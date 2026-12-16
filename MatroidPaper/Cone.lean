import MatroidPaper.Join

/-! A cone obstruction for alternating powers of a weighted shift. -/
namespace MatroidPaper.PP
variable {α G K : Type*} [Field K] {p : ℕ}

lemma inside.map {E : Set α} {s : List (α × G)} (hs : inside E s)
    (σ : G → G → G) (g : G) : inside E (s.map (act σ g)) := by
  constructor
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hs.1 y hy
  · intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    exact fun h => congrArg (σ g) (hs.2 u hu v hv h)

lemma inside.add {E : Set α} {s : List (α × G)} (hs : inside E s) {x : α}
    (hx : x ∉ E) (b : G) : inside (insert x E) ((x,b) :: s) := by
  constructor
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hs.1 y hy)
  · intro y hy z hz he
    rcases List.mem_cons.mp hy with rfl | hy <;> rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · exact (hx (by change x = z.1 at he; rw [he]; exact hs.1 z hz)).elim
    · exact (hx (by change y.1 = x at he; rw [← he]; exact hs.1 y hy)).elim
    · exact hs.2 _ hy _ hz he

variable [Fintype G]

theorem shift_pow_congr (σ : G → G → G) (a : G → K) (m : ℕ) {E : Set α} {n : ℕ}
    {f f' : List (α × G) → K} (h : ∀ s, inside E s → s.length = n → f s = f' s)
    (s : List (α × G)) (hs : inside E s) (hl : s.length = n) :
    (shift (fun g => List.map (act σ g)) a ^ m) f s =
      (shift (fun g => List.map (act σ g)) a ^ m) f' s := by
  induction m generalizing s with
  | zero => simpa only [pow_zero, one_apply_eq_self] using h s hs hl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, shift_apply, shift_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [ih _ (hs.map σ g) (by simpa using hl)]

private def exponent (j : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => j (n+1)

/-- A compatible hierarchy cannot vanish throughout the top dimension.
In fact its shifted top cochain cannot be a coboundary of a cochain shifted
by the same power. Taking the cone over a smaller coordinate set lowers a
hypothetical such equation by one dimension, down to the empty word. -/
theorem descent [Nonempty G] (σ : G → G → G) (a : G → K)
    (hnil : (shift (fun g => List.map (act (α := α) σ g)) a ^ p) = 0)
    (j : ℕ → ℕ) (hj : ∀ n, j (n+1) + j (n+2) = p) (hp : 0 < j 1)
    (hz : (∑ g, a g) = 0) (E : Set α) (he : E.Finite)
    (u : ℕ → List (α × G) → K) (base : u 0 [] = 1)
    (step : ∀ n s, inside E s → s.length = n+1 →
      (shift (fun g => List.map (act σ g)) a ^ j (n+1)) (u (n+1)) s = δ (u n) s) :
    ∃ s, inside E s ∧ s.length = E.ncard ∧ u E.ncard s ≠ 0 := by
  classical
  let D := shift (fun g => List.map (act (α := α) σ g)) a
  let A (n : ℕ) := D ^ exponent j n
  have collapse (n : ℕ) (f : List (α × G) → K) (s : List (α × G)) (hl : s.length = n) :
      A n (A (n+1) f) s = 0 := by
    cases n with
    | zero =>
      have hs := List.length_eq_zero_iff.mp hl
      subst s
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      change (D ^ 0) ((D ^ j 1) f) [] = 0
      rw [pow_zero, one_apply_eq_self, hm, pow_succ', mul_apply_eq_comp]
      simp only [D, shift_apply, List.map_nil, ← Finset.sum_mul, hz, zero_mul]
    | succ n =>
      change (D ^ j (n+1)) ((D ^ j (n+2)) f) s = 0
      have hD : D ^ p = 0 := hnil
      rw [← mul_apply_eq_comp, ← pow_add, hj, hD]
      rfl
  have obstruct (T : Set α) (ht : T.Finite) (hTE : T ⊆ E) (f : List (α × G) → K) :
      ¬ (∀ s, inside T s → s.length = T.ncard →
        A T.ncard (u T.ncard) s = δ (A T.ncard f) s) := by
    induction T, ht using Set.Finite.induction_on generalizing f with
    | empty =>
      intro h
      have h0 := h [] (by simp [inside]) (by simp)
      simp [A, exponent, base, δ] at h0
    | @insert x T hx ht ih =>
      intro h
      rw [Set.ncard_insert_of_notMem hx ht] at h
      let b : G := Classical.choice inferInstance
      let w := u T.ncard - A (T.ncard + 1) f
      let v (s : List (α × G)) := w ((x,b) :: s)
      have cone (s : List (α × G)) (hs : inside T s) (hl : s.length = T.ncard) :
          w s = δ v s := by
        have hs' := hs.add hx b
        have hsE : inside E ((x,b) :: s) :=
          ⟨fun y hy => hTE (hs'.1 y hy), hs'.2⟩
        have hl' : ((x,b) :: s).length = T.ncard + 1 := by simp [hl]
        have hδ : δ w ((x,b) :: s) = 0 := by
          rw [show w = u T.ncard - A (T.ncard + 1) f from rfl, δsub, Pi.sub_apply]
          exact sub_eq_zero.mpr ((step T.ncard _ hsE hl').symm.trans (h _ hs' hl'))
        rw [δ] at hδ
        exact sub_eq_zero.mp hδ
      apply ih (fun z hz' => hTE (Set.mem_insert_of_mem x hz')) v
      intro s hs hl
      have hshift : A T.ncard w s = A T.ncard (δ v) s :=
        shift_pow_congr σ a (exponent j T.ncard) cone s hs hl
      have hcomm : δ (A T.ncard v) = A T.ncard (δ v) :=
        δ_shift_pow (act σ) a _ v
      rw [hcomm, ← hshift]
      dsimp only [w]
      rw [map_sub, Pi.sub_apply, collapse _ _ _ hl, sub_zero]
  by_contra hn
  have vanishes (s : List (α × G)) (hs : inside E s) (hl : s.length = E.ncard) :
      u E.ncard s = (0 : List (α × G) → K) s := by
    by_contra h
    exact hn ⟨s, hs, hl, h⟩
  apply obstruct E he (Set.Subset.refl E) 0
  intro s hs hl
  have hz' : A E.ncard (u E.ncard) s = A E.ncard 0 s :=
    shift_pow_congr σ a (exponent j E.ncard) vanishes s hs hl
  rw [hz', map_zero]
  exact congrFun (map_zero (differential (K := K) (α := α × G))).symm s

end MatroidPaper.PP

import MatroidPaper.Orbit
import MatroidPaper.Heisenberg
import MatroidPaper.Safe

/-! The mask commutes with translation. On its support the weighted
translation operator admits primitives in complementary degrees. -/
namespace MatroidPaper.PP
open scoped Classical
variable {G K β : Type*} [AddCommGroup G] [Fintype G] [Field K]

theorem ladder_mem (ρ : G → β → β) (hz : ∀ x, ρ 0 x = x)
    (ha : ∀ g h x, ρ g (ρ h x) = ρ (g+h) x) (p : ℕ)
    (b : Set β → G → K) (d : Set β → K) {f : List β → K} (hf : f ∈ space ρ K) :
    ladder ρ p b d f ∈ space ρ K := by
  have keep (a : G → K) (n : ℕ) :
      (shift (onWords ρ) a ^ n) f ∈ space ρ K := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact space_shift ρ hz ha a ih
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u x y t
    rw [ladder,ladder,letters_swap u x y t,
      (keep _ _).1.1 u x y t,mul_neg]
  · intro s h
    rw [ladder,(keep _ _).1.2 s h,mul_zero]
  · intro s h
    rw [ladder,(keep _ _).2 s h,mul_zero]

theorem primitive (p : ℕ) [Fact p.Prime] [CharP K p] [Module (ZMod p) G]
    (ρ : G → β → β) (hz : ∀ x, ρ 0 x = x) (ha : ∀ g h x, ρ g (ρ h x) = ρ (g+h) x)
    (a : G → K) (ι : ZMod p →+* K) (hs : Separating p a ι)
    {j : ℕ} (hj : j ≤ p) {f : List β → K} (hf : f ∈ space ρ K)
    (h : (shift (onWords ρ) a ^ (p-j)) f = 0) :
    ∃ y ∈ space ρ K, (shift (onWords ρ) a ^ j) y = f := by
  obtain ⟨b,d,com⟩ := ladder_exists p ρ hz ha a ι hs
  apply integrate (p := p) (shift (onWords ρ) a) (ladder ρ p b d) (space ρ K)
      (fun _ h => space_shift ρ hz ha a h) (fun _ h => ladder_mem ρ hz ha p b d h)
      _ (ladder_zero _ _ _ _) hj hf h
  intro f hf
  apply com
  intro s hn
  have alive : Alive ρ s := by_contra fun h => hn (hf.2 s h)
  exact alive.1 s (List.Subset.refl _) alive.2

def degree (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => p - degree p (n+1)

theorem degree_range {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    1 ≤ degree p (n+1) ∧ degree p (n+1) < p := by
  induction n with
  | zero => rw [degree]; omega
  | succ n ih => rw [degree]; omega

theorem degree_sum {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    degree p (n+1) + degree p (n+2) = p := by
  have h := degree_range hp n
  rw [degree]
  omega

omit [AddCommGroup G] [Fintype G] in
theorem δ_mask (ρ : G → β → β) (f : List β → K) :
    mask ρ (δ (mask ρ (δ f))) = 0 := by
  funext s
  by_cases h : Alive ρ s
  · have eq : δ (mask ρ (δ f)) s = δ (δ f) s := by
      apply δcongr
      intro t ht _
      by_cases hn : t = []
      · subst t
        rw [mask_nil]
        rfl
      have good : Alive ρ t :=
        ⟨fun u hu => h.1 u (fun _ he => ht (hu he)),hn⟩
      simp [mask,good]
    rw [mask,ite_eq_left h,eq,square]
  · simp [mask,h]

theorem sequence_exists (p : ℕ) [hp : Fact p.Prime] [CharP K p] [Module (ZMod p) G]
    (ρ : G → β → β) (hz : ∀ x, ρ 0 x = x) (ha : ∀ g h x, ρ g (ρ h x) = ρ (g+h) x)
    (a : G → K) (ι : ZMod p →+* K) (hzero : ∑ g, a g = 0) (hs : Separating p a ι) :
    ∃ f : ℕ → List β → K, f 0 [] = 1 ∧ (∀ n, Alt (f n)) ∧
      ∀ n, (shift (onWords ρ) a ^ degree p (n+1)) (f (n+1)) = mask ρ (δ (f n)) := by
  let D := shift (onWords ρ) a
  let start : List β → K := fun s => if s = [] then 1 else 0
  have init : Alt start := by
    refine ⟨fun u x y t => by simp [start],?_⟩
    intro s hn
    have ne : s ≠ [] := fun h => hn (h ▸ List.nodup_nil)
    simp [start,ne]
  have zero : D start = 0 := by
    funext s
    rw [show D = shift (onWords ρ) a from rfl,shift_apply]
    cases s <;> simp [start,onWords,hzero]
  let valid (n : ℕ) (f : List β → K) :=
    Alt f ∧ (D ^ (p-degree p (n+1))) (mask ρ (δ f)) = 0
  have begin0 : valid 0 start := by
    refine ⟨init,?_⟩
    have h : ∀ k, 0 < k → (D ^ k) start = 0 := by
      rintro (_|k) hk
      · exact (Nat.not_lt_zero _ hk).elim
      · rw [pow_succ,mul_apply_eq_comp,zero,map_zero]
    have h1 : degree p 1 < p := (degree_range hp.out.two_le 0).2
    change (shift (fun g => List.map (ρ g)) a ^ _) _ = _
    rw [mask_comm ρ hz ha,← δ_shift_pow]
    rw [show (shift (fun g => List.map (ρ g)) a ^ (p-degree p 1)) start = 0 from h _ (by omega)]
    have dz : δ (0 : List β → K) = 0 := map_zero differential
    rw [dz]
    funext s
    simp [mask]
  have pro (n : ℕ) (f : {v // valid n v}) :
      ∃ y : {v // valid (n+1) v}, (D ^ degree p (n+1)) y.val = mask ρ (δ f.val) := by
    have hj := degree_range hp.out.two_le n
    obtain ⟨y,hy,he⟩ := primitive p ρ hz ha a ι hs (j := degree p (n+1)) hj.2.le
      (mask_mem ρ f.property.1.δ) f.property.2
    refine ⟨⟨y,hy.1,?_⟩,he⟩
    have hd : degree p (n+1) + degree p (n+1+1) = p := degree_sum hp.out.two_le n
    rw [show p - degree p (n+1+1) = degree p (n+1) by omega]
    change (shift (fun g => List.map (ρ g)) a ^ _) _ = _
    rw [mask_comm ρ hz ha,← δ_shift_pow]
    change mask ρ (δ ((shift (onWords ρ) a ^ _) y)) = _
    rw [he,δ_mask]
  let f : (n : ℕ) → {v // valid n v} :=
    Nat.rec (motive := fun n => {v // valid n v}) ⟨start,begin0⟩ (fun n v => (pro n v).choose)
  exact ⟨fun n => (f n).val, by simp [f,start],fun n => (f n).property.1,
    fun n => (pro n (f n)).choose_spec⟩

end MatroidPaper.PP

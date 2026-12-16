import MatroidPaper.Cone
import MatroidPaper.Divide
import MatroidPaper.Safe

/-! Pull a hierarchy on labels back to a hierarchy on the source join. -/
namespace MatroidPaper.PP
variable {α β G K : Type*} [Field K] {E : Set α}

private lemma draw_inside {s t : List (α × G)} (hs : inside E s) (ht : t ⊆ s) :
    inside E t :=
  ⟨fun x hx => hs.1 x (ht hx), fun x hx y hy => hs.2 x (ht hx) y (ht hy)⟩

-- List inclusion is membership inclusion, so a lift may repeat faces.
private lemma lift_labels (L : α → β) (l : List α) (t : List β) (ht : t ⊆ l.map L) :
    ∃ r : List α, r ⊆ l ∧ r.map L = t := by
  induction t with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons x t ih =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (ht List.mem_cons_self)
    obtain ⟨r, hr, he⟩ := ih (fun _ hz => ht (List.mem_cons_of_mem _ hz))
    refine ⟨y :: r, ?_, by rw [List.map_cons, he]⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hy
    · exact hr hz

variable [AddCommGroup G] {ρ : G → β → β} {m : ℕ}

private theorem draw_alive (C : Coloring E ρ m) (l : List (List (α × G)))
    (hi : ∀ t ∈ l, inside E t ∧ t ≠ [])
    (hc : ∀ u ∈ l, ∀ v ∈ l, u ⊆ v ∨ v ⊆ u) (hn : l ≠ []) :
    Alive ρ (l.map C.L) := by
  refine ⟨?_, fun h => hn (List.map_eq_nil_iff.mp h)⟩
  intro t ht hne
  obtain ⟨r, hr, he⟩ := lift_labels C.L l t ht
  have hrne : r ≠ [] := by intro h; apply hne; rw [← he, h]; rfl
  rw [← he]
  exact C.moves r (fun u hu => hi u (hr hu))
    (fun u hu v hv => hc u (hr hu) v (hr hv)) hrne

/-- A contributing chain needs as many distinct labels as its length. -/
theorem draw_bound (C : Coloring E ρ m) (f : List β → K) (ha : Alt f) {n : ℕ}
    (s : List (α × G)) (hs : inside E s) (hl : s.length = n) (hn : sd C.L n f s ≠ 0) :
    n ≤ m := by
  classical
  obtain ⟨l, hi, hc, hlen, hv⟩ := sd_witness C.L n f s hl hn
  have hnd : (l.map C.L).Nodup := by
    by_contra h
    exact hv (ha.2 _ h)
  have h := C.bound l
    (fun t ht => ⟨draw_inside hs (hi t ht).1, (hi t ht).2⟩) hc
  have he : letters (l.map C.L) = ((l.map C.L).toFinset : Set β) := by
    ext x
    simp [letters]
  rwa [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_map, hlen] at h

variable [Fintype G]

private theorem draw_shift (C : Coloring E ρ m) (a : G → K) (n : ℕ) (f : List β → K)
    (s : List (α × G)) (hs : inside E s) (hl : s.length = n) :
    shift (fun g => List.map (act (· + ·) g)) a (sd C.L n f) s =
      sd C.L n (shift (fun g => List.map (ρ g)) a f) s := by
  have he : shift (fun g => List.map (ρ g)) a f =
      ∑ g, a g • (fun t : List β => f (t.map (ρ g))) := by
    funext t
    simp only [shift_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [shift_apply, he]
  change _ = sdLinear C.L n (∑ g, a g • (fun t : List β => f (t.map (ρ g)))) s
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact congrArg (a g * ·) (sd_map C.L n f (act (· + ·) g) (ρ g) s hl
    (fun t ht => C.equiv g t (draw_inside hs ht)))

private theorem draw_power (C : Coloring E ρ m) (a : G → K) (k n : ℕ) (f : List β → K)
    (s : List (α × G)) (hs : inside E s) (hl : s.length = n) :
    (shift (fun g => List.map (act (· + ·) g)) a ^ k) (sd C.L n f) s =
      sd C.L n ((shift (fun g => List.map (ρ g)) a ^ k) f) s := by
  induction k generalizing s with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      ← draw_shift C a n _ s hs hl, shift_apply, shift_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [ih _ (hs.map (· + ·) g) (by simpa using hl)]

/-- On valid source words every nonempty label subface moves, so the
support mask leaves the pulled-back coboundary unchanged. -/
theorem draw (C : Coloring E ρ m) (a : G → K) (j : ℕ → ℕ) (f : ℕ → List β → K)
    (step : ∀ n, (shift (fun g => List.map (ρ g)) a ^ j (n+1)) (f (n+1)) =
      mask ρ (δ (f n))) (n : ℕ) (s : List (α × G)) (hs : inside E s)
    (hl : s.length = n+1) :
    (shift (fun g => List.map (act (· + ·) g)) a ^ j (n+1)) (sd C.L (n+1) (f (n+1))) s =
      δ (sd C.L n (f n)) s := by
  rw [draw_power C a _ _ _ s hs hl, step, ← subdivision]
  by_contra h
  have hd : sd C.L (n+1) (mask ρ (δ (f n)) - δ (f n)) s ≠ 0 := by
    change sdLinear C.L (n+1) (mask ρ (δ (f n)) - δ (f n)) s ≠ 0
    rw [map_sub, Pi.sub_apply]
    exact sub_ne_zero.mpr h
  obtain ⟨l, hi, hc, hlen, hv⟩ := sd_witness C.L _ _ s hl hd
  have ha := draw_alive C l
    (fun t ht => ⟨draw_inside hs (hi t ht).1, (hi t ht).2⟩) hc (by intro h; simp [h] at hlen)
  apply hv
  rw [Pi.sub_apply, mask, ite_eq_left ha, sub_self]

end MatroidPaper.PP

import MatroidPaper.Join
import MatroidPaper.Alternating

/-! Alternating cochains supported on nonempty words with no nonempty invariant subface. -/
namespace MatroidPaper.PP
variable {G β : Type*}

def Safe (ρ : G → β → β) (s : List β) : Prop :=
  ∀ t : List β, t ⊆ s → t ≠ [] → ∃ g, ρ g '' letters t ≠ letters t

def Alive (ρ : G → β → β) (s : List β) : Prop := Safe ρ s ∧ s ≠ []

noncomputable def space (ρ : G → β → β) (K : Type*) [Field K] :
    Submodule K (List β → K) where
  carrier := {f | Alt f ∧ ∀ s, ¬ Alive ρ s → f s = 0}
  zero_mem' := by
    exact ⟨⟨fun _ _ _ _ => neg_zero.symm, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro u x y t
      simp only [Pi.add_apply, hf.1.1 u x y t, hg.1.1 u x y t, neg_add]
    · intro s h
      simp only [Pi.add_apply, hf.1.2 s h, hg.1.2 s h, add_zero]
    · intro s h
      simp only [Pi.add_apply, hf.2 s h, hg.2 s h, add_zero]
  smul_mem' := by
    intro c f hf
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro u x y t
      simp only [Pi.smul_apply, hf.1.1 u x y t, smul_neg]
    · intro s h
      simp only [Pi.smul_apply, hf.1.2 s h, smul_zero]
    · intro s h
      simp only [Pi.smul_apply, hf.2 s h, smul_zero]

theorem alive_map [AddCommGroup G] (ρ : G → β → β) (hz : ∀ x, ρ 0 x = x)
    (ha : ∀ g h x, ρ g (ρ h x) = ρ (g + h) x) (g : G) (s : List β) :
    Alive ρ (s.map (ρ g)) ↔ Alive ρ s := by
  have push (k : G) (l : List β) (hl : Alive ρ l) : Alive ρ (l.map (ρ k)) := by
    refine ⟨?_, fun h => hl.2 (List.map_eq_nil_iff.mp h)⟩
    intro t ht hn
    by_contra h
    -- Any invariant subface also lies in the original word by the inverse action.
    have fixed : ρ (-k) '' letters t = letters t := by
      by_contra hne
      exact h ⟨-k, hne⟩
    apply h
    refine hl.1 t ?_ hn
    intro x hx
    have hm : x ∈ ρ (-k) '' letters t := by rw [fixed]; exact hx
    obtain ⟨y, hy, rfl⟩ := hm
    obtain ⟨z, hz', rfl⟩ := List.mem_map.mp (ht hy)
    rw [ha, neg_add_cancel, hz]
    exact hz'
  refine ⟨fun h => ?_, push g s⟩
  have inv : ρ (-g) ∘ ρ g = id := funext fun x => by
    simp only [Function.comp_apply, ha, neg_add_cancel, hz, id_eq]
  simpa only [List.map_map, inv, List.map_id] using push (-g) _ h

private theorem swap_letters (u : List β) (x y : β) (t : List β) :
    letters (u ++ x :: y :: t) = letters (u ++ y :: x :: t) := by
  ext z
  simp [letters, or_left_comm]

variable {K : Type*} [Field K]

theorem space_mul (ρ : G → β → β) {f : List β → K} (hf : f ∈ space ρ K)
    (c : Set β → K) : (fun s => c (letters s) * f s) ∈ space ρ K := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u x y t
    simp only [swap_letters u x y t, hf.1.1 u x y t, mul_neg]
  · intro s h
    simp only [hf.1.2 s h, mul_zero]
  · intro s h
    simp only [hf.2 s h, mul_zero]

theorem space_shift [AddCommGroup G] [Fintype G] (ρ : G → β → β)
    (hz : ∀ x, ρ 0 x = x) (ha : ∀ g h x, ρ g (ρ h x) = ρ (g + h) x)
    (a : G → K) {f : List β → K} (hf : f ∈ space ρ K) :
    shift (fun g => List.map (ρ g)) a f ∈ space ρ K := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u x y t
    simp only [shift_apply, List.map_append, List.map_cons]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hf.1.1 _ _ _ _, mul_neg]
  · intro s h
    rw [shift_apply]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [hf.1.2 _ (fun hn => h (List.Nodup.of_map (ρ g) hn)), mul_zero]
  · intro s h
    rw [shift_apply]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [hf.2 _ (fun ha' => h ((alive_map ρ hz ha g s).mp ha')), mul_zero]

open scoped Classical in
noncomputable def mask (ρ : G → β → β) (f : List β → K) (s : List β) :=
  if Alive ρ s then f s else 0

theorem mask_mem (ρ : G → β → β) {f : List β → K} (hf : Alt f) :
    mask ρ f ∈ space ρ K := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u x y t
    have transfer {v w : List β} (he : letters v = letters w) (hv : Safe ρ v) :
        Safe ρ w := by
      intro l hl hn
      exact hv l (show letters l ⊆ letters v by rw [he]; exact hl) hn
    have he := swap_letters u x y t
    have hs : Alive ρ (u ++ x :: y :: t) ↔ Alive ρ (u ++ y :: x :: t) :=
      ⟨fun h => ⟨transfer he h.1, by simp⟩, fun h => ⟨transfer he.symm h.1, by simp⟩⟩
    by_cases h : Alive ρ (u ++ x :: y :: t)
    · rw [mask, mask, ite_eq_left h, ite_eq_left (hs.mp h), hf.1 u x y t]
    · rw [mask, mask, ite_eq_right h, ite_eq_right (mt hs.mpr h), neg_zero]
  · intro s h
    simp [mask, hf.2 s h]
  · intro s h
    exact ite_eq_right h

theorem mask_nil (ρ : G → β → β) (f : List β → K) : mask ρ f [] = 0 := by
  simp [mask, Alive]

theorem mask_comm [AddCommGroup G] [Fintype G] (ρ : G → β → β)
    (hz : ∀ x, ρ 0 x = x) (ha : ∀ g h x, ρ g (ρ h x) = ρ (g + h) x)
    (a : G → K) (j : ℕ) (f : List β → K) :
    (shift (fun g => List.map (ρ g)) a ^ j) (mask ρ f) =
      mask ρ ((shift (fun g => List.map (ρ g)) a ^ j) f) := by
  induction j with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ j ih =>
    simp only [pow_succ', mul_apply_eq_comp, ih]
    funext s
    by_cases h : Alive ρ s <;> simp [shift_apply, mask, alive_map ρ hz ha, h]

end MatroidPaper.PP

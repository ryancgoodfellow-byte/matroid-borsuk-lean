import MatroidPaper.Ground

/-! Relabeling a finite matroid on its ground subtype preserves the two
cyclic-flat scores, including ties, and the exact partition minimum. -/
namespace MatroidPaper.LMR
open Set Matroid Gap
variable {α : Type*} {M : Matroid α}

private theorem image_onE_subset (X : Set ↥M.E) : Subtype.val '' X ⊆ M.E := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

private theorem image_onE_exists {Y : Set α} (hy : Y ⊆ M.E) :
    ∃ X : Set ↥M.E, Subtype.val '' X = Y :=
  ⟨Subtype.val ⁻¹' Y, image_preimage_eq_of_subset fun x hx => ⟨⟨x, hy hx⟩, rfl⟩⟩

private theorem image_onE_injective :
    Function.Injective (fun X : Set ↥M.E => Subtype.val '' X) :=
  Set.image_injective.mpr Subtype.val_injective

theorem onE_eRk (X : Set ↥M.E) :
    (onE M).eRk X = M.eRk (Subtype.val '' X) := by
  rw [onE, Matroid.comapOn, Matroid.restrict_eRk_eq _ (Set.subset_univ X), Matroid.eRk_comap]

theorem onE_score (X : Set ↥M.E) : score (onE M) X = score M (Subtype.val '' X) := by
  unfold score
  rw [onE_eRk, ncard_image_of_injective _ Subtype.val_injective]

private theorem onE_two (h : TwoBases M) : TwoBases (onE M) := by
  obtain ⟨P, Q, hp, hq, hne⟩ := h
  obtain ⟨X, rfl⟩ := image_onE_exists hp.subset_ground
  obtain ⟨Y, rfl⟩ := image_onE_exists hq.subset_ground
  exact ⟨X, Y, (onE_base X).mpr hp, (onE_base Y).mpr hq, fun he => hne (by rw [he])⟩

private theorem least_of_f_eq {k : ℕ} (h : f M = (k : ℕ∞)) :
    IsLeast {n | Partition M n} k := by
  have low (n : ℕ) (hn : Partition M n) : k ≤ n := by
    have le : f M ≤ (n : ℕ∞) :=
      iInf_le (fun m : {l : ℕ // Partition M l} => (m.val : ℕ∞)) ⟨n, hn⟩
    rw [h, Nat.cast_le] at le
    exact le
  refine ⟨?_, fun n hn => low n hn⟩
  change Partition M k
  by_contra no
  have big : ((k + 1 : ℕ) : ℕ∞) ≤ f M := by
    apply le_iInf
    rintro ⟨n, hn⟩
    have ne : k ≠ n := fun he => no (he.symm ▸ hn)
    exact Nat.cast_le.mpr (Nat.succ_le_of_lt (lt_of_le_of_ne (low n hn) ne))
  rw [h, Nat.cast_le] at big
  omega

variable [M.Finite]

private theorem closure_rank_test {X : Set α} {e : α} (hx : X ⊆ M.E) (he : e ∈ M.E) :
    e ∈ M.closure X ↔ M.eRk (insert e X) = M.eRk X := by
  constructor
  · intro hc
    rw [← M.eRk_closure_eq (insert e X), closure_insert_eq_of_mem_closure hc, M.eRk_closure_eq]
  · intro eq
    have h := (M.isRkFinite_set X).closure_eq_closure_of_subset_of_eRk_ge_eRk
      (subset_insert e X) eq.le
    rw [h]
    exact M.subset_closure _ (insert_subset he hx) (mem_insert _ _)

theorem onE_mem_closure (X : Set ↥M.E) (x : ↥M.E) :
    x ∈ (onE M).closure X ↔ x.val ∈ M.closure (Subtype.val '' X) := by
  let _ : Finite ↥M.E := M.ground_finite
  have ground : (onE M).E = univ := rfl
  have hX : X ⊆ (onE M).E := by rw [ground]; exact subset_univ _
  have hx : x ∈ (onE M).E := by rw [ground]; exact mem_univ _
  rw [closure_rank_test hX hx, closure_rank_test (image_onE_subset X) x.property,
    onE_eRk, onE_eRk, image_insert_eq]

theorem onE_closure (X : Set ↥M.E) :
    Subtype.val '' ((onE M).closure X) = M.closure (Subtype.val '' X) := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (onE_mem_closure X x).mp hx
  · intro he
    let x : ↥M.E := ⟨e, M.closure_subset_ground _ he⟩
    exact ⟨x, (onE_mem_closure X x).mpr he, rfl⟩

theorem onE_cyclic (X : Set ↥M.E) :
    CyclicFlat (onE M) X ↔ CyclicFlat M (Subtype.val '' X) := by
  rw [cyclicFlat_iff_mem, cyclicFlat_iff_mem, isFlat_iff_closure_eq, isFlat_iff_closure_eq,
    ← onE_closure X]
  have trace (e : ↥M.E) : e ∈ (onE M).closure (X \ {e}) ↔
      e.val ∈ M.closure ((Subtype.val '' X) \ {e.val}) := by
    rw [onE_mem_closure, image_sdiff Subtype.val_injective, image_singleton]
  constructor
  · rintro ⟨hf, hc⟩
    refine ⟨by rw [hf], ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact (trace e).mp (hc e he)
  · rintro ⟨hf, hc⟩
    exact ⟨image_onE_injective hf, fun e he => (trace e).mpr (hc _ ⟨e, he, rfl⟩)⟩

theorem literal_scores_finite (M : Matroid α) [M.Finite] (two : TwoBases M) :
    ∃ H X, CyclicFlat M H ∧ CyclicFlat M X ∧ X ≠ H ∧
      (∀ Y, CyclicFlat M Y → score M Y ≤ score M H) ∧
      (∀ Y, CyclicFlat M Y → Y ≠ H → score M Y ≤ score M X) ∧
      ∃ k : ℕ, IsLeast {n | Partition M n} k ∧
        (k : ℤ) = 2 + score M H - score M X ∧ f M = k := by
  let _ : Finite ↥M.E := M.ground_finite
  obtain ⟨H, X, hh, hx, ne, hm, hs, k, _, eq, hk⟩ := literal_scores (onE M) (onE_two two)
  have fk : f M = k := by rw [f_eq, ← onE_number, ← f_eq, hk]
  refine ⟨Subtype.val '' H, Subtype.val '' X, (onE_cyclic H).mp hh, (onE_cyclic X).mp hx,
    image_onE_injective.ne ne, ?_, ?_, k, least_of_f_eq fk, ?_, fk⟩
  · intro Y hy
    obtain ⟨Z, rfl⟩ := image_onE_exists hy.1.subset_ground
    rw [← onE_score, ← onE_score]
    exact hm _ ((onE_cyclic Z).mpr hy)
  · intro Y hy hne
    obtain ⟨Z, rfl⟩ := image_onE_exists hy.1.subset_ground
    rw [← onE_score, ← onE_score]
    exact hs _ ((onE_cyclic Z).mpr hy) (fun he => hne (by rw [he]))
  · rw [← onE_score, ← onE_score]
    exact eq

end MatroidPaper.LMR

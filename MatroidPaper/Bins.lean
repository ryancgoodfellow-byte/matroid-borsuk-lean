import MatroidPaper.Levels

/-!
The labels required by the two-bin Tucker argument in Section 2.
Use the lower levels for assignments with no basis. Above these levels,
choose a basis from the union of the two families of contained bases. The
family does not change on swapping bins. Along a chain, witnesses in
opposite bins are disjoint and hence have different colors.
-/

open Set Matroid
namespace MatroidPaper.Bins

variable {α : Type*} {M : Matroid α} {A B X Y : Set α} {D k : ℕ}

def Good (E A B : Set α) : Prop :=
  A ⊆ E ∧ B ⊆ E ∧ Disjoint A B ∧ (A ∪ B).Nonempty

def Labeling (E : Set α) (m : ℕ) : Prop :=
  ∃ L : Set α → Set α → ℕ × Bool,
    (∀ A B, Good E A B → 1 ≤ (L A B).1 ∧ (L A B).1 ≤ m) ∧
    (∀ A B, Good E A B → L B A = ((L A B).1, !(L A B).2)) ∧
    ∀ A B X Y, Good E A B → Good E X Y → A ⊆ X → B ⊆ Y →
      (L A B).1 = (L X Y).1 → (L A B).2 = (L X Y).2

private abbrev Base (M : Matroid α) := {U : Set α // M.IsBase U}

private def eligible (M : Matroid α) (A B : Set α) : Set (Base M) :=
  {U | U.val ⊆ A ∨ U.val ⊆ B}

private theorem eligible_swap (M : Matroid α) (A B : Set α) :
    eligible M B A = eligible M A B := by
  ext U
  exact or_comm

/-- The arbitrary fallback is never used on an occupied family. -/
private noncomputable def pick (M : Matroid α) (T : Set (Base M)) : Base M := by
  classical
  exact if h : T.Nonempty then h.choose else ⟨M.exists_isBase.choose, M.exists_isBase.choose_spec⟩

private theorem pick_mem {T : Set (Base M)} (h : T.Nonempty) : pick M T ∈ T := by
  unfold pick
  split
  · exact h.choose_spec
  · contradiction

private noncomputable def side (U A : Set α) : Bool := by
  classical
  exact if U ⊆ A then true else false

private theorem side_swap [M.RankPos] (h : Good M.E A B) {U : Base M}
    (hu : U ∈ eligible M A B) : side U.val B = !(side U.val A) := by
  obtain ⟨e, he⟩ := U.property.nonempty
  rcases hu with hl | hr
  · have hn : ¬ U.val ⊆ B := fun hb => Set.disjoint_left.mp h.2.2.1 (hl he) (hb he)
    simp [side, hl, hn]
  · have hn : ¬ U.val ⊆ A := fun ha => Set.disjoint_left.mp h.2.2.1 (ha he) (hr he)
    simp [side, hr, hn]

private theorem side_chain (h : Good M.E X Y) (ha : A ⊆ X) (hb : B ⊆ Y)
    {U V : Base M} (hu : U ∈ eligible M A B) (hv : V ∈ eligible M X Y)
    (hn : ¬ Disjoint U.val V.val) : side U.val A = side V.val X := by
  by_cases hl : U.val ⊆ A
  · have hx : V.val ⊆ X := Or.resolve_right hv fun hy =>
      hn (h.2.2.1.mono (hl.trans ha) hy)
    simp [side, hl, hx]
  · have hr : U.val ⊆ B := Or.resolve_left hu hl
    have hx : ¬ V.val ⊆ X := fun hx => hn (h.2.2.1.symm.mono (hr.trans hb) hx)
    simp [side, hl, hx]

private noncomputable def offset (M : Matroid α) (D : ℕ) : ℕ :=
  2 * (M.eRank.toNat - 1) + D

variable [Finite α]

private theorem valid_of_empty (h : Good M.E A B) (hn : ¬ (eligible M A B).Nonempty) :
    Levels.Valid M A B := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,?_,?_⟩
  · apply lt_of_not_ge
    intro hr
    obtain ⟨U,hu,hsub⟩ := ((spanning_iff_eRk_le h.1).mpr hr).exists_isBase_subset
    exact hn ⟨⟨U,hu⟩,Or.inl hsub⟩
  · apply lt_of_not_ge
    intro hr
    obtain ⟨U,hu,hsub⟩ := ((spanning_iff_eRk_le h.2.1).mpr hr).exists_isBase_subset
    exact hn ⟨⟨U,hu⟩,Or.inr hsub⟩

private noncomputable def combined (M : Matroid α) (D : ℕ) (color : Base M → Fin k)
    (A B : Set α) : ℕ × Bool := by
  classical
  exact if (eligible M A B).Nonempty then
    (offset M D + (color (pick M (eligible M A B))).val + 1, side (pick M (eligible M A B)).val A)
    else Levels.label M D A B

theorem labeling_of_coloring [M.RankPos] (hd : Levels.Bound M D)
    (color : {A : Set α // M.IsBase A} → Fin k)
    (proper : ∀ A B : {U : Set α // M.IsBase U}, Disjoint A.val B.val → color A ≠ color B) :
    Labeling M.E (2 * (M.eRank.toNat - 1) + D + k) := by
  refine ⟨combined M D color, ?_, ?_, ?_⟩
  · intro A B h
    by_cases ho : (eligible M A B).Nonempty
    · simp only [combined, ite_eq_left ho, offset]
      have := (color (pick M (eligible M A B))).isLt
      omega
    · simp only [combined, ite_eq_right ho]
      obtain ⟨h1,h2⟩ := Levels.label_bounds hd (valid_of_empty h ho)
      exact ⟨h1, h2.trans (Nat.le_add_right _ _)⟩
  · intro A B h
    by_cases ho : (eligible M A B).Nonempty
    · have ho' : (eligible M B A).Nonempty := by rwa [eligible_swap M A B]
      simp only [combined, ite_eq_left ho', ite_eq_left ho, eligible_swap M A B]
      exact Prod.ext rfl (side_swap h (pick_mem ho))
    · have ho' : ¬ (eligible M B A).Nonempty := by rwa [eligible_swap M A B]
      simpa only [combined, ite_eq_right ho', ite_eq_right ho] using
        Levels.label_swap M D (valid_of_empty h ho)
  · intro A B X Y h g ha hb he
    by_cases ho : (eligible M A B).Nonempty
    · have hp : (eligible M X Y).Nonempty := by
        obtain ⟨U,hu⟩ := ho
        change U.val ⊆ A ∨ U.val ⊆ B at hu
        exact ⟨U, hu.imp (fun hl => hl.trans ha) (fun hr => hr.trans hb)⟩
      simp only [combined, ite_eq_left ho, ite_eq_left hp] at he ⊢
      apply side_chain g ha hb (pick_mem ho) (pick_mem hp)
      intro hdis
      apply proper _ _ hdis
      exact Fin.ext (by omega)
    · have hv := valid_of_empty h ho
      by_cases hp : (eligible M X Y).Nonempty
      · have hle := (Levels.label_bounds hd hv).2
        simp only [combined, ite_eq_right ho, ite_eq_left hp, offset] at he
        omega
      · simp only [combined, ite_eq_right ho, ite_eq_right hp] at he ⊢
        exact Levels.label_chain hd hv (valid_of_empty g hp) ha hb he

end MatroidPaper.Bins

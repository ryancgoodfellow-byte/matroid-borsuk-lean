import MatroidPaper.Components

/-! A subset is a direct summand when independence is tested separately
on that subset and on its complement in the ground set. The minimal
nonempty such subsets are precisely the components counted in the bound. -/

open Set
namespace MatroidPaper
variable {α : Type*} {M : Matroid α} {S : Set α} {x y : α}

def IsSummand (M : Matroid α) (S : Set α) : Prop :=
  S ⊆ M.E ∧ ∀ X ⊆ M.E, M.Indep X ↔ M.Indep (X ∩ S) ∧ M.Indep (X \ S)

def NoCrossing (M : Matroid α) (S : Set α) : Prop :=
  ∀ C, M.IsCircuit C → C ⊆ S ∨ Disjoint C S

theorem isSummand_iff_noCrossing (hs : S ⊆ M.E) :
    IsSummand M S ↔ NoCrossing M S := by
  constructor
  · rintro ⟨_, h⟩ C hc
    by_cases hsub : C ⊆ S
    · exact Or.inl hsub
    right
    apply Set.disjoint_left.mpr
    intro e he hes
    have hi : M.Indep (C ∩ S) :=
      hc.ssubset_indep ⟨inter_subset_left, fun hle => hsub (hle.trans inter_subset_right)⟩
    have hj : M.Indep (C \ S) :=
      hc.ssubset_indep ⟨sdiff_subset, fun hle => (hle he).2 hes⟩
    exact hc.not_indep ((h C hc.subset_ground).mpr ⟨hi, hj⟩)
  · intro h
    refine ⟨hs, ?_⟩
    intro X hx
    constructor
    · exact fun hi => ⟨hi.subset inter_subset_left, hi.subset sdiff_subset⟩
    rintro ⟨hi, hj⟩
    by_contra hn
    have hd : M.Dep X := ⟨hn, hx⟩
    obtain ⟨C, hcx, hc⟩ := hd.exists_isCircuit_subset
    rcases h C hc with hcs | hdis
    · exact hc.not_indep (hi.subset fun _ he => ⟨hcx he, hcs he⟩)
    · exact hc.not_indep (hj.subset fun _ he => ⟨hcx he, Set.disjoint_left.mp hdis he⟩)

lemma NoCrossing.mem_iff (hs : NoCrossing M S)
    (h : Relation.EqvGen (SameCircuit M) x y) : x ∈ S ↔ y ∈ S := by
  induction h with
  | rel x y h =>
    obtain ⟨C, hc, hx, hy⟩ := h
    rcases hs C hc with hsub | hd
    · exact ⟨fun _ => hsub hy, fun _ => hsub hx⟩
    · exact ⟨fun h => (Set.disjoint_left.mp hd hx h).elim,
             fun h => (Set.disjoint_left.mp hd hy h).elim⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma IsSummand.contains_component (hs : IsSummand M S) (hx : x ∈ S) :
    component M x ⊆ S := by
  have hn := (isSummand_iff_noCrossing hs.1).mp hs
  exact fun _ hy => (hn.mem_iff hy.2).mp hx

theorem isSummand_iff_union :
    IsSummand M S ↔ ∃ P ⊆ components M, S = ⋃₀ P := by
  constructor
  · intro hs
    refine ⟨{C ∈ components M | C ⊆ S}, fun _ h => h.1, ?_⟩
    ext e
    constructor
    · intro he
      exact ⟨component M e, ⟨⟨e, hs.1 he, rfl⟩, hs.contains_component he⟩,
        component_self (hs.1 he)⟩
    · rintro ⟨C, hC, he⟩
      exact hC.2 he
  · rintro ⟨P, hp, rfl⟩
    have hs : ⋃₀ P ⊆ M.E := by
      rintro e ⟨C, hc, he⟩
      obtain ⟨x, _, rfl⟩ := hp hc
      exact he.1
    apply (isSummand_iff_noCrossing hs).mpr
    intro C hc
    by_cases hsub : C ⊆ ⋃₀ P
    · exact Or.inl hsub
    right
    apply Set.disjoint_left.mpr
    rintro e he ⟨D, hd, hed⟩
    obtain ⟨x, _, rfl⟩ := hp hd
    have hcx : C ⊆ component M x := (component_eq hed) ▸ circuit_in_component hc he
    exact hsub fun _ hy => ⟨_, hd, hcx hy⟩

theorem noCrossing_iff_union (hs : S ⊆ M.E) :
    NoCrossing M S ↔ ∃ P ⊆ components M, S = ⋃₀ P :=
  (isSummand_iff_noCrossing hs).symm.trans isSummand_iff_union

theorem component_summand (hx : x ∈ M.E) : IsSummand M (component M x) := by
  apply isSummand_iff_union.mpr
  exact ⟨{component M x}, singleton_subset_iff.mpr ⟨x, hx, rfl⟩, by simp⟩

theorem mem_components_iff_minimal :
    S ∈ components M ↔ IsSummand M S ∧ S.Nonempty ∧
      ∀ T, IsSummand M T → T.Nonempty → T ⊆ S → T = S := by
  constructor
  · rintro ⟨e, he, rfl⟩
    refine ⟨component_summand he, ⟨e, component_self he⟩, ?_⟩
    rintro T ht ⟨f, hf⟩ hsub
    apply Subset.antisymm hsub
    rw [← component_eq (hsub hf)]
    exact ht.contains_component hf
  · rintro ⟨hs, ⟨e, he⟩, hmin⟩
    have hg := hs.1 he
    exact ⟨e, hg, hmin _ (component_summand hg) ⟨e, component_self hg⟩
      (hs.contains_component he)⟩

open Matroid

/-- Extend two independent traces to bases on the two sides of a cut.
This step alone needs no hypothesis that the cut splits the matroid. -/
private lemma extend_traces {X : Set α} (hx : X ⊆ M.E)
    (hi : M.Indep (X ∩ S)) (hj : M.Indep (X \ S)) :
    ∃ A B, (M ↾ S).IsBase A ∧ (M ↾ (M.E \ S)).IsBase B ∧ X ⊆ A ∪ B := by
  have hl : (M ↾ S).Indep (X ∩ S) := restrict_indep_iff.mpr ⟨hi, inter_subset_right⟩
  have hr : (M ↾ (M.E \ S)).Indep (X \ S) :=
    restrict_indep_iff.mpr ⟨hj, fun _ h => ⟨hx h.1, h.2⟩⟩
  obtain ⟨A, ha, hxa⟩ := hl.exists_isBase_superset
  obtain ⟨B, hb, hxb⟩ := hr.exists_isBase_superset
  refine ⟨A, B, ha, hb, ?_⟩
  intro e he
  by_cases hes : e ∈ S
  · exact Or.inl (hxa ⟨he, hes⟩)
  · exact Or.inr (hxb ⟨he, hes⟩)

/-- Direct sum in the bases convention of López-Campos, Meunier and
Ramírez Alfonsín, §3.2. Both factors retain the original element labels. -/
theorem isSummand_iff_base_union (hs : S ⊆ M.E) :
    IsSummand M S ↔ ∀ X, M.IsBase X ↔
      ∃ A B, (M ↾ S).IsBase A ∧ (M ↾ (M.E \ S)).IsBase B ∧ X = A ∪ B := by
  constructor
  · intro h
    have combine {A B : Set α} (ha : (M ↾ S).IsBase A) (hb : (M ↾ (M.E \ S)).IsBase B) :
        M.Indep (A ∪ B) := by
      have a := (isBase_restrict_iff hs).mp ha
      have b := (isBase_restrict_iff (M := M) (show M.E \ S ⊆ M.E from sdiff_subset)).mp hb
      refine (h.2 _ (union_subset (a.subset.trans hs) (b.subset.trans sdiff_subset))).mpr
        ⟨a.indep.subset ?_, b.indep.subset ?_⟩
      · rintro e ⟨he, hes⟩
        exact he.resolve_right fun heb => (b.subset heb).2 hes
      · rintro e ⟨he, hes⟩
        exact he.resolve_left fun hea => hes (a.subset hea)
    intro X
    constructor
    · intro hx
      obtain ⟨A, B, ha, hb, hsub⟩ := extend_traces (S := S) hx.subset_ground
        (hx.indep.subset inter_subset_left) (hx.indep.subset sdiff_subset)
      exact ⟨A, B, ha, hb, hx.eq_of_subset_indep (combine ha hb) hsub⟩
    · rintro ⟨A, B, ha, hb, rfl⟩
      obtain ⟨X, hx, hsub⟩ := (combine ha hb).exists_isBase_superset
      have a := (isBase_restrict_iff hs).mp ha
      have b := (isBase_restrict_iff (M := M) (show M.E \ S ⊆ M.E from sdiff_subset)).mp hb
      have eqA : A = X ∩ S := a.eq_of_subset_indep (hx.indep.subset inter_subset_left)
        (subset_inter (subset_union_left.trans hsub) a.subset) inter_subset_right
      have eqB : B = X \ S := b.eq_of_subset_indep (hx.indep.subset sdiff_subset)
        (fun _ he => ⟨hsub (Or.inr he), (b.subset he).2⟩)
        (fun _ he => ⟨hx.subset_ground he.1, he.2⟩)
      have eq : A ∪ B = X := by
        apply Subset.antisymm hsub
        intro e he
        by_cases hes : e ∈ S
        · exact Or.inl (eqA.symm ▸ (show e ∈ X ∩ S from ⟨he, hes⟩))
        · exact Or.inr (eqB.symm ▸ (show e ∈ X \ S from ⟨he, hes⟩))
      exact eq.symm ▸ hx
  · intro h
    refine ⟨hs, ?_⟩
    intro X hx
    constructor
    · exact fun hi => ⟨hi.subset inter_subset_left, hi.subset sdiff_subset⟩
    rintro ⟨hi, hj⟩
    obtain ⟨A, B, ha, hb, hsub⟩ := extend_traces hx hi hj
    exact ((h _).mpr ⟨A, B, ha, hb, rfl⟩).indep.subset hsub

end MatroidPaper

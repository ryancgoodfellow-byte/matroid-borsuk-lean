import MatroidPaper.Borsuk
import MatroidPaper.Gap

/-! The reduction to disjointness in the diameter graph. The two summands
are tagged because mathlib's binary matroid sum lives on a sum type. -/

namespace MatroidPaper

open Set Matroid

variable {α : Type*} {M : Matroid α} {H A B : Set α}

noncomputable def reflected (M : Matroid α) (H : Set α) : Matroid (α ⊕ α) :=
  (M ↾ H).sum (M✶ ↾ (M.E \ H))

def DisjColorable (M : Matroid α) (k : ℕ) : Prop :=
  ∃ f : Bases M → Fin k, ∀ A B, Disjoint A.val B.val → f A ≠ f B

def reflectSet (M : Matroid α) (H A : Set α) : Set (α ⊕ α) :=
  Gap.combine (A ∩ H) ((M.E \ A) ∩ (M.E \ H))

private lemma mem_left {x : α} :
    Sum.inl x ∈ reflectSet M H A ↔ x ∈ A ∩ H := by
  simp [reflectSet, Gap.combine]

private lemma mem_right {x : α} :
    Sum.inr x ∈ reflectSet M H A ↔ x ∈ (M.E \ A) ∩ (M.E \ H) := by
  simp [reflectSet, Gap.combine]

lemma reflectSet_injective (ha : A ⊆ M.E) (hb : B ⊆ M.E)
    (eq : reflectSet M H A = reflectSet M H B) : A = B := by
  ext x
  by_cases h : x ∈ H
  · have e : x ∈ A ∩ H ↔ x ∈ B ∩ H := by
      rw [← mem_left (M := M), eq, mem_left]
    exact ⟨fun hx => (e.mp ⟨hx, h⟩).1, fun hx => (e.mpr ⟨hx, h⟩).1⟩
  · have e : x ∈ (M.E \ A) ∩ (M.E \ H) ↔ x ∈ (M.E \ B) ∩ (M.E \ H) := by
      rw [← mem_right, eq, mem_right]
    constructor
    · intro hx
      by_contra hn
      exact (e.mpr ⟨⟨ha hx, hn⟩, ha hx, h⟩).1.2 hx
    · intro hx
      by_contra hn
      exact (e.mp ⟨⟨hb hx, hn⟩, hb hx, h⟩).1.2 hx

lemma reflectSet_disjoint_iff :
    Disjoint (reflectSet M H A) (reflectSet M H B) ↔
      Disjoint (A ∩ H) (B ∩ H) ∧ M.E \ H ⊆ A ∪ B := by
  constructor
  · intro dis
    refine ⟨Set.disjoint_left.mpr fun _ ha hb =>
      Set.disjoint_left.mp dis (mem_left.mpr ha) (mem_left.mpr hb), ?_⟩
    intro x hx
    by_cases a : x ∈ A
    · exact Or.inl a
    right
    by_contra b
    exact Set.disjoint_left.mp dis (mem_right.mpr ⟨⟨hx.1, a⟩, hx⟩)
      (mem_right.mpr ⟨⟨hx.1, b⟩, hx⟩)
  · rintro ⟨dis, cover⟩
    apply Set.disjoint_left.mpr
    rintro (x | x) ha hb
    · exact Set.disjoint_left.mp dis (mem_left.mp ha) (mem_left.mp hb)
    · have h := mem_right.mp ha
      exact (mem_right.mp hb).1.2 ((cover h.2).resolve_left h.1.2)

/-- Every pair of bases of the two factors comes from an original basis.
First avoid the dual factor, then extend the primal factor. Maximality of
the dual basis forces equality on the complemented coordinates. -/
theorem lift_reflected (hH : H ⊆ M.E) {X : Set (α ⊕ α)}
    (hx : (reflected M H).IsBase X) :
    ∃ A, M.IsBase A ∧ reflectSet M H A = X := by
  let I := Sum.inl ⁻¹' X
  let Z := Sum.inr ⁻¹' X
  have pair : (M ↾ H).IsBase I ∧ (M✶ ↾ (M.E \ H)).IsBase Z :=
    sum_isBase_iff.mp hx
  have hi : M.IsBasis I H := (isBase_restrict_iff hH).mp pair.1
  have hz : M✶.IsBasis Z (M.E \ H) :=
    (isBase_restrict_iff (M := M✶) (show M.E \ H ⊆ M✶.E from sdiff_subset)).mp pair.2
  obtain ⟨_, P, hp, hd⟩ := dual_indep_iff_exists'.mp hz.indep
  have sub : P ⊆ M.E \ Z :=
    fun _ h => ⟨hp.subset_ground h, fun z => Set.disjoint_left.mp hd z h⟩
  have span := hp.spanning_of_superset sub sdiff_subset
  have hs : H ⊆ M.E \ Z := fun _ h => ⟨hH h, fun z => (hz.subset z).2 h⟩
  obtain ⟨A, hA, left⟩ := hi.exists_isBasis_inter_eq_of_superset hs sdiff_subset
  have base := hA.isBase_of_spanning span
  have right : Z = (M.E \ A) ∩ (M.E \ H) := by
    apply hz.eq_of_subset_indep (base.compl_isBase_dual.indep.subset inter_subset_left)
      _ inter_subset_right
    intro x z
    exact ⟨⟨(hz.subset z).1, fun a => (hA.subset a).2 z⟩, hz.subset z⟩
  refine ⟨A, base, ?_⟩
  unfold reflectSet
  rw [left, ← right]
  exact image_preimage_inl_union_image_preimage_inr X

variable [M.Finite]

/-- Precisely the bases tight on H map to bases of the reflected matroid. -/
theorem reflectSet_isBase_iff (hH : H ⊆ M.E) (ha : M.IsBase A) :
    (reflected M H).IsBase (reflectSet M H A) ↔ (A ∩ H).ncard = rankN M H := by
  have left : Sum.inl ⁻¹' reflectSet M H A = A ∩ H :=
    Set.ext fun _ => mem_left
  have right : Sum.inr ⁻¹' reflectSet M H A = (M.E \ A) ∩ (M.E \ H) :=
    Set.ext fun _ => mem_right
  rw [reflected, sum_isBase_iff, left, right, isBase_restrict_iff hH]
  constructor
  · rintro ⟨hi, _⟩
    exact congrArg ENat.toNat hi.encard_eq_eRk
  · intro eq
    have hf : (A ∩ H).Finite := M.ground_finite.subset (inter_subset_right.trans hH)
    have hi : M.IsBasis (A ∩ H) H := by
      refine (isBasis_iff_indep_encard_eq_of_finite hf hH).mpr
        ⟨inter_subset_right, ha.indep.subset inter_subset_left, ?_⟩
      rw [← hf.cast_ncard_eq, eq, rankN, ENat.natCast_toNat (M.isRkFinite_set H).eRk_lt_top.ne]
    exact ⟨hi, (ha.compl_inter_isBasis_of_inter_isBasis hi).restrict_isBase⟩

/-- This also says that every vertex off the tight face is isolated. -/
theorem diam_iff_reflected (ho : Optimal M H) (ha : M.IsBase A) (hb : M.IsBase B) :
    Diam M A B ↔ (reflected M H).IsBase (reflectSet M H A) ∧
      (reflected M H).IsBase (reflectSet M H B) ∧
      Disjoint (reflectSet M H A) (reflectSet M H B) := by
  rw [diam_iff_tight ho ha hb, Tight, reflectSet_isBase_iff ho.1 ha, reflectSet_isBase_iff ho.1 hb,
    reflectSet_disjoint_iff]

theorem reflected_packed (ho : Optimal M H) (two : TwoBases M) :
    (reflected M H).RankPos ∧ ∃ A B, (reflected M H).IsBase A ∧
      (reflected M H).IsBase B ∧ Disjoint A B := by
  obtain ⟨K, A, B, hk, ha, hb, val⟩ := union_witness M
  have hd : Diam M A B := (diam_iff_bound ho ha hb).mpr
    (le_antisymm (weak_union ha hb H) ((ho.2 K hk).trans_eq val.symm))
  have ne : A ≠ B := by
    intro e
    obtain ⟨P, Q, hp, hq, neq⟩ := two
    have h := (diam_iff_max_union ha hb).mp hd P Q hp hq
    rw [← e, union_self, ha.ncard_eq_ncard_of_isBase hp] at h
    have eq : P = P ∪ Q := eq_of_subset_of_ncard_le subset_union_left h
      (M.ground_finite.subset (union_subset hp.subset_ground hq.subset_ground))
    exact neq (hq.eq_of_subset_isBase hp (subset_union_right.trans_eq eq.symm)).symm
  obtain ⟨ra, rb, dis⟩ := (diam_iff_reflected ho ha hb).mp hd
  refine ⟨?_, _, _, ra, rb, dis⟩
  rw [Matroid.rankPos_iff]
  intro empty
  exact ne (reflectSet_injective ha.subset_ground hb.subset_ground
    ((empty.eq_of_subset_isBase ra (empty_subset _)).symm.trans
      (empty.eq_of_subset_isBase rb (empty_subset _))))

theorem colorable_iff_reflected (ho : Optimal M H) (two : TwoBases M) (k : ℕ) :
    Colorable M k ↔ DisjColorable (reflected M H) k := by
  classical
  constructor
  · rintro ⟨f, proper⟩
    have lift (X : Bases (reflected M H)) := lift_reflected ho.1 X.property
    let g : Bases (reflected M H) → Bases M :=
      fun X => ⟨(lift X).choose, (lift X).choose_spec.1⟩
    have hg (X : Bases (reflected M H)) : reflectSet M H (g X).val = X.val :=
      (lift X).choose_spec.2
    refine ⟨fun X => f (g X), ?_⟩
    intro X Y dis
    apply proper (g X) (g Y)
    rw [diam_iff_reflected ho (g X).property (g Y).property, hg, hg]
    exact ⟨X.property, Y.property, dis⟩
  · rintro ⟨f, proper⟩
    obtain ⟨_, X, _, hx, _, _⟩ := reflected_packed ho two
    let g : Bases M → Bases (reflected M H) := fun A =>
      if h : (reflected M H).IsBase (reflectSet M H A.val) then
        ⟨reflectSet M H A.val, h⟩ else ⟨X, hx⟩
    refine ⟨fun A => f (g A), ?_⟩
    intro A B hd
    obtain ⟨ha, hb, dis⟩ := (diam_iff_reflected ho A.property B.property).mp hd
    apply proper (g A) (g B)
    simpa only [g, dite_eq_left ha, dite_eq_left hb] using dis

end MatroidPaper

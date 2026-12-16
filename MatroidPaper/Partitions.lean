import MatroidPaper.Summand
import MatroidPaper.Dimension

/-! Literal finite partitions for the two Borsuk questions. -/
open Set
namespace MatroidPaper.LMR

variable {α β : Type*} {M : Matroid α} {k : ℕ}

/-- Every part is nonempty. Each point belongs to exactly one part.
A single witnessed distance beats all distances within that part. -/
def Partition (M : Matroid α) (k : ℕ) : Prop :=
  ∃ P : Set (Set (Bases M)), P.Finite ∧ P.ncard ≤ k ∧
    (∀ A, ∃! S, S ∈ P ∧ A ∈ S) ∧
    ∀ S ∈ P, S.Nonempty ∧ ∃ U V : Bases M, ∀ A ∈ S, ∀ B ∈ S,
      distSq A.val B.val < distSq U.val V.val

noncomputable def f (M : Matroid α) : ℕ∞ :=
  ⨅ n : {k : ℕ // Partition M k}, (n.val : ℕ∞)

def indecomposables (M : Matroid α) : Set (Set α) :=
  {S | IsSummand M S ∧ S.Nonempty ∧ ∀ T, IsSummand M T → T.Nonempty → T ⊆ S → T = S}

theorem components_eq (M : Matroid α) : components M = indecomposables M :=
  Set.ext fun _ => mem_components_iff_minimal

theorem of_partition (h : Partition M k) : Colorable M k := by
  classical
  obtain ⟨P, hP, hcard, each, small⟩ := h
  let _ := hP.fintype
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥P ≤ Fintype.card (Fin k) by
      rw [Set.fintypeCard_eq_ncard, Fintype.card_fin]
      exact hcard)
  let cell (A : Bases M) : ↥P := ⟨(each A).choose, (each A).choose_spec.1.1⟩
  have mem (A : Bases M) : A ∈ (cell A).val := (each A).choose_spec.1.2
  refine ⟨fun A => i (cell A), fun A B hd eq => ?_⟩
  have same : cell A = cell B := i.injective eq
  obtain ⟨U,V,lt⟩ := (small _ (cell B).property).2
  exact (lt A (same ▸ mem A) B (mem B)).not_ge (hd.2.2 _ _ U.property V.property)

variable [M.Finite]

theorem partition_iff : Partition M k ↔ Colorable M k := by
  classical
  refine ⟨of_partition, ?_⟩
  rintro ⟨c,hc⟩
  let cell (i : Fin k) := {A | c A = i}
  let P := cell '' Set.range c
  have hf := Set.toFinite (Set.range c)
  have le : P.ncard ≤ k := by
    refine (Set.ncard_image_le hf).trans ?_
    simpa using (Set.ncard_le_ncard (Set.subset_univ (Set.range c)))
  obtain ⟨H,U,V,_,hu,hv,att⟩ := union_witness M
  have d : Diam M U V := (diam_iff_max_union hu hv).mpr fun X Y hx hy =>
    (weak_union hx hy H).trans_eq att.symm
  refine ⟨P,hf.image cell,le,fun A => ?_,?_⟩
  · refine ⟨cell (c A),⟨⟨c A,⟨A,rfl⟩,rfl⟩,rfl⟩,?_⟩
    rintro _ ⟨⟨i,_,rfl⟩,hi⟩
    exact congrArg cell (show c A = i from hi).symm
  · rintro _ ⟨_,⟨W,rfl⟩,rfl⟩
    refine ⟨⟨W,rfl⟩,⟨U,hu⟩,⟨V,hv⟩, fun A ha B hb => ?_⟩
    apply lt_of_not_ge
    intro ge
    exact hc A B ⟨A.property,B.property, fun X Y hx hy =>
      (d.2.2 X Y hx hy).trans ge⟩ ((show c A = c W from ha).trans (Eq.symm hb))

theorem f_eq (M : Matroid α) [M.Finite] : f M = diameterNumber M := by
  have eq : Partition M = Colorable M := funext fun _ => propext partition_iff
  unfold f diameterNumber
  rw [eq]

theorem conjecture (h : TwoBases M) :
    f M ≤ (↑(M.E.ncard - (indecomposables M).ncard + 1) : ℕ∞) := by
  rw [← components_eq, f_eq]
  exact iInf_le (fun n : {k : ℕ // Colorable M k} => (n.val : ℕ∞))
    ⟨_,conjecture_7_1 M h⟩

theorem singleton (h : ¬ TwoBases M) : f M = ⊤ := by
  rw [f_eq]
  apply top_unique
  apply le_iInf
  rintro ⟨k,c,hc⟩
  obtain ⟨A,ha⟩ := M.exists_isBase
  have un : ∀ X, M.IsBase X → X = A :=
    fun X hx => by_contra fun ne => h ⟨X,A,hx,ha,ne⟩
  exact (hc ⟨A,ha⟩ ⟨A,ha⟩ ⟨ha,ha,fun P Q hp hq => by rw [un P hp,un Q hq]⟩ rfl).elim

theorem hull [Fintype α] (M : Matroid α) : f M = Polytope.borsuk M :=
  (f_eq M).trans (Polytope.borsuk_eq M).symm

theorem literal_scores [Finite α] (M : Matroid α) (two : TwoBases M) :
    ∃ H X, Gap.CyclicFlat M H ∧ Gap.CyclicFlat M X ∧ X ≠ H ∧
      (∀ Y, Gap.CyclicFlat M Y → Gap.score M Y ≤ Gap.score M H) ∧
      (∀ Y, Gap.CyclicFlat M Y → Y ≠ H → Gap.score M Y ≤ Gap.score M X) ∧
      ∃ k : ℕ, IsLeast {n | Partition M n} k ∧
        (k : ℤ) = 2 + Gap.score M H - Gap.score M X ∧ f M = k := by
  obtain ⟨H,X,hH,hX,ne,hm,hs,hk⟩ := two_highest_scores two
  have le := hm X hX.1.subset_ground
  refine ⟨H,X,hH,hX,ne,fun Y hY => hm Y hY.1.subset_ground,hs,_,
    ?_,?_,(f_eq M).trans (number_eq_of_least hk)⟩
  · simpa only [partition_iff] using hk
  · omega

end MatroidPaper.LMR

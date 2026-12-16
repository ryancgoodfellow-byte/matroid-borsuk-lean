import MatroidPaper.Exchanges
import MatroidPaper.Fibers
import Mathlib.LinearAlgebra.AffineSpace.Dimension

/-! The affine dimension is n−c, including when the matroid ground is a
proper subset of the finite ambient type. The unused coordinates have
their own zero-sum fibers, so that they cancel out of the rank formula. -/
namespace MatroidPaper.Polytope
open Set Hull
open scoped Classical
noncomputable section
variable {α : Type*} [Fintype α] {M : Matroid α}

attribute [local instance] vertexFintype vertexNonempty

abbrev Parts (M : Matroid α) := ↥(components M) ⊕ ↥(M.Eᶜ : Set α)
def part (M : Matroid α) (x : α) : Parts M :=
  if h : x ∈ M.E then Sum.inl ⟨component M x,x,h,rfl⟩ else Sum.inr ⟨x,h⟩

omit [Fintype α] in
lemma first (c : ↥(components M)) (x : α) : part M x = Sum.inl c ↔ x ∈ c.val := by
  obtain ⟨C,e,he,rfl⟩ := c
  constructor
  · intro h
    unfold part at h
    split at h
    · rename_i hx
      have heq : component M x = component M e := congrArg Subtype.val (Sum.inl.inj h)
      change x ∈ component M e
      rw [← heq]
      exact component_self hx
    contradiction
  · intro h
    unfold part
    rw [dite_eq_left (component_subset _ _ h)]
    exact congrArg Sum.inl (Subtype.ext (component_eq h))

omit [Fintype α] in
lemma last (c : ↥(M.Eᶜ : Set α)) (x : α) : part M x = Sum.inr c ↔ x = c.val := by
  constructor
  · intro h
    unfold part at h
    split at h
    · contradiction
    exact congrArg Subtype.val (Sum.inr.inj h)
  · rintro rfl
    simp [part,show c.val ∉ M.E from c.property]

omit [Fintype α] in
lemma onto (M : Matroid α) : Function.Surjective (part M) := by
  rintro (c|x)
  · obtain ⟨C,e,he,rfl⟩ := c
    exact ⟨e,(first _ _).mpr (component_self he)⟩
  · exact ⟨x.val,(last _ _).mpr rfl⟩

lemma span_unit {x y : α} (h : Relation.EqvGen (SameCircuit M) x y) :
    unit x - unit y ∈ vectorSpan ℝ (poly M) := by
  induction h with
  | rel x y h =>
    obtain ⟨A,B,he⟩ := exchange_edge h
    rw [← he]
    exact vsub_mem_vectorSpan ℝ (vertex_mem (vertex M) A) (vertex_mem (vertex M) B)
  | refl x => rw [sub_self]; exact Submodule.zero_mem _
  | symm x y _ ih => rw [← neg_sub]; exact Submodule.neg_mem _ ih
  | trans x y z _ _ h₁ h₂ =>
    rw [← sub_add_sub_cancel (unit x) (unit y) (unit z)]
    exact Submodule.add_mem _ h₁ h₂

lemma same_direction (x y : α) (eq : part M x = part M y) :
    unit x - unit y ∈ vectorSpan ℝ (poly M) := by
  cases h : part M y with
  | inl c =>
    obtain ⟨C,e,he,rfl⟩ := c
    have hx := (first _ _).mp (eq.trans h)
    have hy := (first _ _).mp h
    exact span_unit (.trans x e y (.symm _ _ hx.2) hy.2)
  | inr c =>
    have he := ((last _ _).mp (eq.trans h)).trans ((last _ _).mp h).symm
    rw [he,sub_self]
    exact Submodule.zero_mem _

lemma fiber_total (c : Parts M) (A B : Bases M) :
    ∑ x ∈ (Set.toFinite {x | part M x = c}).toFinset, vertex M A x =
    ∑ x ∈ (Set.toFinite {x | part M x = c}).toFinset, vertex M B x := by
  cases c with
  | inl c =>
    rw [show {x | part M x = Sum.inl c} = c.val from Set.ext (first c)]
    exact component_total c A B
  | inr c =>
    have hn (P : Bases M) : c.val ∉ P.val := fun h => c.property (P.property.subset_ground h)
    rw [show {x | part M x = Sum.inr c} = {c.val} from Set.ext (last c)]
    rw [show (Set.toFinite ({c.val} : Set α)).toFinset = {c.val} by ext; simp,
      Finset.sum_singleton,Finset.sum_singleton]
    simp [vertex,scaled,support,hn]

lemma mean_total (c : Parts M) (P : Bases M) (p : Weights (Bases M) ℝ) :
    fiberTotals (part M) (mean (vertex M) p) c = fiberTotals (part M) (vertex M P) c := by
  change (∑ x ∈ (Set.toFinite {x | part M x = c}).toFinset, ∑ A, p.w A * vertex M A x) =
    ∑ x ∈ (Set.toFinite {x | part M x = c}).toFinset, vertex M P x
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,fun A => fiber_total c A P]
  rw [← Finset.sum_mul,p.total,one_mul]

theorem dimension (M : Matroid α) :
    Module.finrank ℝ (vectorSpan ℝ (poly M)) = M.E.ncard - (components M).ncard := by
  let _ : Fintype ↥(components M) := Fintype.ofFinite _
  let _ : Fintype ↥(M.Eᶜ : Set α) := Fintype.ofFinite _
  have contains : vectorSpan ℝ (poly M) ≤ LinearMap.ker (fiberTotals (part M)) := by
    rw [vectorSpan_def,Submodule.span_le]
    rintro _ ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    change fiberTotals (part M) (mean (vertex M) p - mean (vertex M) q) = 0
    rw [map_sub,sub_eq_zero]
    obtain ⟨A⟩ := vertexNonempty M
    exact funext fun c => (mean_total c A p).trans (mean_total c A q).symm
  have hd := fiber_finrank (part M) (onto M) (vectorSpan ℝ (poly M))
    (fun x y h => same_direction x y h)
    (fun v hv i => congrFun (LinearMap.mem_ker.mp (contains hv)) i)
  rw [hd,Fintype.card_sum,Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard]
  have hn := Set.ncard_add_ncard_compl M.E
  rw [Nat.card_eq_fintype_card] at hn
  omega

theorem borsuk_dimension_bound (M : Matroid α) (two : TwoBases M) :
    Smaller M (Module.finrank ℝ (vectorSpan ℝ (poly M)) + 1) := by
  rw [dimension]
  exact conjecture_7_1_hull M two

end
end MatroidPaper.Polytope

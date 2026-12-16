import MatroidPaper.Partitions
import Mathlib.Combinatorics.Matroid.Map

/-! Eliminate the finite ambient type in the direct sum question. -/
namespace MatroidPaper.LMR
open Set Matroid

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

theorem number_transport (e : α → β) (inj : Function.Injective e)
    (sur : N.E ⊆ range e)
    (hb : ∀ X, M.IsBase X ↔ N.IsBase (e '' X)) :
    diameterNumber M = diameterNumber N := by
  have eq (A : Bases N) : e '' (e ⁻¹' A.val) = A.val :=
    image_preimage_eq_of_subset (A.property.subset_ground.trans sur)
  let i (A : Bases M) : Bases N := ⟨_,(hb A.val).mp A.property⟩
  let j (A : Bases N) : Bases M := ⟨e ⁻¹' A.val,(hb _).mpr (by rw [eq]; exact A.property)⟩
  have d (X Y : Set α) : distSq (e '' X) (e '' Y) = distSq X Y := by
    rw [distSq,← image_sdiff inj,← image_sdiff inj,← image_union,ncard_image_of_injective _ inj]
    rfl
  have dj (A B : Bases N) : distSq (j A).val (j B).val = distSq A.val B.val := by
    rw [← d (j A).val (j B).val]
    change distSq (e '' (e ⁻¹' A.val)) (e '' (e ⁻¹' B.val)) = _
    rw [eq,eq]
  have co : Colorable M = Colorable N := by
    funext k
    apply propext
    constructor
    · rintro ⟨c,hc⟩
      refine ⟨fun A => c (j A), fun A B h => hc _ _ ⟨(j A).property,(j B).property,?_⟩⟩
      intro X Y hx hy
      rw [dj,← d X Y]
      exact h.2.2 _ _ ((hb X).mp hx) ((hb Y).mp hy)
    · rintro ⟨c,hc⟩
      refine ⟨fun A => c (i A), fun A B h => hc _ _ ⟨(i A).property,(i B).property,?_⟩⟩
      intro X Y hx hy
      change distSq X Y ≤ distSq (e '' A.val) (e '' B.val)
      rw [d,← dj ⟨X,hx⟩ ⟨Y,hy⟩]
      exact h.2.2 _ _ (j ⟨X,hx⟩).property (j ⟨Y,hy⟩).property
  unfold diameterNumber
  rw [co]

def onE (M : Matroid α) := M.comapOn univ (Subtype.val : M.E → α)

theorem onE_base (X : Set ↥M.E) : (onE M).IsBase X ↔ M.IsBase (Subtype.val '' X) := by
  have h : BijOn (Subtype.val : M.E → α) univ M.E :=
    ⟨fun x _ => x.property, Subtype.val_injective.injOn,
      fun x hx => ⟨⟨x,hx⟩,mem_univ _,rfl⟩⟩
  rw [onE,comapOn_isBase_iff_of_bijOn h,and_iff_left (subset_univ X)]

theorem onE_number (M : Matroid α) : diameterNumber (onE M) = diameterNumber M :=
  number_transport _ Subtype.val_injective (fun x hx => ⟨⟨x,hx⟩,rfl⟩) onE_base

theorem onE_sum (M : Matroid α) (N : Matroid β) :
    diameterNumber ((onE M).sum (onE N)) = diameterNumber (M.sum N) := by
  let e : (↥M.E ⊕ ↥N.E) → α ⊕ β := Sum.map Subtype.val Subtype.val
  have inj : Function.Injective e := by
    rintro (x|x) (y|y) h <;> simp [e] at h ⊢ <;> exact Subtype.ext h
  refine number_transport e inj ?_ ?_
  · rw [sum_ground]
    rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact ⟨.inl ⟨x,hx⟩,rfl⟩
    · exact ⟨.inr ⟨x,hx⟩,rfl⟩
  intro X
  have l : Sum.inl ⁻¹' (e '' X) = Subtype.val '' (Sum.inl ⁻¹' X) := by
    ext x
    constructor
    · rintro ⟨(z|z),hz,h⟩
      · exact ⟨z,hz,Sum.inl.inj h⟩
      · cases h
    · rintro ⟨z,hz,rfl⟩
      exact ⟨.inl z,hz,rfl⟩
  have r : Sum.inr ⁻¹' (e '' X) = Subtype.val '' (Sum.inr ⁻¹' X) := by
    ext x
    constructor
    · rintro ⟨(z|z),hz,h⟩
      · cases h
      · exact ⟨z,hz,Sum.inr.inj h⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨.inr z,hz,rfl⟩
  rw [sum_isBase_iff,sum_isBase_iff,l,r,onE_base,onE_base]

theorem sum_f (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite] :
    f (M.sum N) = min (f M) (f N) := by
  let _ : Finite ↥M.E := M.ground_finite
  let _ : Finite ↥N.E := N.ground_finite
  let _ : (M.sum N).Finite := ⟨by
    rw [sum_ground]
    exact (M.ground_finite.image _).union (N.ground_finite.image _)⟩
  rw [f_eq,f_eq,f_eq,← onE_sum,question_7_2,onE_number,onE_number]

theorem no_strict (M : Matroid α) (N : Matroid β) [M.Finite] [N.Finite] :
    ¬ f (M.sum N) < min (f M) (f N) := (sum_f M N).not_lt

end MatroidPaper.LMR

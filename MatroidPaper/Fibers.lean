import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic

/-! # Dimension of the space with zero total in each fiber -/

namespace MatroidPaper

open Finset
open scoped Classical

variable {α ι : Type*} [Fintype α] [Fintype ι]

noncomputable def fiberTotals (p : α → ι) : (α → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun v i := ∑ x ∈ (Set.toFinite {x | p x = i}).toFinset, v x
  map_add' := by
    intro v w
    funext i
    simp only [Pi.add_apply, sum_add_distrib]
  map_smul' := by
    intro r v
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]

-- Put the prescribed total on a single representative of each fiber.
omit [Fintype ι] in
theorem fiberTotals_surjective (p : α → ι) (hp : Function.Surjective p) :
    Function.Surjective (fiberTotals p) := by
  choose s hs using hp
  intro w
  let v : α → ℝ := fun x => if x = s (p x) then w (p x) else 0
  refine ⟨v, ?_⟩
  funext i
  let F := (Set.toFinite {x | p x = i}).toFinset
  have hm : ∀ x, x ∈ F ↔ p x = i := fun x => by simp [F]
  change (∑ x ∈ F, v x) = w i
  rw [sum_eq_single_of_mem (s i) ((hm _).mpr (hs i))]
  · simp [v,hs]
  · intro x hx hne
    simp [v,(hm _).mp hx,hne]

theorem fiberTotals_ker (p : α → ι) (hp : Function.Surjective p)
    (W : Submodule ℝ (α → ℝ))
    (lo : ∀ e f, p e = p f →
      (fun x => (if x = e then (1:ℝ) else 0) - (if x = f then 1 else 0)) ∈ W)
    (hi : ∀ v ∈ W, ∀ i, (∑ x ∈ (Set.toFinite {x | p x = i}).toFinset, v x) = 0) :
    LinearMap.ker (fiberTotals p) = W := by
  choose s hs using hp
  apply le_antisymm
  · intro v hv
    let F (i : ι) := (Set.toFinite {x | p x = i}).toFinset
    have hz : ∀ i, ∑ x ∈ F i, v x = 0 :=
      fun i => congrFun (LinearMap.mem_ker.mp hv) i
    -- The representative contribution cancels by hz, independently in each fiber.
    let piece (i : ι) : α → ℝ := ∑ x ∈ F i, v x •
      (fun y => (if y = x then (1:ℝ) else 0) - (if y = s i then 1 else 0))
    have hw (i : ι) : piece i ∈ W := by
      refine W.sum_mem ?_
      intro x hx
      have hx' : p x = i := by simpa [F] using hx
      exact W.smul_mem (v x) (lo x (s i) (hx'.trans (hs i).symm))
    have he (i : ι) (y : α) : piece i y = if p y = i then v y else 0 := by
      unfold piece
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib]
      rw [← sum_mul, hz i, zero_mul, sub_zero]
      simp [mul_ite, F]
    have hall : ∑ i, piece i = v := by
      funext y
      rw [Finset.sum_apply]
      simp [he]
    rw [← hall]
    exact W.sum_mem fun i _ => hw i
  · intro v hv
    exact LinearMap.mem_ker.mpr (funext (hi v hv))

theorem fiber_finrank (p : α → ι) (hp : Function.Surjective p)
    (W : Submodule ℝ (α → ℝ))
    (lo : ∀ e f, p e = p f →
      (fun x => (if x = e then (1:ℝ) else 0) - (if x = f then 1 else 0)) ∈ W)
    (hi : ∀ v ∈ W, ∀ i, (∑ x ∈ (Set.toFinite {x | p x = i}).toFinset, v x) = 0) :
    Module.finrank ℝ W = Fintype.card α - Fintype.card ι := by
  have h := (fiberTotals p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (fiberTotals_surjective p hp),
    fiberTotals_ker p hp W lo hi] at h
  simp only [finrank_top, Module.finrank_pi] at h
  omega

end MatroidPaper

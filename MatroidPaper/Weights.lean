import MatroidPaper.Height
import Mathlib.FieldTheory.RatFunc.Basic

/-! Simultaneous separation by zero-sum weights over a rational function field. -/
namespace MatroidPaper.PP
open Polynomial

/-- The correction at zero makes the total weight vanish without changing
the pairing with any function vanishing there. Distinct powers of the
indeterminate separate all such nonzero functions simultaneously. -/
theorem generic_weights (p : ℕ) [Fact p.Prime] (G : Type*) [AddCommGroup G]
    [Fintype G] [Module (ZMod p) G] :
    ∃ (K : Type) (_ : Field K) (_ : CharP K p) (a : G → K) (ι : ZMod p →+* K),
      (∑ g, a g) = 0 ∧ ∀ c : G → ZMod p, c 0 = 0 → (∃ g, c g ≠ 0) →
        (∑ g, a g * ι (c g)) ≠ 0 := by
  classical
  let n (g : G) := (Fintype.equivFin G g).val
  have hn : Function.Injective n := fun _ _ h => (Fintype.equivFin G).injective (Fin.ext h)
  let j := algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))
  let ι : ZMod p →+* RatFunc (ZMod p) := j.comp C
  let b (g : G) := j (X ^ n g)
  let a (g : G) := b g - if g = 0 then ∑ h, b h else 0
  refine ⟨RatFunc (ZMod p), inferInstance, inferInstance, a, ι, ?_, ?_⟩
  · simp [a, Finset.sum_sub_distrib]
  intro c hc hne
  obtain ⟨x, hx⟩ := hne
  have hpoly : (∑ g, monomial (n g) (c g)) ≠ 0 := by
    intro he
    have hcoeff := congrArg (fun q : Polynomial (ZMod p) => q.coeff (n x)) he
    apply hx
    simpa only [finsetSum_coeff, coeff_monomial_apply, hn.eq_iff,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, coeff_zero] using hcoeff
  have heq : (∑ g, a g * ι (c g)) = j (∑ g, monomial (n g) (c g)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro g _
    by_cases hg : g = 0
    · simp [hg, hc]
    · simp only [a, ite_eq_right hg, sub_zero, b, ι, RingHom.comp_apply]
      rw [← map_mul, mul_comm, C_mul_X_pow_eq_monomial]
  rw [heq]
  exact RatFunc.algebraMap_ne_zero hpoly

end MatroidPaper.PP

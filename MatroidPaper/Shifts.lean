import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.ZMod.Basic

/-! Weighted translates for an elementary abelian group acting on a set. -/
namespace MatroidPaper.PP

variable {G X K : Type*} [Field K]

private noncomputable def translate (τ : G → X → X) (g : G) (c : K) :
    Module.End K (X → K) where
  toFun f x := c * f (τ g x)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

private theorem translate_apply (τ : G → X → X) (g : G) (c : K) (f : X → K) (x : X) :
    translate τ g c f x = c * f (τ g x) := rfl

noncomputable def shift [Fintype G] (τ : G → X → X) (a : G → K) :
    Module.End K (X → K) :=
  ∑ g, translate τ g (a g)

theorem shift_apply [Fintype G] (τ : G → X → X) (a : G → K) (f : X → K) (x : X) :
    shift τ a f x = ∑ g, a g * f (τ g x) := by
  simp only [shift, LinearMap.sum_apply, Finset.sum_apply, translate_apply]

private theorem translate_comm [AddCommGroup G] (τ : G → X → X)
    (ha : ∀ g h x, τ g (τ h x) = τ (g + h) x) (g h : G) (a b : K) :
    Commute (translate τ g a) (translate τ h b) := by
  unfold Commute SemiconjBy
  apply LinearMap.ext
  intro f
  funext x
  change a * (b * f (τ h (τ g x))) = b * (a * f (τ g (τ h x)))
  rw [ha, ha, add_comm h g, mul_left_comm]

theorem shift_comm [AddCommGroup G] [Fintype G] (τ : G → X → X)
    (ha : ∀ g h x, τ g (τ h x) = τ (g + h) x) (a b : G → K) :
    Commute (shift τ a) (shift τ b) := by
  unfold shift
  refine Commute.sum_left _ _ _ fun g _ => Commute.sum_right _ _ _ fun h _ => ?_
  exact translate_comm τ ha g h (a g) (b h)

private theorem translate_pow [AddCommGroup G] (τ : G → X → X) (hz : ∀ x, τ 0 x = x)
    (ha : ∀ g h x, τ g (τ h x) = τ (g + h) x) (g : G) (c : K) (n : ℕ)
    (f : X → K) (x : X) :
    (translate τ g c ^ n) f x = c ^ n * f (τ (n • g) x) := by
  induction n generalizing x with
  | zero => simp only [pow_zero, one_apply_eq_self, one_mul, zero_smul, hz]
  | succ n ih =>
    rw [pow_succ']
    change c * ((translate τ g c ^ n) f (τ g x)) = _
    rw [ih, ha, succ_nsmul, pow_succ', mul_assoc]

-- Only the vanishing of p is needed, even for the zero endomorphism ring.
private theorem sum_pow_commuting (p : ℕ) [hp : Fact p.Prime] {R : Type*} [Semiring R]
    (hzero : (p : R) = 0) (s : Finset G) (b : G → R) (hc : ∀ g h, Commute (b g) (b h)) :
    (∑ g ∈ s, b g) ^ p = ∑ g ∈ s, b g ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.out.ne_zero]
  | insert g s hg ih =>
    have h := Commute.sum_right s b (b g) fun h _ => hc g h
    obtain ⟨r, hr⟩ := h.exists_add_pow_prime_eq hp.out
    rw [Finset.sum_insert hg, Finset.sum_insert hg, hr, hzero, zero_mul, zero_mul,
      zero_mul, add_zero, ih]

/-- A full p-fold iterate is scalar multiplication by the p-th power of the total weight. -/
theorem shift_pow (p : ℕ) [Fact p.Prime] [AddCommGroup G] [Fintype G] [Module (ZMod p) G]
    [CharP K p] (τ : G → X → X) (hz : ∀ x, τ 0 x = x)
    (ha : ∀ g h x, τ g (τ h x) = τ (g + h) x) (a : G → K) (f : X → K) (x : X) :
    (shift τ a ^ p) f x = (∑ g, a g) ^ p * f x := by
  have hzero : (p : Module.End K (X → K)) = 0 := by
    apply LinearMap.ext
    intro v
    change p • v = 0
    rw [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero K p, zero_smul]
  unfold shift
  rw [sum_pow_commuting p hzero Finset.univ (fun g => translate τ g (a g))
        (fun g h => translate_comm τ ha g h (a g) (a h)),
      sum_pow_commuting p (CharP.cast_eq_zero K p) Finset.univ a (fun _ _ => Commute.all _ _),
      LinearMap.sum_apply, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [translate_pow τ hz ha, ZModModule.char_nsmul_eq_zero p, hz]

end MatroidPaper.PP

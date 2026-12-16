import MatroidPaper.Shifts

/-! Lifting along powers of an endomorphism with a local commutator identity. -/
namespace MatroidPaper.PP

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem iter_mem (D : Module.End K V) (W : Submodule K V)
    (hD : ∀ x ∈ W, D x ∈ W) {x : V} (hx : x ∈ W) (n : ℕ) : (D ^ n) x ∈ W := by
  induction n with
  | zero => simpa only [pow_zero, one_apply_eq_self] using hx
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hD _ ih

private theorem iter_comm (D : Module.End K V) (H : V → V) (W : Submodule K V)
    (hD : ∀ x ∈ W, D x ∈ W) (hcomm : ∀ x ∈ W, D (H x) = x + H (D x))
    {x : V} (hx : x ∈ W) (n : ℕ) :
    (D ^ (n + 1)) (H x) = ((n + 1 : ℕ) : K) • (D ^ n) x + H ((D ^ (n + 1)) x) := by
  induction n with
  | zero =>
    simpa only [Nat.zero_add, Nat.cast_one, pow_zero, pow_one, one_apply_eq_self, one_smul]
      using hcomm x hx
  | succ n ih =>
    have hnext : D ((D ^ n) x) = (D ^ (n + 1)) x := by rw [pow_succ', mul_apply_eq_comp]
    simp only [pow_succ' D (n + 1), mul_apply_eq_comp]
    rw [ih, map_add, map_smul, hnext, hcomm _ (iter_mem D W hD hx (n + 1)),
      Nat.cast_succ (n + 1), add_smul, one_smul, add_assoc]

-- Subtract the derivative of H x / (n+1). The remainder dies one step earlier.
private theorem lift_one {p : ℕ} [CharP K p]
    (D : Module.End K V) (H : V → V) (W : Submodule K V)
    (hD : ∀ x ∈ W, D x ∈ W) (hH : ∀ x ∈ W, H x ∈ W)
    (hcomm : ∀ x ∈ W, D (H x) = x + H (D x)) (hzero : H 0 = 0)
    {n : ℕ} (hn : n < p) {x : V} (hx : x ∈ W) (h : (D ^ n) x = 0) :
    ∃ y ∈ W, D y = x := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, one_apply_eq_self] at h
    exact ⟨0, W.zero_mem, (map_zero D).trans h.symm⟩
  | succ n ih =>
    have hc : ((n + 1 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hn
    let u := ((n + 1 : ℕ) : K)⁻¹ • H x
    have hu : u ∈ W := W.smul_mem _ (hH x hx)
    have hstep : (D ^ n) (x - D u) = 0 := by
      have he : (D ^ n) (D u) = (D ^ (n + 1)) u := by rw [pow_succ, mul_apply_eq_comp]
      rw [map_sub, he]
      dsimp only [u]
      rw [map_smul, iter_comm D H W hD hcomm hx n, h, hzero, add_zero,
        smul_smul, inv_mul_cancel₀ hc, one_smul, sub_self]
    obtain ⟨v, hv, hv'⟩ := ih (Nat.lt_of_succ_lt hn) (W.sub_mem hx (hD u hu)) hstep
    exact ⟨v + u, W.add_mem hv hu, by rw [map_add, hv', sub_add_cancel]⟩

/-- The kernel of the complementary power on W lies in the image of the j-th power
on W. No global nilpotence or linearity of H is needed. -/
theorem integrate {p : ℕ} [CharP K p]
    (D : Module.End K V) (H : V → V) (W : Submodule K V)
    (hD : ∀ x ∈ W, D x ∈ W) (hH : ∀ x ∈ W, H x ∈ W)
    (hcomm : ∀ x ∈ W, D (H x) = x + H (D x)) (hzero : H 0 = 0)
    {j : ℕ} (hj : j ≤ p) {x : V} (hx : x ∈ W) (h : (D ^ (p - j)) x = 0) :
    ∃ y ∈ W, (D ^ j) y = x := by
  induction j generalizing x with
  | zero => exact ⟨x, hx, by rw [pow_zero, one_apply_eq_self]⟩
  | succ j ih =>
    have hlt : p - (j + 1) < p := by omega
    obtain ⟨z, hz, hz'⟩ := lift_one D H W hD hH hcomm hzero hlt hx h
    have hstep : (D ^ (p - j)) z = 0 := by
      rw [show p - j = p - (j + 1) + 1 by omega, pow_succ, mul_apply_eq_comp, hz']
      exact h
    obtain ⟨y, hy, hy'⟩ := ih (by omega) hz hstep
    exact ⟨y, hy, by rw [pow_succ', mul_apply_eq_comp, hy', hz']⟩

end MatroidPaper.PP

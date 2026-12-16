import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Ring

/-!
# Diameter coloring on a finite convex hull

All distances in this file are squared distances. A uniform strict upper
bound within a color class also bounds its supremum. The hull is given
directly as the set of all finite barycentric means of the listed points.
-/

namespace MatroidPaper.Hull

open Finset
open scoped Classical

variable {V E K : Type*} [Fintype V] [Fintype E]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure Weights (V K : Type*) [Fintype V] [Field K] [LinearOrder K] where
  w : V → K
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

namespace Weights

def prod (p q : Weights V K) : Weights (V × V) K where
  w ij := p.w ij.1 * q.w ij.2
  nonneg ij := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, q.total, mul_one, p.total]

noncomputable def dirac (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (i : V) : Weights V K where
  w j := if i = j then 1 else 0
  nonneg _ := by split <;> simp
  total := by simp

theorem max_weight [Nonempty V] (p : Weights V K) :
    ∃ i, 1 / (Fintype.card V : K) ≤ p.w i := by
  obtain ⟨i,_,h⟩ := univ.exists_max_image p.w univ_nonempty
  have hn : (0 : K) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨i, (div_le_iff₀ hn).mpr ?_⟩
  calc
    1 = ∑ j, p.w j := p.total.symm
    _ ≤ ∑ _j : V, p.w i := sum_le_sum h
    _ = p.w i * Fintype.card V := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

-- A single atom accounts for at least this much of the total shortfall.
theorem one_gap (p : Weights V K) (f : V → K) {d : K} (h : ∀ i, f i ≤ d) (k : V) :
    p.w k * (d - f k) ≤ d - ∑ i, p.w i * f i := by
  calc
    _ ≤ ∑ i, p.w i * (d - f i) :=
      single_le_sum (f := fun i => p.w i * (d - f i))
        (fun i _ => mul_nonneg (p.nonneg i) (sub_nonneg.mpr (h i))) (mem_univ k)
    _ = _ := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, p.total, one_mul]

theorem average_le (p : Weights V K) (f : V → K) {d : K} (h : ∀ i, f i ≤ d) :
    (∑ i, p.w i * f i) ≤ d := by
  calc
    _ ≤ ∑ i, p.w i * d := sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (h i) (p.nonneg i))
    _ = d := by rw [← sum_mul, p.total, one_mul]

-- Weighted Jensen inequality from the tangent at the mean.
theorem square_average (p : Weights V K) (z : V → K) :
    (∑ i, p.w i * z i)^2 ≤ ∑ i, p.w i * (z i)^2 := by
  let m := ∑ i, p.w i * z i
  calc
    _ = 2 * m * (∑ i, p.w i * z i) - (∑ i, p.w i) * m^2 := by
      rw [p.total]
      change m^2 = 2 * m * m - 1 * m^2
      ring
    _ = ∑ i, (2 * m * (p.w i * z i) - p.w i * m^2) := by
      rw [mul_sum, sum_mul, sum_sub_distrib]
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro i _
      apply sub_nonneg.mp
      calc
        0 ≤ p.w i * (z i - m)^2 := mul_nonneg (p.nonneg i) (sq_nonneg _)
        _ = _ := by ring

theorem pair_difference (p q : Weights V K) (z : V → K) :
    (∑ ij, (p.prod q).w ij * (z ij.1 - z ij.2)) =
      (∑ i, p.w i * z i) - ∑ j, q.w j * z j := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i, ∑ j, ((p.w i * z i) * q.w j - p.w i * (q.w j * z j)) := by
      refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
      change p.w i * q.w j * (z i - z j) = _
      ring
    _ = _ := by
      simp only [sum_sub_distrib, ← mul_sum, q.total, mul_one, ← sum_mul, p.total, one_mul]

end Weights

def mean (P : V → E → K) (p : Weights V K) (e : E) : K :=
  ∑ i, p.w i * P i e

def hullPoints (P : V → E → K) : Set (E → K) := Set.range (mean P)

def sqDist (x y : E → K) : K := ∑ e, (x e - y e)^2

omit [Fintype E] in
theorem mean_dirac (P : V → E → K) (i : V) : mean P (Weights.dirac K i) = P i := by
  funext e
  simp [mean, Weights.dirac, ite_mul]

omit [Fintype E] in
theorem vertex_mem (P : V → E → K) (i : V) : P i ∈ hullPoints P :=
  ⟨Weights.dirac K i, mean_dirac P i⟩

theorem jensen_sqDist (P : V → E → K) (p q : Weights V K) :
    sqDist (mean P p) (mean P q) ≤
      ∑ ij, (p.prod q).w ij * sqDist (P ij.1) (P ij.2) := by
  unfold sqDist mean
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (V × V)))]
  refine sum_le_sum ?_
  intro e _
  have h := (p.prod q).square_average (fun ij => P ij.1 e - P ij.2 e)
  rw [p.pair_difference q (fun i => P i e)] at h
  exact h

def graphColorable (D : V → V → K) (d : K) (n : ℕ) : Prop :=
  ∃ c : V → Fin n, ∀ i j, D i j = d → c i ≠ c j

def hullColorable (P : V → E → K) (d : K) (n : ℕ) : Prop :=
  ∃ c : hullPoints P → Fin n, ∃ r < d,
    ∀ x y, c x = c y → sqDist x.val y.val ≤ r

variable {d ε : K} {n : ℕ}

theorem finite_gap [Nonempty V] (D : V → V → K) (hd : 0 < d) (hdiag : ∀ i, D i i = 0) :
    ∃ ε : K, 0 < ε ∧ ∀ i j, D i j < d → ε ≤ d - D i j := by
  let S := (univ : Finset (V × V)).filter (fun ij => D ij.1 ij.2 < d)
  obtain ⟨i⟩ := ‹Nonempty V›
  have hn : S.Nonempty := ⟨(i,i), mem_filter.mpr ⟨mem_univ _, by simpa [hdiag] using hd⟩⟩
  obtain ⟨ij,hij,hmin⟩ := S.exists_min_image (fun ij => d - D ij.1 ij.2) hn
  refine ⟨d - D ij.1 ij.2, sub_pos.mpr (mem_filter.mp hij).2, ?_⟩
  intro k l h
  exact hmin (k,l) (mem_filter.mpr ⟨mem_univ _,h⟩)

-- Transfer for any distance bounded by the pairwise weighted expectation.
theorem transfer_bound [Nonempty V] (D : V → V → K)
    (δ : Weights V K → Weights V K → K)
    (hall : ∀ i j, D i j ≤ d)
    (hδ : ∀ p q, δ p q ≤ ∑ ij, (p.prod q).w ij * D ij.1 ij.2)
    (he : 0 < ε) (hgap : ∀ i j, D i j < d → ε ≤ d - D i j)
    (hc : graphColorable D d n) :
    ∃ c : Weights V K → Fin n, ∀ p q, c p = c q →
      δ p q ≤ d - ε / (Fintype.card V : K)^2 := by
  obtain ⟨c,hc⟩ := hc
  choose pick hpick using (fun p : Weights V K => p.max_weight)
  refine ⟨fun p => c (pick p), ?_⟩
  intro p q h
  have hne : D (pick p) (pick q) ≠ d := fun heq => hc _ _ heq h
  have hdiff := hgap _ _ ((hall _ _).lt_of_ne hne)
  let m : K := Fintype.card V
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hw : 1 / m * (1 / m) ≤ (p.prod q).w (pick p, pick q) :=
    mul_le_mul (hpick p) (hpick q) (div_pos zero_lt_one hm).le (p.nonneg _)
  apply (hδ p q).trans
  apply le_sub_comm.mpr
  calc
    ε / m^2 = (1 / m * (1 / m)) * ε := by
      rw [one_div_mul_one_div, one_div_mul_eq_div, pow_two]
    _ ≤ (p.prod q).w (pick p, pick q) * (d - D (pick p) (pick q)) :=
      mul_le_mul hw hdiff he.le ((p.prod q).nonneg _)
    _ ≤ _ := (p.prod q).one_gap (fun ij => D ij.1 ij.2) (fun ij => hall _ _) (pick p, pick q)

theorem colorable_iff [Nonempty V] (P : V → E → K) (d : K) (n : ℕ)
    (hall : ∀ i j, sqDist (P i) (P j) ≤ d) (hd : 0 < d) :
    graphColorable (fun i j => sqDist (P i) (P j)) d n ↔ hullColorable P d n := by
  constructor
  · intro hc
    obtain ⟨ε, he, hgap⟩ := finite_gap (fun i j => sqDist (P i) (P j)) hd
      (by intro i; simp [sqDist])
    obtain ⟨c, h⟩ := transfer_bound (fun i j => sqDist (P i) (P j))
      (fun p q => sqDist (mean P p) (mean P q)) hall (jensen_sqDist P) he hgap hc
    have hm : (0 : K) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hx : ∀ x : hullPoints P, ∃ p, mean P p = x.val := fun x => x.property
    choose rep hrep using hx
    refine ⟨fun x => c (rep x), d - ε / (Fintype.card V : K)^2,
      sub_lt_self _ (div_pos he (pow_pos hm 2)), ?_⟩
    intro x y hxy
    have h' := h (rep x) (rep y) hxy
    rw [hrep, hrep] at h'
    exact h'
  · rintro ⟨c, r, hr, h⟩
    refine ⟨fun i => c ⟨P i, vertex_mem P i⟩, ?_⟩
    intro i j hij heq
    have hle : sqDist (P i) (P j) ≤ r := h ⟨P i, vertex_mem P i⟩ ⟨P j, vertex_mem P j⟩ heq
    exact hr.not_ge (hij ▸ hle)

theorem diameter_attained (P : V → E → K) (hall : ∀ i j, sqDist (P i) (P j) ≤ d)
    (pair : ∃ i j, sqDist (P i) (P j) = d) :
    (∀ x y : hullPoints P, sqDist x.val y.val ≤ d) ∧
    (∃ x y : hullPoints P, sqDist x.val y.val = d) := by
  constructor
  · rintro ⟨_,p,rfl⟩ ⟨_,q,rfl⟩
    exact (jensen_sqDist P p q).trans
      ((p.prod q).average_le (fun ij => sqDist (P ij.1) (P ij.2)) (fun _ => hall _ _))
  · obtain ⟨i,j,h⟩ := pair
    exact ⟨⟨P i, vertex_mem P i⟩, ⟨P j, vertex_mem P j⟩, h⟩

/-! ## Incidence and coordinate-scaled incidence vectors -/

open scoped symmDiff

variable [DecidableEq E]

def scaled (s : E → K) (X : Finset E) (e : E) : K := if e ∈ X then s e else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sqDist_scaled (s : E → K) (X Y : Finset E) :
    sqDist (scaled s X) (scaled s Y) = ∑ e ∈ X ∆ Y, (s e)^2 := by
  calc
    _ = ∑ e, if e ∈ X ∆ Y then (s e)^2 else 0 := by
      refine sum_congr rfl ?_
      intro e _
      by_cases hx : e ∈ X <;> by_cases hy : e ∈ Y <;>
        simp [scaled, mem_symmDiff, hx, hy]
    _ = _ := by rw [← sum_filter]; simp

theorem sqDist_incidence (X Y : Finset E) :
    sqDist (scaled (fun _ => (1 : ℝ)) X) (scaled (fun _ => (1 : ℝ)) Y) =
      ((X ∆ Y).card : ℝ) := by
  rw [sqDist_scaled]
  simp

theorem incidence_colorable_iff [Nonempty V] (B : V → Finset E) (d n : ℕ)
    (hall : ∀ i j, (B i ∆ B j).card ≤ d) (hd : 0 < d) :
    (∃ c : V → Fin n, ∀ i j, (B i ∆ B j).card = d → c i ≠ c j) ↔
      hullColorable (fun i => scaled (fun _ => (1 : ℝ)) (B i)) (d : ℝ) n := by
  have hu : ∀ i j, sqDist (scaled (fun _ => (1 : ℝ)) (B i))
      (scaled (fun _ => (1 : ℝ)) (B j)) ≤ (d : ℝ) := by
    intro i j
    rw [sqDist_incidence]
    exact Nat.cast_le.mpr (hall i j)
  rw [← colorable_iff _ _ _ hu (Nat.cast_pos.mpr hd)]
  simp only [graphColorable, sqDist_incidence, Nat.cast_inj]

end MatroidPaper.Hull

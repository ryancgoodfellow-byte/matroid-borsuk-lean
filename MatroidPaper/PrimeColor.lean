import MatroidPaper.Targets
import MatroidPaper.Genus
import Mathlib.Data.Fintype.BigOperators

/-!
Prime-power matching targets and the chromatic number of disjoint bases.
All bases in the hypergraph have the rank of the original matroid.
-/

namespace MatroidPaper.PrimeColor

open Packing Deletion

variable {α : Type*} {M : Matroid α} {p a q k D : ℕ} {d : ℤ} {t : Fin k → ℕ}

private theorem two_le [Fact p.Prime] (ha : 0 < a) (eq : q = p ^ a) : 2 ≤ q := by
  rw [eq]
  exact one_lt_pow₀ (Fact.out : p.Prime).one_lt ha.ne'

variable [Finite α]

/-- A chain with the prescribed number of bins exists for every equivariant
assignment labeling under the mixed target inequality in Section 2. -/
theorem obstruction [Fact p.Prime] (ha : 0 < a) (eq : q = p ^ a)
    (hd : ManyLevels.Bound M q D) (ht : ∀ i, t i ≤ q)
    (budget : q * (M.eRank.toNat - 1) + D + (∑ i, (t i - 1)) < M.E.ncard) :
    AssignmentObstruction (bases M) q t := by
  intro L he
  by_contra avoid
  have size : Fintype.card (Fin a → ZMod p) = q := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, eq]
  let e : (Fin a → ZMod p) ≃ Fin q := Fintype.equivFinOfCardEq size
  obtain ⟨ρ, ⟨C⟩⟩ := Targets.coloring e (two_le ha eq) hd he
    (show ManyBins.Avoids L t from avoid) ht
  exact (not_lt_of_ge (PP.genus p M.ground_finite C)) budget

variable [M.RankPos]

omit [Finite α] in
private theorem nonempty_base (s : bases M) : s.val.Nonempty :=
  (show M.IsBase s.val from s.property).nonempty

/-- Every coloring meets at least one prescribed matching target. The bound
can use any upper bound D on the deficiency of rank-deficient sets. -/
theorem mixed_target [Fact p.Prime] (ha : 0 < a) (eq : q = p ^ a)
    (hd : ManyLevels.Bound M q D) (ht : ∀ i, t i ≤ q)
    (budget : q * (M.eRank.toNat - 1) + D + (∑ i, (t i - 1)) < M.E.ncard)
    (color : bases M → Fin k) :
    ∃ (c : Fin k) (P : Fin (t c) → bases M), IsPacking (bases M) P ∧
      ∀ i, color (P i) = c :=
  mixed_target_of_obstruction nonempty_base (obstruction ha eq hd ht budget) color

private theorem rank_positive (M : Matroid α) [M.RankPos] : 0 < rank M := by
  have h := M.one_le_eRank
  rw [← show (rank M : ℕ∞) = M.eRank from
    ENat.natCast_toNat (M.eRank_ne_top_iff.mpr inferInstance), ← Nat.cast_one, Nat.cast_le] at h
  exact h

private theorem max_nonnegative (best : IsGreatest (deficiency M q '' deficient M) d) :
    0 ≤ d := by
  have he : ∅ ∈ deficient M :=
    ⟨Set.empty_subset _, by simpa only [rk, Matroid.eRk_empty, ENat.toNat_zero] using rank_positive M⟩
  simpa [deficiency, rk] using best.2 (Set.mem_image_of_mem _ he)

/-- The chromatic number is one plus the ceiling of the minimum transversal
size divided by q − 1. When there is no packing the empty transversal gives
one color and the positive-transversal obstruction is never invoked. -/
theorem exact_coloring (M : Matroid α) [M.RankPos] [Fact p.Prime]
    (ha : 0 < a) (eq : q = p ^ a) :
    ∃ d : ℤ, IsGreatest (deficiency M q '' deficient M) d ∧
      IsLeast (hitSizes M q) (deletionNumber M q d) ∧
      IsLeast {k | Packing.Colorable (bases M) q k}
        (1 + deletionNumber M q d ⌈/⌉ (q - 1)) := by
  have hq := two_le ha eq
  obtain ⟨d, best, minimum, _⟩ := deletion_formula M hq
  refine ⟨d, best, minimum, ?_⟩
  obtain ⟨C, _, hit, size⟩ := minimum.1
  rw [← size]
  have hb : (bases M).Nonempty := M.exists_isBase
  apply exact_of_obstruction hq hb nonempty_base hit
  intro pos k small
  have hz := max_nonnegative best
  have hd : ManyLevels.Bound M q d.toNat := by
    intro F hF
    rw [Int.toNat_of_nonneg hz]
    exact best.2 ⟨F, hF, rfl⟩
  apply obstruction ha eq hd (fun _ => le_rfl)
  have hp := rank_positive M
  have split : q * rank M = q * (M.eRank.toNat - 1) + q := by
    have r : rank M = (M.eRank.toNat - 1) + 1 := by
      unfold rank at hp ⊢
      omega
    rw [r, Nat.mul_add, Nat.mul_one]
  have constant : (∑ _i : Fin k, (q - 1)) = k * (q - 1) := by simp
  rw [constant]
  unfold deletionNumber at size
  rw [split] at size
  omega

end MatroidPaper.PrimeColor

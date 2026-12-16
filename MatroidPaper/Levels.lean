import MatroidPaper.Gap
import MatroidPaper.Diameter
import Mathlib.Basic.Countable.Defs

/-!
Two-bin version of the zero-spanning-bin level construction in Section 2.
The level is min(total size, rank sum + D). This is the rank sum plus the
truncated total nullity. The sign orders the closures, breaking equality by
ordering the bins themselves. Only the statements on valid inputs are needed.
-/

open Set

namespace MatroidPaper.Levels

variable {α : Type*} {M : Matroid α} {A B X Y : Set α} {D : ℕ}

def Valid (M : Matroid α) (A B : Set α) : Prop :=
  A ⊆ M.E ∧ B ⊆ M.E ∧ Disjoint A B ∧ (A ∪ B).Nonempty ∧
    M.eRk A < M.eRank ∧ M.eRk B < M.eRank

def Bound (M : Matroid α) (D : ℕ) : Prop :=
  ∀ F, F ⊆ M.E → M.eRk F < M.eRank → Gap.score M F ≤ (D : ℤ)

noncomputable def level (M : Matroid α) (D : ℕ) (A B : Set α) : ℕ :=
  min (A.ncard + B.ncard) (rankN M A + rankN M B + D)

variable [Finite α]

private noncomputable def compareSets (A B : Set α) : Bool :=
  decide ((exists_injective_nat (Set α)).choose A < (exists_injective_nat (Set α)).choose B)

private theorem compareSets_swap (h : A ≠ B) :
    compareSets B A = !(compareSets A B) := by
  have hn := (exists_injective_nat (Set α)).choose_spec.ne h
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · simp [compareSets, hlt, not_lt_of_ge hlt.le]
  · simp [compareSets, hgt, not_lt_of_ge hgt.le]

private noncomputable def sign (M : Matroid α) (A B : Set α) : Bool := by
  classical
  exact if M.closure A = M.closure B then compareSets A B
    else compareSets (M.closure A) (M.closure B)

noncomputable def label (M : Matroid α) (D : ℕ) (A B : Set α) : ℕ × Bool :=
  (level M D A B, sign M A B)

theorem label_swap (M : Matroid α) (D : ℕ) (h : Valid M A B) :
    label M D B A = ((label M D A B).1, !(label M D A B).2) := by
  have hn : A ≠ B := by
    intro he
    obtain ⟨_,_,hd,⟨e,he'⟩,_⟩ := h
    subst B
    have hm : e ∈ A := he'.elim id id
    exact Set.disjoint_left.mp hd hm hm
  apply Prod.ext
  · change level M D B A = level M D A B
    unfold level
    rw [Nat.add_comm B.ncard, Nat.add_comm (rankN M B)]
  · change sign M B A = !(sign M A B)
    by_cases hc : M.closure A = M.closure B
    · simpa only [sign, ite_eq_left hc, ite_eq_left hc.symm] using compareSets_swap hn
    · simpa only [sign, ite_eq_right hc, ite_eq_right (Ne.symm hc)] using compareSets_swap hc

private theorem rank_cast (M : Matroid α) (A : Set α) :
    (rankN M A : ℕ∞) = M.eRk A :=
  ENat.natCast_toNat (M.isRkFinite_set A).eRk_lt_top.ne

private theorem rank_lt (h : M.eRk A < M.eRank) : rankN M A < M.eRank.toNat := by
  rw [← ENat.natCast_lt_natCast, rank_cast, ENat.natCast_toNat (M.eRank_ne_top_iff.mpr inferInstance)]
  exact h

private theorem rank_mono (M : Matroid α) (h : A ⊆ X) :
    rankN M A ≤ rankN M X :=
  ENat.toNat_le_toNat (M.eRk_mono h) (M.isRkFinite_set X).eRk_lt_top.ne

private theorem same_closure (h : A ⊆ X) (he : rankN M A = rankN M X) :
    M.closure A = M.closure X := by
  apply (M.isRkFinite_set A).closure_eq_closure_of_subset_of_eRk_ge_eRk h
  rw [← rank_cast, ← rank_cast, he]

/-- A shared closure is rank deficient. Its score bound, together with
disjointness, ensures the level counts every assigned element. -/
theorem level_of_common_closure (hd : Bound M D) (h : Valid M A B)
    (hc : M.closure A = M.closure B) : level M D A B = A.ncard + B.ncard := by
  obtain ⟨ha,hb,hdis,_,hr,_⟩ := h
  have hs : A ∪ B ⊆ M.closure A :=
    union_subset (M.subset_closure A ha) ((M.subset_closure B hb).trans_eq hc.symm)
  have hn := ncard_le_ncard hs
  rw [ncard_union_eq hdis] at hn
  have hf := hd (M.closure A) (M.closure_subset_ground A) (by rwa [M.eRk_closure_eq])
  have he : M.eRk A = M.eRk B := by
    rw [← M.eRk_closure_eq A, hc, M.eRk_closure_eq]
  unfold Gap.score at hf
  rw [M.eRk_closure_eq] at hf
  apply min_eq_left
  unfold rankN
  rw [← he]
  omega

theorem label_bounds (hd : Bound M D) (h : Valid M A B) :
    1 ≤ (label M D A B).1 ∧
      (label M D A B).1 ≤ 2 * (M.eRank.toNat - 1) + D := by
  change 1 ≤ level M D A B ∧ level M D A B ≤ _
  have ha := rank_lt h.2.2.2.2.1
  have hb := rank_lt h.2.2.2.2.2
  have hp := (ncard_pos (Set.toFinite (A ∪ B))).mpr h.2.2.2.1
  rw [ncard_union_eq h.2.2.1] at hp
  constructor
  · by_cases hz : rankN M A + rankN M B = 0
    · have he : rankN M ∅ = 0 := by simp [rankN]
      have hc : M.closure A = M.closure B :=
        (same_closure (empty_subset A) (M := M) (by omega)).symm.trans
          (same_closure (empty_subset B) (M := M) (by omega))
      rw [level_of_common_closure hd h hc]
      omega
    · unfold level
      omega
  · unfold level
    omega

/-- If a chain increases total size at a constant level, then its rank sum
is constant and its larger element has distinct closures. -/
theorem label_chain (hd : Bound M D) (_h : Valid M A B) (k : Valid M X Y)
    (ha : A ⊆ X) (hb : B ⊆ Y) (he : (label M D A B).1 = (label M D X Y).1) :
    (label M D A B).2 = (label M D X Y).2 := by
  have hax := ncard_le_ncard ha
  have hby := ncard_le_ncard hb
  change level M D A B = level M D X Y at he
  change sign M A B = sign M X Y
  by_cases ht : X.ncard + Y.ncard ≤ A.ncard + B.ncard
  · have heA := eq_of_subset_of_ncard_le ha (by omega)
    have heB := eq_of_subset_of_ncard_le hb (by omega)
    rw [heA, heB]
  · have hx := rank_mono M ha
    have hy := rank_mono M hb
    have hn : M.closure X ≠ M.closure Y := by
      intro hc
      rw [level_of_common_closure hd k hc] at he
      unfold level at he
      omega
    unfold level at he
    have hca := same_closure (M := M) ha (by omega)
    have hcb := same_closure (M := M) hb (by omega)
    simp only [sign, hca, hcb, ite_eq_right hn]

end MatroidPaper.Levels

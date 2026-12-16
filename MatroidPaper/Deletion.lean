import MatroidPaper.Packing
import CslibFrontier.Algorithms.Lean.Matroid.Union
import Mathlib.Data.Set.Finite.Powerset

/-!
# Packing slack and the minimum deletion certificate

Throughout, a packing must consist of bases of the original matroid, even
after a deletion. Edmonds' disjoint bases theorem for the restriction can
be used only once the surviving set is known to span.
-/

namespace MatroidPaper.Deletion

open MatroidPaper.Packing
open scoped Matroid
open Cslib.Algorithms.Lean.Matroid (exists_disjoint_isBase_iff)

variable {α : Type*} {M : Matroid α} {q : ℕ}

def bases (M : Matroid α) : Set (Set α) := {s | M.IsBase s}

noncomputable def rk (M : Matroid α) (F : Set α) : ℕ := (M.eRk F).toNat

noncomputable def rank (M : Matroid α) : ℕ := M.eRank.toNat

variable [M.Finite]

private theorem cast_rk (M : Matroid α) [M.Finite] (F : Set α) :
    (rk M F : ℕ∞) = M.eRk F :=
  ENat.natCast_toNat (M.isRkFinite_set F).eRk_lt_top.ne

private theorem cast_rank (M : Matroid α) [M.Finite] :
    (rank M : ℕ∞) = M.eRank :=
  ENat.natCast_toNat (M.eRank_ne_top_iff.mpr inferInstance)

private theorem restricted_iff {S : Set α} (span : M.Spanning S) (q : ℕ) :
    (∃ P : Fin q → Set α, (∀ i, (M ↾ S).IsBase (P i)) ∧
      Pairwise (Function.onFun Disjoint P)) ↔
    ∀ T ⊆ S, q * rank M ≤ (S \ T).ncard + q * rk M T := by
  have fin : S.Finite := M.ground_finite.subset span.subset_ground
  rw [exists_disjoint_isBase_iff (M ↾ S) (by rw [Matroid.restrict_ground_eq]; exact fin)]
  simp only [Matroid.restrict_ground_eq, span.eRank_restrict]
  refine forall_congr' fun T => forall_congr' fun hT => ?_
  have hf : (S \ T).Finite := fin.sdiff
  rw [M.restrict_eRk_eq hT, ← cast_rank M, ← cast_rk M T, ← hf.cast_ncard_eq,
    ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_le]

variable [M.RankPos]

/-- A surviving packing exists exactly when every packing inequality
holds with the *original* rank on the left. -/
theorem survives_iff (hq : 2 ≤ q) {S : Set α} (hS : S ⊆ M.E) :
    (∃ P : Fin q → bases M, IsPacking (bases M) P ∧ ∀ i, (P i).val ⊆ S) ↔
    ∀ T ⊆ S, q * rank M ≤ (S \ T).ncard + q * rk M T := by
  constructor
  · rintro ⟨P, edge, sub⟩
    have base (i : Fin q) : M.IsBase (P i).val := (P i).property
    let j : Fin q := ⟨0, by omega⟩
    have span := (base j).spanning_of_superset (sub j) hS
    exact (restricted_iff span q).mp ⟨fun i => (P i).val,
      fun i => span.isBase_restrict_iff.mpr ⟨base i, sub i⟩, fun i j => edge.2 i j⟩
  · intro cond
    have span : M.Spanning S := by
      apply (Matroid.spanning_iff_eRk_le hS).mpr
      rw [← cast_rank M, ← cast_rk M S, Nat.cast_le]
      have h := cond S (Set.Subset.refl S)
      rw [Set.sdiff_self, Set.ncard_empty, zero_add] at h
      exact Nat.le_of_mul_le_mul_left h (by omega)
    obtain ⟨P, base, sep⟩ := (restricted_iff span q).mpr cond
    have both (i : Fin q) : M.IsBase (P i) ∧ P i ⊆ S :=
      span.isBase_restrict_iff.mp (base i)
    let B : Fin q → bases M := fun i => ⟨P i, (both i).1⟩
    have inj : Function.Injective B := by
      intro i j eq
      have he : P i = P j := congrArg Subtype.val eq
      by_contra ne
      obtain ⟨x, hx⟩ := (both i).1.nonempty
      exact Set.disjoint_left.mp (show Disjoint (P i) (P j) from sep ne)
        hx (by rw [← he]; exact hx)
    exact ⟨B, ⟨inj, fun _ _ ne => sep ne⟩, fun i => (both i).2⟩

/-- A certificate for an arbitrary deletion is one violated packing
inequality on the survivors. -/
theorem hits_iff (M : Matroid α) [M.Finite] [M.RankPos] (hq : 2 ≤ q) (C : Finset α) :
    Hits (bases M) q C ↔ ∃ T ⊆ M.E \ (C : Set α),
      ((M.E \ (C : Set α)) \ T).ncard + q * rk M T < q * rank M := by
  let S := M.E \ (C : Set α)
  have hS : S ⊆ M.E := Set.sdiff_subset
  constructor
  · intro hit
    by_contra none
    have cond : ∀ T ⊆ S, q * rank M ≤ (S \ T).ncard + q * rk M T :=
      fun T hT => le_of_not_gt fun h => none ⟨T, hT, h⟩
    obtain ⟨P, edge, sub⟩ := (survives_iff hq hS).mpr cond
    obtain ⟨i, x, hx⟩ := hit P edge
    exact (sub i hx).2 x.property
  · rintro ⟨T, hT, bad⟩ P edge
    by_contra miss
    have sub (i : Fin q) : (P i).val ⊆ S := by
      intro x hx
      have base : M.IsBase (P i).val := (P i).property
      exact ⟨base.subset_ground hx, fun h => miss ⟨i, ⟨x, h⟩, hx⟩⟩
    exact (not_lt_of_ge ((survives_iff hq hS).mp ⟨P, edge, sub⟩ T hT)) bad

/-- Only rank-deficient subsets participate in the maximum. -/
def deficient (M : Matroid α) : Set (Set α) :=
  {F | F ⊆ M.E ∧ rk M F < rank M}

/-- Signed deficiency, with no truncation of negative values. -/
noncomputable def deficiency (M : Matroid α) (q : ℕ) (F : Set α) : ℤ :=
  (F.ncard : ℤ) - ↑(q * rk M F)

/-- The nonnegative part of m + 1 − qr − D, equal to max(0,b − q + 1). -/
noncomputable def deletionNumber (M : Matroid α) (q : ℕ) (D : ℤ) : ℕ :=
  ((M.E.ncard : ℤ) + 1 - ↑(q * rank M) - D).toNat

def hitSizes (M : Matroid α) (q : ℕ) : Set ℕ :=
  {k | ∃ C : Finset α, (C : Set α) ⊆ M.E ∧ Hits (bases M) q C ∧ C.card = k}

private theorem max_int (s : Set ℤ) (hs : s.Finite) :
    s.Nonempty → ∃ d, IsGreatest s d := by
  refine Set.Finite.induction_on (motive := fun t _ => t.Nonempty → ∃ d, IsGreatest t d)
    s hs ?_ ?_
  · rintro ⟨x, hx⟩
    exact False.elim hx
  · intro x t _ _ ih _
    by_cases h : t.Nonempty
    · obtain ⟨d, hd, bound⟩ := ih h
      rcases le_total x d with le | le
      · refine ⟨d, Set.mem_insert_of_mem x hd, ?_⟩
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | ht
        · exact le
        · exact bound ht
      · refine ⟨x, Set.mem_insert x t, ?_⟩
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | ht
        · exact le_rfl
        · exact (bound ht).trans le
    · refine ⟨x, Set.mem_insert x t, ?_⟩
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | ht
      · exact le_rfl
      · exact (h ⟨y, ht⟩).elim

theorem exists_maximum (M : Matroid α) [M.Finite] [M.RankPos] (q : ℕ) :
    ∃ D, IsGreatest (deficiency M q '' deficient M) D := by
  have pos : 0 < rank M := by
    by_contra h
    have hz : rank M = 0 := by omega
    have he : M.eRank = 0 := by rw [← cast_rank M, hz, Nat.cast_zero]
    exact (Matroid.not_rankPos_iff.mpr (Matroid.eRank_eq_zero_iff.mp he)) inferInstance
  have ne : (deficient M).Nonempty := by
    refine ⟨∅, Set.empty_subset _, ?_⟩
    simpa only [rk, Matroid.eRk_empty, ENat.toNat_zero] using pos
  have fin : (deficient M).Finite :=
    M.ground_finite.powerset.subset fun _ h => h.1
  exact max_int _ (fin.image (deficiency M q)) (ne.image (deficiency M q))

/-- Any successful deletion removes at least the certified number of
elements. The argument also allows deletions outside the ground set. -/
theorem lower (hq : 2 ≤ q) {D : ℤ}
    (best : IsGreatest (deficiency M q '' deficient M) D)
    {C : Finset α} (hit : Hits (bases M) q C) :
    deletionNumber M q D ≤ C.card := by
  obtain ⟨T, hT, bad⟩ := (hits_iff M hq C).mp hit
  have sub : T ⊆ M.E := fun _ hx => (hT hx).1
  have low : rk M T < rank M := by
    by_contra h
    have := Nat.mul_le_mul_left q (le_of_not_gt h)
    omega
  have hD : deficiency M q T ≤ D := best.2 ⟨T, ⟨sub, low⟩, rfl⟩
  have split := Set.ncard_sdiff_add_ncard_of_subset sub M.ground_finite
  have loss := Set.ncard_le_ncard_sdiff_add_ncard (M.E \ T) (C : Set α) C.finite_toSet
  rw [Set.ncard_coe_finset] at loss
  rw [Set.sdiff_sdiff_comm] at bad
  unfold deficiency at hD
  unfold deletionNumber
  omega

/-- Delete exactly the certified number outside a maximizing deficient set.
The certificate still works when this number is zero. -/
theorem attain (hq : 2 ≤ q) {D : ℤ}
    (best : IsGreatest (deficiency M q '' deficient M) D) :
    deletionNumber M q D ∈ hitSizes M q := by
  obtain ⟨F, hF, val⟩ := best.1
  have sub : F ⊆ M.E := hF.1
  have low : rk M F < rank M := hF.2
  have strict := Nat.mul_lt_mul_of_pos_left low (show 0 < q by omega)
  have split := Set.ncard_sdiff_add_ncard_of_subset sub M.ground_finite
  unfold deficiency at val
  have cap : deletionNumber M q D ≤ (M.E \ F).ncard := by
    unfold deletionNumber
    omega
  obtain ⟨C, hC, fin, size⟩ := Set.exists_subset_ncard_eq cap
  refine ⟨fin.toFinset, ?_, (hits_iff M hq fin.toFinset).mpr ?_, ?_⟩
  · rw [fin.coe_toFinset]
    exact fun _ hx => (hC hx).1
  · rw [fin.coe_toFinset]
    refine ⟨F, fun x hx => ⟨sub hx, fun h => (hC h).2 hx⟩, ?_⟩
    rw [Set.sdiff_sdiff_comm]
    have loss := Set.ncard_sdiff_add_ncard_of_subset hC M.ground_finite.sdiff
    unfold deletionNumber at size
    omega
  · rw [← Set.ncard_eq_toFinset_card C fin]
    exact size

/-- The packing slack lemma and its coloring consequence for every integer
q ≥ 2. No prime-power or topological assumption is used here. -/
theorem deletion_formula (M : Matroid α) [M.Finite] [M.RankPos] (hq : 2 ≤ q) :
    ∃ D : ℤ, IsGreatest (deficiency M q '' deficient M) D ∧
      IsLeast (hitSizes M q) (deletionNumber M q D) ∧
      Colorable (bases M) q (1 + deletionNumber M q D ⌈/⌉ (q - 1)) := by
  obtain ⟨D, best⟩ := exists_maximum M q
  have att := attain hq best
  refine ⟨D, best, ⟨att, ?_⟩, ?_⟩
  · rintro _ ⟨C, _, hit, rfl⟩
    exact lower hq best hit
  · obtain ⟨C, _, hit, size⟩ := att
    rw [← size]
    exact colorable_of_hits hq hit

end MatroidPaper.Deletion

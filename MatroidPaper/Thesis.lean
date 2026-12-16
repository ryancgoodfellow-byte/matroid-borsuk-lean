import MatroidPaper.Exact

/-! Question 4 on disjoint-base graphs. A positive-rank matroid has
nonempty bases, so disjointness already implies distinctness. An edgeless
graph has chromatic number one, even for a matroid with a single basis. -/

namespace MatroidPaper.Thesis
open Set
variable {α β : Type*} {M : Matroid α} {N : Matroid β}

noncomputable def chi (M : Matroid α) : ℕ∞ :=
  ⨅ n : {k : ℕ // DisjColorable M k}, (n.val : ℕ∞)

def Packed (M : Matroid α) : Prop :=
  ∃ A B, M.IsBase A ∧ M.IsBase B ∧ Disjoint A B

theorem chi_of_least {k : ℕ} (h : IsLeast {n | DisjColorable M n} k) :
    chi M = (k : ℕ∞) := by
  apply le_antisymm
  · exact iInf_le (fun n : {k : ℕ // DisjColorable M k} => (n.val : ℕ∞)) ⟨k, h.1⟩
  · exact le_iInf fun n => Nat.cast_le.mpr (h.2 n.property)

theorem chi_of_not_packed (h : ¬ Packed M) : chi M = 1 := by
  have least : IsLeast {n | DisjColorable M n} 1 := by
    refine ⟨⟨fun _ => 0, ?_⟩, ?_⟩
    · intro A B hd
      exact (h ⟨_, _, A.property, B.property, hd⟩).elim
    · rintro k ⟨f, _⟩
      obtain ⟨A, ha⟩ := M.exists_isBase
      exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt (f ⟨A, ha⟩).isLt)
  simpa only [Nat.cast_one] using chi_of_least least

private theorem combine_base {A : Set α} {B : Set β} (ha : M.IsBase A) (hb : N.IsBase B) :
    (M.sum N).IsBase (Gap.combine A B) := by
  have left : Sum.inl ⁻¹' Gap.combine A B = A := by ext x; simp [Gap.combine]
  have right : Sum.inr ⁻¹' Gap.combine A B = B := by ext x; simp [Gap.combine]
  rw [Matroid.sum_isBase_iff, left, right]
  exact ⟨ha, hb⟩

theorem packed_sum_iff : Packed (M.sum N) ↔ Packed M ∧ Packed N := by
  constructor
  · rintro ⟨A, B, ha, hb, hd⟩
    obtain ⟨al, ar⟩ := Matroid.sum_isBase_iff.mp ha
    obtain ⟨bl, br⟩ := Matroid.sum_isBase_iff.mp hb
    refine ⟨⟨_, _, al, bl, Set.disjoint_left.mpr ?_⟩,
      ⟨_, _, ar, br, Set.disjoint_left.mpr ?_⟩⟩
    · intro x h h'
      exact Set.disjoint_left.mp hd (show Sum.inl x ∈ A from h) h'
    · intro y h h'
      exact Set.disjoint_left.mp hd (show Sum.inr y ∈ A from h) h'
  · rintro ⟨⟨A, B, ha, hb, hd⟩, ⟨C, D, hc, he, hf⟩⟩
    refine ⟨_, _, combine_base ha hc, combine_base hb he, Set.disjoint_left.mpr ?_⟩
    rintro (x | y) h h'
    · simp [Gap.combine] at h h'
      exact Set.disjoint_left.mp hd h h'
    · simp [Gap.combine] at h h'
      exact Set.disjoint_left.mp hf h h'

variable [Finite α]

theorem diam_iff_disjoint (h : Packed M) {A B : Set α} (ha : M.IsBase A) (hb : M.IsBase B) :
    Diam M A B ↔ Disjoint A B := by
  obtain ⟨X, Y, hx, hy, dis⟩ := h
  have ho := (optimal_iff (Subset.rfl : M.E ⊆ M.E)).mpr (packed_max hx hy dis)
  rw [diam_iff_tight ho ha hb, Tight, inter_eq_self_of_subset_left ha.subset_ground,
    inter_eq_self_of_subset_left hb.subset_ground]
  constructor
  · exact fun ht => ht.2.2.1
  · intro hd
    refine ⟨?_, ?_, hd, by simp⟩
    · rw [Set.ncard, rankN, M.eRk_ground, ← ha.encard_eq_eRank]
    · rw [Set.ncard, rankN, M.eRk_ground, ← hb.encard_eq_eRank]

theorem chi_of_packed (h : Packed M) : chi M = diameterNumber M := by
  have equal : DisjColorable M = Colorable M := by
    funext k
    apply propext
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f, fun A B hd => hf A B ((diam_iff_disjoint h A.property B.property).mp hd)⟩
    · rintro ⟨f, hf⟩
      exact ⟨f, fun A B hd => hf A B ((diam_iff_disjoint h A.property B.property).mpr hd)⟩
  unfold chi diameterNumber
  rw [equal]

theorem chi_bounds (M : Matroid α) [M.RankPos] : 1 ≤ chi M ∧ chi M < ⊤ := by
  obtain ⟨_, _, _, least⟩ := exact_two M
  rw [chi_of_least least]
  refine ⟨?_, ENat.natCast_lt_top _⟩
  rw [← Nat.cast_one, Nat.cast_le]
  omega

/-- The direct-sum minimum law for the chromatic number of the
disjoint-base graph. Neither summand is required to have an edge. -/
theorem question_4 [Finite β] (M : Matroid α) (N : Matroid β) [M.RankPos] [N.RankPos] :
    chi (M.sum N) = min (chi M) (chi N) := by
  by_cases hm : Packed M
  · by_cases hn : Packed N
    · rw [chi_of_packed (packed_sum_iff.mpr ⟨hm, hn⟩), chi_of_packed hm,
        chi_of_packed hn, question_7_2]
    · have h : ¬ Packed (M.sum N) := fun p => hn (packed_sum_iff.mp p).2
      rw [chi_of_not_packed h, chi_of_not_packed hn, min_eq_right (chi_bounds M).1]
  · have h : ¬ Packed (M.sum N) := fun p => hm (packed_sum_iff.mp p).1
    rw [chi_of_not_packed h, chi_of_not_packed hm, min_eq_left (chi_bounds N).1]

end MatroidPaper.Thesis

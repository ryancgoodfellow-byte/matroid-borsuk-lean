import MatroidPaper.Lower

/-! Exact graph version of Theorem 1.2. The upper and lower bounds meet at
the gap of the two highest scores on distinct cyclic flats. The infimum
convention assigns infinity to the case of a single basis. -/
namespace MatroidPaper
open Set Gap Deletion

variable {α β : Type*} [Finite α] [Finite β] {M : Matroid α} {H : Set α}

lemma score_bound (hx : H ⊆ M.E) :
    score M H + (unionBound M H : ℤ) = (M.E.ncard : ℤ) := by
  have h := ncard_sdiff_add_ncard_of_subset hx M.ground_finite
  unfold score unionBound rankN
  omega

lemma optimal_iff (hx : H ⊆ M.E) :
    Optimal M H ↔ ∀ X, X ⊆ M.E → score M X ≤ score M H := by
  have h := score_bound hx
  constructor
  · intro ho X hX
    have he := score_bound hX
    have hb := ho.2 X hX
    omega
  · intro hm
    refine ⟨hx,fun X hX => ?_⟩
    have he := score_bound hX
    have hb := hm X hX
    omega

theorem packed_max {A B : Set α} (ha : M.IsBase A) (hb : M.IsBase B)
    (hd : Disjoint A B) : ∀ X, X ⊆ M.E → score M X ≤ score M M.E := by
  apply (optimal_iff (Subset.rfl : M.E ⊆ M.E)).mp
  refine ⟨Subset.rfl,fun X _ => le_trans ?_ (weak_union ha hb X)⟩
  rw [unionBound,sdiff_self,ncard_empty,zero_add,rankN,M.eRk_ground,
    ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
  rw [← ha.encard_eq_eRank, hb.ncard_eq_ncard_of_isBase ha]
  exact Nat.le_refl _

lemma score_gap_of_best {D : ℤ} (hd : IsGreatest (deficiency M 2 '' deficient M) D) :
    cyclicGap M M.E = ((score M M.E - D).toNat : ℕ∞) := by
  rw [cyclicGap_ground]
  obtain ⟨X,⟨hx,hr⟩,eq⟩ := hd.1
  rw [score_two] at eq
  have lt := (rank_lt_iff M X).mp hr
  have ne : X ≠ M.E := by
    rintro rfl
    rw [M.eRk_ground] at lt
    exact (lt_irrefl _ lt)
  rw [← eq]
  apply gap_eq_of_second (x := X) ⟨hx,lt⟩ ne
  intro Y hy _
  rw [eq,← score_two]
  exact hd.2 ⟨Y,⟨hy.1,(rank_lt_iff M Y).mpr hy.2⟩,rfl⟩

theorem disjoint_exact [M.RankPos]
    (pair : ∃ A B, M.IsBase A ∧ M.IsBase B ∧ Disjoint A B) :
    ∃ k : ℕ, IsLeast {n | DisjColorable M n} k ∧ (k : ℕ∞) = 2 + cyclicGap M M.E := by
  obtain ⟨A,B,ha,hb,dis⟩ := pair
  obtain ⟨D,hd,_,hχ⟩ := exact_two M
  refine ⟨_,hχ,?_⟩
  rw [score_gap_of_best hd]
  obtain ⟨F,⟨hf,_⟩,eq⟩ := hd.1
  rw [score_two] at eq
  have le : D ≤ score M M.E := eq.symm.trans_le (packed_max ha hb dis _ hf)
  have h : 1 + deletionNumber M 2 D = 2 + (score M M.E - D).toNat := by
    unfold deletionNumber rank
    unfold score at *
    rw [M.eRk_ground] at *
    omega
  rw [h,Nat.cast_add,Nat.cast_ofNat]

theorem exact_diameter_number (two : TwoBases M) :
    ∃ k : ℕ, IsLeast {n | Colorable M n} k ∧ (k : ℕ∞) = formula M := by
  obtain ⟨H,hH,hm⟩ := exists_score_max M
  have ho := (optimal_iff hH).mpr hm
  obtain ⟨pos,pair⟩ := reflected_packed ho two
  obtain ⟨k,hk,hg⟩ := disjoint_exact pair
  refine ⟨k,⟨(colorable_iff_reflected ho two k).mpr hk.1,
    fun n hn => hk.2 ((colorable_iff_reflected ho two n).mp hn)⟩,?_⟩
  rw [hg,formula_eq hH hm,← cyclicGap_reflected hH hm]
  rfl

/-- Concrete theorem without an infimum or a choice of maximizer. -/
theorem two_highest_scores (two : TwoBases M) :
    ∃ H X, CyclicFlat M H ∧ CyclicFlat M X ∧ X ≠ H ∧
      (∀ Y, Y ⊆ M.E → score M Y ≤ score M H) ∧
      (∀ Y, CyclicFlat M Y → Y ≠ H → score M Y ≤ score M X) ∧
      IsLeast {n | Colorable M n} (2 + (score M H - score M X).toNat) := by
  obtain ⟨H,X,hH,hX,hne,hm,hs,hg⟩ := exists_two_scores two
  obtain ⟨k,hk,he⟩ := exact_diameter_number two
  rw [formula_eq hH.1.subset_ground hm,hg,← Nat.cast_ofNat (n := 2),← Nat.cast_add,
    Nat.cast_inj] at he
  exact ⟨H,X,hH,hX,hne,hm,hs,he ▸ hk⟩

noncomputable def diameterNumber (M : Matroid α) : ℕ∞ :=
  ⨅ n : {k : ℕ // Colorable M k}, (n.val : ℕ∞)

omit [Finite α] in
theorem number_eq_of_least {k : ℕ} (hk : IsLeast {n | Colorable M n} k) :
    diameterNumber M = k := by
  apply le_antisymm
  · exact iInf_le (fun n : {k : ℕ // Colorable M k} => (n.val : ℕ∞)) ⟨k,hk.1⟩
  · exact le_iInf fun n => Nat.cast_le.mpr (hk.2 n.property)

theorem number_eq_formula (M : Matroid α) : diameterNumber M = formula M := by
  by_cases two : TwoBases M
  · obtain ⟨k,hk,hf⟩ := exact_diameter_number two
    exact (number_eq_of_least hk).trans hf
  have h : ∀ B C, M.IsBase B → M.IsBase C → B = C :=
    fun B C hb hc => by_contra fun ne => two ⟨B,C,hb,hc,ne⟩
  obtain ⟨H,hH,hm⟩ := exists_score_max M
  rw [formula_eq hH hm,(cyclicGap_top_iff (cyclicFlat_of_max hH hm)).mpr h,add_top]
  apply top_unique
  apply le_iInf
  rintro ⟨k,f,hf⟩
  obtain ⟨A,ha⟩ := M.exists_isBase
  have hd : Diam M A A :=
    ⟨ha,ha,fun P Q hp hq => by rw [h P A hp ha,h Q A hq ha]⟩
  exact (hf ⟨A,ha⟩ ⟨A,ha⟩ hd rfl).elim

/-- Question 7.2, with infinity on a one-base matroid. -/
theorem question_7_2 (M : Matroid α) (N : Matroid β) :
    diameterNumber (M.sum N) = min (diameterNumber M) (diameterNumber N) := by
  simp only [number_eq_formula,formula_sum]

end MatroidPaper

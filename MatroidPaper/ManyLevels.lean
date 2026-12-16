import MatroidPaper.Deletion
import MatroidPaper.Levels

/-!
The labels on assignments with no spanning bin in Section 2. The
construction commutes with every permutation of the bins. We use one
alphabet for both kinds of labels, forgetting the tag in the manuscript.
This preserves the chain property and nonconstancy.
-/

namespace MatroidPaper.ManyLevels

open Set Deletion

variable {α : Type*} {M : Matroid α} {q D : ℕ} {A B : Fin q → Set α}

def Valid (M : Matroid α) (A : Fin q → Set α) : Prop :=
  (∀ i, A i ⊆ M.E) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (∃ i, (A i).Nonempty) ∧ (∀ i, M.eRk (A i) < M.eRank)

def Bound (M : Matroid α) (q D : ℕ) : Prop :=
  ∀ F ∈ deficient M, deficiency M q F ≤ (D : ℤ)

private def Common (C : Fin q → Set α) : Prop := ∀ i j, C i = C j

private noncomputable def mark (A C : Fin q → Set α) : Fin q → Set α := by
  classical
  exact if Common C then A else C

private noncomputable def level (M : Matroid α) (D : ℕ) (A : Fin q → Set α) : ℕ :=
  min (∑ i, (A i).ncard) ((∑ i, rk M (A i)) + D)

noncomputable def label (M : Matroid α) (D : ℕ) (A : Fin q → Set α) :
    ℕ × (Fin q → Set α) :=
  (level M D A, mark A (M.closure ∘ A))

theorem label_perm (M : Matroid α) (D : ℕ) (A : Fin q → Set α) (σ : Equiv.Perm (Fin q)) :
    label M D (A ∘ σ) = ((label M D A).1, (label M D A).2 ∘ σ) := by
  apply Prod.ext
  · change level M D (A ∘ σ) = level M D A
    unfold level
    exact congrArg₂ min (Equiv.sum_comp σ (fun i => (A i).ncard))
      (congrArg (· + D) (Equiv.sum_comp σ (fun i => rk M (A i))))
  · let C := M.closure ∘ A
    change mark (A ∘ σ) (C ∘ σ) = mark A C ∘ σ
    by_cases hc : Common C
    · have hp : Common (C ∘ σ) := fun i j => hc (σ i) (σ j)
      simp only [mark, ite_eq_left hp, ite_eq_left hc]
    · have hp : ¬ Common (C ∘ σ) := by
        intro hp
        apply hc
        intro i j
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
          hp (σ.symm i) (σ.symm j)
      simp only [mark, ite_eq_right hp, ite_eq_right hc]

theorem label_moves (hq : 2 ≤ q) (h : Valid M A) (D : ℕ) :
    ∃ i j, (label M D A).2 i ≠ (label M D A).2 j := by
  change ∃ i j, mark A (M.closure ∘ A) i ≠ mark A (M.closure ∘ A) j
  by_cases hc : Common (M.closure ∘ A)
  · rw [mark, ite_eq_left hc]
    obtain ⟨i, x, hx⟩ := h.2.2.1
    have other : ∃ j : Fin q, i ≠ j := by
      by_cases hi : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun he => by have := congrArg Fin.val he; simp [hi] at this⟩
      · exact ⟨⟨0, by omega⟩, fun he => hi (congrArg Fin.val he)⟩
    obtain ⟨j, ne⟩ := other
    exact ⟨i, j, fun he => Set.disjoint_left.mp (h.2.1 i j ne) hx (he ▸ hx)⟩
  · rw [mark, ite_eq_right hc]
    unfold Common at hc
    obtain ⟨i, hi⟩ := not_forall.mp hc
    exact ⟨i, not_forall.mp hi⟩

variable [Finite α]

private theorem rank_cast (M : Matroid α) (X : Set α) :
    (rk M X : ℕ∞) = M.eRk X :=
  ENat.natCast_toNat (M.isRkFinite_set X).eRk_lt_top.ne

private theorem rank_lt {X : Set α} (h : M.eRk X < M.eRank) :
    rk M X < M.eRank.toNat := by
  rw [← ENat.natCast_lt_natCast, rank_cast, ENat.natCast_toNat (M.eRank_ne_top_iff.mpr inferInstance)]
  exact h

private theorem same_closure {X Y : Set α} (sub : X ⊆ Y) (he : rk M X = rk M Y) :
    M.closure X = M.closure Y := by
  apply (M.isRkFinite_set X).closure_eq_closure_of_subset_of_eRk_ge_eRk sub
  rw [← rank_cast, ← rank_cast, he]

private theorem size_union (h : Valid M A) (s : Finset (Fin q)) :
    (⋃ i ∈ s, A i).ncard = ∑ i ∈ s, (A i).ncard := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have dis : Disjoint (A a) (⋃ i ∈ s, A i) := by
      rw [Set.disjoint_iUnion₂_right]
      exact fun b hb => h.2.1 a b (fun eq => ha (eq ▸ hb))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ncard_union_eq dis, ih]

/-- When every bin has the same closure, its deficiency bounds the total
nullity. Hence the level counts every assigned element, including loops. -/
private theorem level_of_common (hd : Bound M q D) (h : Valid M A)
    (hc : Common (M.closure ∘ A)) : level M D A = ∑ i, (A i).ncard := by
  obtain ⟨j, _⟩ := h.2.2.1
  let F := M.closure (A j)
  have eq (i) : M.closure (A i) = F := hc i j
  have sub : (⋃ i ∈ (Finset.univ : Finset (Fin q)), A i) ⊆ F :=
    iUnion₂_subset fun i _ => (M.subset_closure (A i) (h.1 i)).trans_eq (eq i)
  have size := ncard_le_ncard sub
  rw [size_union h] at size
  have low : M.eRk F < M.eRank := by
    rw [← eq j, M.eRk_closure_eq]
    exact h.2.2.2 j
  have bound := hd F ⟨M.closure_subset_ground _, rank_lt low⟩
  have ranks : (∑ i, rk M (A i)) = q * rk M F := by
    calc
      _ = ∑ _i : Fin q, rk M F := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold rk
        rw [← M.eRk_closure_eq (A i), eq i]
      _ = _ := by simp
  unfold deficiency at bound
  unfold level
  rw [ranks]
  apply min_eq_left
  omega

theorem label_bounds (_hq : 2 ≤ q) (hd : Bound M q D) (h : Valid M A) :
    1 ≤ (label M D A).1 ∧ (label M D A).1 ≤ q * (M.eRank.toNat - 1) + D := by
  change 1 ≤ level M D A ∧ level M D A ≤ _
  constructor
  · obtain ⟨j, hj⟩ := h.2.2.1
    have pos : 0 < ∑ i, (A i).ncard :=
      ((ncard_pos (Set.toFinite (A j))).mpr hj).trans_le
        (Finset.single_le_sum (f := fun i => (A i).ncard)
          (fun i _ => Nat.zero_le _) (Finset.mem_univ j))
    by_cases hz : (∑ i, rk M (A i)) = 0
    · have e (i) : M.closure ∅ = M.closure (A i) := by
        have le := Finset.single_le_sum (f := fun i => rk M (A i))
          (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
        have emp : rk M ∅ = 0 := by simp [rk]
        exact same_closure (empty_subset _) (by omega)
      have hc : Common (M.closure ∘ A) := fun i j => (e i).symm.trans (e j)
      rw [level_of_common hd h hc]
      exact pos
    · unfold level
      omega
  · have hi (i : Fin q) (_ : i ∈ Finset.univ) : rk M (A i) ≤ M.eRank.toNat - 1 := by
      have := rank_lt (h.2.2.2 i)
      omega
    have cap : (∑ i, rk M (A i)) ≤ q * (M.eRank.toNat - 1) := by
      simpa using Finset.sum_le_sum hi
    exact (min_le_right _ _).trans (Nat.add_le_add_right cap D)

private theorem eq_terms {f g : Fin q → ℕ} (mono : ∀ i, f i ≤ g i)
    (le : (∑ i, g i) ≤ ∑ i, f i) : ∀ i, f i = g i := by
  have b (i : Fin q) (_ : i ∈ Finset.univ) := mono i
  have eq := (Finset.sum_eq_sum_iff_of_le b).mp (le_antisymm (Finset.sum_le_sum b) le)
  exact fun i => eq i (Finset.mem_univ i)

/-- A strict increase of total size at a common level forces equal
coordinate ranks, and the common-closure case is then impossible. -/
theorem label_chain (hd : Bound M q D) (_h : Valid M A) (k : Valid M B)
    (sub : ∀ i, A i ⊆ B i) (he : (label M D A).1 = (label M D B).1) :
    (label M D A).2 = (label M D B).2 := by
  by_cases ht : (∑ i, (B i).ncard) ≤ ∑ i, (A i).ncard
  · have eq := eq_terms (fun i => ncard_le_ncard (sub i)) ht
    have ab : A = B := funext fun i => eq_of_subset_of_ncard_le (sub i) (eq i).ge
    rw [ab]
  change level M D A = level M D B at he
  have hn : ¬ Common (M.closure ∘ B) := by
    intro hc
    rw [level_of_common hd k hc] at he
    unfold level at he
    omega
  have mono (i) : rk M (A i) ≤ rk M (B i) :=
    ENat.toNat_le_toNat (M.eRk_mono (sub i)) (M.isRkFinite_set _).eRk_lt_top.ne
  have ranks := eq_terms mono (by unfold level at he; omega)
  have hc : M.closure ∘ A = M.closure ∘ B := funext fun i => same_closure (sub i) (ranks i)
  change mark A (M.closure ∘ A) = mark B (M.closure ∘ B)
  rw [hc]
  simp only [mark, ite_eq_right hn]

end MatroidPaper.ManyLevels

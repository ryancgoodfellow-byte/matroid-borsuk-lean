import MatroidPaper.ManyLevels
import MatroidPaper.Packing

/-!
Combine the two parts of the labeling of the assignment complex in
Section 2. A hypothetical failure of the matching target obstruction
gives a bound on each chain image and forbids invariant nonempty chain
images. Neither assertion here uses a topological lower bound.
-/

namespace MatroidPaper.ManyBins

open Set Packing Deletion

variable {α ι : Type*} {M : Matroid α} {q k D : ℕ}

structure Vertex (M : Matroid α) (q : ℕ) where
  bin : Fin q → Set α
  ground : ∀ i, bin i ⊆ M.E
  sep : ∀ i j, i ≠ j → Disjoint (bin i) (bin j)
  used : ∃ i, (bin i).Nonempty

def Chain (A : ι → Vertex M q) : Prop :=
  ∀ i j, (∀ a, (A i).bin a ⊆ (A j).bin a) ∨ (∀ a, (A j).bin a ⊆ (A i).bin a)

def Avoids (L : Assignment (bases M) q → Fin k × Fin q) (t : Fin k → ℕ) : Prop :=
  ¬ ∃ (c : Fin k) (f : Fin (t c) → Fin q) (P : Fin (t c) → Assignment (bases M) q),
    Function.Injective f ∧ (∀ i j, Below (P i) (P j) ∨ Below (P j) (P i)) ∧
    ∀ j, L (P j) = (c, f j)

abbrev Target (α : Type*) (q k : ℕ) := (ℕ × (Fin q → Set α)) ⊕ (Fin k × Fin q)

def act (σ : Equiv.Perm (Fin q)) : Target α q k → Target α q k
  | .inl (j, C) => .inl (j, C ∘ σ.symm)
  | .inr (c, i) => .inr (c, σ i)

private def Eligible (A : Vertex M q) : Prop :=
  ∃ s : bases M, ∃ i, s.val ⊆ A.bin i

private def upper (A : Vertex M q) (h : Eligible A) : Assignment (bases M) q :=
  ⟨A.bin, A.sep, h⟩

noncomputable def label (D : ℕ) (L : Assignment (bases M) q → Fin k × Fin q)
    (A : Vertex M q) : Target α q k := by
  classical
  exact if h : Eligible A then .inr (L (upper A h)) else .inl (ManyLevels.label M D A.bin)

variable {L : Assignment (bases M) q → Fin k × Fin q} {t : Fin k → ℕ}
  {A : ι → Vertex M q}

theorem label_perm (D : ℕ) (he : Equivariant L) (A B : Vertex M q)
    (σ : Equiv.Perm (Fin q)) (hσ : ∀ i, A.bin i = B.bin (σ i)) :
    label D L B = act σ (label D L A) := by
  have eq : B.bin = A.bin ∘ σ.symm := by
    funext i
    rw [Function.comp_apply, hσ, σ.apply_symm_apply]
  by_cases ha : Eligible A
  · have hb : Eligible B := by
      obtain ⟨s, i, hi⟩ := ha
      exact ⟨s, σ i, by rw [← hσ]; exact hi⟩
    simp only [label, dite_eq_left ha, dite_eq_left hb]
    rw [he (upper A ha) (upper B hb) σ hσ]
    rfl
  · have hb : ¬ Eligible B := by
      rintro ⟨s, i, hi⟩
      apply ha
      exact ⟨s, σ.symm i, by rw [hσ, σ.apply_symm_apply]; exact hi⟩
    simp only [label, dite_eq_right ha, dite_eq_right hb]
    rw [eq, ManyLevels.label_perm]
    rfl

private def bins (S : Set (Target α q k)) (c : Fin k) : Set (Fin q) :=
  {b | Sum.inr (c, b) ∈ S}

/-- Every upper label has a witness at the very same vertex of the chain. -/
private theorem upper_witness {c : Fin k} {b : Fin q}
    (h : b ∈ bins (range (label D L ∘ A)) c) :
    ∃ (P : Assignment (bases M) q) (i : ι), P.bin = (A i).bin ∧ L P = (c, b) := by
  obtain ⟨i, hi⟩ := h
  change label D L (A i) = Sum.inr (c, b) at hi
  by_cases e : Eligible (A i)
  · rw [label, dite_eq_left e] at hi
    exact ⟨upper (A i) e, i, rfl, Sum.inr.inj hi⟩
  · rw [label, dite_eq_right e] at hi
    contradiction

private theorem bins_lt (D : ℕ) (avoid : Avoids L t) (chain : Chain A) (c : Fin k) :
    (bins (range (label D L ∘ A)) c).ncard < t c := by
  classical
  let U := bins (range (label D L ∘ A)) c
  by_contra! le
  have size : Fintype.card (Fin (t c)) ≤ Fintype.card ↥U := by
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]
    exact le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  choose P i eq val using fun j => upper_witness (D := D) (A := A) (L := L)
    (c := c) (e j).property
  apply avoid
  refine ⟨c, fun j => (e j).val, P, ?_, ?_, val⟩
  · exact fun a b h => e.injective (Subtype.ext h)
  · intro a b
    unfold Below
    rw [eq a, eq b]
    exact chain (i a) (i b)

variable [Finite α]

private theorem lower_witness {p : ℕ × (Fin q → Set α)}
    (h : Sum.inl p ∈ range (label D L ∘ A)) :
    ∃ i, ManyLevels.Valid M (A i).bin ∧ ManyLevels.label M D (A i).bin = p := by
  obtain ⟨i, hi⟩ := h
  change label D L (A i) = Sum.inl p at hi
  by_cases e : Eligible (A i)
  · rw [label, dite_eq_left e] at hi
    contradiction
  rw [label, dite_eq_right e] at hi
  refine ⟨i, ⟨(A i).ground, (A i).sep, (A i).used, ?_⟩, Sum.inl.inj hi⟩
  intro b
  apply lt_of_not_ge
  intro le
  have span := (Matroid.spanning_iff_eRk_le ((A i).ground b)).mpr le
  obtain ⟨X, hx, sub⟩ := span.exists_isBase_subset
  exact e ⟨⟨X, hx⟩, b, sub⟩

private theorem level_bounds (hq : 2 ≤ q) (hd : ManyLevels.Bound M q D)
    {p : ℕ × (Fin q → Set α)} (h : Sum.inl p ∈ range (label D L ∘ A)) :
    1 ≤ p.1 ∧ p.1 ≤ q * (M.eRank.toNat - 1) + D := by
  obtain ⟨i, hi, rfl⟩ := lower_witness h
  exact ManyLevels.label_bounds hq hd hi

private theorem same_level (hd : ManyLevels.Bound M q D) (chain : Chain A)
    {p r : ℕ × (Fin q → Set α)}
    (hp : Sum.inl p ∈ range (label D L ∘ A)) (hr : Sum.inl r ∈ range (label D L ∘ A))
    (eq : p.1 = r.1) : p.2 = r.2 := by
  obtain ⟨i, hi, rfl⟩ := lower_witness hp
  obtain ⟨j, hj, rfl⟩ := lower_witness hr
  rcases chain i j with h | h
  · exact ManyLevels.label_chain hd hi hj h eq
  · exact (ManyLevels.label_chain hd hj hi h eq.symm).symm

private def lows (S : Set (Target α q k)) : Set (Target α q k) :=
  {x | x ∈ S ∧ ∃ p, x = Sum.inl p}

private theorem low_count (L : Assignment (bases M) q → Fin k × Fin q)
    (hq : 2 ≤ q) (hd : ManyLevels.Bound M q D) (chain : Chain A) :
    (lows (range (label D L ∘ A))).ncard ≤ q * (M.eRank.toNat - 1) + D := by
  let n := q * (M.eRank.toNat - 1) + D
  let f : Target α q k → ℕ := Sum.elim (fun p => p.1 - 1) (fun _ => 0)
  change _ ≤ n
  have card : (↑(Finset.range n) : Set ℕ).ncard = n := by
    rw [Set.ncard_coe_finset, Finset.card_range]
  refine le_trans ?_ card.le
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ (Finset.range n).finite_toSet
  · rintro x ⟨hx, p, rfl⟩
    have hp := level_bounds hq hd hx
    apply Finset.mem_range.mpr
    change p.1 - 1 < q * (M.eRank.toNat - 1) + D
    omega
  · rintro x ⟨hx, p, rfl⟩ y ⟨hy, r, rfl⟩ eq
    have hp := level_bounds hq hd hx
    have hr := level_bounds hq hd hy
    change p.1 - 1 = r.1 - 1 at eq
    have he : p.1 = r.1 := by omega
    exact congrArg Sum.inl (Prod.ext he (same_level hd chain hx hy he))

private theorem union_le {β : Type*} (U : Fin k → Set β) (s : Finset (Fin k)) :
    (⋃ i ∈ s, U i).ncard ≤ ∑ i ∈ s, (U i).ncard := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- The image of any finite chain uses at most one lower label at each
level and at most t c − 1 upper labels for each color c. -/
theorem label_count [Finite ι] (hq : 2 ≤ q) (hd : ManyLevels.Bound M q D)
    (avoid : Avoids L t) (chain : Chain A) :
    (range (label D L ∘ A)).ncard ≤ q * (M.eRank.toNat - 1) + D + ∑ i, (t i - 1) := by
  let S := range (label D L ∘ A)
  let U (c : Fin k) : Set (Target α q k) := (fun b => Sum.inr (c, b)) '' bins S c
  have cover : S ⊆ lows S ∪ ⋃ c ∈ (Finset.univ : Finset (Fin k)), U c := by
    rintro (p | ⟨c, b⟩) h
    · exact Or.inl ⟨h, p, rfl⟩
    · exact Or.inr (mem_iUnion₂.mpr ⟨c, Finset.mem_univ _, b, h, rfl⟩)
  have lowfin : (lows S).Finite := (finite_range _).subset fun _ hx => hx.1
  have ufin (c) : (U c).Finite := (Set.toFinite (bins S c)).image _
  have fin := lowfin.union (finite_iUnion fun c =>
    finite_iUnion fun _ : c ∈ (Finset.univ : Finset (Fin k)) => ufin c)
  refine (Set.ncard_le_ncard cover fin).trans ((ncard_union_le _ _).trans ?_)
  refine Nat.add_le_add (low_count L hq hd chain) ((union_le U _).trans ?_)
  refine Finset.sum_le_sum fun c _ => ?_
  have lt := bins_lt D avoid chain c
  have h : (bins S c).ncard ≤ t c - 1 := Nat.le_sub_one_of_lt lt
  exact (ncard_image_le (Set.toFinite (bins S c))).trans h

/-- A nonempty chain image is moved by some permutation from any transitive
family. In the lower part one level has only a single nonconstant tuple.
In the upper part a color occurring on the chain necessarily misses a bin. -/
theorem label_moves [Nonempty ι] (hq : 2 ≤ q) (hd : ManyLevels.Bound M q D)
    (avoid : Avoids L t) (ht : ∀ i, t i ≤ q) (chain : Chain A)
    {G : Type*} (σ : G → Equiv.Perm (Fin q)) (trans : ∀ i j, ∃ g, σ g i = j) :
    ∃ g i, act (σ g) (label D L (A i)) ∉ range (label D L ∘ A) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  cases he : label D L (A i) with
  | inl p =>
    have hp : Sum.inl p ∈ range (label D L ∘ A) := ⟨i, he⟩
    obtain ⟨j, hj, eq⟩ := lower_witness hp
    have move := ManyLevels.label_moves hq hj D
    rw [eq] at move
    obtain ⟨a, b, ne⟩ := move
    obtain ⟨g, hg⟩ := trans a b
    refine ⟨g, i, ?_⟩
    rw [he]
    intro hm
    have same : p.2 = p.2 ∘ (σ g).symm :=
      same_level hd chain hp (r := (p.1, p.2 ∘ (σ g).symm)) hm rfl
    have hb := congrFun same b
    rw [Function.comp_apply, ← hg, Equiv.symm_apply_apply] at hb
    exact ne (by rw [← hg]; exact hb.symm)
  | inr u =>
    obtain ⟨c, a⟩ := u
    have miss : ¬ ∀ b, b ∈ bins (range (label D L ∘ A)) c := by
      intro all
      have same : bins (range (label D L ∘ A)) c = Set.univ := Set.eq_univ_of_forall all
      have lt := (bins_lt D avoid chain c).trans_le (ht c)
      rw [same, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at lt
      exact lt_irrefl _ lt
    obtain ⟨b, hb⟩ := not_forall.mp miss
    obtain ⟨g, hg⟩ := trans a b
    refine ⟨g, i, ?_⟩
    rw [he, act, hg]
    exact hb

end MatroidPaper.ManyBins

import MatroidPaper.PrimeColor

/-!
The reverse mixed target inequality follows directly from a minimum
transversal. All colors except a chosen one with target q receive at most
t i − 1 elements. The chosen color is reserved for bases avoiding the
transversal, so a packing of size q in that color is impossible.
-/

namespace MatroidPaper.Converse

open Packing Deletion

variable {α : Type*} {B : Set (Set α)} {M : Matroid α} {C : Finset α}
  {p a q k n : ℕ} {d : ℤ} {t : Fin k → ℕ}

def MeetsTargets (B : Set (Set α)) (t : Fin k → ℕ) : Prop :=
  ∀ color : B → Fin k, ∃ (i : Fin k) (P : Fin (t i) → B),
    IsPacking B P ∧ ∀ b, color (P b) = i

private theorem hits_of_eq (hit : Hits B q C) (eq : n = q) (P : Fin n → B)
    (pack : IsPacking B P) : ∃ b, ∃ x : ↥C, x.val ∈ (P b).val := by
  subst n
  exact hit P pack

private theorem slot_eq {s : Fin k → ℕ} (u v : Σ i, Fin (s i))
    (first : u.1 = v.1) (second : u.2.val = v.2.val) : u = v := by
  obtain ⟨i, x⟩ := u
  obtain ⟨j, y⟩ := v
  change i = j at first
  subst j
  have eq : x = y := Fin.ext second
  rw [eq]

/-- This coloring construction applies to any family with a transversal
for the q-packings. -/
theorem avoid_of_capacity (hit : Hits B q C) (pos : ∀ i, 1 ≤ t i)
    {j : Fin k} (full : t j = q)
    (cap : C.card + (q - 1) ≤ ∑ i, (t i - 1)) : ¬ MeetsTargets B t := by
  classical
  let s (i : Fin k) := if i = j then 0 else t i - 1
  have split : (∑ i, s i) + (q - 1) = ∑ i, (t i - 1) := by
    calc
      _ = (∑ i, s i) + (∑ i : Fin k, if i = j then q - 1 else 0) := by simp
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = j
        · subst i
          simp [s, full]
        · simp [s, h]
  have size : Fintype.card ↥C ≤ Fintype.card (Σ i, Fin (s i)) := by
    simp only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  have other (x : ↥C) : (e x).1 ≠ j := by
    intro eq
    have h := (e x).2.isLt
    have z : s (e x).1 = 0 := by simp [s, eq]
    omega
  let color (P : B) := if h : ∃ x : ↥C, x.val ∈ P.val then (e h.choose).1 else j
  intro unavoidable
  obtain ⟨i, P, pack, mono⟩ := unavoidable color
  by_cases hj : i = j
  · obtain ⟨b, x, hx⟩ := hits_of_eq hit ((congrArg t hj).trans full) P pack
    have h : ∃ x : ↥C, x.val ∈ (P b).val := ⟨x, hx⟩
    have eq := mono b
    dsimp only [color] at eq
    rw [dite_eq_left h] at eq
    exact other h.choose (eq.trans hj)
  have meets (b) : ∃ x : ↥C, x.val ∈ (P b).val := by
    by_contra none
    have eq := mono b
    dsimp only [color] at eq
    rw [dite_eq_right none] at eq
    exact hj eq.symm
  let f (b) := (meets b).choose
  have same (b) : (e (f b)).1 = i := by
    have eq := mono b
    dsimp only [color] at eq
    rw [dite_eq_left (meets b)] at eq
    exact eq
  let g (b) : Fin (s i) := Fin.cast (congrArg s (same b)) (e (f b)).2
  have inj : Function.Injective g := by
    intro b c h
    have vals := congrArg Fin.val h
    have ef : f b = f c := e.injective (slot_eq _ _ ((same b).trans (same c).symm) vals)
    by_contra ne
    have hx : (f b).val ∈ (P b).val := (meets b).choose_spec
    rw [ef] at hx
    exact Set.disjoint_left.mp (pack.2 b c ne) hx (meets c).choose_spec
  have le := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_fin, s, ite_eq_right hj] at le
  have := pos i
  omega

variable [Finite α] [M.RankPos]

/-- Necessity of the strict mixed target inequality when some target is q.
This direction makes no prime-power assumption. -/
theorem necessary (hq : 2 ≤ q) (best : IsGreatest (deficiency M q '' deficient M) d)
    (pos : ∀ i, 1 ≤ t i) (full : ∃ i, t i = q) (force : MeetsTargets (bases M) t) :
    q * (M.eRank.toNat - 1) + d.toNat + (∑ i, (t i - 1)) < M.E.ncard := by
  obtain ⟨C, _, hit, size⟩ := attain hq best
  obtain ⟨j, hj⟩ := full
  have small : (∑ i, (t i - 1)) < C.card + (q - 1) :=
    lt_of_not_ge fun cap => avoid_of_capacity hit pos hj cap force
  have enough : q - 1 ≤ ∑ i, (t i - 1) := by
    rw [← hj]
    exact Finset.single_le_sum (f := fun i => t i - 1)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨F, hF, _⟩ := best.1
  have hp : 0 < rank M := (Nat.zero_le _).trans_lt hF.2
  have hz : 0 ≤ d := by
    have he : ∅ ∈ deficient M :=
      ⟨Set.empty_subset _, by simpa only [rk, Matroid.eRk_empty, ENat.toNat_zero] using hp⟩
    simpa [deficiency, rk] using best.2 (Set.mem_image_of_mem _ he)
  have split : q * rank M = q * (M.eRank.toNat - 1) + q := by
    have r : rank M = (M.eRank.toNat - 1) + 1 := by
      unfold rank at hp ⊢
      omega
    rw [r, Nat.mul_add, Nat.mul_one]
  unfold deletionNumber at size
  rw [split] at size
  omega

/-- The mixed matching target criterion of Section 2 in both directions. -/
theorem mixed_target_iff [Fact p.Prime] (ha : 0 < a) (eq : q = p ^ a)
    (best : IsGreatest (deficiency M q '' deficient M) d)
    (pos : ∀ i, 1 ≤ t i) (ht : ∀ i, t i ≤ q) (full : ∃ i, t i = q) :
    MeetsTargets (bases M) t ↔
      q * (M.eRank.toNat - 1) + d.toNat + (∑ i, (t i - 1)) < M.E.ncard := by
  have hq : 2 ≤ q := by
    rw [eq]
    exact one_lt_pow₀ (Fact.out : p.Prime).one_lt ha.ne'
  refine ⟨necessary hq best pos full, ?_⟩
  intro budget
  have hd : ManyLevels.Bound M q d.toNat := by
    intro F hF
    have h : deficiency M q F ≤ d := best.2 ⟨F, hF, rfl⟩
    omega
  exact PrimeColor.mixed_target ha eq hd ht budget

end MatroidPaper.Converse

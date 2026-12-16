import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Disjoint
import Mathlib.Order.Bounds.Defs

/-!
# Coloring packings of disjoint sets

For the basis hypergraph take `B = {s | M.IsBase s}`. There is no restriction
on the ground type in the upper bound. Only the transversal must be finite.
The lower bound in the second part isolates an unproved topological input.
-/

namespace MatroidPaper.Packing

variable {E : Type*} {B : Set (Set E)} {q k : ℕ} {C : Finset E}

/-- Order the members of an edge arbitrarily. Injectivity also handles families
that contain the empty set. -/
def IsPacking (B : Set (Set E)) (P : Fin q → B) : Prop :=
  Function.Injective P ∧ ∀ i j, i ≠ j → Disjoint (P i).val (P j).val

/-- Each packing uses a member of the transversal in some bin. -/
def Hits (B : Set (Set E)) (q : ℕ) (C : Finset E) : Prop :=
  ∀ P : Fin q → B, IsPacking B P → ∃ i, ∃ x : ↥C, x.val ∈ (P i).val

/-- Forbid monochromatic packings, allowing unused colors. -/
def Proper (B : Set (Set E)) (q : ℕ) (color : B → Fin k) : Prop :=
  ∀ P : Fin q → B, IsPacking B P → ∀ c, (∀ i, color (P i) = c) → False

def Colorable (B : Set (Set E)) (q k : ℕ) : Prop :=
  ∃ color : B → Fin k, Proper B q color

/-- Put the transversal into `k` blocks of at most `q-1` elements each.
Color zero is reserved for members avoiding it. -/
theorem colorable_of_capacity (hq : 2 ≤ q) (hit : Hits B q C)
    (cap : C.card ≤ k * (q - 1)) : Colorable B q (k + 1) := by
  classical
  have size : Fintype.card ↥C ≤ Fintype.card (Fin k × Fin (q - 1)) := by
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using cap
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let color : B → Fin (k + 1) := fun s =>
    if h : ∃ x : ↥C, x.val ∈ s.val then (e h.choose).1.succ else 0
  refine ⟨color, ?_⟩
  intro P edge c mono
  obtain ⟨i, x, hx⟩ := hit P edge
  have hi : ∃ y : ↥C, y.val ∈ (P i).val := ⟨x, hx⟩
  have ci := mono i
  dsimp only [color] at ci
  rw [dite_eq_left hi] at ci
  have nz : c ≠ 0 := by
    rw [← ci]
    exact Fin.succ_ne_zero _
  have meets (j : Fin q) : ∃ y : ↥C, y.val ∈ (P j).val := by
    by_contra h
    have cj := mono j
    dsimp only [color] at cj
    rw [dite_eq_right h] at cj
    exact nz cj.symm
  let f : Fin q → ↥C := fun j => (meets j).choose
  have same (j : Fin q) : (e (f j)).1.succ = c := by
    have cj := mono j
    dsimp only [color] at cj
    rw [dite_eq_left (meets j)] at cj
    exact cj
  have inj : Function.Injective (fun j => (e (f j)).2) := by
    intro a b hab
    have eq : f a = f b := e.injective
      (Prod.ext (Fin.succ_inj.mp ((same a).trans (same b).symm)) hab)
    by_contra hne
    have ha : (f a).val ∈ (P a).val := (meets a).choose_spec
    rw [eq] at ha
    exact Set.disjoint_left.mp (edge.2 a b hne) ha (meets b).choose_spec
  have tooMany := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin] at tooMany
  omega

/-- The upper half of the packing coloring theorem, for every integer `q ≥ 2`. -/
theorem colorable_of_hits (hq : 2 ≤ q) (hit : Hits B q C) :
    Colorable B q (1 + C.card ⌈/⌉ (q - 1)) := by
  rw [Nat.add_comm]
  apply colorable_of_capacity hq hit
  rw [Nat.mul_comm]
  exact (ceilDiv_le_iff_le_mul (show 0 < q - 1 by omega)).mp le_rfl

/-- An edgeless hypergraph on a nonempty family has chromatic number one. -/
theorem one_of_no_packing (hB : B.Nonempty)
    (none : ∀ P : Fin q → B, ¬ IsPacking B P) :
    IsLeast {k | Colorable B q k} 1 := by
  refine ⟨⟨fun _ => 0, fun P h => (none P h).elim⟩, ?_⟩
  intro k hk
  obtain ⟨color, _⟩ := hk
  obtain ⟨s, hs⟩ := hB
  exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt (color ⟨s, hs⟩).isLt)

/-- The first nontrivial range is exact for every `q`, without topology. -/
theorem two_of_small_hits (hq : 2 ≤ q) (hit : Hits B q C)
    (small : C.card ≤ q - 1) (packed : ∃ P : Fin q → B, IsPacking B P) :
    IsLeast {k | Colorable B q k} 2 := by
  refine ⟨colorable_of_capacity (k := 1) hq hit (by simpa using small), ?_⟩
  intro k hk
  obtain ⟨color, proper⟩ := hk
  obtain ⟨P, edge⟩ := packed
  by_contra lt
  let i : Fin q := ⟨0, by omega⟩
  apply proper P edge (color (P i))
  intro j
  apply Fin.ext
  have hi := (color (P i)).isLt
  have hj := (color (P j)).isLt
  omega

/-! ## The lower bound, conditional on an assignment-labeling obstruction -/

/-- Vertices of the complex with at least one spanning bin, for a family of
nonempty bases. -/
structure Assignment (B : Set (Set E)) (q : ℕ) where
  bin : Fin q → Set E
  sep : ∀ i j, i ≠ j → Disjoint (bin i) (bin j)
  eligible : ∃ s : B, ∃ i, s.val ⊆ bin i

/-- A relabeling of the bins preserves the color and moves the label's bin. -/
def Equivariant (L : Assignment B q → Fin k × Fin q) : Prop :=
  ∀ (A D : Assignment B q) (σ : Equiv.Perm (Fin q)),
    (∀ i, A.bin i = D.bin (σ i)) → L D = ((L A).1, σ (L A).2)

/-- Order on assignments used in the order complex. -/
def Below (A D : Assignment B q) : Prop := ∀ i, A.bin i ⊆ D.bin i

/-- **Topological input, left as a hypothesis.** For each equivariant labeling
there is a chain with labels of one color in at least its target number of
distinct bins. Equivariance under all permutations includes equivariance
under translations of the group in the paper. -/
def AssignmentObstruction (B : Set (Set E)) (q : ℕ) (t : Fin k → ℕ) : Prop :=
  ∀ L : Assignment B q → Fin k × Fin q, Equivariant L →
    ∃ (c : Fin k) (f : Fin (t c) → Fin q) (D : Fin (t c) → Assignment B q),
      Function.Injective f ∧ (∀ i j, Below (D i) (D j) ∨ Below (D j) (D i)) ∧
      ∀ j, L (D j) = (c, f j)

/-- The combinatorial step of the mixed matching target theorem. In each
assignment choose a basis from the *set* of available bases, so that the
choice is independent of how its bins are named. -/
theorem mixed_target_of_obstruction {t : Fin k → ℕ}
    (pos : ∀ s : B, s.val.Nonempty) (ob : AssignmentObstruction B q t)
    (color : B → Fin k) :
    ∃ (c : Fin k) (P : Fin (t c) → B), IsPacking B P ∧ ∀ i, color (P i) = c := by
  let V (A : Assignment B q) : {S : Set B // S.Nonempty} :=
    ⟨{s | ∃ i, s.val ⊆ A.bin i}, A.eligible⟩
  let pick (S : {S : Set B // S.Nonempty}) : B := Classical.choose S.property
  let w (A : Assignment B q) := pick (V A)
  have hw (A : Assignment B q) : ∃ i, (w A).val ⊆ A.bin i :=
    Classical.choose_spec (V A).property
  let slot (A : Assignment B q) := (hw A).choose
  have inside (A : Assignment B q) : (w A).val ⊆ A.bin (slot A) :=
    (hw A).choose_spec
  let L (A : Assignment B q) := (color (w A), slot A)
  have equiv : Equivariant L := by
    intro A D σ hσ
    have hv : V A = V D := by
      apply Subtype.ext
      apply Set.ext
      intro s
      change (∃ i, s.val ⊆ A.bin i) ↔ ∃ j, s.val ⊆ D.bin j
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨σ i, by rw [← hσ]; exact hi⟩
      · rintro ⟨j, hj⟩
        exact ⟨σ.symm j, by rw [hσ, σ.apply_symm_apply]; exact hj⟩
    have same : w A = w D := congrArg pick hv
    have move : slot D = σ (slot A) := by
      by_contra ne
      obtain ⟨x, hx⟩ := pos (w D)
      have hs : (w D).val ⊆ D.bin (σ (slot A)) := by
        rw [← hσ, ← same]
        exact inside A
      exact Set.disjoint_left.mp (D.sep _ _ ne) (inside D hx) (hs hx)
    exact Prod.ext (congrArg color same.symm) move
  obtain ⟨c, f, D, hf, chain, labels⟩ := ob L equiv
  let P (j : Fin (t c)) := w (D j)
  have sub (j : Fin (t c)) : (P j).val ⊆ (D j).bin (f j) := by
    have hj : slot (D j) = f j := congrArg Prod.snd (labels j)
    rw [← hj]
    exact inside (D j)
  have sep (i j : Fin (t c)) (ne : i ≠ j) : Disjoint (P i).val (P j).val := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases chain i j with h | h
    · exact Set.disjoint_left.mp ((D j).sep _ _ (hf.ne ne)) (h _ (sub i hx)) (sub j hy)
    · exact Set.disjoint_left.mp ((D i).sep _ _ (hf.ne ne)) (sub i hx) (h _ (sub j hy))
  have inj : Function.Injective P := by
    intro i j eq
    by_contra ne
    obtain ⟨x, hx⟩ := pos (P i)
    exact Set.disjoint_left.mp (sep i j ne) hx (by rw [← eq]; exact hx)
  exact ⟨c, P, ⟨inj, sep⟩, fun i => congrArg Prod.fst (labels i)⟩

/-- The exact formula conditional on the assignment obstruction at
`b = |C| + q - 1` for a nonempty transversal. In the intended application
`C` is minimum. The empty-transversal case needs no topological input. -/
theorem exact_of_obstruction (hq : 2 ≤ q) (hB : B.Nonempty)
    (pos : ∀ s : B, s.val.Nonempty) (hit : Hits B q C)
    (ob : 0 < C.card → ∀ k : ℕ, k * (q - 1) < C.card + (q - 1) →
      AssignmentObstruction B q (fun _ : Fin k => q)) :
    IsLeast {k | Colorable B q k} (1 + C.card ⌈/⌉ (q - 1)) := by
  refine ⟨colorable_of_hits hq hit, ?_⟩
  intro n hn
  obtain ⟨color, proper⟩ := hn
  cases n with
  | zero =>
    obtain ⟨s, hs⟩ := hB
    exact Fin.elim0 (color ⟨s, hs⟩)
  | succ l =>
    rw [Nat.add_comm]
    apply Nat.succ_le_succ
    rw [ceilDiv_le_iff_le_mul (show 0 < q - 1 by omega)]
    by_contra h
    have hp : 0 < C.card := by omega
    have small : l.succ * (q - 1) < C.card + (q - 1) := by
      rw [Nat.succ_mul, Nat.mul_comm l]
      omega
    obtain ⟨c, P, edge, mono⟩ := mixed_target_of_obstruction pos (ob hp _ small) color
    exact proper P edge c mono

end MatroidPaper.Packing

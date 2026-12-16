import MatroidPaper.PrimeColor

/-! Theorem 1.1 with unordered hyperedges. An edge is a finite set of
bases of the original matroid. Its support is their union in the ground set. -/

namespace MatroidPaper.Unordered
open Deletion

variable {α : Type*} {M : Matroid α} {q k : ℕ}

def Edge (M : Matroid α) (q : ℕ) (H : Finset (bases M)) : Prop :=
  H.card = q ∧ ∀ A ∈ H, ∀ B ∈ H, A ≠ B → Disjoint A.val B.val

def support (H : Finset (bases M)) : Set α := ⋃ B ∈ H, B.val

def Colorable (M : Matroid α) (q k : ℕ) : Prop :=
  ∃ f : bases M → Fin k, ∀ H, Edge M q H → ¬ ∃ c, ∀ B ∈ H, f B = c

theorem enumerate {H : Finset (bases M)} (h : Edge M q H) :
    ∃ P : Fin q → bases M, Packing.IsPacking (bases M) P ∧
      ∀ B, B ∈ H ↔ ∃ i, P i = B := by
  have size : Fintype.card ↥H = q := (Fintype.card_coe H).trans h.1
  let e : Fin q ≃ ↥H := (Fintype.equivFinOfCardEq size).symm
  let P : Fin q → bases M := fun i => (e i).val
  have inj : Function.Injective P := fun _ _ eq => e.injective (Subtype.ext eq)
  refine ⟨P, ⟨inj, ?_⟩, ?_⟩
  · intro i j ne
    exact h.2 _ (e i).property _ (e j).property (inj.ne ne)
  · intro B
    constructor
    · intro hb
      obtain ⟨i, hi⟩ := e.surjective ⟨B, hb⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact (e i).property

theorem forget_order {P : Fin q → bases M} (h : Packing.IsPacking (bases M) P) :
    ∃ H, Edge M q H ∧ ∀ B, B ∈ H ↔ ∃ i, P i = B := by
  let H := Finset.univ.map (⟨P, h.1⟩ : Fin q ↪ bases M)
  have mem (B) : B ∈ H ↔ ∃ i, P i = B := by
    simp [H, Finset.mem_map]
  refine ⟨H, ⟨by simp [H], ?_⟩, mem⟩
  intro A ha B hb ne
  obtain ⟨i, rfl⟩ := (mem A).mp ha
  obtain ⟨j, rfl⟩ := (mem B).mp hb
  exact h.2 i j fun eq => ne (congrArg P eq)

theorem hits_iff (C : Finset α) :
    Packing.Hits (bases M) q C ↔ ∀ H, Edge M q H → ((C : Set α) ∩ support H).Nonempty := by
  constructor
  · intro h H he
    obtain ⟨P, pack, mem⟩ := enumerate he
    obtain ⟨i, x, hx⟩ := h P pack
    have hi : P i ∈ H := (mem _).mpr ⟨i, rfl⟩
    exact ⟨x.val, x.property, Set.mem_iUnion.mpr ⟨P i, Set.mem_iUnion.mpr ⟨hi, hx⟩⟩⟩
  · intro h P pack
    obtain ⟨H, he, mem⟩ := forget_order pack
    obtain ⟨x, hx, hu⟩ := h H he
    obtain ⟨B, hb⟩ := Set.mem_iUnion.mp hu
    obtain ⟨hin, hxb⟩ := Set.mem_iUnion.mp hb
    obtain ⟨i, rfl⟩ := (mem B).mp hin
    exact ⟨i, ⟨x, hx⟩, hxb⟩

theorem colorable_iff : Packing.Colorable (bases M) q k ↔ Colorable M q k := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    rintro H he ⟨c, mono⟩
    obtain ⟨P, pack, mem⟩ := enumerate he
    exact hf P pack c fun i => mono _ ((mem _).mpr ⟨i, rfl⟩)
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    intro P pack c mono
    obtain ⟨H, he, mem⟩ := forget_order pack
    apply hf H he
    refine ⟨c, ?_⟩
    intro B hb
    obtain ⟨i, rfl⟩ := (mem B).mp hb
    exact mono i

/-- The minimum transversal size and the chromatic number, with no
assumption that an edge exists. The division is natural ceiling division. -/
theorem exact_coloring [Finite α] (M : Matroid α) [M.RankPos] {p a : ℕ}
    (hp : p.Prime) (ha : 0 < a) (eq : q = p ^ a) :
    ∃ L : ℕ,
      IsLeast {n | ∃ C : Finset α, (C : Set α) ⊆ M.E ∧
        (∀ H, Edge M q H → ((C : Set α) ∩ support H).Nonempty) ∧ C.card = n} L ∧
      IsLeast {k | Colorable M q k} (1 + L ⌈/⌉ (q - 1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨d, _, hit, color⟩ := PrimeColor.exact_coloring M ha eq
  refine ⟨deletionNumber M q d, ?_, ?_⟩
  · simpa only [hitSizes, hits_iff] using hit
  · simpa only [colorable_iff] using color

end MatroidPaper.Unordered

import MatroidPaper.Coboundary

namespace MatroidPaper.PP
variable {α G β : Type*}
def act (σ : G → G → G) (g : G) (x : α × G) := (x.1, σ g x.2)
def inside (E : Set α) (s : List (α × G)) : Prop :=
  (∀ x ∈ s, x.1 ∈ E) ∧ (∀ x ∈ s, ∀ y ∈ s, x.1 = y.1 → x.2 = y.2)

def letters (s : List β) : Set β := {x | x ∈ s}

structure Coloring [AddCommGroup G] (E : Set α) (ρ : G → β → β) (m : ℕ) where
  L : List (α × G) → β
  zero : ∀ x, ρ 0 x = x
  add : ∀ g h x, ρ g (ρ h x) = ρ (g+h) x
  equiv : ∀ g s, inside E s → s ≠ [] →
    L (s.map (act (· + ·) g)) = ρ g (L s)
  bound : ∀ l : List (List (α × G)), (∀ t ∈ l, inside E t ∧ t ≠ []) →
    (∀ u ∈ l, ∀ v ∈ l, u ⊆ v ∨ v ⊆ u) → (letters (l.map L)).ncard ≤ m
  moves : ∀ l : List (List (α × G)), (∀ t ∈ l, inside E t ∧ t ≠ []) →
    (∀ u ∈ l, ∀ v ∈ l, u ⊆ v ∨ v ⊆ u) → l ≠ [] →
    ∃ g, ρ g '' letters (l.map L) ≠ letters (l.map L)

end MatroidPaper.PP

import MatroidPaper.ManyBins
import MatroidPaper.Join

/-!
Translate words in the join into partial assignments. A hypothetical
equivariant labeling avoiding all mixed targets would give a coloring
of the join with the stated bound on the size of every chain image.
-/

namespace MatroidPaper.Targets

open ManyBins Packing Deletion

variable {α G : Type*} {M : Matroid α} {q k D : ℕ} {t : Fin k → ℕ}
  {L : Assignment (bases M) q → Fin k × Fin q}

private def Good (M : Matroid α) (s : List (α × G)) : Prop :=
  PP.inside M.E s ∧ s ≠ []

private def vertex (e : G ≃ Fin q) (s : List (α × G)) (h : Good M s) : Vertex M q where
  bin i := {x | (x, e.symm i) ∈ s}
  ground i := fun x hx => h.1.1 (x, e.symm i) hx
  sep i j ne := Set.disjoint_left.mpr fun x hx hy =>
    ne (e.symm.injective (h.1.2 (x, e.symm i) hx (x, e.symm j) hy rfl))
  used := by
    obtain ⟨⟨x, g⟩, hx⟩ := List.exists_mem_of_ne_nil s h.2
    refine ⟨e g, x, ?_⟩
    change (x, e.symm (e g)) ∈ s
    rwa [e.symm_apply_apply]

/-- Only good words enter the chain and equivariance conditions. -/
private noncomputable def word (e : G ≃ Fin q) (D : ℕ)
    (L : Assignment (bases M) q → Fin k × Fin q) (s : List (α × G)) : Target α q k := by
  classical
  exact if h : Good M s then label D L (vertex e s h) else .inl (0, fun _ => ∅)

variable {l : List (List (α × G))}

private def family (e : G ≃ Fin q) (hl : ∀ s ∈ l, Good M s) (i : Fin l.length) : Vertex M q :=
  vertex e (l.get i) (hl _ (l.get_mem i))

private theorem comparable (e : G ≃ Fin q) (hl : ∀ s ∈ l, Good M s)
    (hc : ∀ u ∈ l, ∀ v ∈ l, u ⊆ v ∨ v ⊆ u) : Chain (family e hl) := by
  intro i j
  rcases hc _ (l.get_mem i) _ (l.get_mem j) with h | h
  · exact Or.inl fun _ _ hx => h hx
  · exact Or.inr fun _ _ hx => h hx

private theorem letters_eq (e : G ≃ Fin q) (D : ℕ)
    (L : Assignment (bases M) q → Fin k × Fin q) (hl : ∀ s ∈ l, Good M s) :
    PP.letters (l.map (word e D L)) = Set.range (label D L ∘ family e hl) := by
  apply Set.ext
  intro z
  change z ∈ l.map (word e D L) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hs
    exact ⟨i, by rw [word, dite_eq_left (hl _ (l.get_mem i))]; rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨l.get i, l.get_mem i, by rw [word, dite_eq_left (hl _ (l.get_mem i))]; rfl⟩

variable [AddCommGroup G]

private def shift (e : G ≃ Fin q) (g : G) : Equiv.Perm (Fin q) where
  toFun i := e (g + e.symm i)
  invFun i := e (-g + e.symm i)
  left_inv i := by simp
  right_inv i := by simp

private theorem transitive (e : G ≃ Fin q) (i j : Fin q) : ∃ g, shift e g i = j := by
  refine ⟨e.symm j - e.symm i, ?_⟩
  change e (e.symm j - e.symm i + e.symm i) = j
  rw [sub_add_cancel, e.apply_symm_apply]

private theorem act_zero (e : G ≃ Fin q) (x : Target α q k) :
    act (shift e 0) x = x := by
  rcases x with ⟨j, C⟩ | ⟨c, i⟩
  · simp [act, shift, Function.comp_def]
  · simp [act, shift]

private theorem act_add (e : G ≃ Fin q) (g h : G) (x : Target α q k) :
    act (shift e g) (act (shift e h) x) = act (shift e (g + h)) x := by
  rcases x with ⟨j, C⟩ | ⟨c, i⟩
  · simp [act, shift, Function.comp_def, add_assoc, add_comm, add_left_comm]
  · simp [act, shift, add_assoc]

private theorem mapped (g : G) {s : List (α × G)} (hs : Good M s) :
    Good M (s.map (PP.act (· + ·) g)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hs.1.1 y hy
  · intro x hx y hy eq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    exact congrArg (g + ·) (hs.1.2 u hu v hv eq)
  · simpa using hs.2

private theorem word_equiv (e : G ≃ Fin q) (D : ℕ) (he : Equivariant L)
    (g : G) (s : List (α × G)) (hs : Good M s) :
    word e D L (s.map (PP.act (· + ·) g)) = act (shift e g) (word e D L s) := by
  simp only [word, dite_eq_left (mapped g hs), dite_eq_left hs]
  apply label_perm D he
  intro i
  apply Set.ext
  intro x
  change (x, e.symm i) ∈ s ↔ (x, e.symm (e (g + e.symm i))) ∈ s.map (PP.act (· + ·) g)
  rw [e.symm_apply_apply]
  constructor
  · exact fun h => List.mem_map.mpr ⟨(x, e.symm i), h, rfl⟩
  · intro h
    obtain ⟨⟨y, a⟩, hy, eq⟩ := List.mem_map.mp h
    change (y, g + a) = (x, g + e.symm i) at eq
    have ha : a = e.symm i := add_left_cancel (congrArg Prod.snd eq)
    have hyx := congrArg Prod.fst eq
    exact (show (y, a) = (x, e.symm i) from Prod.ext hyx ha) ▸ hy

/-- The combinatorial reduction works for the regular action of every finite
abelian group. The prime-power hypothesis belongs to the obstruction. -/
theorem coloring [Finite α] (e : G ≃ Fin q) (hq : 2 ≤ q) (hd : ManyLevels.Bound M q D)
    (he : Equivariant L) (avoid : Avoids L t) (ht : ∀ i, t i ≤ q) :
    ∃ ρ : G → Target α q k → Target α q k,
      Nonempty (PP.Coloring M.E ρ (q * (M.eRank.toNat - 1) + D + ∑ i, (t i - 1))) := by
  refine ⟨fun g => act (shift e g), ⟨⟨word e D L, act_zero e, act_add e, ?_, ?_, ?_⟩⟩⟩
  · exact fun g s hs ne => word_equiv e D he g s ⟨hs, ne⟩
  · intro l hl hc
    rw [letters_eq e D L hl]
    exact label_count hq hd avoid (comparable e hl hc)
  · intro l hl hc ne
    let _ : Nonempty (Fin l.length) := ⟨⟨0, List.length_pos_iff.mpr ne⟩⟩
    obtain ⟨g, i, miss⟩ :=
      label_moves hq hd avoid ht (comparable e hl hc) (shift e) (transitive e)
    refine ⟨g, ?_⟩
    rw [letters_eq e D L hl]
    intro eq
    apply miss
    rw [← eq]
    exact ⟨label D L (family e hl i), ⟨i, rfl⟩, rfl⟩

end MatroidPaper.Targets

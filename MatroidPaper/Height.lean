import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Orbit heights for an action of an elementary abelian group. -/
namespace MatroidPaper.PP

/-- The stabilizer is a subspace over the prime field. On a nontrivial orbit
we can therefore separate it from some moving element by a linear form. -/
private theorem character (p : ℕ) [Fact p.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod p) G] {X : Type*} (τ : G → X → X)
    (hz : ∀ x, τ 0 x = x) (ha : ∀ g h x, τ g (τ h x) = τ (g + h) x) (x : X) :
    ∃ f : G →ₗ[ZMod p] ZMod p, (∀ g, τ g x = x → f g = 0) ∧
      ((∃ g, τ g x ≠ x) → ∃ g, f g ≠ 0) := by
  let S : Submodule (ZMod p) G := {
    carrier := {g | τ g x = x}
    zero_mem' := hz x
    add_mem' := by
      intro g h hg hh
      change τ g x = x at hg
      change τ h x = x at hh
      change τ (g + h) x = x
      rw [← ha, hh, hg]
    smul_mem' := by
      intro a g hg
      change τ g x = x at hg
      change τ (a • g) x = x
      obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
      rw [Nat.cast_smul_eq_nsmul]
      induction n with
      | zero => rw [zero_smul, hz]
      | succ n ih => rw [succ_nsmul, ← ha, hg, ih] }
  by_cases h : ∃ g, τ g x ≠ x
  · obtain ⟨g, hg⟩ := h
    obtain ⟨f, hfg, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (p := S) (x := g) hg inferInstance
    refine ⟨f, ?_, fun _ => ⟨g, hfg⟩⟩
    intro a ha'
    have hm : f a ∈ S.map f := ⟨a, ha', rfl⟩
    rw [hS] at hm
    exact (Submodule.mem_bot _).mp hm
  exact ⟨0, fun _ _ => rfl, fun h' => (h h').elim⟩

/-- Choose a height on each orbit, with translation increments constant along
that orbit and at least one nonzero increment on every nonsingleton orbit. -/
theorem heights (p : ℕ) [Fact p.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod p) G] {X : Type*} (τ : G → X → X)
    (hz : ∀ x, τ 0 x = x) (ha : ∀ g h x, τ g (τ h x) = τ (g + h) x) :
    ∃ (H : X → ZMod p) (c : X → G → ZMod p), (∀ g x, c (τ g x) = c x) ∧
      (∀ g x, H (τ g x) = H x + c x g) ∧
      (∀ x, (∃ g, τ g x ≠ x) → ∃ g, c x g ≠ 0) := by
  -- Index the representative by the entire orbit so choice is invariant.
  let O (x : X) : {s : Set X // s.Nonempty} :=
    ⟨{y | ∃ g, τ g y = x}, x, 0, hz x⟩
  have ho (g : G) (x : X) : O (τ g x) = O x := by
    apply Subtype.ext
    apply Set.ext
    intro y
    change (∃ h, τ h y = τ g x) ↔ (∃ h, τ h y = x)
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨-g + h, by rw [← ha, hh, ha, neg_add_cancel, hz]⟩
    · rintro ⟨h, hh⟩
      exact ⟨g + h, by rw [← ha, hh]⟩
  let r (x : X) := (O x).property.some
  have hr (g : G) (x : X) : r (τ g x) = r x :=
    congrArg (fun s : {s : Set X // s.Nonempty} => s.property.some) (ho g x)
  have reach (x : X) : ∃ h, τ h (r x) = x := (O x).property.some_mem
  obtain ⟨k, hk⟩ := Classical.axiomOfChoice reach
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (character p τ hz ha)
  refine ⟨fun x => f (r x) (k x), fun x => ⇑(f (r x)), ?_, ?_, ?_⟩
  · intro g x
    dsimp only
    rw [hr]
  · intro g x
    -- The two lifts of the translated point differ by a stabilizer element.
    have he : τ (k (τ g x)) (r x) = τ (g + k x) (r x) := by
      have ht := hk (τ g x)
      rw [hr] at ht
      rw [← ha, hk]
      exact ht
    have hs : τ (k (τ g x) - (g + k x)) (r x) = r x := by
      rw [sub_eq_add_neg, add_comm, ← ha, he, ha, neg_add_cancel, hz]
    have h := (hf (r x)).1 _ hs
    rw [map_sub, sub_eq_zero, map_add, add_comm] at h
    dsimp only
    rw [hr]
    exact h
  · intro x hx
    apply (hf (r x)).2
    obtain ⟨g, hg⟩ := hx
    refine ⟨g, fun h => hg ?_⟩
    calc
      τ g x = τ g (τ (k x) (r x)) := congrArg (τ g) (hk x).symm
      _ = τ (k x) (τ g (r x)) := by rw [ha, add_comm, ha]
      _ = x := by rw [h, hk]

end MatroidPaper.PP

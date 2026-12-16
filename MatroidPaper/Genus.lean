import MatroidPaper.Draw
import MatroidPaper.Lifting
import MatroidPaper.Weights

/-! A finite non-fixed-label theorem for elementary abelian p-groups.
No assumption that stabilizers of proper subfaces are trivial. -/
namespace MatroidPaper.PP

theorem genus (p : ℕ) [hp : Fact p.Prime] {G α β : Type*}
    [AddCommGroup G] [Fintype G] [Module (ZMod p) G]
    {ρ : G → β → β} {E : Set α} {m : ℕ} (he : E.Finite) (C : Coloring E ρ m) :
    E.ncard ≤ m := by
  obtain ⟨K,hK,hpK,a,ι,zero,sep⟩ := generic_weights p G
  let _ : Field K := hK
  let _ : CharP K p := hpK
  obtain ⟨f,base,alt,step⟩ := sequence_exists p ρ C.zero C.add a ι zero sep
  let σ : G → G → G := (· + ·)
  let r := act (α := α) σ
  have hz : ∀ x, r 0 x = x := fun x => by simp [r,act,σ]
  have ha : ∀ g h x, r g (r h x) = r (g+h) x := fun g h x => by simp [r,act,σ,add_assoc]
  have nil : (shift (fun g => List.map (r g)) a ^ p) = 0 := by
    apply LinearMap.ext
    intro v
    funext s
    have ht := shift_pow p (onWords r) (on_zero r hz) (on_add r ha) a v s
    rw [zero,zero_pow hp.out.ne_zero,zero_mul] at ht
    exact ht
  obtain ⟨s,hs,len,ne⟩ := descent σ a nil (degree p) (degree_sum hp.out.two_le)
    (degree_range hp.out.two_le 0).1 zero E he (fun n => sd C.L n (f n))
    base (draw C a (degree p) f step)
  exact draw_bound C (f E.ncard) (alt _) s hs len ne

end MatroidPaper.PP

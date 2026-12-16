import MatroidPaper.Join
import MatroidPaper.Height
import Mathlib.Tactic.Ring

/-! A contracting operator for any non-fixed unordered support, including
ones with nontrivial stabilizer. The same weights work on every orbit. -/
namespace MatroidPaper.PP

variable {G K β : Type*} [AddCommGroup G] [Fintype G] [Field K]

def onWords (ρ : G → β → β) (g : G) := List.map (ρ g)

omit [Fintype G] in
theorem on_zero (ρ : G → β → β) (hz : ∀ x, ρ 0 x = x) (s : List β) :
    onWords ρ 0 s = s := by
  have : ρ 0 = id := funext hz
  simp [onWords,this]

omit [Fintype G] in
theorem on_add (ρ : G → β → β) (ha : ∀ g h x, ρ g (ρ h x) = ρ (g+h) x)
    (g h : G) (s : List β) :
    onWords ρ g (onWords ρ h s) = onWords ρ (g+h) s := by
  simp only [onWords,List.map_map]
  exact congrArg (fun f => s.map f) (funext (ha g h))

omit [AddCommGroup G] [Fintype G] in
theorem letters_map (ρ : G → β → β) (g : G) (s : List β) :
    letters (onWords ρ g s) = ρ g '' letters s := by
  ext
  simp [letters,onWords]

theorem letters_swap (u : List β) (x y : β) (t : List β) :
    letters (u ++ x :: y :: t) = letters (u ++ y :: x :: t) := by
  ext a
  simp only [letters, Set.mem_ofPred_eq, List.mem_append,List.mem_cons]
  tauto

def Separating (p : ℕ) [Fact p.Prime] (a : G → K) (ι : ZMod p →+* K) : Prop :=
  ∀ c : G → ZMod p, c 0 = 0 → (∃ g, c g ≠ 0) → (∑ g, a g * ι (c g)) ≠ 0

noncomputable def ladder (ρ : G → β → β) (p : ℕ)
    (b : Set β → G → K) (d : Set β → K) (f : List β → K) (s : List β) : K :=
  d (letters s) * (shift (onWords ρ) (b (letters s)) ^ (p-1)) f s

omit [AddCommGroup G] in
theorem ladder_zero (ρ : G → β → β) (p : ℕ) (b : Set β → G → K) (d : Set β → K) :
    ladder ρ p b d 0 = 0 := by
  funext s
  simp [ladder]

/-- The equation D H = 1 + H D holds on every moving support.
On a fixed support the equation is required only when the input vanishes. -/
theorem ladder_exists (p : ℕ) [hp : Fact p.Prime] [CharP K p] [Module (ZMod p) G]
    (ρ : G → β → β) (hz : ∀ x, ρ 0 x = x) (ha : ∀ g h x, ρ g (ρ h x) = ρ (g+h) x)
    (a : G → K) (ι : ZMod p →+* K) (hs : Separating p a ι) :
    ∃ (b : Set β → G → K) (d : Set β → K),
    ∀ (f : List β → K), (∀ s, f s ≠ 0 → ∃ g, ρ g '' letters s ≠ letters s) →
    shift (onWords ρ) a (ladder ρ p b d f) = f + ladder ρ p b d (shift (onWords ρ) a f) := by
  classical
  let τ := fun (g : G) (S : Set β) => ρ g '' S
  have z (S : Set β) : τ 0 S = S := by
    have h0 : ρ 0 = id := funext hz
    simp [τ,h0]
  have add (g h : G) (S : Set β) : τ g (τ h S) = τ (g+h) S := by
    simp [τ,Set.image_image,ha]
  obtain ⟨u,c,hc,hu,hn⟩ := heights p τ z add
  let b := fun S g => a g * ι (c S g)
  let v := fun S => (∑ g, b S g)^p
  let d := fun S => ι (u S) / v S
  have hb (S : Set β) (g : G) : b (τ g S) = b S := by
    unfold b
    rw [hc]
  have hv (S : Set β) (g : G) : v (τ g S) = v S := by
    unfold v
    rw [hb]
  have cancel (S : Set β) (move : ∃ g, τ g S ≠ S) : v S ≠ 0 := by
    have hc0 : c S 0 = 0 := by
      have h := hu 0 S
      rw [z] at h
      exact (add_left_cancel (h.symm.trans (add_zero _).symm))
    exact pow_ne_zero _ (hs (c S) hc0 (hn S move))
  refine ⟨b,d,fun f hf => ?_⟩
  funext s
  let S := letters s
  let F := (shift (onWords ρ) (b S) ^ (p-1)) f
  have commute : (shift (onWords ρ) (b S) ^ (p-1)) (shift (onWords ρ) a f) =
      shift (onWords ρ) a F := by
    have h := ((shift_comm (onWords ρ) (on_add ρ ha) (b S) a).pow_left (p-1)).eq
    exact congrArg (fun T : Module.End K (List β → K) => T f) h
  have main : shift (onWords ρ) a (ladder ρ p b d f) s =
      d S * shift (onWords ρ) a F s + (shift (onWords ρ) (b S) F s) / v S := by
    simp only [shift_apply,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    have he : letters (onWords ρ g s) = τ g S := letters_map ρ g s
    rw [ladder,he,hb]
    change a g * (d (τ g S) * F (onWords ρ g s)) = _
    unfold d
    rw [hu,hv,map_add]
    change _ = _ + a g * ι (c S g) * F (onWords ρ g s) * (v S)⁻¹
    simp only [div_eq_mul_inv]
    ring
  have mul : shift (onWords ρ) (b S) F s = v S * f s := by
    have e : shift (onWords ρ) (b S) F = (shift (onWords ρ) (b S) ^ p) f := by
      rw [← mul_apply_eq_comp,← pow_succ',Nat.sub_add_cancel hp.out.pos]
    rw [e]
    exact shift_pow p _ (on_zero ρ hz) (on_add ρ ha) _ _ _
  have val : v S * f s / v S = f s := by
    by_cases h : f s = 0
    · simp [h]
    exact mul_div_cancel_left₀ _ (cancel S (hf s h))
  rw [main,mul,val,add_comm,Pi.add_apply,ladder]
  change f s + d S * shift (onWords ρ) a F s = f s + d S * _
  rw [commute]

end MatroidPaper.PP

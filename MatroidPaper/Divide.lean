import MatroidPaper.Coboundary

/-! Signed barycentric subdivision on list cochains. -/
namespace MatroidPaper.PP
variable {α β K : Type*} [Field K]

/-- Cone the subdivided boundary to the label of the whole face.
The coboundary supplies the alternating signs of the facets. -/
noncomputable def sd (L : List α → β) : ℕ → (List β → K) → List α → K
  | 0, f, _ => f []
  | n+1, f, s => δ (sd L n (fun t => f (L s :: t))) s

private lemma sd_sub (L : List α → β) (n : ℕ) (f g : List β → K) :
    sd L n (f - g) = sd L n f - sd L n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    funext s
    rw [sd]
    change δ (sd L n ((fun t => f (L s :: t)) - (fun t => g (L s :: t)))) s = _
    exact congrFun ((congrArg δ (ih _ _)).trans (δsub _ _)) s

private lemma sd_smul (L : List α → β) (n : ℕ) (c : K) (f : List β → K) :
    sd L n (c • f) = c • sd L n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    funext s
    rw [sd]
    change δ (sd L n (c • (fun t => f (L s :: t)))) s = _
    exact congrFun ((congrArg δ (ih _)).trans (δsmul _ _)) s

/-- The subdivision pullback as a linear map of cochains. -/
noncomputable def sdLinear (L : List α → β) (n : ℕ) :
    (List β → K) →ₗ[K] (List α → K) where
  toFun := sd L n
  map_add' := by
    intro f g
    apply sub_eq_iff_eq_add.mp
    rw [← sd_sub, add_sub_cancel_right]
  map_smul' := fun c f => sd_smul L n c f

/-- The subdivision pullback commutes with the signed coboundary. -/
theorem subdivision (L : List α → β) (n : ℕ) (f : List β → K) (s : List α) :
    sd L (n+1) (δ f) s = δ (sd L n f) s := by
  induction n generalizing f s with
  | zero =>
    simp only [sd]
    apply δcongr
    intro t _ _
    simp [δ]
  | succ n ih =>
    rw [sd]
    change δ (sd L (n+1) (f - δ (fun a => f (L s :: a)))) s = _
    rw [sd_sub, δsub, show sd L (n+1) (δ (fun a => f (L s :: a))) =
      δ (sd L n (fun a => f (L s :: a))) from funext (ih _), square, sub_zero]

/-- Equivariance only needs to hold on nonempty subfaces of this list. -/
theorem sd_map (L : List α → β) (n : ℕ) (f : List β → K) (u : α → α) (v : β → β)
    (s : List α) (hl : s.length = n)
    (he : ∀ t, t ⊆ s → t ≠ [] → L (t.map u) = v (L t)) :
    sd L n f (s.map u) = sd L n (fun t => f (t.map v)) s := by
  induction n generalizing f s with
  | zero => rfl
  | succ n ih =>
    have hs : s ≠ [] := by intro h; simp [h] at hl
    rw [sd, sd, δmap, he s (List.Subset.refl s) hs]
    apply δcongr
    intro t ht hlen
    exact ih (fun a => f (v (L s) :: a)) t (Nat.succ.inj (hlen.trans hl))
      (fun z hz => he z (fun _ hx => ht (hz hx)))

/-- A nonzero evaluation has a contributing chain of nonempty faces. -/
theorem sd_witness (L : List α → β) (n : ℕ) (f : List β → K) (s : List α)
    (hl : s.length = n) (hn : sd L n f s ≠ 0) :
    ∃ l : List (List α), (∀ t ∈ l, t ⊆ s ∧ t ≠ []) ∧
      (∀ u ∈ l, ∀ v ∈ l, u ⊆ v ∨ v ⊆ u) ∧ l.length = n ∧ f (l.map L) ≠ 0 := by
  induction n generalizing f s with
  | zero => exact ⟨[], by simp, by simp, rfl, hn⟩
  | succ n ih =>
    rw [sd] at hn
    obtain ⟨t, ht, hlen, hval⟩ := face hn
    obtain ⟨l, hsub, hchain, hsize, hnonzero⟩ :=
      ih (fun a => f (L s :: a)) t (Nat.succ.inj (hlen.trans hl)) hval
    have hls (u) (hu : u ∈ l) : u ⊆ s := fun _ hx => ht ((hsub u hu).1 hx)
    refine ⟨s :: l, ?_, ?_, by simp [hsize], hnonzero⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨List.Subset.refl _, by intro h; simp [h] at hl⟩
      · exact ⟨hls u hu, (hsub u hu).2⟩
    · intro u hu v hv
      rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
      · exact .inl (List.Subset.refl _)
      · exact .inr (hls v hv')
      · exact .inl (hls u hu')
      · exact hchain u hu' v hv'

end MatroidPaper.PP

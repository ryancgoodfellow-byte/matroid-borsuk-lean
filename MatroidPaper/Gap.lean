import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-!
The second score in Section 3. Losses take values in ℕ∞, with ⊤ for an empty
family of competitors. Scores themselves are signed. The truncation to ℕ in
`gap` is exact whenever the reference point maximizes the score.
-/

namespace MatroidPaper.Gap

variable {α β : Type*} {P : α → Prop} {Q : β → Prop} {g : α → ℤ} {f : β → ℤ}
  {a : α} {b : β}

noncomputable def gap (P : α → Prop) (g : α → ℤ) (a : α) : ℕ∞ :=
  ⨅ x : {x // P x ∧ x ≠ a}, ((g a - g x.1).toNat : ℕ∞)

theorem le_gap {d : ℕ∞}
    (h : ∀ x, P x → x ≠ a → d ≤ ((g a - g x).toNat : ℕ∞)) :
    d ≤ gap P g a :=
  le_iInf fun x => h x.1 x.2.1 x.2.2

theorem gap_le {x : α} (hx : P x) (hne : x ≠ a) :
    gap P g a ≤ ((g a - g x).toNat : ℕ∞) :=
  iInf_le (fun y : {y // P y ∧ y ≠ a} => ((g a - g y.1).toNat : ℕ∞)) ⟨x, hx, hne⟩

theorem gap_le_gap_of
    (h : ∀ y, Q y → y ≠ b → ∃ x, P x ∧ x ≠ a ∧ g a - g x ≤ f b - f y) :
    gap P g a ≤ gap Q f b := by
  apply le_gap
  intro y hy hne
  obtain ⟨x, hx, hxa, hxy⟩ := h y hy hne
  apply (gap_le hx hxa).trans
  exact ENat.natCast_le_natCast.mpr (by omega)

theorem gap_eq_top_iff : gap P g a = ⊤ ↔ ∀ x, P x → x = a := by
  constructor
  · intro h x hx
    by_contra hne
    have hu := gap_le (g := g) hx hne
    rw [h] at hu
    exact (not_le_of_gt (ENat.natCast_lt_top _)) hu
  · intro h
    exact top_unique (le_gap fun x hx hne => (hne (h x hx)).elim)

theorem gap_eq_zero_iff (hmax : ∀ x, P x → g x ≤ g a) :
    gap P g a = 0 ↔ ∃ x, P x ∧ x ≠ a ∧ g x = g a := by
  constructor
  · intro hz
    by_contra h
    have hpos : (1 : ℕ∞) ≤ gap P g a := by
      apply le_gap
      intro x hx hne
      have hlt : g x < g a :=
        lt_of_le_of_ne (hmax x hx) (fun he => h ⟨x, hx, hne, he⟩)
      change ((1 : ℕ) : ℕ∞) ≤ _
      exact ENat.natCast_le_natCast.mpr (by omega)
    rw [hz] at hpos
    exact (not_le_of_gt zero_lt_one) hpos
  · rintro ⟨x, hx, hne, heq⟩
    have hu := gap_le (g := g) hx hne
    rw [heq, sub_self] at hu
    exact le_antisymm (by simpa using hu) zero_le

theorem gap_eq_of_second {x : α} (hx : P x) (hne : x ≠ a)
    (hsecond : ∀ y, P y → y ≠ a → g y ≤ g x) :
    gap P g a = ((g a - g x).toNat : ℕ∞) := by
  apply le_antisymm (gap_le hx hne)
  apply le_gap
  intro y hy hya
  have := hsecond y hy hya
  exact ENat.natCast_le_natCast.mpr (by omega)

/-- Product law with no uniqueness or nontriviality hypothesis on the factors. -/
theorem gap_prod (ha : P a) (hb : Q b)
    (hg : ∀ x, P x → g x ≤ g a) (hf : ∀ y, Q y → f y ≤ f b) :
    gap (fun z : α × β => P z.1 ∧ Q z.2) (fun z => g z.1 + f z.2) (a, b) =
      min (gap P g a) (gap Q f b) := by
  apply le_antisymm
  · apply le_min
    · apply gap_le_gap_of
      intro x hx hne
      refine ⟨(x,b), ⟨hx,hb⟩, fun h => hne (congrArg Prod.fst h), ?_⟩
      change g a + f b - (g x + f b) ≤ g a - g x
      omega
    · apply gap_le_gap_of
      intro y hy hne
      refine ⟨(a,y), ⟨ha,hy⟩, fun h => hne (congrArg Prod.snd h), ?_⟩
      change g a + f b - (g a + f y) ≤ f b - f y
      omega
  · apply le_gap
    rintro ⟨x,y⟩ ⟨hx,hy⟩ hne
    change _ ≤ ((g a + f b - (g x + f y)).toNat : ℕ∞)
    by_cases hxa : x = a
    · have hyb : y ≠ b := fun he => hne (Prod.ext hxa he)
      have := hg x hx
      exact (min_le_right _ _).trans ((gap_le (x := y) hy hyb).trans
        (ENat.natCast_le_natCast.mpr (by omega)))
    · have := hf y hy
      exact (min_le_left _ _).trans ((gap_le (x := x) hx hxa).trans
        (ENat.natCast_le_natCast.mpr (by omega)))

/-- A competitor outside the lower interval can be replaced by one strictly
above the maximizer without lowering its score. -/
theorem gap_split [PartialOrder α]
    (hdom : ∀ x, P x → ¬ x ≤ a → ∃ y, P y ∧ a < y ∧ g x ≤ g y) :
    gap P g a =
      min (gap (fun x => P x ∧ x < a) g a) (gap (fun x => P x ∧ a < x) g a) := by
  apply le_antisymm
  · exact le_min (gap_le_gap_of fun x hx hne => ⟨x, hx.1, hne, le_rfl⟩)
      (gap_le_gap_of fun x hx hne => ⟨x, hx.1, hne, le_rfl⟩)
  · apply le_gap
    intro x hx hne
    by_cases hxa : x ≤ a
    · exact (min_le_left _ _).trans
        (gap_le (P := fun x => P x ∧ x < a) ⟨hx, lt_of_le_of_ne hxa hne⟩ hne)
    · obtain ⟨y, hy, hay, hxy⟩ := hdom x hx hxa
      apply (min_le_right _ _).trans
      apply (gap_le (P := fun x => P x ∧ a < x) (g := g) ⟨hy, hay⟩ hay.ne').trans
      exact ENat.natCast_le_natCast.mpr (by omega)

theorem gap_split_of_supermodular [Lattice α]
    (hmax : ∀ x, P x → g (a ⊓ x) ≤ g a)
    (hsuper : ∀ x, P x → g a + g x ≤ g (a ⊓ x) + g (a ⊔ x))
    (hclose : ∀ x, P x → ∃ y, P y ∧ a ⊔ x ≤ y ∧ g (a ⊔ x) ≤ g y) :
    gap P g a =
      min (gap (fun x => P x ∧ x < a) g a) (gap (fun x => P x ∧ a < x) g a) := by
  apply gap_split
  intro x hx hxa
  obtain ⟨y, hy, hle, hscore⟩ := hclose x hx
  have hm := hmax x hx
  have hs := hsuper x hx
  exact ⟨y, hy, lt_of_le_not_ge (le_sup_left.trans hle)
    (fun h => hxa (le_sup_right.trans (hle.trans h))), by omega⟩

open Set Matroid

/-- The definition in the manuscript, using mathlib's flat and coloop predicates. -/
def CyclicFlat (M : Matroid α) (X : Set α) : Prop :=
  M.IsFlat X ∧ ∀ e, ¬ (M ↾ X).IsColoop e

noncomputable def score (M : Matroid α) (X : Set α) : ℤ :=
  (X.ncard : ℤ) - 2 * ((M.eRk X).toNat : ℤ)

noncomputable def cyclicGap (M : Matroid α) (H : Set α) : ℕ∞ :=
  gap (CyclicFlat M) (score M) H

variable {M : Matroid α} {X Y H : Set α}

theorem cyclicFlat_iff_mem :
    CyclicFlat M X ↔ M.IsFlat X ∧ ∀ e ∈ X, e ∈ M.closure (X \ {e}) := by
  constructor
  · rintro ⟨hf, hc⟩
    refine ⟨hf, fun e he => ?_⟩
    by_contra h
    exact hc e ((restrict_isColoop_iff hf.subset_ground).mpr ⟨h, he⟩)
  · rintro ⟨hf, hc⟩
    refine ⟨hf, fun e he => ?_⟩
    obtain ⟨h, heX⟩ := (restrict_isColoop_iff hf.subset_ground).mp he
    exact h (hc e heX)

theorem CyclicFlat.closure_union (hx : CyclicFlat M X) (hy : CyclicFlat M Y) :
    CyclicFlat M (M.closure (X ∪ Y)) := by
  have hu := M.subset_closure (X ∪ Y) (union_subset hx.1.subset_ground hy.1.subset_ground)
  refine cyclicFlat_iff_mem.mpr ⟨isFlat_closure _, ?_⟩
  intro e he
  by_cases hm : e ∈ X ∪ Y
  · rcases hm with hm | hm
    · exact M.closure_subset_closure
        (sdiff_subset_sdiff_left (subset_union_left.trans hu)) ((cyclicFlat_iff_mem.mp hx).2 e hm)
    · exact M.closure_subset_closure
        (sdiff_subset_sdiff_left (subset_union_right.trans hu)) ((cyclicFlat_iff_mem.mp hy).2 e hm)
  · apply M.closure_subset_closure _ he
    intro z hz
    exact ⟨hu hz, fun hze => hm ((mem_singleton_iff.mp hze) ▸ hz)⟩

theorem CyclicFlat.restrict_iff (hh : CyclicFlat M H) :
    CyclicFlat (M ↾ H) X ↔ CyclicFlat M X ∧ X ⊆ H := by
  rw [cyclicFlat_iff_mem, cyclicFlat_iff_mem]
  have hE := hh.1.subset_ground
  constructor
  · rintro ⟨hf, hc⟩
    have hX : X ⊆ H := hf.subset_ground
    have hs : M.closure X ⊆ H := (M.closure_subset_closure hX).trans_eq hh.1.closure
    have ht := hf.closure
    rw [M.restrict_closure_eq hX hE, inter_eq_self_of_subset_left hs] at ht
    refine ⟨⟨isFlat_iff_closure_eq.mpr ht, ?_⟩, hX⟩
    intro e he
    have h := hc e he
    rw [M.restrict_closure_eq (sdiff_subset.trans hX) hE] at h
    exact h.1
  · rintro ⟨⟨hf, hc⟩, hX⟩
    constructor
    · rw [isFlat_iff_closure_eq, M.restrict_closure_eq hX hE, hf.closure,
        inter_eq_self_of_subset_left hX]
    · intro e he
      rw [M.restrict_closure_eq (sdiff_subset.trans hX) hE]
      exact ⟨hc e he, hX he⟩

theorem score_restrict (M : Matroid α) (h : X ⊆ H) :
    score (M ↾ H) X = score M X := by
  unfold score
  rw [M.restrict_eRk_eq h]

variable [Finite α]

private theorem rank_cast (M : Matroid α) (X : Set α) :
    ((M.eRk X).toNat : ℕ∞) = M.eRk X :=
  ENat.natCast_toNat (M.isRkFinite_set X).eRk_lt_top.ne

theorem score_supermodular (M : Matroid α) (X Y : Set α) :
    score M X + score M Y ≤ score M (X ∩ Y) + score M (X ∪ Y) := by
  have hr : (M.eRk (X ∩ Y)).toNat + (M.eRk (X ∪ Y)).toNat ≤
      (M.eRk X).toNat + (M.eRk Y).toNat := by
    rw [← ENat.natCast_le_natCast, Nat.cast_add, Nat.cast_add, rank_cast, rank_cast,
      rank_cast, rank_cast]
    exact M.eRk_inter_add_eRk_union_le X Y
  have hn := ncard_inter_add_ncard_union X Y
  unfold score
  omega

private theorem score_insert_mem {e : α} (he : e ∉ X) (hc : e ∈ M.closure X) :
    score M (insert e X) = score M X + 1 := by
  have hr : M.eRk (insert e X) = M.eRk X := by
    rw [← M.eRk_closure_eq (insert e X), closure_insert_eq_of_mem_closure hc, M.eRk_closure_eq]
  unfold score
  rw [hr, ncard_insert_of_notMem he]
  omega

private theorem score_insert_notMem {e : α} (hX : X ⊆ M.E)
    (he : e ∈ M.E) (hc : e ∉ M.closure X) :
    score M (insert e X) = score M X - 1 := by
  have hm : e ∉ X := fun h => hc (M.subset_closure X hX h)
  have hr := eRk_insert_eq_add_one (M := M) (X := X) (e := e) ⟨he, hc⟩
  unfold score
  rw [hr, ENat.toNat_add (M.isRkFinite_set X).eRk_lt_top.ne (by simp),
    ENat.toNat_one, ncard_insert_of_notMem hm]
  omega

/-- Local score optimality is equivalent to the two cyclic-flat conditions. -/
theorem cyclicFlat_iff_local :
    CyclicFlat M X ↔ X ⊆ M.E ∧ ∀ e ∈ M.E,
      score M (insert e X) ≤ score M X ∧ score M (X \ {e}) ≤ score M X := by
  rw [cyclicFlat_iff_mem]
  constructor
  · rintro ⟨hf, hc⟩
    refine ⟨hf.subset_ground, fun e he => ?_⟩
    by_cases hm : e ∈ X
    · have h := score_insert_mem (by simp : e ∉ X \ {e}) (hc e hm)
      rw [insert_sdiff_singleton, insert_eq_of_mem hm] at h
      rw [insert_eq_of_mem hm]
      exact ⟨le_rfl, by omega⟩
    · have h := score_insert_notMem hf.subset_ground he (by rwa [hf.closure] : e ∉ M.closure X)
      have ht : X \ {e} = X := by ext z; simp; grind
      rw [ht]
      exact ⟨by omega, le_rfl⟩
  · rintro ⟨hX, ht⟩
    constructor
    · apply isFlat_iff_closure_eq.mpr
      apply Subset.antisymm _ (M.subset_closure X hX)
      intro e he
      by_contra hm
      have h := score_insert_mem hm he
      have := (ht e (M.closure_subset_ground X he)).1
      omega
    · intro e he
      by_contra hm
      have h := score_insert_notMem (sdiff_subset.trans hX) (hX he) hm
      rw [insert_sdiff_singleton, insert_eq_of_mem he] at h
      have := (ht e (hX he)).2
      omega

theorem cyclicFlat_of_max (hH : H ⊆ M.E)
    (hmax : ∀ X, X ⊆ M.E → score M X ≤ score M H) : CyclicFlat M H :=
  cyclicFlat_iff_local.mpr ⟨hH, fun _ he =>
    ⟨hmax _ (insert_subset he hH), hmax _ (sdiff_subset.trans hH)⟩⟩

/-- The comparison with the intersection uses maximality over all ground subsets. -/
theorem cyclicGap_split (hH : H ⊆ M.E)
    (hmax : ∀ X, X ⊆ M.E → score M X ≤ score M H) :
    cyclicGap M H =
      min (gap (fun X => CyclicFlat M X ∧ X ⊂ H) (score M) H)
        (gap (fun X => CyclicFlat M X ∧ H ⊂ X) (score M) H) := by
  apply gap_split_of_supermodular
  · exact fun X _ => hmax _ (inter_subset_left.trans hH)
  · exact fun X _ => score_supermodular M H X
  · intro X hx
    have hs := M.subset_closure (H ∪ X) (union_subset hH hx.1.subset_ground)
    refine ⟨_, (cyclicFlat_of_max hH hmax).closure_union hx, hs, ?_⟩
    change score M (H ∪ X) ≤ score M (M.closure (H ∪ X))
    have := ncard_le_ncard hs
    unfold score
    rw [M.eRk_closure_eq]
    omega

theorem score_dual (hx : X ⊆ M.E) :
    score M✶ (M.E \ X) = score M X + 2 * (M.eRank.toNat : ℤ) - (M.E.ncard : ℤ) := by
  have hr := M.eRk_dual_add_eRank (M.E \ X) sdiff_subset
  rw [sdiff_sdiff_cancel_left hx, ← M.eRk_ground] at hr
  have hh : (M✶.eRk (M.E \ X)).toNat + (M.eRk M.E).toNat =
      (M.eRk X).toNat + (M.E \ X).ncard := by
    apply (Nat.cast_injective (R := ℕ∞))
    rw [Nat.cast_add, Nat.cast_add, rank_cast, rank_cast, rank_cast,
      (Set.toFinite (M.E \ X)).cast_ncard_eq]
    exact hr
  have hn := ncard_sdiff_add_ncard_of_subset hx
  unfold score
  rw [← M.eRk_ground]
  omega

theorem CyclicFlat.dual (hx : CyclicFlat M X) : CyclicFlat M✶ (M.E \ X) := by
  have hX := hx.1.subset_ground
  refine cyclicFlat_iff_local.mpr ⟨sdiff_subset, fun e he => ?_⟩
  change e ∈ M.E at he
  have hi : insert e (M.E \ X) = M.E \ (X \ {e}) := by
    rw [Set.sdiff_sdiff_eq_sdiff_union (singleton_subset_iff.mpr he), union_singleton]
  have hd : (M.E \ X) \ {e} = M.E \ insert e X := by
    rw [Set.sdiff_sdiff, union_singleton]
  have ⟨h1, h2⟩ := (cyclicFlat_iff_local.mp hx).2 e he
  rw [hi, hd, score_dual (sdiff_subset.trans hX), score_dual hX,
    score_dual (M := M) (insert_subset he hX)]
  constructor <;> omega

theorem dual_max (hH : H ⊆ M.E) (hmax : ∀ X, X ⊆ M.E → score M X ≤ score M H) :
    ∀ X, X ⊆ M✶.E → score M✶ X ≤ score M✶ (M.E \ H) := by
  intro X hX
  change X ⊆ M.E at hX
  have h := score_dual (M := M) (X := M.E \ X) sdiff_subset
  rw [sdiff_sdiff_cancel_left hX] at h
  have := hmax (M.E \ X) sdiff_subset
  rw [h, score_dual hH]
  omega

omit [Finite α] in
theorem cyclicGap_restrict (hh : CyclicFlat M H) :
    cyclicGap (M ↾ H) H = gap (fun X => CyclicFlat M X ∧ X ⊂ H) (score M) H := by
  apply le_antisymm
  · apply gap_le_gap_of
    intro X hx hne
    refine ⟨X, hh.restrict_iff.mpr ⟨hx.1, hx.2.1⟩, hne, ?_⟩
    rw [score_restrict M (Subset.rfl : H ⊆ H), score_restrict M hx.2.1]
  · apply gap_le_gap_of
    intro X hx hne
    obtain ⟨hf, hs⟩ := hh.restrict_iff.mp hx
    refine ⟨X, ⟨hf, lt_of_le_of_ne hs hne⟩, hne, ?_⟩
    rw [score_restrict M (Subset.rfl : H ⊆ H), score_restrict M hs]

theorem cyclicGap_dual_restrict (hh : CyclicFlat M H) :
    cyclicGap (M✶ ↾ (M.E \ H)) (M.E \ H) =
      gap (fun X => CyclicFlat M X ∧ H ⊂ X) (score M) H := by
  rw [cyclicGap_restrict hh.dual]
  have hH := hh.1.subset_ground
  apply le_antisymm
  · apply gap_le_gap_of
    intro X hx hne
    have hX := hx.1.1.subset_ground
    have hne' : M.E \ X ≠ M.E \ H := by
      intro he
      exact hne (by rw [← sdiff_sdiff_cancel_left hX, he, sdiff_sdiff_cancel_left hH])
    refine ⟨_, ⟨hx.1.dual, lt_of_le_of_ne (sdiff_subset_sdiff_right hx.2.1) hne'⟩, hne', ?_⟩
    rw [score_dual hH, score_dual hX]
    omega
  · apply gap_le_gap_of
    intro X hx hne
    have hX : X ⊆ M.E := hx.1.1.subset_ground
    have hf : CyclicFlat M (M.E \ X) := by simpa only [dual_dual, dual_ground] using hx.1.dual
    have hs : H ⊆ M.E \ X := by
      have ht := sdiff_subset_sdiff_right (s := M.E) hx.2.1
      rwa [sdiff_sdiff_cancel_left hH] at ht
    have hne' : M.E \ X ≠ H := by
      intro he
      exact hne (by rw [← he, sdiff_sdiff_cancel_left hX])
    refine ⟨_, ⟨hf, lt_of_le_of_ne hs (Ne.symm hne')⟩, hne', ?_⟩
    have h := score_dual (M := M) (X := M.E \ X) sdiff_subset
    rw [sdiff_sdiff_cancel_left hX] at h
    rw [score_dual hH, h]
    omega

/-- Both sides of the loss decomposition for the reflected matroid. -/
theorem cyclicGap_eq_min_restrict (hH : H ⊆ M.E)
    (hmax : ∀ X, X ⊆ M.E → score M X ≤ score M H) :
    cyclicGap M H = min (cyclicGap (M ↾ H) H) (cyclicGap (M✶ ↾ (M.E \ H)) (M.E \ H)) := by
  have hh := cyclicFlat_of_max hH hmax
  rw [cyclicGap_restrict hh, cyclicGap_dual_restrict hh, cyclicGap_split hH hmax]

/-- A tagged union puts the two sets on the ground type of mathlib's binary sum. -/
def combine (X : Set α) (Y : Set β) : Set (α ⊕ β) :=
  Sum.inl '' X ∪ Sum.inr '' Y

variable {N : Matroid β} {Z K : Set β}

omit [Finite α] in
private theorem left_combine (X : Set α) (Z : Set β) : Sum.inl ⁻¹' combine X Z = X := by
  ext e
  simp [combine]

omit [Finite α] in
private theorem right_combine (X : Set α) (Z : Set β) : Sum.inr ⁻¹' combine X Z = Z := by
  ext e
  simp [combine]

omit [Finite α] in
private theorem combine_inj :
    combine X Z = combine H K ↔ X = H ∧ Z = K := by
  constructor
  · intro h
    exact ⟨by rw [← left_combine X Z, h, left_combine],
      by rw [← right_combine X Z, h, right_combine]⟩
  · rintro ⟨rfl,rfl⟩
    rfl

omit [Finite α] in
private theorem combine_ground (M : Matroid α) (N : Matroid β) :
    (M.sum N).E = combine M.E N.E := Matroid.sum_ground M N

omit [Finite α] in
private theorem combine_subset :
    combine X Z ⊆ (M.sum N).E ↔ X ⊆ M.E ∧ Z ⊆ N.E := by
  rw [combine_ground]
  constructor
  · intro h
    have hl := preimage_mono (f := Sum.inl) h
    have hr := preimage_mono (f := Sum.inr) h
    rw [left_combine, left_combine] at hl
    rw [right_combine, right_combine] at hr
    exact ⟨hl, hr⟩
  · rintro ⟨hx, hz⟩
    exact union_subset_union (image_mono hx) (image_mono hz)

variable [Finite β]

private theorem ncard_combine (X : Set α) (Z : Set β) :
    (combine X Z).ncard = X.ncard + Z.ncard := by
  unfold combine
  rw [ncard_union_eq disjoint_image_inl_image_inr,
    ncard_image_of_injective _ Sum.inl_injective, ncard_image_of_injective _ Sum.inr_injective]

theorem score_combine (hx : X ⊆ M.E) (hz : Z ⊆ N.E) :
    score (M.sum N) (combine X Z) = score M X + score N Z := by
  obtain ⟨I, hi⟩ := M.exists_isBasis X hx
  obtain ⟨J, hj⟩ := N.exists_isBasis Z hz
  have hb : (M.sum N).IsBasis (combine I J) (combine X Z) := by
    rw [Matroid.sum_isBasis_iff, left_combine, left_combine, right_combine, right_combine]
    exact ⟨hi, hj⟩
  unfold score
  rw [hb.eRk_eq_encard, hi.eRk_eq_encard, hj.eRk_eq_encard]
  change ((combine X Z).ncard : ℤ) - 2 * ((combine I J).ncard : ℤ) =
    (X.ncard : ℤ) - 2 * (I.ncard : ℤ) + ((Z.ncard : ℤ) - 2 * (J.ncard : ℤ))
  rw [ncard_combine, ncard_combine]
  omega

theorem cyclicFlat_combine :
    CyclicFlat (M.sum N) (combine X Z) ↔ CyclicFlat M X ∧ CyclicFlat N Z := by
  rw [cyclicFlat_iff_local, combine_subset, cyclicFlat_iff_local, cyclicFlat_iff_local]
  by_cases hg : X ⊆ M.E ∧ Z ⊆ N.E
  · obtain ⟨hx, hz⟩ := hg
    have hl : ∀ e ∈ M.E,
        (score (M.sum N) (insert (Sum.inl e) (combine X Z)) ≤ score (M.sum N) (combine X Z) ∧
         score (M.sum N) (combine X Z \ {Sum.inl e}) ≤ score (M.sum N) (combine X Z)) ↔
        (score M (insert e X) ≤ score M X ∧ score M (X \ {e}) ≤ score M X) := by
      intro e he
      have hi : insert (Sum.inl e) (combine X Z) = combine (insert e X) Z := by
        ext (a|b) <;> simp [combine]
      have hd : combine X Z \ {Sum.inl e} = combine (X \ {e}) Z := by
        ext (a|b) <;> simp [combine]
      rw [hi, hd, score_combine (insert_subset he hx) hz, score_combine hx hz,
        score_combine (sdiff_subset.trans hx) hz]
      omega
    have hr : ∀ e ∈ N.E,
        (score (M.sum N) (insert (Sum.inr e) (combine X Z)) ≤ score (M.sum N) (combine X Z) ∧
         score (M.sum N) (combine X Z \ {Sum.inr e}) ≤ score (M.sum N) (combine X Z)) ↔
        (score N (insert e Z) ≤ score N Z ∧ score N (Z \ {e}) ≤ score N Z) := by
      intro e he
      have hi : insert (Sum.inr e) (combine X Z) = combine X (insert e Z) := by
        ext (a|b) <;> simp [combine]
      have hd : combine X Z \ {Sum.inr e} = combine X (Z \ {e}) := by
        ext (a|b) <;> simp [combine]
      rw [hi, hd, score_combine hx (insert_subset he hz), score_combine hx hz,
        score_combine hx (sdiff_subset.trans hz)]
      omega
    rw [combine_ground]
    constructor
    · rintro ⟨_,h⟩
      exact ⟨⟨hx, fun e he => (hl e he).mp (h _ (Or.inl ⟨e, he, rfl⟩))⟩,
        ⟨hz, fun e he => (hr e he).mp (h _ (Or.inr ⟨e, he, rfl⟩))⟩⟩
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      refine ⟨⟨hx,hz⟩, ?_⟩
      rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
      · exact (hl e he).mpr (h1 e he)
      · exact (hr e he).mpr (h2 e he)
  · exact iff_of_false (fun h => hg h.1) (fun h => hg ⟨h.1.1, h.2.1⟩)

/-- The direct-sum minimum law for cyclic-flat losses, including infinite losses. -/
theorem cyclicGap_sum (hH : H ⊆ M.E) (hK : K ⊆ N.E)
    (hmax : ∀ X, X ⊆ M.E → score M X ≤ score M H)
    (kmax : ∀ Z, Z ⊆ N.E → score N Z ≤ score N K) :
    cyclicGap (M.sum N) (combine H K) = min (cyclicGap M H) (cyclicGap N K) := by
  have hh := cyclicFlat_of_max hH hmax
  have hk := cyclicFlat_of_max hK kmax
  unfold cyclicGap
  rw [← gap_prod hh hk (g := score M) (f := score N)
    (fun X hx => hmax X hx.1.subset_ground) (fun Z hz => kmax Z hz.1.subset_ground)]
  apply le_antisymm
  · apply gap_le_gap_of
    rintro ⟨X,Z⟩ ⟨hx,hz⟩ hne
    refine ⟨combine X Z, cyclicFlat_combine.mpr ⟨hx,hz⟩, ?_, ?_⟩
    · intro he
      obtain ⟨rfl,rfl⟩ := combine_inj.mp he
      exact hne rfl
    · rw [score_combine hH hK, score_combine hx.1.subset_ground hz.1.subset_ground]
  · apply gap_le_gap_of
    intro S hs hne
    have ht : combine (Sum.inl ⁻¹' S) (Sum.inr ⁻¹' S) = S :=
      image_preimage_inl_union_image_preimage_inr S
    have hp := cyclicFlat_combine.mp (ht.symm ▸ hs :
      CyclicFlat (M.sum N) (combine (Sum.inl ⁻¹' S) (Sum.inr ⁻¹' S)))
    refine ⟨(Sum.inl ⁻¹' S, Sum.inr ⁻¹' S), hp, ?_, ?_⟩
    · intro he
      exact hne (ht.symm.trans (combine_inj.mpr ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩))
    · have he := score_combine hp.1.1.subset_ground hp.2.1.subset_ground
      rw [ht] at he
      rw [he, score_combine hH hK]

/-- In the proof of the second-score formula the reflected matroid has the
same gap at its ground set. This assertion is solely about the two rank functions. -/
theorem cyclicGap_reflected (hH : H ⊆ M.E)
    (hmax : ∀ X, X ⊆ M.E → score M X ≤ score M H) :
    cyclicGap ((M ↾ H).sum (M✶ ↾ (M.E \ H))) ((M ↾ H).sum (M✶ ↾ (M.E \ H))).E =
      cyclicGap M H := by
  rw [combine_ground, cyclicGap_eq_min_restrict hH hmax]
  change cyclicGap ((M ↾ H).sum (M✶ ↾ (M.E \ H))) (combine H (M.E \ H)) = _
  apply cyclicGap_sum (Subset.rfl : H ⊆ (M ↾ H).E) (Subset.rfl : M.E \ H ⊆ (M✶ ↾ (M.E \ H)).E)
  · intro X hx
    change X ⊆ H at hx
    rw [score_restrict M hx, score_restrict M (Subset.rfl : H ⊆ H)]
    exact hmax X (hx.trans hH)
  · intro X hx
    change X ⊆ M.E \ H at hx
    rw [score_restrict M✶ hx, score_restrict M✶ (Subset.rfl : M.E \ H ⊆ M.E \ H)]
    exact dual_max hH hmax X (hx.trans sdiff_subset)

omit [Finite α] in
theorem cyclicFlat_loops (M : Matroid α) : CyclicFlat M M.loops :=
  cyclicFlat_iff_mem.mpr ⟨isFlat_closure _, fun _ he =>
    M.closure_subset_closure (empty_subset _) he⟩

omit [Finite α] in
theorem CyclicFlat.eq_loops_of_uniqueBase (hx : CyclicFlat M X)
    (h : ∀ B C, M.IsBase B → M.IsBase C → B = C) : X = M.loops := by
  apply Subset.antisymm _ ((M.closure_subset_closure (empty_subset X)).trans_eq hx.1.closure)
  intro e he
  by_contra hne
  have hn := (not_isLoop_iff (hx.1.subset_ground he)).mp hne
  obtain ⟨B, hb, heB⟩ := hn.exists_mem_isBase
  have hc : M.IsColoop e := isColoop_iff_forall_mem_isBase.mpr fun C hC =>
    (h B C hb hC) ▸ heB
  exact (hc.mem_of_mem_closure ((cyclicFlat_iff_mem.mp hx).2 e he)).2 rfl

/-- The infinite case agrees with the single-basis convention. -/
theorem cyclicGap_top_iff (hh : CyclicFlat M H) :
    cyclicGap M H = ⊤ ↔ ∀ B C, M.IsBase B → M.IsBase C → B = C := by
  rw [cyclicGap, gap_eq_top_iff]
  constructor
  · intro h B C hb hc
    have hf : CyclicFlat M (M.E \ M.coloops) := by
      simpa only [dual_ground, dual_dual, dual_loops] using (cyclicFlat_loops M✶).dual
    have heq := (h _ hf).trans (h _ (cyclicFlat_loops M)).symm
    apply hb.eq_of_subset_isBase hc
    intro e he
    apply hc.mem_of_isColoop
    by_contra hn
    have hl : e ∈ M.E \ M.coloops := ⟨hb.subset_ground he, hn⟩
    rw [heq] at hl
    exact (isLoop_iff_forall_notMem_isBase (hb.subset_ground he)).mp hl B hb he
  · intro h X hx
    exact (hx.eq_loops_of_uniqueBase h).trans (hh.eq_loops_of_uniqueBase h).symm

private theorem exists_score_max_in (M : Matroid α) (s : Set (Set α)) (h : s.Nonempty) :
    ∃ X ∈ s, ∀ Y ∈ s, score M Y ≤ score M X := by
  obtain ⟨Z,hz⟩ := h
  have hs := Set.toFinite s
  obtain ⟨X,hx,hm⟩ := hs.toFinset.exists_max_image (score M) ⟨Z, hs.mem_toFinset.mpr hz⟩
  exact ⟨X,hs.mem_toFinset.mp hx,fun Y hy => hm Y (hs.mem_toFinset.mpr hy)⟩

theorem exists_score_max (M : Matroid α) :
    ∃ H, H ⊆ M.E ∧ ∀ X, X ⊆ M.E → score M X ≤ score M H :=
  exists_score_max_in M {X | X ⊆ M.E} ⟨∅,empty_subset _⟩

/-- A pair of *distinct* cyclic flats realizing the first two scores. Ties
between scores are allowed. Maximality of the first is over all ground subsets. -/
theorem exists_two_scores (h : ∃ B C, M.IsBase B ∧ M.IsBase C ∧ B ≠ C) :
    ∃ H X, CyclicFlat M H ∧ CyclicFlat M X ∧ X ≠ H ∧
      (∀ Y, Y ⊆ M.E → score M Y ≤ score M H) ∧
      (∀ Y, CyclicFlat M Y → Y ≠ H → score M Y ≤ score M X) ∧
      cyclicGap M H = ((score M H - score M X).toNat : ℕ∞) := by
  obtain ⟨H,hH,hmax⟩ := exists_score_max M
  have hh := cyclicFlat_of_max hH hmax
  have hn : {X | CyclicFlat M X ∧ X ≠ H}.Nonempty := by
    by_contra hno
    have ht : cyclicGap M H = ⊤ :=
      gap_eq_top_iff.mpr fun X hx => Classical.byContradiction fun hne => hno ⟨X,hx,hne⟩
    obtain ⟨B,C,hb,hc,hne⟩ := h
    exact hne ((cyclicGap_top_iff hh).mp ht B C hb hc)
  obtain ⟨X,⟨hx,hne⟩,h2⟩ :=
    exists_score_max_in M {X | CyclicFlat M X ∧ X ≠ H} hn
  have hr : ∀ Y, CyclicFlat M Y → Y ≠ H → score M Y ≤ score M X :=
    fun Y hy hyH => h2 Y ⟨hy,hyH⟩
  exact ⟨H,X,hh,hx,hne,hmax,hr,gap_eq_of_second hx hne hr⟩

/-- The extra rank constraint does not invalidate the local improvement argument. -/
theorem cyclicFlat_of_max_deficient (hH : H ⊆ M.E) (hr : M.eRk H < M.eRank)
    (hm : ∀ X, X ⊆ M.E → M.eRk X < M.eRank → score M X ≤ score M H) :
    CyclicFlat M H := by
  refine cyclicFlat_iff_local.mpr ⟨hH, fun e he => ⟨?_, ?_⟩⟩
  · by_cases hc : e ∈ M.closure H
    · apply hm _ (insert_subset he hH)
      rw [← M.eRk_closure_eq (insert e H), closure_insert_eq_of_mem_closure hc, M.eRk_closure_eq]
      exact hr
    · rw [score_insert_notMem hH he hc]
      omega
  · exact hm _ (sdiff_subset.trans hH) (lt_of_le_of_lt (M.eRk_mono sdiff_subset) hr)

theorem CyclicFlat.rank_lt_of_ne_ground (hx : CyclicFlat M X) (hne : X ≠ M.E) :
    M.eRk X < M.eRank := by
  by_contra h
  have hr := le_of_not_gt h
  rw [← M.eRk_ground] at hr
  have hc := (M.isRkFinite_set X).closure_eq_closure_of_subset_of_eRk_ge_eRk
    hx.1.subset_ground hr
  rw [hx.1.closure, M.closure_ground] at hc
  exact hne hc

/-- The q = 2 packing score maximized over rank-deficient sets gives exactly
the proper cyclic-flat loss, including rank zero (both losses infinite). -/
theorem cyclicGap_ground (M : Matroid α) :
    cyclicGap M M.E = gap (fun X => X ⊆ M.E ∧ M.eRk X < M.eRank) (score M) M.E := by
  apply le_antisymm
  · apply gap_le_gap_of
    intro Y hy _
    obtain ⟨X,⟨hx,hr⟩,hm⟩ := exists_score_max_in M {X | X ⊆ M.E ∧ M.eRk X < M.eRank} ⟨Y,hy⟩
    have hc := cyclicFlat_of_max_deficient hx hr (fun Z hz hrz => hm Z ⟨hz,hrz⟩)
    have hn : X ≠ M.E := by
      intro he
      rw [he, M.eRk_ground] at hr
      exact (lt_irrefl _ hr)
    exact ⟨X, hc, hn, sub_le_sub_left (hm Y hy) _⟩
  · exact gap_le_gap_of fun X hx hne =>
      ⟨X, ⟨hx.1.subset_ground, hx.rank_lt_of_ne_ground hne⟩, hne, le_rfl⟩

/-- The number prescribed by the second-score formula. It is defined without
a choice of maximizer in the *statement* of the sum law. An identification with
a chromatic number or a polytope partition number requires a separate theorem. -/
noncomputable def formula (M : Matroid α) : ℕ∞ :=
  2 + cyclicGap M (exists_score_max M).choose

theorem formula_eq (hH : H ⊆ M.E)
    (hmax : ∀ X, X ⊆ M.E → score M X ≤ score M H) :
    formula M = 2 + cyclicGap M H := by
  unfold formula
  let X := (exists_score_max M).choose
  have hx : X ⊆ M.E := (exists_score_max M).choose_spec.1
  have hm : ∀ Y, Y ⊆ M.E → score M Y ≤ score M X := (exists_score_max M).choose_spec.2
  change 2 + cyclicGap M X = _
  by_cases he : X = H
  · rw [he]
  have heq := le_antisymm (hmax X hx) (hm H hH)
  have h1 : cyclicGap M X = 0 :=
    (gap_eq_zero_iff (fun Y (hy : CyclicFlat M Y) => hm Y hy.1.subset_ground)).mpr
      ⟨H, cyclicFlat_of_max hH hmax, Ne.symm he, heq.symm⟩
  have h2 : cyclicGap M H = 0 :=
    (gap_eq_zero_iff (fun Y (hy : CyclicFlat M Y) => hmax Y hy.1.subset_ground)).mpr
      ⟨X, cyclicFlat_of_max hx hm, he, heq⟩
  rw [h1, h2]

theorem formula_sum (M : Matroid α) (N : Matroid β) :
    formula (M.sum N) = min (formula M) (formula N) := by
  obtain ⟨H,hH,hm⟩ := exists_score_max M
  obtain ⟨K,hK,hk⟩ := exists_score_max N
  have hmax : ∀ S, S ⊆ (M.sum N).E → score (M.sum N) S ≤ score (M.sum N) (combine H K) := by
    intro S hs
    have ht : combine (Sum.inl ⁻¹' S) (Sum.inr ⁻¹' S) = S :=
      image_preimage_inl_union_image_preimage_inr S
    obtain ⟨hl,hr⟩ := combine_subset.mp (ht.subset.trans hs)
    rw [← ht, score_combine hl hr, score_combine hH hK]
    exact add_le_add (hm _ hl) (hk _ hr)
  rw [formula_eq (combine_subset.mpr ⟨hH,hK⟩) hmax, formula_eq hH hm, formula_eq hK hk,
    cyclicGap_sum hH hK hm hk]
  rcases le_total (cyclicGap M H) (cyclicGap N K) with h | h
  · rw [min_eq_left h, min_eq_left (add_le_add le_rfl h)]
  · rw [min_eq_right h, min_eq_right (add_le_add le_rfl h)]

end MatroidPaper.Gap

import MatroidPaper.Shifts
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-! Alternating, augmented cochains on words, with the empty word in degree -1. -/
namespace MatroidPaper.PP
variable {α β K : Type*} [Field K]

def δ (f : List α → K) : List α → K
  | [] => 0
  | x :: s => f s - δ (fun l => f (x :: l)) s

theorem δsub (f g : List α → K) : δ (f-g) = δ f - δ g := by
  funext s
  induction s generalizing f g with
  | nil => simp [δ]
  | cons x s ih =>
    simp only [δ,Pi.sub_apply]
    have h := ih (fun l => f (x :: l)) (fun l => g (x :: l))
    simp only [Pi.sub_def] at h
    rw [h]
    exact sub_sub_sub_comm _ _ _ _

theorem δsmul (c : K) (f : List α → K) : δ (c • f) = c • δ f := by
  funext s
  induction s generalizing f with
  | nil => simp [δ]
  | cons x s ih =>
    simp only [δ,Pi.smul_apply,smul_sub]
    exact congrArg (fun z => c • f s - z) (ih (fun l => f (x :: l)))

noncomputable def differential : (List α → K) →ₗ[K] (List α → K) where
  toFun := δ
  map_add' := by
    intro f g
    have h := δsub (f+g) g
    rw [add_sub_cancel_right,eq_sub_iff_add_eq] at h
    exact h.symm
  map_smul' := δsmul

theorem square (f : List α → K) : δ (δ f) = 0 := by
  funext s
  induction s generalizing f with
  | nil => rfl
  | cons x s ih =>
    rw [δ]
    have h := δsub f (δ (fun l => f (x :: l)))
    change δ f s - δ (f - δ (fun l => f (x :: l))) s = 0
    rw [h,Pi.sub_apply,ih,Pi.zero_apply,sub_zero,sub_self]

theorem δmap (f : List β → K) (u : α → β) (s : List α) :
    δ f (s.map u) = δ (fun t => f (t.map u)) s := by
  induction s generalizing f with
  | nil => rfl
  | cons x s ih => simp only [List.map_cons,δ]; rw [ih]

theorem δcongr {f g : List α → K} {s : List α}
    (h : ∀ t : List α, t ⊆ s → t.length + 1 = s.length → f t = g t) : δ f s = δ g s := by
  induction s generalizing f g with
  | nil => rfl
  | cons x s ih =>
    rw [δ,δ,h s (List.subset_cons_of_subset x (List.Subset.refl s)) rfl]
    congr 1
    apply ih
    intro t ht he
    exact h (x :: t) (List.cons_subset_cons x ht) (by simp [he])

theorem face {f : List α → K} {s : List α} (h : δ f s ≠ 0) :
    ∃ t : List α, t ⊆ s ∧ t.length + 1 = s.length ∧ f t ≠ 0 := by
  by_contra hn
  have he : δ f s = δ (0 : List α → K) s :=
    δcongr fun t ht hl => by_contra fun h' => hn ⟨t,ht,hl,h'⟩
  exact h (he.trans (congrFun (map_zero (differential (K := K) (α := α))) s))

theorem δ_shift {G : Type*} [Fintype G] (ρ : G → α → α) (a : G → K)
    (f : List α → K) :
    δ (shift (fun g => List.map (ρ g)) a f) =
    shift (fun g => List.map (ρ g)) a (δ f) := by
  have eq : shift (fun g => List.map (ρ g)) a f =
      ∑ g, a g • (fun l : List α => f (l.map (ρ g))) := by
    funext s
    simp only [shift_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [eq]
  change differential _ = _
  rw [map_sum]
  funext s
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,shift_apply,δmap]
  rfl

theorem δ_shift_pow {G : Type*} [Fintype G] (ρ : G → α → α) (a : G → K)
    (n : ℕ) (f : List α → K) :
    δ ((shift (fun g => List.map (ρ g)) a ^ n) f) =
    (shift (fun g => List.map (ρ g)) a ^ n) (δ f) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,δ_shift,ih]

end MatroidPaper.PP

import MatroidPaper.Coboundary
import MatroidPaper.Signs

/-! Alternation of the augmented coboundary, including in characteristic two. -/
namespace MatroidPaper.PP
variable {α K : Type*} [Field K]

def Alt (f : List α → K) : Prop :=
  (∀ u : List α, ∀ x y t, f (u ++ x :: y :: t) = -f (u ++ y :: x :: t)) ∧
  (∀ s, ¬ s.Nodup → f s = 0)

private theorem swap_delta {f : List α → K}
    (h : ∀ u : List α, ∀ x y t, f (u ++ x :: y :: t) = -f (u ++ y :: x :: t))
    (u : List α) (x y : α) (t : List α) :
    δ f (u ++ x :: y :: t) = -δ f (u ++ y :: x :: t) := by
  induction u generalizing f with
  | nil =>
    have he : (fun l => f (x :: y :: l)) = -(fun l => f (y :: x :: l)) :=
      funext fun l => h [] x y l
    have hd : δ (fun l => f (x :: y :: l)) t = -δ (fun l => f (y :: x :: l)) t := by
      rw [he]
      exact congrFun (map_neg differential (fun l => f (y :: x :: l))) t
    simp only [List.nil_append, δ]
    rw [hd, neg_sub, sub_neg_eq_add, sub_add_eq_sub_sub_swap]
  | cons a u ih =>
    have hd := ih (f := fun l => f (a :: l)) (fun v => h (a :: v))
    simp only [List.cons_append, δ]
    rw [h u x y t, hd, neg_sub_neg, neg_sub]

theorem Alt.δ {f : List α → K} (hf : Alt f) : Alt (PP.δ f) := by
  have hs := swap_delta hf.1
  refine ⟨hs, ?_⟩
  intro s hn
  obtain ⟨a, t, hp⟩ := Parity.dup hn
  have transfer {v w : List α} (hw : v.Perm w) (u : List α) :
      PP.δ f (u ++ w) = 0 → PP.δ f (u ++ v) = 0 := by
    induction hw generalizing u with
    | nil => exact id
    | cons b _ ih => simpa only [List.append_assoc, List.singleton_append] using ih (u ++ [b])
    | swap b c l =>
      intro hz
      rw [hs u c b l, hz, neg_zero]
    | trans _ _ ih ik => exact fun hz => ih u (ik u hz)
  apply transfer hp []
  have he : (fun l => f (a :: a :: l)) = 0 := funext fun _ => hf.2 _ (by simp)
  have hd : PP.δ (fun l => f (a :: a :: l)) t = 0 := by
    rw [he]
    exact congrFun (map_zero (differential (K := K) (α := α))) t
  simp only [List.nil_append, PP.δ]
  rw [hd, sub_zero, sub_self]

end MatroidPaper.PP

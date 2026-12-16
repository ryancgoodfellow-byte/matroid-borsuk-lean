import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-! Reduced cochains over the two-element field. An (n-1)-simplex is represented
by a list of n vertices. The subdivision pullback uses an arbitrary label on
each face. Only the chain identity is needed, even if vertices repeat. -/
namespace MatroidPaper.Parity
variable {α β : Type*}

def δ (f : List α → Bool) : List α → Bool
  | [] => false
  | x :: s => f s ^^ δ (fun l => f (x :: l)) s

theorem xor4 (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma linear (f g : List α → Bool) (s : List α) :
    δ (fun t => f t ^^ g t) s = (δ f s ^^ δ g s) := by
  induction s generalizing f g with
  | nil => rfl
  | cons a s ih =>
    simp only [δ]
    rw [ih (fun t => f (a :: t)) (fun t => g (a :: t))]
    exact xor4 _ _ _ _

lemma square (f : List α → Bool) (s : List α) : δ (δ f) s = false := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih =>
    rw [δ]
    change (δ f s ^^ δ (fun l => f l ^^ δ (fun t => f (a :: t)) l) s) = _
    rw [linear, ih, Bool.xor_false, Bool.xor_self]

lemma δmap (f : List β → Bool) (u : α → β) (s : List α) :
    δ f (s.map u) = δ (fun t => f (t.map u)) s := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih =>
    simp only [List.map_cons,δ]
    rw [ih]

lemma δcongr {f g : List α → Bool} {s : List α}
    (h : ∀ t : List α, t ⊆ s → t.length + 1 = s.length → f t = g t) : δ f s = δ g s := by
  induction s generalizing f g with
  | nil => rfl
  | cons x s ih =>
    rw [δ,δ,h s (List.subset_cons_of_subset x (List.Subset.refl s)) rfl]
    congr 1
    apply ih
    intro t ht he
    exact h (x :: t) (List.cons_subset_cons x ht) (by simp [he])

theorem face {f : List α → Bool} {s : List α} (h : δ f s = true) :
    ∃ t : List α, t ⊆ s ∧ t.length + 1 = s.length ∧ f t = true := by
  by_contra hn
  have he : δ f s = δ (fun _ => false) s :=
    δcongr fun t ht le => Bool.eq_false_iff.mpr fun he => hn ⟨t,ht,le,he⟩
  have hz : δ (fun _ => false) s = false := by
    clear h hn he
    induction s with
    | nil => rfl
    | cons x s ih => rw [δ, ih]; rfl
  rw [he,hz] at h
  contradiction

/-- Pull back along barycentric subdivision, with labels on nonempty faces. -/
def sd (L : List α → β) : ℕ → (List β → Bool) → List α → Bool
  | 0, f, _ => f []
  | n+1, f, s => δ (sd L n (fun t => f (L s :: t))) s

lemma sd_linear (L : List α → β) (n : ℕ) (f g : List β → Bool) :
    sd L n (fun t => f t ^^ g t) = fun s => sd L n f s ^^ sd L n g s := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    funext s
    simp only [sd]
    rw [ih (fun t => f (L s :: t)) (fun t => g (L s :: t)), linear]

theorem subdivision (L : List α → β) (n : ℕ) (f : List β → Bool) (s : List α) :
    sd L (n+1) (δ f) s = δ (sd L n f) s := by
  induction n generalizing f s with
  | zero =>
    simp only [sd]
    apply δcongr
    intro t _ _
    simp [δ]
  | succ n ih =>
    rw [sd]
    change δ (sd L (n+1) (fun t => f t ^^ δ (fun a => f (L s :: a)) t)) s = _
    rw [sd_linear,linear,show sd L (n+1) (δ (fun a => f (L s :: a))) =
      δ (sd L n (fun a => f (L s :: a))) from funext (ih _),square,Bool.xor_false]

/-- The unsigned part and the sign. -/
abbrev Signed (α : Type*) := α × Bool
def flip (x : Signed α) : Signed α := (x.1,!x.2)
def inside (E : Set α) (s : List (Signed α)) : Prop :=
  (∀ x ∈ s, x.1 ∈ E) ∧ (∀ x ∈ s, ∀ y ∈ s, x.1 = y.1 → x.2 = y.2)

lemma inside.sub {E : Set α} {s t : List (Signed α)} (hs : inside E s) (h : t ⊆ s) :
    inside E t := ⟨fun x hx => hs.1 x (h hx),fun x hx y hy => hs.2 x (h hx) y (h hy)⟩

lemma inside.add {E : Set α} {s : List (Signed α)} (hs : inside E s) {x : α}
    (hx : x ∉ E) (b : Bool) : inside (insert x E) ((x,b) :: s) := by
  constructor
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hs.1 y hy)
  · intro y hy z hz he
    rcases List.mem_cons.mp hy with rfl | hy <;> rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · exact (hx (by change x = z.1 at he; rw [he]; exact hs.1 z hz)).elim
    · exact (hx (by change y.1 = x at he; rw [← he]; exact hs.1 y hy)).elim
    · exact hs.2 _ hy _ hz he

/-- Descent by the two cones on a coordinate. The top cochain cannot vanish. -/
theorem descent (E : Set α) (he : E.Finite) (u : ℕ → List (Signed α) → Bool)
    (base : u 0 [] = true)
    (step : ∀ n s, inside E s → s.length = n+1 →
       (u (n+1) s ^^ u (n+1) (s.map flip)) = δ (u n) s) :
    ∃ s, inside E s ∧ s.length = E.ncard ∧ u E.ncard s = true := by
  classical
  induction E, he using Set.Finite.induction_on generalizing u with
  | empty => exact ⟨[],by simp [inside],by simp,by simpa using base⟩
  | @insert x E hx hf ih =>
    let v (n : ℕ) (s : List (Signed α)) :=
      u (n+1) ((x,true)::s) ^^ u (n+1) ((x,false)::s)
    have vb : v 0 [] = true := by
      have t := step 0 [(x,true)] ((show inside E [] by simp [inside]).add hx true) rfl
      simpa [flip, δ, v, base] using t
    have vs : ∀ n s, inside E s → s.length = n+1 →
        (v (n+1) s ^^ v (n+1) (s.map flip)) = δ (v n) s := by
      intro n s hs le
      have p := step (n+1) _ (hs.add hx true) (by simp [le])
      have q := step (n+1) _ (hs.add hx false) (by simp [le])
      simp only [List.map_cons,flip,Bool.not_true,Bool.not_false] at p q
      unfold v
      rw [Bool.xor_comm (u _ ((x,true) :: s.map flip)), xor4, p, q, δ, δ, xor4,
        Bool.xor_self, Bool.false_xor,linear]
    obtain ⟨s,hs,le,hv⟩ := ih v vb vs
    rw [Set.ncard_insert_of_notMem hx hf]
    by_cases h : u (E.ncard + 1) ((x,true)::s) = true
    · exact ⟨_,hs.add hx true,by simp [le],h⟩
    · refine ⟨_,hs.add hx false,by simp [le],?_⟩
      simpa [v,h] using hv

end MatroidPaper.Parity

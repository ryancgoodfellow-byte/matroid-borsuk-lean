import MatroidPaper.Parity
import Mathlib.Data.List.Nodup

/-! A symmetric cochain splits a flip-invariant coboundary into its two halves.
Repeated labels cancel in pairs. This is the target side of Tucker's lemma. -/
namespace MatroidPaper.Parity
variable {α : Type*}

def Symm (f : List α → Bool) := ∀ s t, s.Perm t → f s = f t

lemma symmδ {f : List α → Bool} (h : Symm f) : Symm (δ f) := by
  intro s t hp
  induction hp generalizing f with
  | nil => rfl
  | cons a p ih =>
    rw [δ,δ,h _ _ p,ih (f := fun l => f (a::l)) (fun _ _ q => h _ _ (.cons _ q))]
  | swap a b l =>
    have eq : (fun s => f (b::a::s)) = (fun s => f (a::b::s)) :=
      funext fun _ => h _ _ (.swap a b _)
    simp only [δ]
    rw [eq,Bool.xor_left_comm]
  | trans _ _ ih ik => exact (ih h).trans (ik h)

lemma dup {l : List α} (h : ¬ l.Nodup) : ∃ a t, l.Perm (a::a::t) := by
  classical
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases hx : x ∈ l
    · exact ⟨x,_,.cons _ (List.perm_cons_erase hx)⟩
    obtain ⟨a,t,ht⟩ := ih (fun hd => h (List.nodup_cons.mpr ⟨hx,hd⟩))
    exact ⟨a,x::t,(ht.cons x).trans ((List.Perm.swap a x _).trans (.cons a (.swap a x _)))⟩

lemma nodupδ {f : List α → Bool} (h : Symm f) (hn : ∀ s, f s = true → s.Nodup)
    {l : List α} (he : δ f l = true) : l.Nodup := by
  by_contra hh
  obtain ⟨a,t,ht⟩ := dup hh
  rw [symmδ h _ _ ht,δ,δ,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor] at he
  obtain ⟨s,_,_,hs⟩ := face he
  have h' := hn (a :: a :: s) hs
  simp at h'

abbrev Word := List (Signed ℕ)
noncomputable def pick (s : Finset ℕ) : ℕ := if h : s.Nonempty then h.choose else 0
noncomputable def orient (s : Word) : Bool :=
  decide ((pick (s.map Prod.fst).toFinset, true) ∈ s)

lemma orient_symm : Symm orient := by
  intro s t hp
  have h : (s.map Prod.fst).toFinset = (t.map Prod.fst).toFinset := by
    ext x
    simp only [List.mem_toFinset, (hp.map Prod.fst).mem_iff]
  unfold orient
  simp only [h,hp.mem_iff]

lemma orient_flip {E : Set ℕ} {s : Word} (hs : inside E s) (hne : s ≠ []) :
    orient (s.map flip) = !(orient s) := by
  let a := pick (s.map Prod.fst).toFinset
  have hn : (s.map Prod.fst).toFinset.Nonempty := by
    cases s with
    | nil => contradiction
    | cons x s => exact ⟨x.1, by simp⟩
  have hm : a ∈ (s.map Prod.fst).toFinset := by
    unfold a pick
    rw [dite_eq_left hn]
    exact hn.choose_spec
  obtain ⟨x,hx,hxa⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have hsign (b : Bool) : (a,b) ∈ s ↔ x.2 = b := by
    constructor
    · exact fun h => hs.2 x hx _ h hxa
    · intro he
      rwa [← show x = (a,b) from Prod.ext hxa he]
  have fl : (a,true) ∈ s.map flip ↔ (a,false) ∈ s := by
    simp only [List.mem_map]
    constructor
    · rintro ⟨⟨i,b⟩,hi,h⟩
      simp [flip] at h
      exact (show (i,b) = (a,false) from Prod.ext h.1 h.2) ▸ hi
    · exact fun h => ⟨(a,false),h,rfl⟩
  have hm' : (s.map flip).map Prod.fst = s.map Prod.fst := by rw [List.map_map]; rfl
  unfold orient
  simp only [hm']
  change decide ((a,true) ∈ s.map flip) = !decide ((a,true) ∈ s)
  simp only [fl,hsign]
  cases x.2 <;> decide

noncomputable def half : ℕ → Word → Bool
  | 0, _ => true
  | n+1, s => orient s && δ (half n) s

lemma half_symm (n : ℕ) : Symm (half n) := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro s t h
    rw [half,half,orient_symm _ _ h,symmδ ih _ _ h]

lemma half_nodup (n : ℕ) (s : Word) (hl : s.length = n) (hh : half n s = true) :
    s.Nodup := by
  induction n generalizing s with
  | zero => simp [List.eq_nil_of_length_eq_zero hl]
  | succ n ih =>
    rw [half, Bool.and_eq_true] at hh
    by_contra ha
    obtain ⟨a,t,ht⟩ := dup ha
    have h := hh.2
    rw [symmδ (half_symm n) _ _ ht,δ,δ,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor] at h
    obtain ⟨l,_,le,hu⟩ := face h
    have eq := ht.length_eq
    simp only [List.length_cons] at eq
    have hu' := ih (a::a::l) (by simp; omega) hu
    simp at hu'

lemma xor_false_eq {a b : Bool} (h : (a ^^ b) = false) : b = a := by
  cases a <;> cases b <;> simp_all

lemma half_step {E : Set ℕ} (n : ℕ) (s : Word) (hs : inside E s) (hl : s.length = n+1) :
    (half (n+1) s ^^ half (n+1) (s.map flip)) = δ (half n) s := by
  induction n generalizing s with
  | zero =>
    have ne : s ≠ [] := by intro h; simp [h] at hl
    rw [half,half,orient_flip hs ne,δmap]
    change ((orient s && δ (half 0) s) ^^ (!orient s && δ (half 0) s)) = _
    cases orient s <;> simp
  | succ n ih =>
    have ne : s ≠ [] := by intro h; simp [h] at hl
    have h : δ (half (n+1)) (s.map flip) = δ (half (n+1)) s := by
      rw [δmap]
      have h' : (δ (half (n+1)) s ^^ δ (fun t => half (n+1) (t.map flip)) s) = false := by
        rw [← linear,← square (half n) s]
        exact δcongr fun t ht le => ih t (hs.sub ht) (by omega)
      exact xor_false_eq h'
    rw [half,half,orient_flip hs ne,h]
    cases orient s <;> simp

end MatroidPaper.Parity

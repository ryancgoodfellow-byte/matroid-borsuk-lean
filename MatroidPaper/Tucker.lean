import MatroidPaper.Signs

/-! A list version of the octahedral Tucker lemma. Pull the symmetric target
cochains back to signed words, then descend by adding one signed atom at a time.
No topological assumptions or external decision procedures. -/
namespace MatroidPaper.Parity
variable {α : Type*} {E : Set α} {m : ℕ}

def admissible (E : Set α) (s : List (Signed α)) := inside E s ∧ s ≠ []

structure Labels (E : Set α) (m : ℕ) where
  L : List (Signed α) → Signed ℕ
  bounds : ∀ u, admissible E u → 1 ≤ (L u).1 ∧ (L u).1 ≤ m
  odd : ∀ u, admissible E u → L (u.map flip) = flip (L u)
  agrees : ∀ u v, admissible E u → admissible E v → u ⊆ v →
    (L u).1 = (L v).1 → (L u).2 = (L v).2

variable (a : Labels E m)

lemma sd_flip (n : ℕ) (f : Word → Bool) (s : List (Signed α)) (hs : inside E s)
    (hl : s.length = n) :
    sd a.L n f (s.map flip) = sd a.L n (fun t => f (t.map flip)) s := by
  induction n generalizing f s with
  | zero => rfl
  | succ n ih =>
    have ne : s ≠ [] := by intro h; simp [h] at hl
    rw [sd,sd,a.odd s ⟨hs,ne⟩,δmap]
    apply δcongr
    intro t ht le
    exact ih _ t (hs.sub ht) (by omega)

lemma sd_witness (n : ℕ) (f : Word → Bool) (s : List (Signed α)) (hs : inside E s)
    (hl : s.length = n) (h : sd a.L n f s = true) :
    ∃ t : Word, inside {x | 1 ≤ x ∧ x ≤ m} t ∧ t.length = n ∧ f t = true ∧
      ∀ b ∈ t, ∃ u, u ⊆ s ∧ admissible E u ∧ a.L u = b := by
  induction n generalizing f s with
  | zero => exact ⟨[],by simp [inside],rfl,h,by simp⟩
  | succ n ih =>
    have ne : s ≠ [] := by intro he; simp [he] at hl
    have good : admissible E s := ⟨hs,ne⟩
    rw [sd] at h
    obtain ⟨r,hr,le,hv⟩ := face h
    obtain ⟨t,ht,lt,hf,mem⟩ := ih _ r (hs.sub hr) (by omega) hv
    have sign : ∀ b ∈ t, b.1 = (a.L s).1 → b.2 = (a.L s).2 := by
      intro b hb
      obtain ⟨u,hu,hg,rfl⟩ := mem b hb
      exact a.agrees u s hg good (fun _ hz => hr (hu hz))
    refine ⟨a.L s :: t, ⟨?_,?_⟩,by simp [lt],hf,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact a.bounds _ good
      exact ht.1 b hb
    · intro b hb c hc he
      rcases List.mem_cons.mp hb with rfl|hb <;> rcases List.mem_cons.mp hc with rfl|hc
      · rfl
      · exact (sign _ hc he.symm).symm
      · exact sign _ hb he
      · exact ht.2 b hb c hc he
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨s,List.Subset.refl _,good,rfl⟩
      obtain ⟨u,hu,hg,hb'⟩ := mem b hb
      exact ⟨u,fun _ hz => hr (hu hz),hg,hb'⟩

lemma pull_step (n : ℕ) (s : List (Signed α)) (hs : inside E s) (hl : s.length = n+1) :
    (sd a.L (n+1) (half (n+1)) s ^^ sd a.L (n+1) (half (n+1)) (s.map flip)) =
      δ (sd a.L n (half n)) s := by
  rw [sd_flip a _ _ _ hs hl,← subdivision,← show
      sd a.L (n+1) (fun t => half (n+1) t ^^ half (n+1) (t.map flip)) s =
        (sd a.L (n+1) (half (n+1)) s ^^
          sd a.L (n+1) (fun t => half (n+1) (t.map flip)) s) from
        congrFun (sd_linear a.L _ (half (n+1)) (fun t => half (n+1) (t.map flip))) s]
  let g := fun t => half (n+1) t ^^ half (n+1) (t.map flip)
  have hz : sd a.L (n+1) (fun t => g t ^^ δ (half n) t) s = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨t,ht,lt,hf,_⟩ := sd_witness a _ _ _ hs hl h
    unfold g at hf
    rw [half_step _ t ht lt,Bool.xor_self] at hf
    contradiction
  rw [sd_linear] at hz
  exact (xor_false_eq hz).symm

theorem tucker (he : E.Finite) (a : Labels E m) : E.ncard ≤ m := by
  obtain ⟨s,hs,le,h⟩ := descent E he (fun n => sd a.L n (half n)) rfl (pull_step a)
  obtain ⟨t,ht,lt,hf,_⟩ := sd_witness a _ _ _ hs le h
  have hd : (t.map (fun b => b.1 - 1)).Nodup := by
    apply List.Nodup.map_on _ (half_nodup _ _ lt hf)
    intro b hb c hc eq
    have hb' : 1 ≤ b.1 := (ht.1 b hb).1
    have hc' : 1 ≤ c.1 := (ht.1 c hc).1
    have heq : b.1 = c.1 := by omega
    exact Prod.ext heq (ht.2 _ hb _ hc heq)
  have hsub : (t.map (fun b => b.1 - 1)).toFinset ⊆ Finset.range m := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨lo,hi⟩ := ht.1 b hb
    exact Finset.mem_range.mpr (by omega)
  simpa only [List.toFinset_card_of_nodup hd,List.length_map,lt,Finset.card_range] using
    Finset.card_le_card hsub

end MatroidPaper.Parity

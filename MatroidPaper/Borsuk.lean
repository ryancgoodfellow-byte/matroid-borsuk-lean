import MatroidPaper.Diameter

/-! Combinatorial Borsuk bound. Base vertices are colored, including vertices
off the maximum face. No restriction on rank, simplicity or connectedness. -/
open Set
namespace MatroidPaper
variable {α : Type*} {M : Matroid α} [M.Finite] {H : Set α}

abbrev Bases (M : Matroid α) := {A : Set α // M.IsBase A}

def Colorable (M : Matroid α) (k : ℕ) : Prop :=
  ∃ f : Bases M → Fin k, ∀ A B, Diam M A.val B.val → f A ≠ f B

def TwoBases (M : Matroid α) : Prop := ∃ P Q, M.IsBase P ∧ M.IsBase Q ∧ P ≠ Q

lemma components_le (M : Matroid α) [M.Finite] : (components M).ncard ≤ M.E.ncard :=
  ncard_image_le M.ground_finite

lemma color_by_component {x : α} (c : Bases M → ↥(component M x))
    (hc : ∀ A B, Diam M A.val B.val → c A ≠ c B) :
    Colorable M (M.E.ncard - (components M).ncard + 1) := by
  let _ : Fintype ↥(component M x) := (M.ground_finite.subset (component_subset M x)).fintype
  have hb : Fintype.card ↥(component M x) ≤
      Fintype.card (Fin (M.E.ncard - (components M).ncard + 1)) := by
    rw [Set.fintypeCard_eq_ncard, Fintype.card_fin]
    exact component_bound M x
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hb
  exact ⟨fun A => i (c A), fun A B h => i.injective.ne (hc A B h)⟩

/-- On the tight face every basis touches the component in the primal factor. -/
lemma choose_primal {x : α} (hx : x ∈ H) (hs : M.Indep {x}) (A : Bases M) :
    ∃ f : ↥(component M x), (A.val ∩ H).ncard = rankN M H → f.val ∈ A.val ∩ H := by
  have hg := hs.subset_ground (mem_singleton x)
  let z : ↥(component M x) := ⟨x,component_self hg⟩
  by_cases ht : (A.val ∩ H).ncard = rankN M H
  · by_cases hxa : x ∈ A.val
    · exact ⟨z,fun _ => ⟨hxa,hx⟩⟩
    have hi : M.Indep (A.val ∩ H) := A.property.indep.subset inter_subset_left
    have hd : M.Dep (insert x (A.val ∩ H)) := by
      refine ⟨fun hI => ?_,insert_subset hg hi.subset_ground⟩
      have hcard := rank_bound hI (insert_subset hx inter_subset_right)
      have hn : x ∉ A.val ∩ H := fun h => hxa h.1
      rw [Set.ncard_insert_of_notMem hn (M.ground_finite.subset hi.subset_ground)] at hcard
      omega
    obtain ⟨f,hf,hfc⟩ := touches_component hs hi hd
    exact ⟨⟨f,hfc⟩,fun _ => hf⟩
  exact ⟨z,fun h => (ht h).elim⟩

theorem conjecture_7_1 (M : Matroid α) [M.Finite] (two : TwoBases M) :
    Colorable M (M.E.ncard - (components M).ncard + 1) := by
  obtain ⟨P,Q,hp,hq,hne⟩ := two
  obtain ⟨C,e,hC,he,hs⟩ := genuine_circuit hp hq hne
  obtain ⟨H,ho⟩ := exists_optimal M
  by_cases h : ∃ x, x ∈ C ∧ x ∈ H
  · obtain ⟨x,hxc,hxh⟩ := h
    have hsx : M.Indep {x} := by
      by_cases heq : e = x
      · exact heq ▸ hs
      exact hC.ssubset_indep ⟨singleton_subset_iff.mpr hxc,fun hsub => heq (hsub he)⟩
    let pick := choose_primal hxh hsx
    apply color_by_component (fun A => (pick A).choose)
    intro A B hd heq
    obtain ⟨ha,hb,dis,_⟩ := (diam_iff_tight ho A.property B.property).mp hd
    have hmem := (pick A).choose_spec ha
    change (pick A).choose = (pick B).choose at heq
    rw [heq] at hmem
    exact Set.disjoint_left.mp dis hmem ((pick B).choose_spec hb)
  · have pick (A : Bases M) : ∃ f : ↥(component M e), f.val ∈ C ∧ f.val ∉ A.val := by
      obtain ⟨x,hxc,hxa⟩ := Set.not_subset.mp
        (show ¬ C ⊆ A.val from fun hsub => hC.not_indep (A.property.indep.subset hsub))
      exact ⟨⟨x,circuit_in_component hC he hxc⟩,hxc,hxa⟩
    apply color_by_component (fun A => (pick A).choose)
    intro A B hd heq
    obtain ⟨_,_,_,cover⟩ := (diam_iff_tight ho A.property B.property).mp hd
    obtain ⟨hxc,hxa⟩ := (pick A).choose_spec
    have hx : (pick A).choose.val ∈ M.E \ H :=
      ⟨hC.subset_ground hxc,fun hxh => h ⟨_,hxc,hxh⟩⟩
    have hxb := (cover hx).resolve_left hxa
    change (pick A).choose = (pick B).choose at heq
    rw [heq] at hxb
    exact (pick B).choose_spec.2 hxb

theorem conjecture_7_1_explicit (M : Matroid α) [M.Finite]
    (h : ∃ P Q, M.IsBase P ∧ M.IsBase Q ∧ P ≠ Q) :
    ∃ f : {A : Set α // M.IsBase A} → Fin (M.E.ncard + 1 - (components M).ncard),
    ∀ A B, (∀ P Q, M.IsBase P → M.IsBase Q →
      ((P \ Q) ∪ (Q \ P)).ncard ≤ ((A.val \ B.val) ∪ (B.val \ A.val)).ncard) → f A ≠ f B := by
  have le := components_le M
  rw [show M.E.ncard + 1 - (components M).ncard = M.E.ncard - (components M).ncard + 1 by omega]
  obtain ⟨f,hf⟩ := conjecture_7_1 M h
  exact ⟨f,fun A B hab => hf A B ⟨A.property,B.property,hab⟩⟩
end MatroidPaper

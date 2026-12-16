import MatroidPaper.Polytope

/-!
Basis-exchange directions and the affine component constraints.
For a common circuit C, extend C minus e to a base. The fundamental circuit
of e in that base is C, so any other f in C can be exchanged for e.
-/

namespace MatroidPaper.Polytope

open Set Classical
variable {α : Type*} [Fintype α] {M : Matroid α}

noncomputable def unit (e : α) : α → ℝ := fun x => if x = e then 1 else 0

theorem exchange_edge {e f : α} (h : SameCircuit M e f) :
    ∃ A B : Bases M, vertex M A - vertex M B = unit e - unit f := by
  by_cases hne : e = f
  · obtain ⟨B,hb⟩ := M.exists_isBase
    exact ⟨⟨B,hb⟩,⟨B,hb⟩,by rw [hne,sub_self,sub_self]⟩
  obtain ⟨C,hc,he,hf⟩ := h
  obtain ⟨B,hb,hs⟩ := (hc.sdiff_singleton_indep he).exists_isBase_superset
  have hfb : f ∈ B := hs ⟨hf,Ne.symm hne⟩
  have hsub : C ⊆ insert e B := by
    intro x hx
    by_cases hxe : x = e
    · exact Or.inl hxe
    · exact Or.inr (hs ⟨hx,hxe⟩)
  have heb : e ∉ B := by
    intro hem
    rw [insert_eq_of_mem hem] at hsub
    exact hc.not_indep (hb.indep.subset hsub)
  have hcl : e ∈ M.closure B := by rw [hb.closure_eq]; exact hc.subset_ground he
  have hmem : f ∈ M.fundCircuit e B := by
    rw [← hc.eq_fundCircuit_of_subset hb.indep hsub]
    exact hf
  have hi : M.Indep (insert e B \ {f}) := (hb.indep.mem_fundCircuit_iff hcl heb).mp hmem
  have ha : M.IsBase (insert e B \ {f}) := by
    apply hi.isBase_of_eRk_ge (Set.toFinite _)
    rw [hi.eRk_eq_encard, encard_exchange' heb hfb, hb.encard_eq_eRank]
  refine ⟨⟨_,ha⟩,⟨B,hb⟩,?_⟩
  funext x
  by_cases hxe : x = e
  · subst x
    simp [vertex,Hull.scaled,support,unit,hne,heb]
  by_cases hxf : x = f
  · subst x
    simp [vertex,Hull.scaled,support,unit,Ne.symm hne,hfb]
  simp [vertex,Hull.scaled,support,unit,hxe,hxf]

omit [Fintype α] in
theorem component_basis (C : ↥(components M)) (A : Bases M) :
    M.IsBasis (C.val ∩ A.val) C.val := by
  obtain ⟨e,_,he⟩ := C.property
  have hs : C.val ⊆ M.E := he ▸ component_subset M e
  apply (A.property.indep.subset inter_subset_right).isBasis_of_forall_insert inter_subset_left
  intro f hf
  have hfa : f ∉ A.val := fun h => hf.2 ⟨hf.1,h⟩
  have hfe : f ∈ M.E := hs hf.1
  have hfc : f ∈ component M e := by rw [he]; exact hf.1
  have hc : M.IsCircuit (M.fundCircuit f A.val) :=
    A.property.fundCircuit_isCircuit hfe hfa
  have hsub : M.fundCircuit f A.val ⊆ C.val :=
    (circuit_in_component hc (M.mem_fundCircuit f A.val)).trans_eq ((component_eq hfc).trans he)
  refine ⟨fun hi => hc.not_indep (hi.subset ?_),insert_subset hfe (inter_subset_left.trans hs)⟩
  intro x hx
  rcases M.fundCircuit_subset_insert f A.val hx with rfl | hxA
  · exact mem_insert _ _
  · exact Or.inr ⟨hsub hx,hxA⟩

private theorem sum_vertex (C : Set α) (A : Bases M) :
    (∑ x ∈ (Set.toFinite C).toFinset, vertex M A x) = ((C ∩ A.val).ncard : ℝ) := by
  have he : (Set.toFinite C).toFinset.filter (fun e => e ∈ support A) =
      (Set.toFinite (C ∩ A.val)).toFinset := by
    ext e
    simp [support]
  simp only [vertex,Hull.scaled]
  rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

theorem component_total (C : ↥(components M)) (A B : Bases M) :
    (∑ x ∈ (Set.toFinite C.val).toFinset, vertex M A x) =
      ∑ x ∈ (Set.toFinite C.val).toFinset, vertex M B x := by
  have hc : (C.val ∩ A.val).ncard = (C.val ∩ B.val).ncard := by
    unfold Set.ncard
    rw [(component_basis C A).encard_eq_eRk,(component_basis C B).encard_eq_eRk]
  rw [sum_vertex,sum_vertex,hc]

end MatroidPaper.Polytope

import MatroidPaper.Components
import CslibFrontier.Algorithms.Lean.Matroid.Union
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The equality case of two-copy matroid union, including the converse.
A diameter is measured by the cardinality of the symmetric difference. -/
open Set
namespace MatroidPaper
variable {α : Type*} {M : Matroid α} [M.Finite] {A B H : Set α}

noncomputable def distSq (A B : Set α) := ((A \ B) ∪ (B \ A)).ncard

def Diam (M : Matroid α) (A B : Set α) : Prop :=
  M.IsBase A ∧ M.IsBase B ∧
    ∀ P Q, M.IsBase P → M.IsBase Q → distSq P Q ≤ distSq A B

theorem dist_identity (ha : A.Finite) (hb : B.Finite) :
    distSq A B + A.ncard + B.ncard = 2 * (A ∪ B).ncard := by
  have hd : Disjoint (A \ B) (B \ A) := Set.disjoint_left.mpr (fun _ h k => h.2 k.1)
  rw [distSq, ncard_union_eq hd ha.sdiff hb.sdiff]
  have h := ncard_sdiff_add_ncard A B ha hb
  have g := ncard_sdiff_add_ncard B A hb ha
  rw [union_comm B A] at g
  omega

theorem diam_iff_max_union (ha : M.IsBase A) (hb : M.IsBase B) :
    Diam M A B ↔ ∀ P Q, M.IsBase P → M.IsBase Q → (P ∪ Q).ncard ≤ (A ∪ B).ncard := by
  have ab := dist_identity (M.ground_finite.subset ha.subset_ground)
    (M.ground_finite.subset hb.subset_ground)
  constructor
  · intro h P Q hp hq
    have h₁ := h.2.2 P Q hp hq
    have h₂ := dist_identity (M.ground_finite.subset hp.subset_ground)
      (M.ground_finite.subset hq.subset_ground)
    rw [hp.ncard_eq_ncard_of_isBase ha,hq.ncard_eq_ncard_of_isBase hb] at h₂
    omega
  · intro h
    refine ⟨ha,hb,?_⟩
    intro P Q hp hq
    have h₁ := h P Q hp hq
    have h₂ := dist_identity (M.ground_finite.subset hp.subset_ground)
      (M.ground_finite.subset hq.subset_ground)
    rw [hp.ncard_eq_ncard_of_isBase ha,hq.ncard_eq_ncard_of_isBase hb] at h₂
    omega

noncomputable def rankN (M : Matroid α) (S : Set α) := (M.eRk S).toNat
noncomputable def unionBound (M : Matroid α) (S : Set α) :=
  (M.E \ S).ncard + rankN M S + rankN M S

lemma rank_bound (hi : M.Indep A) (hh : A ⊆ H) : A.ncard ≤ rankN M H :=
  ENat.toNat_le_toNat (hi.encard_le_eRk_of_subset hh) (M.isRkFinite_set H).eRk_lt_top.ne

lemma split_card (A B H : Set α) (ha : A.Finite) (hb : B.Finite) :
    ((A ∪ B) \ H).ncard + ((A ∩ H) ∪ (B ∩ H)).ncard = (A ∪ B).ncard := by
  rw [← union_inter_distrib_right]
  have he : (A ∪ B) \ H = (A ∪ B) \ ((A ∪ B) ∩ H) := by ext; simp
  rw [he]
  exact ncard_sdiff_add_ncard_of_subset inter_subset_left (ha.union hb)

lemma weak_union (ha : M.IsBase A) (hb : M.IsBase B) (H : Set α) :
    (A ∪ B).ncard ≤ unionBound M H := by
  have h := split_card A B H (M.ground_finite.subset ha.subset_ground)
    (M.ground_finite.subset hb.subset_ground)
  have hout : ((A ∪ B) \ H).ncard ≤ (M.E \ H).ncard :=
    ncard_le_ncard (fun _ hx => ⟨union_subset ha.subset_ground hb.subset_ground hx.1,hx.2⟩)
      M.ground_finite.sdiff
  have hi := ncard_union_le (A ∩ H) (B ∩ H)
  have h₁ : (A ∩ H).ncard ≤ rankN M H :=
    rank_bound (ha.indep.subset inter_subset_left) inter_subset_right
  have h₂ : (B ∩ H).ncard ≤ rankN M H :=
    rank_bound (hb.indep.subset inter_subset_left) inter_subset_right
  unfold unionBound
  omega

/-- Applied to the actual ground set, the union certificate supplies two
independent sets. Extending to bases preserves attainment by weak duality. -/
theorem union_witness (M : Matroid α) [M.Finite] :
    ∃ H A B, H ⊆ M.E ∧ M.IsBase A ∧ M.IsBase B ∧ (A ∪ B).ncard = unionBound M H := by
  classical
  let S := M.ground_finite.toFinset
  have hs : (S : Set α) = M.E := Set.Finite.coe_toFinset _
  obtain ⟨I,T,_,ht,⟨f,hf,hI⟩,he⟩ :=
    Cslib.Algorithms.Lean.Matroid.exists_isUnionIndep_card_eq (fun _ : Bool => M) S
  obtain ⟨P,hp,hfp⟩ := (hf false).exists_isBase_superset
  obtain ⟨Q,hq,hfq⟩ := (hf true).exists_isBase_superset
  have hsub : (I : Set α) ⊆ P ∪ Q := by
    rw [hI]
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    cases i with
    | false => exact Or.inl (hfp hi)
    | true => exact Or.inr (hfq hi)
  have hcard := ncard_le_ncard hsub ((M.ground_finite.subset hp.subset_ground).union
    (M.ground_finite.subset hq.subset_ground))
  rw [Set.ncard_coe_finset] at hcard
  have htop := (M.isRkFinite_set (T : Set α)).eRk_lt_top.ne
  rw [Fintype.sum_bool, ← add_assoc] at he
  have he' := congrArg ENat.toNat he
  rw [ENat.toNat_add (by simp [htop]) htop, ENat.toNat_add (by simp) htop] at he'
  simp only [ENat.toNat_natCast] at he'
  have hbound : unionBound M (T : Set α) = I.card := by
    unfold unionBound rankN
    rw [← hs, ← Finset.coe_sdiff, ncard_coe_finset]
    exact he'.symm
  refine ⟨T,P,Q,?_,hp,hq,le_antisymm (weak_union hp hq _) (hbound.trans_le hcard)⟩
  rw [← hs]
  exact Finset.coe_subset.mpr ht

def Optimal (M : Matroid α) (H : Set α) : Prop :=
  H ⊆ M.E ∧ ∀ X, X ⊆ M.E → unionBound M H ≤ unionBound M X

theorem exists_optimal (M : Matroid α) [M.Finite] : ∃ H, Optimal M H := by
  obtain ⟨H,A,B,hh,ha,hb,he⟩ := union_witness M
  exact ⟨H,hh,fun X _ => he.symm.trans_le (weak_union ha hb X)⟩

theorem diam_iff_bound (ho : Optimal M H) (ha : M.IsBase A) (hb : M.IsBase B) :
    Diam M A B ↔ (A ∪ B).ncard = unionBound M H := by
  rw [diam_iff_max_union ha hb]
  constructor
  · intro h
    obtain ⟨X,P,Q,hx,hp,hq,he⟩ := union_witness M
    exact le_antisymm (weak_union ha hb H)
      ((ho.2 X hx).trans (he.symm.trans_le (h P Q hp hq)))
  · intro he P Q hp hq
    exact (weak_union hp hq H).trans_eq he.symm

def Tight (M : Matroid α) (H A B : Set α) : Prop :=
  (A ∩ H).ncard = rankN M H ∧ (B ∩ H).ncard = rankN M H ∧
  Disjoint (A ∩ H) (B ∩ H) ∧ M.E \ H ⊆ A ∪ B

theorem diam_iff_tight (ho : Optimal M H) (ha : M.IsBase A) (hb : M.IsBase B) :
    Diam M A B ↔ Tight M H A B := by
  have af := M.ground_finite.subset ha.subset_ground
  have bf := M.ground_finite.subset hb.subset_ground
  have h := split_card A B H af bf
  have hs : (A ∪ B) \ H ⊆ M.E \ H :=
    fun _ hx => ⟨union_subset ha.subset_ground hb.subset_ground hx.1,hx.2⟩
  have hout := ncard_le_ncard hs M.ground_finite.sdiff
  have hi := ncard_union_le (A ∩ H) (B ∩ H)
  have h₁ : (A ∩ H).ncard ≤ rankN M H :=
    rank_bound (ha.indep.subset inter_subset_left) inter_subset_right
  have h₂ : (B ∩ H).ncard ≤ rankN M H :=
    rank_bound (hb.indep.subset inter_subset_left) inter_subset_right
  rw [diam_iff_bound ho ha hb]
  unfold unionBound Tight
  rw [← ncard_union_eq_iff (af.inter_of_left H) (bf.inter_of_left H)]
  constructor
  · intro he
    refine ⟨by omega,by omega,by omega,?_⟩
    have heq := eq_of_subset_of_ncard_le hs (by omega) M.ground_finite.sdiff
    exact heq ▸ (show ((A ∪ B) \ H) ⊆ A ∪ B from sdiff_subset)
  · rintro ⟨_,_,_,hc⟩
    have hh : M.E \ H ⊆ (A ∪ B) \ H := fun _ hx => ⟨hc hx,hx.2⟩
    have hl := ncard_le_ncard hh (af.union bf).sdiff
    omega

end MatroidPaper

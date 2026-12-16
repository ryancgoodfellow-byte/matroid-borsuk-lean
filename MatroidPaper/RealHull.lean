import MatroidPaper.Partitions
import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace MatroidPaper.LMR
open Set Hull Polytope
variable {ι α : Type*}

private theorem weighted (P : ι → α → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {C : Set (α → ℝ)} (ne : C.Nonempty) (h : Convex ℝ C) (sub : ∀ i, P i ∈ C)
    (s : Finset ι) :
    ∃ y ∈ C, ∀ x, ∑ i ∈ s, w i * P i x = (∑ i ∈ s, w i) * y x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨y,hy⟩ := ne
    exact ⟨y,hy,fun x => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy,ey⟩ := ih
    let b := ∑ j ∈ s, w j
    have hb : 0 ≤ b := Finset.sum_nonneg (fun j _ => hw j)
    have ha := hw i
    by_cases hz : w i + b = 0
    · have za : w i = 0 := by linarith
      refine ⟨y,hy,fun x => ?_⟩
      rw [Finset.sum_insert hi,Finset.sum_insert hi,ey,za,zero_mul,zero_add,zero_add]
    have ht : 0 ≤ w i + b := add_nonneg ha hb
    have mem := h (sub i) hy (div_nonneg ha ht) (div_nonneg hb ht)
      (by rw [← add_div,div_self hz])
    refine ⟨_,mem,fun x => ?_⟩
    rw [Finset.sum_insert hi,Finset.sum_insert hi,ey,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul]
    change w i * P i x + b * y x =
      (w i + b) * (w i / (w i + b) * P i x + b / (w i + b) * y x)
    rw [mul_add,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hz,mul_div_cancel₀ _ hz]

theorem hull_eq [Fintype ι] [Nonempty ι] (P : ι → α → ℝ) :
    hullPoints P = convexHull ℝ (range P) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    apply mem_convexHull_iff.mpr
    intro C sub hc
    have inside : ∀ i, P i ∈ C := fun i => sub (mem_range_self i)
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨y,hy,eq⟩ := weighted P p.w p.nonneg ⟨_,inside i⟩ hc inside Finset.univ
    have same : mean P p = y := funext fun e => (eq e).trans (by rw [p.total,one_mul])
    exact same.symm ▸ hy
  · apply convexHull_min
    · rintro _ ⟨i,rfl⟩
      exact vertex_mem P i
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ a b ha hb hab
    let r : Weights ι ℝ :=
      ⟨fun i => a * p.w i + b * q.w i,
        fun i => add_nonneg (mul_nonneg ha (p.nonneg i)) (mul_nonneg hb (q.nonneg i)), by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
          p.total,q.total,mul_one,mul_one,hab]⟩
    refine ⟨r,?_⟩
    funext x
    simp only [r,mean,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      Finset.sum_add_distrib,Finset.mul_sum]

variable [Fintype α] {M : Matroid α}
attribute [local instance] vertexFintype vertexNonempty

theorem poly_eq (M : Matroid α) :
    poly M = convexHull ℝ (range (vertex M)) := hull_eq _

noncomputable def distances (S : Set (α → ℝ)) : Set ℝ :=
  {d | ∃ x ∈ S, ∃ y ∈ S, sqDist x y = d}

noncomputable def diam2 (S : Set (α → ℝ)) : ℝ := sSup (distances S)

theorem attained (M : Matroid α) : IsGreatest (distances (poly M)) (diam2 (poly M)) := by
  obtain ⟨A,B,hab⟩ := maximum M
  have ub (P Q : Bases M) : sqDist (vertex M P) (vertex M Q) ≤ (distSq A.val B.val : ℝ) := by
    rw [incidence_distance]
    exact Nat.cast_le.mpr (hab.2.2 _ _ P.property Q.property)
  obtain ⟨bound,⟨x,y,eq⟩⟩ := diameter_attained (vertex M) ub ⟨A,B,incidence_distance A B⟩
  have maxD : IsGreatest (distances (poly M)) (distSq A.val B.val : ℝ) := by
    refine ⟨⟨_,x.property,_,y.property,eq⟩,?_⟩
    rintro _ ⟨u,hu,v,hv,rfl⟩
    exact bound ⟨u,hu⟩ ⟨v,hv⟩
  rw [diam2,maxD.csSup_eq]
  exact maxD

def Split (M : Matroid α) (k : ℕ) : Prop :=
  ∃ P : Set (Set (α → ℝ)), P.Finite ∧ P.ncard ≤ k ∧
    (∀ x ∈ poly M, ∃! S, S ∈ P ∧ x ∈ S) ∧
    ∀ S ∈ P, S.Nonempty ∧ S ⊆ poly M ∧ diam2 S < diam2 (poly M)

theorem split_iff (M : Matroid α) (k : ℕ) : Split M k ↔ Partition M k := by
  classical
  rw [partition_iff]
  have ma := attained M
  constructor
  · rintro ⟨P,hf,le,each,strict⟩
    let _ := hf.fintype
    obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥P ≤ Fintype.card (Fin k) by
        rw [Set.fintypeCard_eq_ncard, Fintype.card_fin]
        exact le)
    have belongs (A : Bases M) : vertex M A ∈ poly M := vertex_mem _ _
    let pick (A : Bases M) := each _ (belongs A)
    let p (A : Bases M) : ↥P := ⟨(pick A).choose,(pick A).choose_spec.1.1⟩
    have mem (A : Bases M) : vertex M A ∈ (p A).val := (pick A).choose_spec.1.2
    refine ⟨fun A => i (p A),fun A B hd eq => ?_⟩
    have same : p A = p B := i.injective eq
    obtain ⟨_,sub,lt⟩ := strict _ (p B).property
    have bd : BddAbove (distances (p B).val) := by
      refine ⟨diam2 (poly M),?_⟩
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact ma.2 ⟨x,sub hx,y,sub hy,rfl⟩
    have pair : sqDist (vertex M A) (vertex M B) ∈ distances (p B).val :=
      ⟨_,same ▸ mem A,_,mem B,rfl⟩
    apply ((le_csSup bd pair).trans_lt lt).not_ge
    obtain ⟨bound,_⟩ := diameter_attained (vertex M)
      (d := (distSq A.val B.val : ℝ))
      (fun U V => by rw [incidence_distance]; exact Nat.cast_le.mpr (hd.2.2 _ _ U.property V.property))
      ⟨A,B,incidence_distance A B⟩
    obtain ⟨x,hx,y,hy,he⟩ := ma.1
    rw [incidence_distance,← he]
    exact bound ⟨x,hx⟩ ⟨y,hy⟩
  · intro co
    obtain ⟨c,r,⟨x,y,lt⟩,upper⟩ := (smaller_iff M k).mpr co
    let cell (i : Fin k) := {z | ∃ hz : z ∈ poly M, c ⟨z,hz⟩ = i}
    have hf := Set.toFinite (range c)
    have le : (cell '' range c).ncard ≤ k := by
      refine (Set.ncard_image_le hf).trans ?_
      simpa using Set.ncard_le_ncard (Set.subset_univ (range c))
    refine ⟨_,hf.image cell,le,fun z hz => ?_,?_⟩
    · let w : ↥(poly M) := ⟨z,hz⟩
      refine ⟨cell (c w),⟨⟨_,⟨w,rfl⟩,rfl⟩,hz,rfl⟩,?_⟩
      rintro _ ⟨⟨i,_,rfl⟩,_,hc⟩
      exact congrArg cell hc.symm
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    have ne : (cell (c w)).Nonempty := ⟨_,w.property,rfl⟩
    refine ⟨ne,fun _ h => h.choose, lt_of_le_of_lt (csSup_le ?_ ?_)
      (lt.trans_le (ma.2 ⟨_,x.property,_,y.property,rfl⟩))⟩
    · exact ⟨_,_,ne.some_mem,_,ne.some_mem,rfl⟩
    · rintro _ ⟨a,⟨ha,ea⟩,b,⟨hb,eb⟩,rfl⟩
      exact upper ⟨a,ha⟩ ⟨b,hb⟩ (ea.trans eb.symm)

theorem geometric_bound (M : Matroid α) (two : TwoBases M) :
    Split M (Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (range (vertex M)))) + 1) := by
  rw [← poly_eq,split_iff,partition_iff,← smaller_iff]
  exact borsuk_dimension_bound M two

end MatroidPaper.LMR

import MatroidPaper.Tucker
import MatroidPaper.Bins
import MatroidPaper.Deletion
import MatroidPaper.Reflection

/-! The two-bin obstruction, and the unconditional graph coloring theorem for
q = 2. No genus or topological obstruction is a hypothesis. -/
namespace MatroidPaper
open Parity
variable {α : Type*}

def shore (s : List (Signed α)) (b : Bool) : Set α := {x | (x,b) ∈ s}

lemma shore_flip (s : List (Signed α)) (b : Bool) :
    shore (s.map Parity.flip) b = shore s (!b) := by
  ext x
  change ((x,b) ∈ s.map Parity.flip) ↔ (x,!b) ∈ s
  constructor
  · intro h
    obtain ⟨⟨y,c⟩,hy,eq⟩ := List.mem_map.mp h
    have e := congrArg Parity.flip eq
    simp [Parity.flip] at e
    exact (show (y,c) = (x,!b) from Prod.ext e.1 e.2) ▸ hy
  · exact fun h => List.mem_map.mpr ⟨(x,!b),h,by simp [Parity.flip]⟩

lemma shore_good {E : Set α} {s : List (Signed α)} (h : admissible E s) :
    Bins.Good E (shore s true) (shore s false) := by
  refine ⟨fun x hx => h.1.1 (x,true) hx, fun x hx => h.1.1 (x,false) hx,?_,?_⟩
  · exact Set.disjoint_left.mpr fun x hx hy =>
      (by decide : true ≠ false) (h.1.2 (x,true) hx (x,false) hy rfl)
  · obtain ⟨⟨x,b⟩,hx⟩ := List.exists_mem_of_ne_nil s h.2
    cases b
    · exact ⟨x,Or.inr hx⟩
    · exact ⟨x,Or.inl hx⟩

theorem bins_tucker {E : Set α} {m : ℕ} (he : E.Finite) (h : Bins.Labeling E m) :
    E.ncard ≤ m := by
  obtain ⟨L,hb,hs,hc⟩ := h
  refine tucker he ⟨fun s => L (shore s true) (shore s false),fun _ hv => hb _ _ (shore_good hv),
    ?_,?_⟩
  · intro u hu
    simpa only [shore_flip,Bool.not_true,Bool.not_false,Parity.flip] using hs _ _ (shore_good hu)
  · intro u v hu hv huv
    exact hc _ _ _ _ (shore_good hu) (shore_good hv)
      (fun _ hx => huv hx) (fun _ hx => huv hx)

section Graph
open Deletion
variable [Finite α] {M : Matroid α} {D : ℤ} {k : ℕ}

omit [Finite α] in
lemma score_two (M : Matroid α) (F : Set α) : deficiency M 2 F = Gap.score M F := by
  simp [deficiency,Gap.score,rk]

lemma rank_lt_iff (M : Matroid α) (F : Set α) :
    rk M F < rank M ↔ M.eRk F < M.eRank := by
  have hr : (rank M : ℕ∞) = M.eRank := ENat.natCast_toNat (M.eRank_ne_top_iff.mpr inferInstance)
  have hf : (rk M F : ℕ∞) = M.eRk F := ENat.natCast_toNat (M.isRkFinite_set F).eRk_lt_top.ne
  rw [← hr,← hf,Nat.cast_lt]

lemma rank_pos (M : Matroid α) [M.RankPos] : 0 < rank M := by
  have h := M.one_le_eRank
  rw [← show (rank M : ℕ∞) = M.eRank from
    ENat.natCast_toNat (M.eRank_ne_top_iff.mpr inferInstance), ← Nat.cast_one, Nat.cast_le] at h
  exact h

theorem disjoint_lower [M.RankPos] (hd : IsGreatest (deficiency M 2 '' deficient M) D)
    (h : DisjColorable M k) : 1 + deletionNumber M 2 D ≤ k := by
  have hp := rank_pos M
  have hz : 0 ≤ D := by
    have he : ∅ ∈ deficient M :=
      ⟨Set.empty_subset _,by simpa only [rk,Matroid.eRk_empty,ENat.toNat_zero] using hp⟩
    simpa [deficiency,rk] using hd.2 (Set.mem_image_of_mem _ he)
  have bound : Levels.Bound M D.toNat := by
    intro F hf hr
    rw [Int.toNat_of_nonneg hz,← score_two]
    exact hd.2 ⟨F,⟨hf,(rank_lt_iff M F).mpr hr⟩,rfl⟩
  obtain ⟨color,proper⟩ := h
  have low := bins_tucker M.ground_finite (Bins.labeling_of_coloring bound color proper)
  obtain ⟨A,ha⟩ := M.exists_isBase
  have nz := (color ⟨A,ha⟩).isLt
  unfold deletionNumber rank at *
  omega

omit [Finite α] in
theorem packing_two_iff [M.RankPos] :
    Packing.Colorable (bases M) 2 k ↔ DisjColorable M k := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f,?_⟩
    intro A B hd he
    have ne : A ≠ B := by
      rintro rfl
      obtain ⟨x,hx⟩ := A.property.nonempty
      exact Set.disjoint_left.mp hd hx hx
    let P : Fin 2 → bases M := fun i => if i.val = 0 then A else B
    have edge : Packing.IsPacking (bases M) P := by
      have cases₂ (i : Fin 2) : i = 0 ∨ i = 1 := by omega
      constructor
      · intro i j
        rcases cases₂ i with rfl|rfl <;> rcases cases₂ j with rfl|rfl
        · exact fun _ => rfl
        · exact fun eq => (ne eq).elim
        · exact fun eq => (ne eq.symm).elim
        · exact fun _ => rfl
      · intro i j hn
        rcases cases₂ i with rfl|rfl <;> rcases cases₂ j with rfl|rfl
        · exact (hn rfl).elim
        · exact hd
        · exact hd.symm
        · exact (hn rfl).elim
    apply hf P edge (f B)
    intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact he
    · rfl
  · rintro ⟨f,hf⟩
    refine ⟨f,?_⟩
    intro P edge c mono
    exact hf (P 0) (P 1) (edge.2 0 1 (by decide)) ((mono 0).trans (mono 1).symm)

/-- For two bins this is exact even if there is no packing. -/
theorem exact_two (M : Matroid α) [M.RankPos] :
    ∃ D, IsGreatest (deficiency M 2 '' deficient M) D ∧
      IsLeast (hitSizes M 2) (deletionNumber M 2 D) ∧
      IsLeast {n | DisjColorable M n} (1 + deletionNumber M 2 D) := by
  obtain ⟨D,hd,hit,col⟩ := deletion_formula M (q := 2) (by decide)
  refine ⟨D,hd,hit,packing_two_iff.mp ?_, fun _ h => disjoint_lower hd h⟩
  simpa only [show 2 - 1 = (1:ℕ) by decide,ceilDiv_one] using col
end Graph

end MatroidPaper

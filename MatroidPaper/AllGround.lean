import MatroidPaper.Ground
import MatroidPaper.Unordered

/-! The prime-power result for arbitrary finite ground, including matroids
represented in an infinite ambient type. -/
namespace MatroidPaper.LMR
open Set Deletion Packing
variable {α : Type*} {M : Matroid α} {q k : ℕ}

def push (A : ↥(bases (onE M))) : ↥(bases M) :=
  ⟨_,(onE_base A.val).mp A.property⟩

theorem push_injective (M : Matroid α) : Function.Injective (push (M := M)) := by
  intro A B eq
  exact Subtype.ext ((image_injective.mpr Subtype.val_injective) (congrArg Subtype.val eq))

theorem pull_color (h : Packing.Colorable (bases M) q k) :
    Packing.Colorable (bases (onE M)) q k := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun A => c (push A),fun P hp => hc (fun i => push (P i))
    ⟨(push_injective M).comp hp.1,?_⟩⟩
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro x ⟨y,hy,rfl⟩ ⟨z,hz,eq⟩
  have same : z = y := Subtype.ext eq
  subst z
  exact Set.disjoint_left.mp (hp.2 i j ne) hy hz

def pull (A : ↥(bases M)) : ↥(bases (onE M)) :=
  ⟨Subtype.val ⁻¹' A.val, (onE_base _).mpr (by
    have sub : A.val ⊆ range (Subtype.val : M.E → α) :=
      fun x hx => ⟨⟨x,(show M.IsBase A.val from A.property).subset_ground hx⟩,rfl⟩
    rw [image_preimage_eq_of_subset sub]
    exact A.property)⟩

theorem push_pull (A : ↥(bases M)) : push (pull A) = A := by
  apply Subtype.ext
  exact image_preimage_eq_of_subset fun x hx =>
    ⟨⟨x,(show M.IsBase A.val from A.property).subset_ground hx⟩,rfl⟩

theorem push_hit (h : k ∈ hitSizes (onE M) q) : k ∈ hitSizes M q := by
  obtain ⟨C,_,hit,rfl⟩ := h
  let e : ↥M.E ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨C.map e,?_,?_,Finset.card_map e⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  intro P hp
  have pack : IsPacking (bases (onE M)) (fun i => pull (P i)) :=
    ⟨(Function.LeftInverse.injective (push_pull (M := M))).comp hp.1,
      fun i j ne => Set.disjoint_left.mpr fun x hx hy =>
        Set.disjoint_left.mp (hp.2 i j ne) (show x.val ∈ (P i).val from hx) hy⟩
  obtain ⟨i,x,hx⟩ := hit _ pack
  exact ⟨i,⟨x.val.val,Finset.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩,hx⟩

theorem all_ground_coloring (M : Matroid α) [M.Finite] [M.RankPos] {p a : ℕ}
    (hp : p.Prime) (ha : 0 < a) (eq : q = p ^ a) :
    ∃ L : ℕ,
      IsLeast {n | ∃ C : Finset α, (C : Set α) ⊆ M.E ∧
        (∀ H, Unordered.Edge M q H → ((C : Set α) ∩ Unordered.support H).Nonempty) ∧
        C.card = n} L ∧ IsLeast {k | Unordered.Colorable M q k} (1 + L ⌈/⌉ (q - 1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Finite ↥M.E := M.ground_finite
  let _ : (onE M).RankPos := by
    rw [Matroid.rankPos_iff,onE_base,image_empty]
    rw [← Matroid.rankPos_iff]
    infer_instance
  have hq : 2 ≤ q := eq.symm ▸ one_lt_pow₀ hp.one_lt ha.ne'
  obtain ⟨d,_,hit,upper⟩ := deletion_formula M hq
  obtain ⟨d',_,hit',lower⟩ := PrimeColor.exact_coloring (onE M) ha eq
  refine ⟨deletionNumber M q d,?_,⟨Unordered.colorable_iff.mp upper,?_⟩⟩
  · simpa only [hitSizes, Unordered.hits_iff] using hit
  intro k h
  have le := hit.2 (push_hit hit'.1)
  apply le_trans _ (lower.2 (pull_color (Unordered.colorable_iff.mpr h)))
  apply Nat.add_le_add_left
  have pos : 0 < q - 1 := by omega
  exact (ceilDiv_le_iff_le_mul pos).mpr
    (le.trans ((ceilDiv_le_iff_le_mul pos).mp le_rfl))

end MatroidPaper.LMR

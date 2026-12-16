import MatroidPaper.Exact
import MatroidPaper.Hull

/-! Borsuk numbers for the actual convex hulls in real coordinates. The
partition is a map on points, not on representations of points. A strict
uniform bound for each of finitely many classes is equivalent to one common
strict bound. An attained larger distance witnesses strictness. -/
namespace MatroidPaper.Polytope
open Set Hull
open scoped symmDiff
open Classical
noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]
local instance vertexFintype (M : Matroid α) : Fintype (Bases M) := Fintype.ofFinite _
local instance vertexNonempty (M : Matroid α) : Nonempty (Bases M) :=
  ⟨⟨M.exists_isBase.choose,M.exists_isBase.choose_spec⟩⟩

def support {M : Matroid α} (A : Bases M) : Finset α := (Set.toFinite A.val).toFinset
def vertex (M : Matroid α) (A : Bases M) : α → ℝ := scaled (fun _ => 1) (support A)
def poly (M : Matroid α) : Set (α → ℝ) := hullPoints (vertex M)

/-- There is a pair of points strictly farther apart than the *uniform*
squared-distance bound in each part. No regularity is imposed on the parts. -/
def Smaller (M : Matroid α) (k : ℕ) : Prop :=
  ∃ c : poly M → Fin k, ∃ r : ℝ, (∃ x y : poly M, r < sqDist x.val y.val) ∧
    ∀ x y, c x = c y → sqDist x.val y.val ≤ r

def borsuk (M : Matroid α) : ℕ∞ :=
  ⨅ n : {k : ℕ // Smaller M k}, (n.val : ℕ∞)

variable {M : Matroid α}

lemma dist_support (A B : Bases M) :
    (support A ∆ support B).card = distSq A.val B.val := by
  have he : (↑(support A ∆ support B) : Set α) =
      (A.val \ B.val) ∪ (B.val \ A.val) := by
    ext x
    simp [support,Set.mem_symmDiff]
  rw [← Set.ncard_coe_finset,he,distSq]

theorem incidence_distance (A B : Bases M) :
    sqDist (vertex M A) (vertex M B) = (distSq A.val B.val : ℝ) := by
  rw [vertex,vertex,sqDist_incidence,dist_support]

theorem maximum (M : Matroid α) :
    ∃ A B : Bases M, Diam M A.val B.val := by
  obtain ⟨H,A,B,_,ha,hb,eq⟩ := union_witness M
  exact ⟨⟨A,ha⟩,⟨B,hb⟩,(diam_iff_max_union ha hb).mpr
    (fun _ _ hp hq => (weak_union hp hq H).trans_eq eq.symm)⟩

theorem smaller_iff (M : Matroid α) (k : ℕ) : Smaller M k ↔ Colorable M k := by
  obtain ⟨A,B,hab⟩ := maximum M
  let d := distSq A.val B.val
  have bound (P Q : Bases M) : distSq P.val Q.val ≤ d := hab.2.2 _ _ P.property Q.property
  have hall (P Q : Bases M) : sqDist (vertex M P) (vertex M Q) ≤ (d : ℝ) := by
    rw [incidence_distance]
    exact Nat.cast_le.mpr (bound _ _)
  obtain ⟨hull,attain⟩ := diameter_attained (vertex M) hall ⟨A,B,incidence_distance A B⟩
  constructor
  · rintro ⟨c,r,⟨x,y,hxy⟩,same⟩
    refine ⟨fun i => c ⟨_,vertex_mem (vertex M) i⟩,?_⟩
    intro i j hij he
    have hs : sqDist (vertex M i) (vertex M j) ≤ r :=
      same ⟨_,vertex_mem _ i⟩ ⟨_,vertex_mem _ j⟩ he
    rw [incidence_distance] at hs
    have hg : (d : ℝ) ≤ (distSq i.val j.val : ℝ) :=
      Nat.cast_le.mpr (hij.2.2 _ _ A.property B.property)
    exact hxy.not_ge ((hull x y).trans (hg.trans hs))
  · rintro ⟨c,hc⟩
    have hd : 0 < d := by
      by_contra hz
      have haa : Diam M A.val A.val := by
        refine ⟨A.property,A.property,fun P Q hp hq => ?_⟩
        have hu := bound ⟨P,hp⟩ ⟨Q,hq⟩
        change distSq P Q ≤ d at hu
        omega
      exact hc A A haa rfl
    have graph : graphColorable (fun i j => sqDist (vertex M i) (vertex M j)) (d : ℝ) k := by
      refine ⟨c,fun i j he => hc i j ⟨i.property,j.property,?_⟩⟩
      change sqDist (vertex M i) (vertex M j) = (d : ℝ) at he
      rw [incidence_distance,Nat.cast_inj] at he
      intro P Q hp hq
      exact (hab.2.2 P Q hp hq).trans_eq he.symm
    obtain ⟨f,r,hr,hf⟩ := (colorable_iff (vertex M) _ k hall (Nat.cast_pos.mpr hd)).mp graph
    obtain ⟨x,y,hxy⟩ := attain
    exact ⟨f,r,⟨x,y,hr.trans_eq hxy.symm⟩,hf⟩

theorem borsuk_eq (M : Matroid α) : borsuk M = diameterNumber M := by
  have eq : Smaller M = Colorable M := funext fun k => propext (smaller_iff M k)
  unfold borsuk diameterNumber
  rw [eq]

theorem conjecture_7_1_hull (M : Matroid α) (two : TwoBases M) :
    Smaller M (M.E.ncard - (components M).ncard + 1) :=
  (smaller_iff M _).mpr (conjecture_7_1 M two)

theorem exact_hull (two : TwoBases M) :
    ∃ H X, Gap.CyclicFlat M H ∧ Gap.CyclicFlat M X ∧ X ≠ H ∧
      (∀ Y, Y ⊆ M.E → Gap.score M Y ≤ Gap.score M H) ∧
      (∀ Y, Gap.CyclicFlat M Y → Y ≠ H → Gap.score M Y ≤ Gap.score M X) ∧
      IsLeast {n | Smaller M n} (2 + (Gap.score M H - Gap.score M X).toNat) := by
  simpa only [smaller_iff] using two_highest_scores two

theorem borsuk_formula (M : Matroid α) : borsuk M = Gap.formula M :=
  (borsuk_eq M).trans (number_eq_formula M)

theorem question_7_2_hull (M : Matroid α) (N : Matroid β) :
    borsuk (M.sum N) = min (borsuk M) (borsuk N) := by
  simp only [borsuk_eq,question_7_2]

end
end MatroidPaper.Polytope

import MatroidPaper.Thesis
import MatroidPaper.RealHull
import MatroidPaper.ScoreTransport
import MatroidPaper.AllGround
import MatroidPaper.Converse
import Lean.Util.CollectAxioms
set_option pp.funBinderTypes true
#check MatroidPaper.conjecture_7_1_explicit
#print axioms MatroidPaper.conjecture_7_1_explicit
#check MatroidPaper.union_witness
#print axioms MatroidPaper.union_witness
#check MatroidPaper.diam_iff_tight
#print axioms MatroidPaper.diam_iff_tight
#check MatroidPaper.reflected_packed
#print axioms MatroidPaper.reflected_packed
#check MatroidPaper.colorable_iff_reflected
#print axioms MatroidPaper.colorable_iff_reflected
#check MatroidPaper.Deletion.deletion_formula
#print axioms MatroidPaper.Deletion.deletion_formula
#check MatroidPaper.Packing.colorable_of_hits
#print axioms MatroidPaper.Packing.colorable_of_hits
#check MatroidPaper.exact_two
#print axioms MatroidPaper.exact_two
#check MatroidPaper.disjoint_exact
#print axioms MatroidPaper.disjoint_exact
#check MatroidPaper.Gap.formula_sum
#print axioms MatroidPaper.Gap.formula_sum
#check MatroidPaper.two_highest_scores
#print axioms MatroidPaper.two_highest_scores
#check MatroidPaper.number_eq_formula
#print axioms MatroidPaper.number_eq_formula
#check MatroidPaper.question_7_2
#print axioms MatroidPaper.question_7_2
#check Cslib.Algorithms.Lean.Matroid.exists_isUnionIndep_card_eq
#print axioms Cslib.Algorithms.Lean.Matroid.exists_isUnionIndep_card_eq
#check Cslib.Algorithms.Lean.Matroid.matroidUnion_eRk_eq_iInf
#print axioms Cslib.Algorithms.Lean.Matroid.matroidUnion_eRk_eq_iInf
#check Cslib.Algorithms.Lean.Matroid.exists_disjoint_isBase_iff
#print axioms Cslib.Algorithms.Lean.Matroid.exists_disjoint_isBase_iff
#check MatroidPaper.PP.genus
#print axioms MatroidPaper.PP.genus
#check MatroidPaper.PrimeColor.obstruction
#print axioms MatroidPaper.PrimeColor.obstruction
#check MatroidPaper.PrimeColor.mixed_target
#print axioms MatroidPaper.PrimeColor.mixed_target
#check MatroidPaper.PrimeColor.exact_coloring
#print axioms MatroidPaper.PrimeColor.exact_coloring
#check MatroidPaper.Converse.mixed_target_iff
#print axioms MatroidPaper.Converse.mixed_target_iff
#check MatroidPaper.mem_components_iff_minimal
#print axioms MatroidPaper.mem_components_iff_minimal
#check MatroidPaper.isSummand_iff_base_union
#print axioms MatroidPaper.isSummand_iff_base_union
#check MatroidPaper.LMR.partition_iff
#print axioms MatroidPaper.LMR.partition_iff
#check MatroidPaper.LMR.f_eq
#print axioms MatroidPaper.LMR.f_eq
#check MatroidPaper.LMR.conjecture
#print axioms MatroidPaper.LMR.conjecture
#check MatroidPaper.LMR.singleton
#print axioms MatroidPaper.LMR.singleton
#check MatroidPaper.LMR.sum_f
#print axioms MatroidPaper.LMR.sum_f
#check MatroidPaper.LMR.no_strict
#print axioms MatroidPaper.LMR.no_strict
#check MatroidPaper.LMR.literal_scores_finite
#print axioms MatroidPaper.LMR.literal_scores_finite
#check MatroidPaper.Thesis.question_4
#print axioms MatroidPaper.Thesis.question_4
#check MatroidPaper.Unordered.exact_coloring
#print axioms MatroidPaper.Unordered.exact_coloring
#check MatroidPaper.LMR.all_ground_coloring
#print axioms MatroidPaper.LMR.all_ground_coloring
#check MatroidPaper.LMR.poly_eq
#print axioms MatroidPaper.LMR.poly_eq
#check MatroidPaper.LMR.split_iff
#print axioms MatroidPaper.LMR.split_iff
#check MatroidPaper.LMR.geometric_bound
#print axioms MatroidPaper.LMR.geometric_bound

open Lean in
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut proofCount : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if `MatroidPaper |>.isPrefixOf mod then
      modules := modules + 1
      let mut c : Nat := 0
      for info in data.constants do
        let axs ← collectAxioms info.name
        for ax in axs do
          unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {info.name}"
        if info.isAxiom then throwError "Local axiom {info.name}"
        if info.isTheorem then
          c := c + 1
          proofCount := proofCount + 1
        total := total + 1
      logInfo m!"AXIOM SCAN {mod} declarations {data.constants.size} theorem constants {c}"
  if modules == 0 then throwError "No project declarations found"
  logInfo m!"AXIOM SCAN OK modules {modules} declarations {total} theorem constants {proofCount}"

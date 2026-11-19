import Renyi1.Corollaries
import Renyi1.Endpoint
import Lean.Util.CollectAxioms

/-! The default build prints the axioms of the main steps and fails if any
theorem in the project's namespace depends on an axiom outside the three
standard foundational axioms listed below. -/

#print axioms Renyi1.mixedCAR
#print axioms Renyi1.annihCAR
#print axioms Renyi1.creationCAR
#print axioms Renyi1.oneBody_sub_sq_psd
#print axioms Renyi1.pauli_row
#print axioms Renyi1.projected_oneBody
#print axioms Renyi1.purification_gram
#print axioms Renyi1.density_posSemidef
#print axioms Renyi1.root_sq
#print axioms Renyi1.traceNorm_eq_trace_sqrt
#print axioms Renyi1.gramSandwich
#print axioms Renyi1.F_eq_recordSum
#print axioms Renyi1.gram_lower
#print axioms Renyi1.gram_upper
#print axioms Renyi1.localErasureHermitian
#print axioms Renyi1.localErasure
#print axioms Renyi1.rowQ_cons_le
#print axioms Renyi1.commonMask_finset
#print axioms Renyi1.physical_mask
#print axioms Renyi1.optimize_mask
#print axioms Renyi1.unconditional_fourth
#print axioms Renyi1.F_project_le
#print axioms Renyi1.conditional_row_norm
#print axioms Renyi1.conditional_fourth
#print axioms Renyi1.F_le_affinity
#print axioms Renyi1.P_le_affinity
#print axioms Renyi1.jointZero_eq_sum
#print axioms Renyi1.jointOne_eq_sum
#print axioms Renyi1.affinity_le_sd
#print axioms Renyi1.hoppingTrace_gram
#print axioms Renyi1.P_posSemidef
#print axioms Renyi1.P_symmetric
#print axioms Renyi1.P_trace_real
#print axioms Renyi1.P_nonneg
#print axioms Renyi1.P_diag_le
#print axioms Renyi1.expect_sq_le_P
#print axioms Renyi1.F_sq_le_P
#print axioms Renyi1.P_le_F
#print axioms Renyi1.theorem_one
#print axioms Renyi1.row_norm_g
#print axioms Renyi1.mean_correlation
#print axioms Renyi1.count_correlations
#print axioms Renyi1.spectral_bound
#print axioms Renyi1.no_LRO

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, ci) in env.constants.toList do
    if (`Renyi1).isPrefixOf name then
      if ci.isAxiom then throwError "Unexpected axiom declaration {name}"
      if ci.isTheorem then
        let axioms ← Lean.collectAxioms name
        for a in axioms do
          unless allowed.contains a do
            throwError "{name} depends on an unexpected axiom: {a}"
        count := count + 1
  if count == 0 then throwError "Found no Renyi1 theorems to audit"
  logInfo m!"Checked the axiom whitelist for {count} Renyi1 theorems."

#check Renyi1.conditional_fourth
#check Renyi1.spectral_bound
#check Renyi1.no_LRO

import Lean
import DiagTest.Basic
import DiagTest.Combination
import DiagTest.Sequential
import DiagTest.Threshold
import DiagTest.Witnesses

/-!
# Axiom audit

Every theorem declared with `theorem` in the four main files is listed below (36 in
`Basic.lean`, 23 in `Combination.lean`, 12 in `Sequential.lean`, 18 in `Threshold.lean`:
89 theorems). Not listed are the three private helper lemmas, which are covered through the
theorems that use them, and the 9 theorems that Lean generates for the structure `Table2` (see
below), which the check at the end covers.
Each may depend only on `propext`, `Classical.choice` and `Quot.sound`, the standard axioms used
throughout Mathlib. Any other axiom is rejected (the build fails) if a checked declaration depends
on it, in particular `sorryAx` (an unfinished proof), the auxiliary axioms that `native_decide`
adds, `Lean.ofReduceBool`, and any axiom declared by the library. The check is on dependencies:
an axiom declaration that no checked declaration uses would not be reported.

The check at the end goes through the environment instead of this list: it collects every
theorem and definition of the main modules and of `DiagTest.Witnesses` (skipping internal names,
including private lemmas, and equation lemmas), makes the build fail if any of them uses another
axiom, and also checks the theorem counts (98 main, 22 witness). The count of the main
modules is the 89 theorems listed here plus 9 that Lean generates for the structure `Table2`
(the five `Prop` fields `h11`, `h10`, `h01`, `h00`, `sum_eq`, and `mk.inj`, `mk.injEq`,
`mk.congr_simp`, `mk.sizeOf_spec`).
-/

open DiagTest


/-! ## DiagTest/Basic.lean (36 theorems) -/
#print axioms DiagTest.ppv_eq_postProb
#print axioms DiagTest.postNeg_eq_postProb
#print axioms DiagTest.npv_eq_postProb
#print axioms DiagTest.postProb_nonneg
#print axioms DiagTest.postProb_le_one
#print axioms DiagTest.one_sub_postProb
#print axioms DiagTest.one_sub_npv
#print axioms DiagTest.oddsToProb_odds
#print axioms DiagTest.odds_oddsToProb
#print axioms DiagTest.odds_lt_odds_iff
#print axioms DiagTest.odds_postProb
#print axioms DiagTest.odds_ppv
#print axioms DiagTest.odds_postNeg
#print axioms DiagTest.postProb_eq_oddsToProb
#print axioms DiagTest.monotoneOn_postProb
#print axioms DiagTest.strictMonoOn_postProb
#print axioms DiagTest.monotoneOn_ppv
#print axioms DiagTest.strictMonoOn_ppv
#print axioms DiagTest.antitoneOn_npv
#print axioms DiagTest.strictAntiOn_npv
#print axioms DiagTest.lt_postProb_iff
#print axioms DiagTest.postProb_lt_iff
#print axioms DiagTest.lt_ppv_iff
#print axioms DiagTest.one_lt_lrPos_iff
#print axioms DiagTest.lt_ppv_iff_one_lt_lrPos
#print axioms DiagTest.postNeg_lt_iff
#print axioms DiagTest.one_sub_lt_npv_iff
#print axioms DiagTest.lrNeg_lt_one_iff
#print axioms DiagTest.ppv_le_odds_mul_lrPos
#print axioms DiagTest.ppv_le_lrPos_mul
#print axioms DiagTest.ppv_counts
#print axioms DiagTest.npv_counts
#print axioms DiagTest.lrPos_mul
#print axioms DiagTest.postProb_postProb
#print axioms DiagTest.ppv_ppv
#print axioms DiagTest.odds_postProb_indep

/-! ## DiagTest/Combination.lean (23 theorems) -/
#print axioms DiagTest.Table2.pA_mem_Icc
#print axioms DiagTest.Table2.pB_mem_Icc
#print axioms DiagTest.Table2.pOr_eq
#print axioms DiagTest.Table2.p00_eq
#print axioms DiagTest.Table2.p00_eq_add_cov
#print axioms DiagTest.Table2.p11_le_min
#print axioms DiagTest.Table2.max_le_p11
#print axioms DiagTest.Table2.pOr_mem_Icc
#print axioms DiagTest.Table2.exists_table_iff
#print axioms DiagTest.Table2.ofEvents_spec
#print axioms DiagTest.serialSens_eq
#print axioms DiagTest.parallelSens_eq
#print axioms DiagTest.serialSpec_eq
#print axioms DiagTest.parallelSpec_eq
#print axioms DiagTest.le_serialSens_iff
#print axioms DiagTest.parallelSens_le_iff
#print axioms DiagTest.serialSens_mem_Icc
#print axioms DiagTest.parallelSens_mem_Icc
#print axioms DiagTest.serialSpec_mem_Icc
#print axioms DiagTest.parallelSpec_mem_Icc
#print axioms DiagTest.exists_parallelSens
#print axioms DiagTest.measureReal_biInter_le
#print axioms DiagTest.one_sub_sum_le_measureReal_biInter

/-! ## DiagTest/Sequential.lean (12 theorems) -/
#print axioms DiagTest.postProb_le_postProb
#print axioms DiagTest.strictMonoOn_postProb_left
#print axioms DiagTest.strictAntiOn_postProb_right
#print axioms DiagTest.postProb_mem_Icc
#print axioms DiagTest.bothPos_mem_Icc
#print axioms DiagTest.exists_bothPos_eq_lower
#print axioms DiagTest.exists_bothPos_eq_upper
#print axioms DiagTest.odds_bothPos_of_indep
#print axioms DiagTest.div_eq_lr_mul_lr_mul
#print axioms DiagTest.jointLR_eq
#print axioms DiagTest.odds_bothPos
#print axioms DiagTest.jointLR_ge

/-! ## DiagTest/Threshold.lean (18 theorems) -/
#print axioms DiagTest.treatThreshold_mem_Ioo
#print axioms DiagTest.euTreat_pos_iff
#print axioms DiagTest.euTreat_neg_iff
#print axioms DiagTest.euTreat_eq_zero_iff
#print axioms DiagTest.treatThreshold_of_odds
#print axioms DiagTest.odds_treatThreshold
#print axioms DiagTest.euTest_pos_iff
#print axioms DiagTest.euTreat_lt_euTest_iff
#print axioms DiagTest.test_useful_iff
#print axioms DiagTest.lowerThreshold_lt_treatThreshold_iff
#print axioms DiagTest.treatThreshold_lt_upperThreshold_iff
#print axioms DiagTest.thresholds_order
#print axioms DiagTest.mul_netBenefit_eq_utility
#print axioms DiagTest.netBenefit_lt_iff
#print axioms DiagTest.netBenefit_treatAll
#print axioms DiagTest.netBenefit_treatNone
#print axioms DiagTest.utility_treatAll_test
#print axioms DiagTest.netBenefit_test_iff

/-! ## Machine check over the whole environment -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let checkModules (mods : List Name) : CommandElabM Nat := do
    let mut n : Nat := 0
    let mut bad : Array (Name × Array Name) := #[]
    for mod in mods do
      let some idx := env.getModuleIdx? mod | throwError m!"module {mod} not found"
      let some data := env.header.moduleData[idx.toNat]? | throwError m!"no data for {mod}"
      for name in data.constNames do
        if name.isInternal then continue
        -- equation lemmas generated for definitions (`ppv.eq_1`, ...) are skipped
        let isEqn : Bool := match name with
          | .str p s => s.startsWith "eq_" && (env.find? p).any (fun c => c matches .defnInfo _)
          | _ => false
        if isEqn then continue
        let some info := env.find? name | continue
        let isThm := info matches .thmInfo _
        let isDef := info matches .defnInfo _
        if !(isThm || isDef) then continue
        if isThm then n := n + 1
        let axs ← liftCoreM (collectAxioms name)
        if axs.any (fun ax => !(allowed.contains ax)) then bad := bad.push (name, axs)
    if !bad.isEmpty then
      throwError m!"declarations with other axioms: {bad}"
    return n
  let nMain ← checkModules [`DiagTest.Basic, `DiagTest.Combination, `DiagTest.Sequential,
    `DiagTest.Threshold]
  if nMain != 98 then
    throwError m!"expected 98 theorems in the main modules, found {nMain}"
  let nWit ← checkModules [`DiagTest.Witnesses]
  if nWit != 22 then
    throwError m!"expected 22 theorems in the witness module, found {nWit}"
  logInfo m!"{nMain} main theorems and {nWit} witness theorems checked: each uses at most propext, Classical.choice, Quot.sound"

module

public import DiagTest.Sequential
public import DiagTest.Threshold

/-!
# Worked examples and non-vacuity witnesses

Main numbers: a test with sensitivity and specificity 90 % (`9/10`), so `LR+ = 9` and
`LR− = 1/9`. Two examples use other values: `ppv_gt_lrPos_mul` (`se = sp = 1/10`) and
`lrPos_one_one` (`se = sp = 1`, the `x / 0 = 0` convention).

* Single test (`Basic`): prevalence 1 % gives `PPV = 1/12` (about 8 %), also from the count
  table `TP = 9, FP = 99, FN = 1, TN = 891`; prevalence 10 % gives `PPV = 1/2`. A test with
  `se = sp = 1/10` shows that `PPV ≤ LR+ · π` can fail when `se + sp < 1`.
* Two tests (`Combination`): with `se₁ = se₂ = 9/10`, the serial sensitivity is `81/100` under
  independence and can be anywhere in `[4/5, 9/10]`; the parallel sensitivity `99/100` and
  `[9/10, 1]`.
* Two positive results (`Sequential`): `π = 1/10`, both tests `se = sp = 9/10`: conditional
  independence 90 %, complete dependence in both groups 50 %, Fréchet bounds `8/17` and `1`,
  both attained.
* Thresholds (`Threshold`): net gain `B = 3`, net loss `H = 1` give the treatment threshold
  `1/4`; with the 90 %/90 % test the testing thresholds are `1/28` and `3/4`.
-/

@[expose] public section

namespace DiagTest.Witnesses

open DiagTest

/-! ## Single test -/

/-- Prevalence 1 %, sensitivity and specificity 90 %: `PPV = 1/12` (about 8 %). -/
theorem ex_ppv_rare : ppv (1 / 100) (9 / 10) (9 / 10) = 1 / 12 := by
  unfold ppv; norm_num

/-- `PPV = 1/12` again, from the count table of 1000 people (prevalence 1 %, sensitivity and
specificity 90 %): `TP = 9`, `FP = 99`, `FN = 1`, `TN = 891`, through `ppv_counts`. -/
theorem ex_ppv_counts : ppv ((9 + 1) / (9 + 99 + 1 + 891)) (9 / (9 + 1)) (891 / (99 + 891))
    = 1 / 12 := by
  rw [ppv_counts (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Prevalence 1 %, sensitivity and specificity 90 %: `NPV = 891/892`. -/
theorem ex_npv_rare : npv (1 / 100) (9 / 10) (9 / 10) = 891 / 892 := by
  unfold npv; norm_num

/-- Prevalence 10 %, sensitivity and specificity 90 %: `PPV = 1/2`, above the `1/12` at
prevalence 1 % (for `se > 0` and `sp < 1` the PPV is strictly increasing in the prevalence on
`[0, 1]`: `strictMonoOn_ppv`). -/
theorem ex_ppv_common : ppv (1 / 10) (9 / 10) (9 / 10) = 1 / 2 := by
  unfold ppv; norm_num

/-- `LR+ = 9` and `LR− = 1/9` for sensitivity and specificity 90 %. -/
theorem ex_lr : lrPos (9 / 10) (9 / 10) = 9 ∧ lrNeg (9 / 10) (9 / 10) = 1 / 9 := by
  unfold lrPos lrNeg; norm_num

/-- Odds form (prevalence 1 %, sensitivity and specificity 90 %): pre-test odds `1/99` times
`LR+ = 9` is `1/11`, the odds of `PPV = 1/12`. -/
theorem ex_odds : odds (1 / 100) * lrPos (9 / 10) (9 / 10) = odds (1 / 12) := by
  unfold odds lrPos; norm_num

/-- `PPV ≤ LR+ · π` can fail without `se + sp ≥ 1`: with `π = 1/2`, `se = sp = 1/10` the PPV is
`1/10` but `LR+ · π = 1/18`. -/
theorem ppv_gt_lrPos_mul : lrPos (1 / 10) (1 / 10) * (1 / 2) < ppv (1 / 2) (1 / 10) (1 / 10) := by
  unfold lrPos ppv; norm_num

/-- Why many `LR+` theorems assume `sp < 1`: for `se = sp = 1`, Lean's `x / 0 = 0` makes
`lrPos 1 1 = 0`, not "infinite". -/
theorem lrPos_one_one : lrPos 1 1 = 0 := by unfold lrPos; norm_num

/-! ## Two tests: serial and parallel rules -/

/-- Diseased, sensitivities 90 % each, independent: cells `81, 9, 9, 1` (per 100). -/
noncomputable def dIndep : Table2 :=
  ⟨81 / 100, 9 / 100, 9 / 100, 1 / 100, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- Diseased, sensitivities 90 % each, completely dependent (the second test copies the first):
cells `90, 0, 0, 10` (per 100). -/
noncomputable def dSame : Table2 :=
  ⟨9 / 10, 0, 0, 1 / 10, by norm_num, le_rfl, le_rfl, by norm_num, by norm_num⟩

/-- Diseased, sensitivities 90 % each, the two tests miss different patients: cells
`80, 10, 10, 0` (per 100). -/
noncomputable def dApart : Table2 :=
  ⟨8 / 10, 1 / 10, 1 / 10, 0, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num⟩

/-- Non-diseased, false-positive rates 10 % each, independent: cells `1, 9, 9, 81` (per 100). -/
noncomputable def nIndep : Table2 :=
  ⟨1 / 100, 9 / 100, 9 / 100, 81 / 100, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- Non-diseased, false-positive rates 10 % each, completely dependent: cells `10, 0, 0, 90`
(per 100). -/
noncomputable def nSame : Table2 :=
  ⟨1 / 10, 0, 0, 9 / 10, by norm_num, le_rfl, le_rfl, by norm_num, by norm_num⟩

/-- Non-diseased, false-positive rates 10 % each, false positives in different patients (never
both positive): cells `0, 10, 10, 80` (per 100). -/
noncomputable def nApart : Table2 :=
  ⟨0, 1 / 10, 1 / 10, 8 / 10, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- All three diseased tables have sensitivities 90 %, all three non-diseased tables
false-positive rates 10 %. -/
theorem ex_marginals :
    dIndep.pA = 9 / 10 ∧ dIndep.pB = 9 / 10 ∧ dSame.pA = 9 / 10 ∧ dSame.pB = 9 / 10 ∧
      dApart.pA = 9 / 10 ∧ dApart.pB = 9 / 10 ∧ nIndep.pA = 1 / 10 ∧ nIndep.pB = 1 / 10 ∧
      nSame.pA = 1 / 10 ∧ nSame.pB = 1 / 10 ∧ nApart.pA = 1 / 10 ∧ nApart.pB = 1 / 10 := by
  simp only [Table2.pA, Table2.pB, dIndep, dSame, dApart, nIndep, nSame, nApart]; norm_num

/-- Two tests with sensitivity 90 % each, serial sensitivity: 81 % (independent, `dIndep`),
90 % (completely dependent, `dSame`), 80 % (missing different patients, `dApart`). -/
theorem ex_serialSens :
    serialSens dIndep = 81 / 100 ∧ serialSens dSame = 9 / 10 ∧ serialSens dApart = 4 / 5 := by
  simp only [serialSens, dIndep, dSame, dApart]; norm_num

/-- Two tests with sensitivity 90 % each, parallel sensitivity: 99 % (independent, `dIndep`),
90 % (completely dependent, `dSame`), 100 % (missing different patients, `dApart`). -/
theorem ex_parallelSens :
    parallelSens dIndep = 99 / 100 ∧ parallelSens dSame = 9 / 10 ∧ parallelSens dApart = 1 := by
  simp only [parallelSens, Table2.pOr, dIndep, dSame, dApart]; norm_num

/-- Covariance in the completely dependent diseased table `dSame` (sensitivities 90 % each):
`9/10 − 81/100 = 9/100 > 0`. -/
theorem ex_cov_dSame : dSame.cov = 9 / 100 := by
  simp only [Table2.cov, Table2.pA, Table2.pB, dSame]; norm_num

/-! ## Two positive results -/

/-- Probability of disease after two positive results, prevalence 10 %, two tests with
sensitivity and specificity 90 % each, conditionally independent (`dIndep`, `nIndep`): 90 %. -/
theorem ex_bothPos_indep : bothPos (1 / 10) dIndep nIndep = 9 / 10 := by
  simp only [bothPos, postProb, dIndep, nIndep]; norm_num

/-- The same setting (prevalence 10 %, two tests with sensitivity and specificity 90 % each,
both positive) with complete dependence in both groups (`dSame`, `nSame`): 50 %. -/
theorem ex_bothPos_same : bothPos (1 / 10) dSame nSame = 1 / 2 := by
  simp only [bothPos, postProb, dSame, nSame]; norm_num

/-- Prevalence 10 %, two tests with sensitivity and specificity 90 % each, both positive: the
lower Fréchet bound is `8/17` (about 47 %), attained by `dApart`, `nSame`. -/
theorem ex_bothPosLower : bothPosLower (1 / 10) (9 / 10) (9 / 10) (1 / 10) (1 / 10) = 8 / 17 ∧
    bothPos (1 / 10) dApart nSame = 8 / 17 := by
  simp only [bothPosLower, bothPos, postProb, dApart, nSame]; norm_num

/-- Prevalence 10 %, two tests with sensitivity and specificity 90 % each, both positive: the
upper Fréchet bound is 100 %, attained by `dSame`, `nApart`. -/
theorem ex_bothPosUpper : bothPosUpper (1 / 10) (9 / 10) (9 / 10) (1 / 10) (1 / 10) = 1 ∧
    bothPos (1 / 10) dSame nApart = 1 := by
  simp only [bothPosUpper, bothPos, postProb, dSame, nApart]; norm_num

/-- For two tests with sensitivity 90 % and false-positive rate 10 % each: the likelihood ratio
of two positive results is 81 under conditional independence, 9 under complete dependence in
both groups, and at least `8` for every pair of tables with these values and
`P(both + | no disease) > 0` (`jointLR_ge`; the bound is attained by `dApart`, `nSame`). -/
theorem ex_jointLR : dIndep.p11 / nIndep.p11 = 81 ∧ dSame.p11 / nSame.p11 = 9 ∧
    dApart.p11 / nSame.p11 = 8 ∧
    max 0 (dIndep.pA + dIndep.pB - 1) / min nIndep.pA nIndep.pB = 8 := by
  simp only [Table2.pA, Table2.pB, dIndep, dSame, dApart, nIndep, nSame]; norm_num

/-! ## Thresholds -/

/-- `B = 3`, `H = 1` (net gain from treating a diseased patient and net loss from treating a
non-diseased patient, compared with not treating, as in `Threshold`): treatment threshold
`1/4`. -/
theorem ex_treatThreshold : treatThreshold 3 1 = 1 / 4 := by
  unfold treatThreshold; norm_num

/-- Testing thresholds for a test with sensitivity and specificity 90 %, net gain `B = 3`, net
loss `H = 1`: `1/28` and `3/4`. -/
theorem ex_testThresholds :
    lowerThreshold (9 / 10) (9 / 10) 3 1 = 1 / 28 ∧ upperThreshold (9 / 10) (9 / 10) 3 1 = 3 / 4 := by
  unfold lowerThreshold upperThreshold; norm_num

/-- Test with sensitivity and specificity 90 %, net gain `B = 3`, net loss `H = 1`: at pre-test
probability 10 % testing and treating the positives is strictly better than both treating
everyone and treating no one. -/
theorem ex_test_useful :
    0 < euTest (1 / 10) (9 / 10) (9 / 10) 3 1 ∧
      euTreat (1 / 10) 3 1 < euTest (1 / 10) (9 / 10) (9 / 10) 3 1 := by
  rw [test_useful_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ex_testThresholds.1, ex_testThresholds.2]
  norm_num

/-- Test with sensitivity and specificity 90 %, net gain `B = 3`, net loss `H = 1`: at pre-test
probability 90 % treating everyone is strictly better than testing and treating the positives. -/
theorem ex_test_not_useful :
    euTest (9 / 10) (9 / 10) (9 / 10) 3 1 < euTreat (9 / 10) 3 1 := by
  unfold euTest euTreat; norm_num

/-- Net benefit at `p_t = 1/4`, prevalence 10 %, test with sensitivity and specificity 90 %:
treat-all `−1/5`, testing and treating the positives `3/50` (treat-none is `0` for every `p_t`:
`netBenefit_treatNone`). -/
theorem ex_netBenefit :
    netBenefit (1 / 4) (1 / 10) (1 - 1 / 10) = -1 / 5 ∧
      netBenefit (1 / 4) (1 / 10 * (9 / 10)) ((1 - 1 / 10) * (1 - 9 / 10)) = 3 / 50 := by
  unfold netBenefit; norm_num

end DiagTest.Witnesses

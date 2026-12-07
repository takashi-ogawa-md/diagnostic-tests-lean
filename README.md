# diagnostic-tests-lean

**The arithmetic of binary diagnostic tests (predictive values, likelihood ratios, combining
tests, treatment and testing thresholds): machine-checked proofs in Lean 4.**

DOI: [10.5281/zenodo.24943269](https://doi.org/10.5281/zenodo.24943269)

This repository proves, in Lean 4 with Mathlib, the basic statements that clinicians use when they
read a test result, and states hypotheses under which they hold. Prevalence `π`, sensitivity `se` and
specificity `sp` are real numbers (in clinical use all three lie in `[0, 1]`; each theorem states
the ranges it needs). Lean's division gives `x / 0 = 0`. Many theorems that contain a division
exclude a zero denominator by an explicit hypothesis (for example `sp < 1` for
`LR+ = se / (1 − sp)`). Some statements also allow a zero denominator (for example
`lrPos_mul` with `sp₁ = 1`, `ppv_counts` with `TP = FP = 0`, `jointLR_eq` with
`P(both + | no disease) = 0`, `lt_ppv_iff` with both `se = 0` and `sp = 1`); at such a point
they hold only through the value `x / 0 = 0`, which has no clinical meaning.

* **Basics** (`Basic.lean`). PPV, NPV, LR+, LR−, odds. In this item `se, sp ∈ [0, 1]`. For
  `0 ≤ π < 1`: post-test odds = pre-test odds × LR+ after a positive result (`sp < 1`) and
  × LR− after a negative result (`sp > 0`). PPV is non-decreasing in the prevalence `π ∈ [0, 1]`
  (strictly increasing if `se > 0` and `sp < 1`); NPV is non-increasing (strictly decreasing if
  `sp > 0` and `se < 1`). For `0 < π < 1`: `π < PPV ⟺ se + sp > 1`, and `⟺ LR+ > 1` when `sp < 1`.
  For `0 ≤ π < 1` and `sp < 1`: `PPV ≤ odds(π) · LR+`, and `PPV ≤ LR+ · π` when also
  `se + sp ≥ 1` (it can fail when `se + sp < 1`). PPV and NPV computed from `π, se, sp` agree
  with `TP / (TP + FP)` and `TN / (TN + FN)` from a 2×2 count table when `π, se, sp` are the
  proportions of that same table (`π = (TP + FN) / N`, `se = TP / (TP + FN)`,
  `sp = TN / (FP + TN)`, `N` the total), `TP + FN > 0` and `FP + TN > 0` (identities of the
  formulas; as clinical predictive values the PPV also needs `TP + FP > 0` and the NPV
  `TN + FN > 0`; when such a sum is 0, both sides of that identity are the Lean value 0). If the
  proportion of diseased in the table differs from the prevalence of the population of interest
  (for example in a case-control sample), `TP / (TP + FP)` and `TN / (TN + FN)` need not be the
  PPV and NPV in that population: 100 diseased and 100 non-diseased with `TP = 90`, `FP = 10`
  (`se = sp = 9/10`) give `TP / (TP + FP) = 9/10`, while the PPV at prevalence 1 % with the same
  `se = sp = 9/10` is `1/12`.
  For two positive results ("both positive") under conditional independence
  given disease status, with false-positive rates `f_i = 1 − sp_i > 0`, the LR of "both
  positive" is `se₁ se₂ / (f₁ f₂) = LR₁+ · LR₂+` (`lrPos_mul`, an identity of real numbers that
  also holds, without clinical meaning, when some `f_i = 0`), so post-test odds = pre-test odds
  × `LR₁+ · LR₂+` for `0 ≤ π < 1` (`odds_postProb_indep`). Likelihood ratios of other combined
  results are not treated.
* **Combining two tests** (`Combination.lean`). Serial rule (positive only if both are positive)
  and parallel rule (positive if either is). With the covariance `c_D` of the 0/1 indicators of
  the two positive results among the diseased, `c_D = P(both + | disease) − se₁ se₂` (a
  covariance, not a correlation coefficient): serial sensitivity = independence value `+ c_D`,
  parallel sensitivity = independence value `− c_D`. For the specificities, with the covariance
  `c_N = P(both + | no disease) − f₁ f₂` among the non-diseased, the signs are reversed: serial
  specificity = independence value `− c_N`, parallel specificity = independence value `+ c_N`.
  Fréchet bounds for all four quantities, each sharp: every value in each range is attained by
  a joint distribution with the given single-test values (serial sensitivity:
  `Table2.exists_table_iff` directly; parallel sensitivity: `exists_parallelSens`; the two
  specificities follow from `Table2.exists_table_iff` by a change of variables and are not
  stated as separate theorems).
  For many items (for example laboratory values each judged against a reference range;
  finitely many measurable events `A_i` (at least one) in a probability space):
  `1 − Σ(1 − P(A_i)) ≤ P(all) ≤ min P(A_i)`.
* **Multiplying likelihood ratios** (`Sequential.lean`). After two positive results the
  post-test probability is `π a / (π a + (1 − π) b)` with `a = P(both + | disease)`,
  `b = P(both + | no disease)`.
  * Bounds. For `0 ≤ π ≤ 1` and `a, b ≥ 0` it is non-decreasing in `a` and non-increasing in `b`
    (strictly increasing in `a` when `0 < π < 1` and `b > 0`; strictly decreasing in `b` when
    `0 < π < 1` and `a > 0`), so the Fréchet ranges of `a` and `b` give Fréchet lower and upper
    bounds `bothPosLower ≤ bothPos ≤ bothPosUpper` (`bothPos_mem_Icc`) for `bothPos`, the Lean
    name of this post-test probability, a total function that is 0 when
    `P(both +) = π a + (1 − π) b = 0`. These are bounds: the theorems do not say that every
    value between them occurs (for `π = 1/2`, `se₁ = se₂ = 1/2`, `f₁ = f₂ = 0` the bounds are 0
    and 1, but `bothPos` takes only the values 0 and 1; see the next item). Example: pre-test
    10 %, both tests 90 % sensitive and 90 % specific, both positive: 90 % if conditionally
    independent, 50 % if completely dependent (each test copies the other in both groups), and
    always at least `8/17` and at most `1` (about 47 % and 100 %).
  * Lean value and clinical value at the ends. For rates in `[0, 1]` both ends are attained as
    Lean values (`exists_bothPos_eq_lower` / `exists_bothPos_eq_upper`; the statements record
    only the marginals and the value). The proofs build, for the lower end, tables with
    `a = max(0, se₁ + se₂ − 1)` and `b = min(f₁, f₂)`, and for the upper end, tables with
    `a = min(se₁, se₂)` and `b = max(0, f₁ + f₂ − 1)`. If `P(both +) > 0` on the tables for an
    end (with `0 ≤ π ≤ 1`), that end is a clinical post-test probability. If it is 0, they give
    only the Lean value 0, but another pair of tables with the same single-test values may give
    the same number as a clinical post-test probability (`π = 1/2`, `se₁ = 0`,
    `se₂ = f₁ = f₂ = 1/2`: the upper end is 0, and the pair with `a = 0`, `b = 1/4` gives 0 with
    `P(both +) = 1/8`). By contrast, for `π = 1/2`, `se₁ = se₂ = 1/2`, `f₁ = f₂ = 0` the lower
    end is only the Lean value 0: every pair with `P(both +) > 0` gives 1. In the 10 % example of
    the Bounds item (`π = 1/10`, both tests 90 % sensitive and 90 % specific) both ends are
    clinical post-test probabilities: the lower end 8/17 is attained by the pair (`dApart`,
    `nSame`) and the upper end 1 by the pair (`dSame`, `nApart`) of `Witnesses.lean`
    (`ex_bothPosLower`, `ex_bothPosUpper`); `P(both +)` is 0.17 on the first pair and 0.09 on
    the second (computed from their cells, not a theorem).
  * True likelihood ratio. When `b > 0` and the four single-test rates are nonzero, the true LR
    of "both positive", `a / b`, is `LR₁+ · LR₂+ · ρ_D / ρ_N`, with dependence factors
    `ρ_D = a / (se₁ se₂)` in the diseased and `ρ_N = b / (f₁ f₂)` in the non-diseased; it equals
    `LR₁+ · LR₂+` under conditional independence and whenever `ρ_D = ρ_N`. The identities
    `div_eq_lr_mul_lr_mul` and `jointLR_eq` (four rates nonzero) also hold for `b = 0`, where
    both sides are the Lean value 0, not a clinical LR.
* **Thresholds and net benefit** (`Threshold.lean`). `B > 0` is the net gain from treating a
  patient who has the disease, compared with not treating (the benefit minus the harm of
  treatment in that patient), and `H > 0` is the net loss from treating a patient who does not
  have the disease, compared with not treating. Expected values are relative to treating nobody
  (value 0). For example, a gross benefit of 3 in the diseased and a harm of 1 for every treated
  patient give `B = 2`, `H = 1` and the threshold `1/3` (not `1/4`). Treating is strictly better
  than not treating iff the probability of disease `p` exceeds `H / (H + B)` (equal at the
  threshold). With a test without harm or cost of its own (`R = 0`), `se, sp ∈ [0, 1]` and
  `se + sp > 1`, the strategy "test, and treat those who test positive (and only them)" beats
  both treat-all and treat-none iff the pre-test probability lies strictly between `(1 − sp) H / ((1 − sp) H + se B)` and
  `sp H / (sp H + (1 − se) B)`. Net benefit at the threshold probability `p_t = H / (H + B)` is
  the expected value divided by `B`, so ranking strategies by net benefit is ranking them by
  expected value. (`netBenefit` uses the weight `p_t / (1 − p_t)`, the odds of the threshold
  probability, meaningful only for `0 ≤ p_t < 1`; at `p_t = 1` Lean returns a value through
  `x / 0 = 0`, without meaning. With `B, H > 0`, `H / (H + B)` lies in `(0, 1)`.)

Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0`. Build with `lake build` (0 errors, 0 warnings;
no `sorry`, no custom axioms). The library depends on Mathlib only.

## What is proved

Notation: `π` pre-test probability (prevalence; the two rows on the treatment and testing
thresholds write `p`, as `euTreat` and `euTest` do, and `p` also denotes a generic
probability), `se`, `sp` sensitivity and specificity, `f = 1 − sp` false-positive rate, `a`,
`b` the probabilities of the observed result in the diseased and in the non-diseased (for two
positive results `a = P(both + | disease)`, `b = P(both + | no disease)`), `c_D`, `c_N` the
covariances of the 0/1 indicators of the two positive results in the diseased and in the
non-diseased, `c_D = P(both + | disease) − se₁ se₂`, `c_N = P(both + | no disease) − f₁ f₂`
(covariances, not correlation coefficients),
`ρ_D = a / (se₁ se₂)`, `ρ_N = b / (f₁ f₂)`, `B` the net gain from treating a diseased patient
and `H` the net loss from treating a non-diseased patient (both compared with not treating; see
the Thresholds item above), `p_L`, `p_U`
the lower and upper testing thresholds, `p_t` the threshold probability, NB net benefit. Each row
lists its main conditions; the Lean statements are authoritative.

| File | Lean name(s) | Statement (plain words) |
|---|---|---|
| Basic | `postProb`, `ppv`, `npv`, `postNeg`, `lrPos`, `lrNeg`, `odds`, `oddsToProb`, `ppv_eq_postProb`, `postNeg_eq_postProb`, `npv_eq_postProb` | Definitions; PPV and the post-negative probability are the Bayes form `postProb π a b = π a / (π a + (1 − π) b)` (positive result: `a = se`, `b = 1 − sp`; negative result: `a = 1 − se`, `b = sp`); NPV is the same form with disease and no disease exchanged, `NPV = postProb (1 − π) sp (1 − se)`. |
| Basic | `postProb_nonneg`, `postProb_le_one`, `one_sub_postProb`, `one_sub_npv` | For π ∈ [0, 1] and a, b ≥ 0 the post-test probability is in [0, 1]; when the denominator is nonzero (for example `0 ≤ π < 1`, `se ≤ 1` and `sp > 0`), `1 − NPV` is the probability of disease after a negative result. |
| Basic | `oddsToProb_odds`, `odds_oddsToProb`, `odds_lt_odds_iff`, `postProb_eq_oddsToProb` | Odds ⇔ probability: probability → odds → probability returns p for p < 1 (`oddsToProb_odds`), and odds → probability → odds returns o for o ≠ −1 (`odds_oddsToProb`; in particular for every o ≥ 0); odds are increasing on [0, 1); for 0 ≤ π < 1, a ≥ 0 and b > 0 (after a positive result sp < 1, after a negative result sp > 0), the post-test probability is read off the post-test odds. |
| Basic | `odds_postProb`, `odds_ppv`, `odds_postNeg` | 0 ≤ π < 1: post-test odds = pre-test odds × LR+ (se ≥ 0, sp < 1) or × LR− (se ≤ 1, sp > 0). |
| Basic | `monotoneOn_postProb`, `strictMonoOn_postProb`, `monotoneOn_ppv`, `strictMonoOn_ppv`, `antitoneOn_npv`, `strictAntiOn_npv` | On π ∈ [0, 1], se, sp ∈ [0, 1]: PPV non-decreasing (strictly increasing if se > 0, sp < 1); NPV non-increasing (strictly decreasing if sp > 0, se < 1). |
| Basic | `lt_postProb_iff`, `postProb_lt_iff`, `lt_ppv_iff`, `one_lt_lrPos_iff`, `lt_ppv_iff_one_lt_lrPos`, `postNeg_lt_iff`, `one_sub_lt_npv_iff`, `lrNeg_lt_one_iff` | 0 < π < 1, se, sp ∈ [0, 1]: π < PPV ⟺ se + sp > 1, and ⟺ LR+ > 1 when sp < 1; for sp > 0, a negative result lowers the probability ⟺ se + sp > 1 ⟺ LR− < 1. |
| Basic | `ppv_le_odds_mul_lrPos`, `ppv_le_lrPos_mul` | 0 ≤ π < 1, se ≥ 0, sp < 1: PPV ≤ odds(π) · LR+; PPV ≤ LR+ · π if also se + sp ≥ 1. |
| Basic | `ppv_counts`, `npv_counts` | With π, se, sp the proportions of the same count table (π = (TP + FN) / N, se = TP / (TP + FN), sp = TN / (FP + TN), N the total), TP + FN > 0, FP + TN > 0: PPV = TP / (TP + FP), NPV = TN / (TN + FN) (identities of the formulas; a clinical PPV also needs TP + FP > 0, a clinical NPV TN + FN > 0). If the proportion of diseased in the table differs from the prevalence of interest (for example a case-control sample), TP / (TP + FP) and TN / (TN + FN) need not be the PPV and NPV in that population. |
| Basic | `lrPos_mul`, `postProb_postProb`, `ppv_ppv`, `odds_postProb_indep` | Two positive results, conditional independence given disease status, false-positive rates 1 − sp₁, 1 − sp₂ > 0: the LR of "both positive" is LR₁+ · LR₂+ (`lrPos_mul` is the underlying identity of real numbers, also true with a zero false-positive rate, where it has no clinical meaning); for 0 ≤ π ≤ 1 and se₁ ≥ 0, the PPV of test 1 used as the prior of test 2 gives the joint posterior (`ppv_ppv`; `postProb_postProb` in general: with a₁, b₁ ≥ 0 the probabilities of the first result in the diseased and in the non-diseased, its products a₁ a₂, b₁ b₂ are the probabilities of both results in each group when a₂, b₂ are the probabilities of the second result given the first in each group where the first result has positive probability (in a group where it has probability 0, the joint probability is 0 and the corresponding input can be any value in [0, 1]), or when they are single-test probabilities and the two results are conditionally independent; otherwise a positive product does not mean that both results can occur). These are identities of total functions; read as a clinical sequential update they need the two results to be possible: P(both +) = π se₁ se₂ + (1 − π)(1 − sp₁)(1 − sp₂) > 0 for `ppv_ppv` (conditional independence), and π a₁ a₂ + (1 − π) b₁ b₂ > 0 for `postProb_postProb` under the readings above (the probability of the two results it is applied to; P(both +) when both are positive), so that both results, in particular the first, can occur (for `ppv_ppv` with π = 1, se₁ = 0, se₂ = 1/2, sp₁ = sp₂ = 1/2 the identity holds, but the first test cannot be positive: its PPV and the right side are 0 by x / 0 = 0, so both sides are 0). |
| Combination | `Table2`, `Table2.pA`, `Table2.pB`, `Table2.pOr`, `Table2.cov`, `Table2.pA_mem_Icc`, `Table2.pB_mem_Icc`, `Table2.pOr_eq`, `Table2.p00_eq`, `Table2.p00_eq_add_cov` | 2×2 table of two events (four nonnegative cells summing to 1), marginals, union, covariance; complements have the same covariance. |
| Combination | `Table2.p11_le_min`, `Table2.max_le_p11`, `Table2.pOr_mem_Icc`, `Table2.exists_table_iff` | Fréchet bounds `max(0, P(A) + P(B) − 1) ≤ P(A ∩ B) ≤ min(P(A), P(B))` and for the union; every value in the range occurs. |
| Combination | `Table2.ofEvents`, `Table2.ofEvents_spec` | The table of two measurable events in a probability space. |
| Combination | `serialSens`, `parallelSens`, `serialSpec`, `parallelSpec`, `serialSens_eq`, `parallelSens_eq`, `serialSpec_eq`, `parallelSpec_eq`, `le_serialSens_iff`, `parallelSens_le_iff` | Serial sensitivity = se₁se₂ + c_D, parallel = 1 − (1 − se₁)(1 − se₂) − c_D; serial specificity = 1 − f₁f₂ − c_N, parallel = sp₁sp₂ + c_N. |
| Combination | `serialSens_mem_Icc`, `parallelSens_mem_Icc`, `serialSpec_mem_Icc`, `parallelSpec_mem_Icc`, `exists_parallelSens` | Fréchet ranges of the four quantities, each sharp (for the serial sensitivity `Table2.exists_table_iff` directly, for the parallel sensitivity `exists_parallelSens`; for the two specificities it follows from `Table2.exists_table_iff` by a change of variables, not stated as a separate theorem). |
| Combination | `measureReal_biInter_le`, `one_sub_sum_le_measureReal_biInter` | Many items (measurable events A_i, finitely many): 1 − Σ(1 − P(A_i)) ≤ P(⋂ A_i) ≤ P(A_i). |
| Sequential | `postProb_le_postProb`, `strictMonoOn_postProb_left`, `strictAntiOn_postProb_right`, `postProb_mem_Icc` | 0 ≤ π ≤ 1, a, b ≥ 0: the posterior is non-decreasing in a and non-increasing in b (strictly when 0 < π < 1 and b > 0, resp. a > 0); bounds from ranges of a and b. |
| Sequential | `bothPos`, `bothPosLower`, `bothPosUpper`, `bothPos_mem_Icc`, `exists_bothPos_eq_lower`, `exists_bothPos_eq_upper` | 0 ≤ π ≤ 1: Fréchet bounds of the total function `bothPos`, the posterior after two positive results (Lean value 0 when P(both +) = π a + (1 − π) b = 0), bothPosLower ≤ bothPos ≤ bothPosUpper (bounds; the theorems do not say that every value between them occurs); for rates in [0, 1] both ends attained as Lean values, and an end as a clinical post-test probability when P(both +) > 0 on the tables built for it in the proofs of `exists_bothPos_eq_lower` / `exists_bothPos_eq_upper` (lower end: a = max(0, se₁ + se₂ − 1), b = min(f₁, f₂); upper end: a = min(se₁, se₂), b = max(0, f₁ + f₂ − 1); the statements record only the marginals and the value; see the Sequential item above). |
| Sequential | `odds_bothPos_of_indep`, `div_eq_lr_mul_lr_mul`, `jointLR_eq`, `odds_bothPos`, `jointLR_ge` | Conditionally independent (0 ≤ π < 1, f₁, f₂ > 0): odds after "both positive" = odds × LR₁+ × LR₂+. In general (b > 0, se₁, se₂, f₁, f₂ ≠ 0): true LR of "both positive" = LR₁+ · LR₂+ · ρ_D / ρ_N; LR ≥ max(0, se₁ + se₂ − 1) / min(f₁, f₂) (b > 0). `div_eq_lr_mul_lr_mul` and `jointLR_eq` (se₁, se₂, f₁, f₂ ≠ 0) are real identities that also hold for b = 0, where the Lean value 0 is not a clinical LR. |
| Threshold | `treatThreshold`, `euTreat`, `euTest`, `lowerThreshold`, `upperThreshold`, `netBenefit`, `utility`, `treatThreshold_mem_Ioo`, `euTreat_pos_iff`, `euTreat_neg_iff`, `euTreat_eq_zero_iff`, `treatThreshold_of_odds`, `odds_treatThreshold` | B, H > 0 (net gain from treating a diseased patient, net loss from treating a non-diseased patient, both compared with not treating): treating has a strictly larger expected value than treating nobody ⟺ p > H / (H + B); threshold odds = H / B; every p_t ∈ (0, 1) is such a threshold. |
| Threshold | `euTest_pos_iff`, `euTreat_lt_euTest_iff`, `test_useful_iff`, `lowerThreshold_lt_treatThreshold_iff`, `treatThreshold_lt_upperThreshold_iff`, `thresholds_order` | B, H > 0, test without harm or cost of its own, se, sp ∈ [0, 1], se + sp > 1: "test, treat the positives (and only them)" beats both treat-all and treat-none ⟺ p_L < p < p_U, and 0 ≤ p_L < H/(H + B) < p_U ≤ 1. |
| Threshold | `mul_netBenefit_eq_utility`, `netBenefit_lt_iff`, `netBenefit_treatAll`, `netBenefit_treatNone`, `utility_treatAll_test`, `netBenefit_test_iff` | B, H > 0: B · NB = expected value at p_t = H/(H + B) ∈ (0, 1); NB(treat all) = π − (1 − π) p_t/(1 − p_t) (meaningful for 0 ≤ p_t < 1; at p_t = 1 Lean gives π through x / 0 = 0), NB(treat none) = 0; for se, sp ∈ [0, 1] with se + sp > 1, at p_t = H/(H + B) "test, treat the positives (and only them)" has a strictly larger NB than both ⟺ p_L < π < p_U. |
| Witnesses | 22 examples | Sensitivity and specificity 90 % unless stated. Prevalence 1 %: PPV 1/12, also from the counts TP = 9, FP = 99, FN = 1, TN = 891; one counterexample (π = 1/2, se = sp = 1/10) to PPV ≤ LR+ · π when se + sp < 1; `lrPos 1 1 = 0` (se = sp = 1, the `x / 0 = 0` convention); serial/parallel examples; after two positives (prevalence 10 %, both tests 90 %) 90 % under conditional independence, 50 % under complete dependence in both groups, and the Fréchet lower and upper bounds 8/17 and 100 % (both attained); thresholds 1/4, 1/28, 3/4 (net gain B = 3, net loss H = 1); net benefits −1/5 (treat all) and 3/50 (test, treat the positives and only them) at p_t = 1/4, prevalence 10 %. |

## Model and assumptions

* Wherever the prevalence is varied (for example PPV and NPV as functions of `π`), sensitivity
  and specificity are held fixed. This is a modelling choice for these comparisons, not a claim
  that a test performs the same in every real population (case mix can change sensitivity and
  specificity: spectrum effect).
* Combining tests: the joint behaviour of two tests is described separately in the diseased and
  in the non-diseased by a 2×2 table (`Table2`). For two tests, "independent" means
  conditionally independent given disease status (covariance 0 within each group), not
  independent in the whole population.
* Thresholds: expected-value model with a fixed net gain `B > 0` from treating a diseased
  patient and a fixed net loss `H > 0` from treating a non-diseased patient (both compared with
  not treating, which has value 0), linear in the probability of disease; the test itself has no harm or cost (`R = 0`, where `R`
  denotes the harm or cost of performing the test). A test with its own harm or cost is not
  treated here.

## Scope and limitations / Not claimed

* The theorems are statements inside these models. They do not say which tests to use, and no
  threshold, prevalence or test characteristic is recommended.
* No statement about ROC curves or AUC is included.
* The many-items inequality is stated only as inequalities; no numerical example is formalised.

## Build

Requires [elan](https://github.com/leanprover/elan). Lean version 4.36.0 (`lean-toolchain`),
Mathlib tag `v4.36.0` (commit pinned in `lake-manifest.json`).

```
lake exe cache get   # downloads the prebuilt Mathlib files; do not build Mathlib from source
lake build
```

The build finishes without errors or warnings. Definitions and theorems are in the namespace
`DiagTest`; `import DiagTest` imports every file.

Axiom audit. `DiagTest/Axioms.lean` runs `#print axioms` once on each of the 89 theorems
declared with `theorem` in the four main files (36 in `Basic.lean`, 23 in `Combination.lean`,
12 in `Sequential.lean`, 18 in `Threshold.lean`); the three private helper lemmas and the 9
theorems that Lean generates for the structure `Table2` are not listed (the private lemmas are
covered through the theorems that use them, the 9 by the check described next). It also walks
through the Lean environment and makes the build fail if a theorem or definition of the main
modules or of `Witnesses.lean` (internal names, including private lemmas, and equation lemmas
are skipped) uses an axiom other than `propext`, `Classical.choice` and `Quot.sound` (the
standard axioms of Mathlib), or if the number of theorems changes (98 in the main modules, i.e.
the 89 above plus 9 that Lean generates for the structure `Table2`; 22 in `Witnesses.lean`).
During the build it prints

```
98 main theorems and 22 witness theorems checked: each uses at most propext, Classical.choice, Quot.sound
```

Files:

- `DiagTest/Basic.lean` — PPV, NPV, likelihood ratios, odds, monotonicity, count table.
- `DiagTest/Combination.lean` — 2×2 table of two events, Fréchet bounds, serial and parallel rules.
- `DiagTest/Sequential.lean` — two positive results: bounds of the posterior and the true LR.
- `DiagTest/Threshold.lean` — treatment threshold, testing thresholds, net benefit.
- `DiagTest/Witnesses.lean` — worked examples (kept apart from the main files).
- `DiagTest/Axioms.lean` — the axiom audit described above.
- `DiagTest.lean` — root module.

## Background

The formulas are standard. Treatment threshold: S. G. Pauker and J. P. Kassirer, Therapeutic
decision making: a cost-benefit analysis, *N Engl J Med* 293(5) (1975) 229–234
(doi:10.1056/NEJM197507312930505). Testing thresholds: S. G. Pauker and J. P. Kassirer, The
threshold approach to clinical decision making, *N Engl J Med* 302(20) (1980) 1109–1117
(doi:10.1056/NEJM198005153022003). Net benefit and decision curves: A. J. Vickers and
E. B. Elkin, Decision curve analysis: a novel method for evaluating prediction models,
*Med Decis Making* 26(6) (2006) 565–574 (doi:10.1177/0272989X06295361). Bounds for a table with
given margins: M. Fréchet, Sur les tableaux de corrélation dont les marges sont données,
*Annales de l'Université de Lyon*, Série 3, Section A, Sciences mathématiques et astronomie
(1951) 53–77. The contribution of this
repository is the machine-checked statements with explicit hypotheses, not new formulas.

## Acknowledgement

Proofs and documentation were developed with the assistance of an AI model (Claude); every proof
is machine-checked by Lean.

## Citation

Ogawa T (2026). diagnostic-tests-lean: Machine-checked proofs on the arithmetic of binary diagnostic
tests (version 0.1.0). Zenodo. https://doi.org/10.5281/zenodo.24943269

See also `CITATION.cff`.

## License

Apache License 2.0; see `LICENSE`. Copyright 2026 Takashi Ogawa.

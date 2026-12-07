module

public import DiagTest.Basic

/-!
# Treatment threshold, the two testing thresholds, and net benefit

Expected-value model (threshold approach). `B > 0` is the net gain from treating a patient who
has the disease, compared with not treating (the benefit minus the harm of treatment in that
patient; not the decision-curve net benefit below); `H > 0` is the net loss from treating a
patient who does not have it, compared with not treating. Not treating is the reference
(value 0), and every expected value below is relative to it. For example, if treatment brings a
patient with the disease a gross benefit of 3 and harms every treated patient by 1, then
`B = 2`, `H = 1` and the treatment threshold is `1/3` (not `1/4`). With probability of
disease `p`:

* treat everyone: expected value `p B − (1 − p) H` (`euTreat`);
* treat nobody: 0;
* test (sensitivity `se`, specificity `sp`), treat if positive, and the test itself has no harm
  or cost (`R = 0`, where `R` denotes the harm or cost of performing the test):
  `p se B − (1 − p)(1 − sp) H` (`euTest`).

Results:
* `euTreat_pos_iff`: treating is strictly better than not treating iff `p > H / (H + B)`
  (treatment threshold);
* `test_useful_iff`: if `se + sp > 1` (with `se, sp ∈ [0, 1]`), testing and treating those who
  test positive (and only them) is strictly better than both treat-all and treat-none iff the
  pre-test probability lies strictly between
  `p_L = (1 − sp) H / ((1 − sp) H + se B)` and `p_U = sp H / (sp H + (1 − se) B)`;
  and `p_L < H / (H + B) < p_U`;
* net benefit at threshold probability `0 ≤ p_t < 1`: `NB = TP − FP · p_t / (1 − p_t)`, where,
  for the strategy considered, `TP` and `FP` are the proportions of all patients whom the
  strategy treats and who have, respectively do not have, the disease (treat-all: `π`, `1 − π`;
  treat-none: 0, 0; test and treat the positives: `π se`, `(1 − π)(1 − sp)`). With
  `p_t = H / (H + B)` one has `B · NB = TP · B − FP · H`, the expected value; so comparing
  strategies by net benefit at `p_t` is the same as comparing expected values
  (`netBenefit_lt_iff`). Treat-all has `NB = π − (1 − π) p_t / (1 − p_t)`, treat-none `NB = 0`.

A test with its own harm or cost (`R > 0`) is not treated here.
-/

@[expose] public section

namespace DiagTest

/-- Treatment threshold `H / (H + B)`, with `B` the net gain from treating a patient who has the
disease and `H` the net loss from treating a patient who does not, both compared with not
treating. -/
noncomputable def treatThreshold (B H : ℝ) : ℝ := H / (H + B)

/-- Expected value of treating everyone, relative to treating nobody: `p B − (1 − p) H` (`B`, `H`
the net gain and net loss of treatment compared with not treating, as in the module docstring). -/
def euTreat (p B H : ℝ) : ℝ := p * B - (1 - p) * H

/-- Expected value of testing and treating the positives (no harm or cost from the test itself),
relative to treating nobody: `p se B − (1 − p)(1 − sp) H`. -/
def euTest (p se sp B H : ℝ) : ℝ := p * se * B - (1 - p) * (1 - sp) * H

/-- Lower testing threshold `(1 − sp) H / ((1 − sp) H + se B)`. If the denominator is 0 (with
`B, H > 0` and `se, sp ∈ [0, 1]`, exactly when `se = 0` and `sp = 1`), this is only the Lean
value 0 (`x / 0 = 0`), not a clinical cutoff; the hypotheses of every theorem below that contains
`lowerThreshold` make this denominator positive. -/
noncomputable def lowerThreshold (se sp B H : ℝ) : ℝ := (1 - sp) * H / ((1 - sp) * H + se * B)

/-- Upper testing threshold `sp H / (sp H + (1 − se) B)`. If the denominator is 0 (with
`B, H > 0` and `se, sp ∈ [0, 1]`, exactly when `se = 1` and `sp = 0`), this is only the Lean
value 0 (`x / 0 = 0`), not a clinical cutoff; the hypotheses of every theorem below that contains
`upperThreshold` make this denominator positive. -/
noncomputable def upperThreshold (se sp B H : ℝ) : ℝ := sp * H / (sp * H + (1 - se) * B)

/-- Net benefit `TP − FP · p_t / (1 − p_t)` at threshold probability `p_t`. For the strategy
considered, `tp` and `fp` are the proportions of all patients whom the strategy treats and who
have the disease (true positives), respectively do not have it (false positives); they are not
the sensitivity and the false-positive rate. So the same arguments serve strategies without a
test: treat-all has `tp = π`, `fp = 1 − π`, treat-none `tp = fp = 0`, and "test, treat the
positives" `tp = π se`, `fp = (1 − π)(1 − sp)`. Meaningful for `0 ≤ p_t < 1`, where the weight
`p_t / (1 − p_t)` is the odds of the threshold probability (at `p_t = 0` the weight is 0 and
`netBenefit 0 tp fp = tp`; for `p_t < 0` the weight would be negative). Lean also returns a
value at `p_t = 1` (through `x / 0 = 0`, `netBenefit 1 tp fp = tp`), which has no
decision-analytic meaning. For `p_t = H / (H + B)` with `B, H > 0` one has `0 < p_t < 1`
(`treatThreshold_mem_Ioo`). -/
noncomputable def netBenefit (pt tp fp : ℝ) : ℝ := tp - fp * (pt / (1 - pt))

/-- Expected value `TP · B − FP · H` of a strategy, relative to treating nobody, with `TP`, `FP`
the proportions of all patients whom the strategy treats and who have, respectively do not have,
the disease (as in `netBenefit`). -/
def utility (B H tp fp : ℝ) : ℝ := tp * B - fp * H

/-! ## Treatment threshold -/

/-- The treatment threshold `H / (H + B)` lies in `(0, 1)` (`B, H > 0`). -/
theorem treatThreshold_mem_Ioo {B H : ℝ} (hB : 0 < B) (hH : 0 < H) :
    treatThreshold B H ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨div_pos hH (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- Treating is strictly better than not treating iff `p > H / (H + B)` (`B, H > 0`). -/
theorem euTreat_pos_iff {p B H : ℝ} (hB : 0 < B) (hH : 0 < H) :
    0 < euTreat p B H ↔ treatThreshold B H < p := by
  unfold euTreat treatThreshold
  rw [div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- Not treating is strictly better iff `p < H / (H + B)` (`B, H > 0`). -/
theorem euTreat_neg_iff {p B H : ℝ} (hB : 0 < B) (hH : 0 < H) :
    euTreat p B H < 0 ↔ p < treatThreshold B H := by
  unfold euTreat treatThreshold
  rw [lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- Indifference exactly at the threshold: the expected value of treating is 0 iff
`p = H / (H + B)` (`B, H > 0`). -/
theorem euTreat_eq_zero_iff {p B H : ℝ} (hB : 0 < B) (hH : 0 < H) :
    euTreat p B H = 0 ↔ p = treatThreshold B H := by
  unfold euTreat treatThreshold
  rw [eq_div_iff (by linarith)]
  constructor <;> intro h <;> linarith

/-- Every threshold probability `p_t ∈ (0, 1)` comes from a ratio `H / B` of the net loss `H` to
the net gain `B` (as in the module docstring): for `B > 0`, `H = B p_t / (1 − p_t)` gives
`H / (H + B) = p_t` (the identity needs only `B > 0` and `p_t < 1`). -/
theorem treatThreshold_of_odds {B pt : ℝ} (hB : 0 < B) (hpt : pt < 1) :
    treatThreshold B (B * (pt / (1 - pt))) = pt := by
  have h1 : 1 - pt ≠ 0 := by linarith
  unfold treatThreshold
  rw [show B * (pt / (1 - pt)) + B = B / (1 - pt) by field_simp; ring]
  field_simp

/-- The threshold odds are the ratio `H / B` of the net loss `H` to the net gain `B` (as in the
module docstring): `p_t / (1 − p_t) = H / B` (`B, H > 0`). In the example of the module
docstring (gross benefit 3 in a patient with the disease, harm 1 for every treated patient) they
are `1/2`, not `1/3`. -/
theorem odds_treatThreshold {B H : ℝ} (hB : 0 < B) (hH : 0 < H) :
    odds (treatThreshold B H) = H / B := by
  unfold odds treatThreshold
  have h : H + B ≠ 0 := by linarith
  rw [show 1 - H / (H + B) = B / (H + B) by field_simp; ring]
  field_simp

/-! ## The two testing thresholds -/

/-- Testing and treating the positives is strictly better than treating nobody iff `p > p_L`
(`B, H > 0`, `se > 0`, `sp ≤ 1`). -/
theorem euTest_pos_iff {p se sp B H : ℝ} (hB : 0 < B) (hH : 0 < H) (hse : 0 < se)
    (hsp : sp ≤ 1) : 0 < euTest p se sp B H ↔ lowerThreshold se sp B H < p := by
  have hD : 0 < (1 - sp) * H + se * B := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - sp by linarith) hH.le, mul_pos hse hB]
  unfold euTest lowerThreshold
  rw [div_lt_iff₀ hD]
  constructor <;> intro h <;> nlinarith

/-- Testing and treating the positives is strictly better than treating everyone iff `p < p_U`
(`B, H > 0`, `sp > 0`, `se ≤ 1`). -/
theorem euTreat_lt_euTest_iff {p se sp B H : ℝ} (hB : 0 < B) (hH : 0 < H) (hse : se ≤ 1)
    (hsp : 0 < sp) : euTreat p B H < euTest p se sp B H ↔ p < upperThreshold se sp B H := by
  have hD : 0 < sp * H + (1 - se) * B := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - se by linarith) hB.le, mul_pos hsp hH]
  unfold euTest euTreat upperThreshold
  rw [lt_div_iff₀ hD]
  constructor <;> intro h <;> nlinarith

/-- The test is useful: the strategy "test, and treat those who test positive (and only them)"
(`euTest`) is strictly better than both treat-all and treat-none iff
`p_L < p < p_U` (`B, H > 0`, `se, sp ∈ [0, 1]`, `se + sp > 1`). -/
theorem test_useful_iff {p se sp B H : ℝ} (hB : 0 < B) (hH : 0 < H) (hse : se ≤ 1)
    (hsp : sp ≤ 1) (h : 1 < se + sp) :
    (0 < euTest p se sp B H ∧ euTreat p B H < euTest p se sp B H) ↔
      lowerThreshold se sp B H < p ∧ p < upperThreshold se sp B H := by
  rw [euTest_pos_iff hB hH (by linarith) hsp, euTreat_lt_euTest_iff hB hH hse (by linarith)]

/-- `p_L < H / (H + B)` iff `se + sp > 1` (`B, H > 0`, denominator of `p_L` positive). -/
theorem lowerThreshold_lt_treatThreshold_iff {se sp B H : ℝ} (hB : 0 < B) (hH : 0 < H)
    (hD : 0 < (1 - sp) * H + se * B) :
    lowerThreshold se sp B H < treatThreshold B H ↔ 1 < se + sp := by
  unfold lowerThreshold treatThreshold
  rw [div_lt_div_iff₀ hD (by linarith)]
  have hHH : 0 < H * B := mul_pos hH hB
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- `H / (H + B) < p_U` iff `se + sp > 1` (`B, H > 0`, denominator of `p_U` positive). -/
theorem treatThreshold_lt_upperThreshold_iff {se sp B H : ℝ} (hB : 0 < B) (hH : 0 < H)
    (hD : 0 < sp * H + (1 - se) * B) :
    treatThreshold B H < upperThreshold se sp B H ↔ 1 < se + sp := by
  unfold upperThreshold treatThreshold
  rw [div_lt_div_iff₀ (by linarith) hD]
  have hHH : 0 < H * B := mul_pos hH hB
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Order of the thresholds: `0 ≤ p_L < H / (H + B) < p_U ≤ 1`
(`B, H > 0`, `se, sp ∈ [0, 1]`, `se + sp > 1`). -/
theorem thresholds_order {se sp B H : ℝ} (hB : 0 < B) (hH : 0 < H) (hse : se ≤ 1)
    (hsp : sp ≤ 1) (h : 1 < se + sp) :
    0 ≤ lowerThreshold se sp B H ∧ lowerThreshold se sp B H < treatThreshold B H ∧
      treatThreshold B H < upperThreshold se sp B H ∧ upperThreshold se sp B H ≤ 1 := by
  have hse0 : 0 < se := by linarith
  have hsp0 : 0 < sp := by linarith
  have hDL : 0 < (1 - sp) * H + se * B := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - sp by linarith) hH.le, mul_pos hse0 hB]
  have hDU : 0 < sp * H + (1 - se) * B := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - se by linarith) hB.le, mul_pos hsp0 hH]
  refine ⟨?_, (lowerThreshold_lt_treatThreshold_iff hB hH hDL).2 h,
    (treatThreshold_lt_upperThreshold_iff hB hH hDU).2 h, ?_⟩
  · exact div_nonneg (mul_nonneg (by linarith) hH.le) hDL.le
  · unfold upperThreshold
    rw [div_le_one hDU]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - se by linarith) hB.le]

/-! ## Net benefit -/

/-- At `p_t = H / (H + B)` (`B, H > 0`), `B · NB` is the expected value `TP · B − FP · H`. -/
theorem mul_netBenefit_eq_utility {B H : ℝ} (hB : 0 < B) (hH : 0 < H) (tp fp : ℝ) :
    B * netBenefit (treatThreshold B H) tp fp = utility B H tp fp := by
  unfold netBenefit utility
  rw [← odds, odds_treatThreshold hB hH]
  field_simp

/-- Comparing two strategies by net benefit at `p_t = H / (H + B)` is the same as comparing
their expected values (`B, H > 0`). -/
theorem netBenefit_lt_iff {B H : ℝ} (hB : 0 < B) (hH : 0 < H) (tp fp tp' fp' : ℝ) :
    netBenefit (treatThreshold B H) tp fp < netBenefit (treatThreshold B H) tp' fp' ↔
      utility B H tp fp < utility B H tp' fp' := by
  rw [← mul_netBenefit_eq_utility hB hH, ← mul_netBenefit_eq_utility hB hH]
  exact (mul_lt_mul_iff_of_pos_left hB).symm

/-- Net benefit of treating everyone (`TP = π`, `FP = 1 − π`), meaningful for `0 ≤ p_t < 1`
(at `p_t = 1` the Lean value is `π`, through `x / 0 = 0`). -/
theorem netBenefit_treatAll (pt π : ℝ) :
    netBenefit pt π (1 - π) = π - (1 - π) * (pt / (1 - pt)) := rfl

/-- Net benefit of treating nobody is 0. -/
theorem netBenefit_treatNone (pt : ℝ) : netBenefit pt 0 0 = 0 := by simp [netBenefit]

/-- The expected value of treat-all is `euTreat`, that of testing and treating the positives is
`euTest`. -/
theorem utility_treatAll_test (π se sp B H : ℝ) :
    utility B H π (1 - π) = euTreat π B H ∧
      utility B H (π * se) ((1 - π) * (1 - sp)) = euTest π se sp B H := by
  constructor <;> simp only [utility, euTreat, euTest]

/-- In net-benefit terms: at `p_t = H / (H + B)`, the strategy "test, and treat those who test
positive (and only them)" (`TP = π se`, `FP = (1 − π)(1 − sp)`) has a strictly larger net
benefit than both treat-none and treat-all iff `p_L < π < p_U`
(`B, H > 0`, `se, sp ∈ [0, 1]`, `se + sp > 1`). -/
theorem netBenefit_test_iff {π se sp B H : ℝ} (hB : 0 < B) (hH : 0 < H) (hse : se ≤ 1)
    (hsp : sp ≤ 1) (h : 1 < se + sp) :
    (netBenefit (treatThreshold B H) 0 0 <
        netBenefit (treatThreshold B H) (π * se) ((1 - π) * (1 - sp)) ∧
      netBenefit (treatThreshold B H) π (1 - π) <
        netBenefit (treatThreshold B H) (π * se) ((1 - π) * (1 - sp))) ↔
      lowerThreshold se sp B H < π ∧ π < upperThreshold se sp B H := by
  rw [netBenefit_lt_iff hB hH, netBenefit_lt_iff hB hH, (utility_treatAll_test π se sp B H).1,
    (utility_treatAll_test π se sp B H).2, ← test_useful_iff hB hH hse hsp h]
  simp [utility]

end DiagTest

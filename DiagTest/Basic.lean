module

public import Mathlib

/-!
# Basic arithmetic of a binary diagnostic test

A binary test is applied to a population with prevalence (pre-test probability) `π`.
Its sensitivity is `se = P(test + | disease)` and its specificity `sp = P(test − | no disease)`.
All three are real numbers; the theorems state the ranges they need (usually `0 ≤ π ≤ 1`,
`0 ≤ se ≤ 1`, `0 ≤ sp ≤ 1`, and strict inequalities where a denominator must not vanish).

Lean's division gives `x / 0 = 0`. The definitions below are therefore *total* functions. Many
theorems exclude a zero denominator by an explicit hypothesis. Some statements also allow a
zero denominator (for example `lrPos_mul` with `sp₁ = 1`, `ppv_counts` with `TP = FP = 0`,
`lt_ppv_iff` with `se = 0` and `sp = 1`, `monotoneOn_ppv` at `π = 0` with `sp = 1`); at such a
point they hold only through the value `x / 0 = 0`, which has no clinical meaning.

The central object is the post-test probability in Bayes form

`postProb π a b = π a / (π a + (1 − π) b)`,

where `a` is the probability of the observed result in the diseased and `b` in the
non-diseased. A positive test gives `a = se`, `b = 1 − sp` (the PPV); a negative test gives
`a = 1 − se`, `b = sp`; two tests that are both positive give `a = P(both + | disease)` and
`b = P(both + | no disease)` (used in `DiagTest.Sequential`).

Contents:
* definitions of PPV, NPV, LR+, LR−, odds and the inverse map from odds to probability;
* odds form of Bayes' rule: for `0 ≤ π < 1`, post-test odds = pre-test odds × likelihood ratio,
  for a positive result (`se ≥ 0`, `sp < 1`) and for a negative result (`se ≤ 1`, `sp > 0`);
* for `se, sp ∈ [0, 1]`: PPV is non-decreasing in the prevalence on `[0, 1]` (strictly
  increasing if `se > 0` and `sp < 1`); NPV is non-increasing (strictly decreasing if `sp > 0`
  and `se < 1`);
* for `0 < π < 1` and `se, sp ∈ [0, 1]`: `π < PPV ⟺ se + sp > 1`, and `⟺ LR+ > 1` when
  `sp < 1` (and, for `sp > 0`, the analogue for a negative result);
* for `0 ≤ π < 1`, `se ≥ 0` and `sp < 1`: `PPV ≤ odds(π) · LR+` (no condition on `se + sp`),
  and `PPV ≤ LR+ · π` when also `se + sp ≥ 1`;
* the bridge to the 2×2 count table: with `π`, `se`, `sp` the proportions of the same table
  (`π = (TP + FN) / N`, `se = TP / (TP + FN)`, `sp = TN / (FP + TN)`, `N` the total),
  `PPV = TP / (TP + FP)`, `NPV = TN / (TN + FN)`, as
  identities of the formulas when the diseased and the non-diseased groups are nonempty
  (`TP + FN > 0`, `FP + TN > 0`); as clinical predictive values the PPV also needs
  `TP + FP > 0` and the NPV `TN + FN > 0`, which do not follow (when `TP + FP = 0`, for example
  `TP = FP = 0`, both sides of the PPV identity are 0 by `x / 0 = 0`; likewise for the NPV
  identity when `TN + FN = 0`). If the proportion of diseased in the table differs from the
  prevalence of the population of interest (for example in a case-control sample),
  `TP / (TP + FP)` and `TN / (TN + FN)` need not be the PPV and NPV in that population;
* for two positive results under conditional independence given disease status, with
  `se₁, se₂ ≥ 0` and false-positive rates `1 − sp₁, 1 − sp₂ > 0`: the likelihood ratio of
  "both positive" is `se₁ se₂ / ((1 − sp₁)(1 − sp₂)) = LR₁+ · LR₂+` (`lrPos_mul`, an identity
  of real numbers that also holds, with no clinical meaning, when a false-positive rate is 0),
  so the post-test odds are the pre-test odds times `LR₁+ · LR₂+` for `0 ≤ π < 1`
  (`odds_postProb_indep`); for `0 ≤ π ≤ 1`, using the PPV of the first test as the prior of the
  second gives the joint posterior (`ppv_ppv`; `postProb_postProb` is the general form, whose
  docstring says when its products are joint probabilities). These two are identities of total
  functions. Read as a clinical sequential update they need the two results to be possible:
  `P(both +) = π se₁ se₂ + (1 − π)(1 − sp₁)(1 − sp₂) > 0` for `ppv_ppv` (conditional
  independence), and `π a₁ a₂ + (1 − π) b₁ b₂ > 0` for `postProb_postProb` under the readings in
  its docstring (the probability of the two results it is applied to; `P(both +)` when both are
  positive) (so that both results can occur, in particular the first, and the value after the
  first test is a post-test probability). For example, for `ppv_ppv`, `π = 1`, `se₁ = 0`,
  `se₂ = 1/2`, `sp₁ = sp₂ = 1/2` satisfies the hypotheses and the identity holds, but the first
  test cannot be positive: the PPV of the first test and the right side are 0 by `x / 0 = 0`, so
  both sides are 0.
-/

@[expose] public section

namespace DiagTest

/-! ## Definitions -/

/-- Post-test probability `π a / (π a + (1 − π) b)`: pre-test probability `π`, probability `a`
of the observed result in the diseased and `b` in the non-diseased. -/
noncomputable def postProb (π a b : ℝ) : ℝ := π * a / (π * a + (1 - π) * b)

/-- Positive predictive value `π se / (π se + (1 − π)(1 − sp))`. -/
noncomputable def ppv (π se sp : ℝ) : ℝ := π * se / (π * se + (1 - π) * (1 - sp))

/-- Negative predictive value `(1 − π) sp / ((1 − π) sp + π (1 − se))`. -/
noncomputable def npv (π se sp : ℝ) : ℝ := (1 - π) * sp / ((1 - π) * sp + π * (1 - se))

/-- Probability of disease after a negative result, `π (1 − se) / (π (1 − se) + (1 − π) sp)`. -/
noncomputable def postNeg (π se sp : ℝ) : ℝ := π * (1 - se) / (π * (1 - se) + (1 - π) * sp)

/-- Positive likelihood ratio `se / (1 − sp)`. -/
noncomputable def lrPos (se sp : ℝ) : ℝ := se / (1 - sp)

/-- Negative likelihood ratio `(1 − se) / sp`. -/
noncomputable def lrNeg (se sp : ℝ) : ℝ := (1 - se) / sp

/-- Odds `p / (1 − p)` of a probability `p` (meaningful for `0 ≤ p < 1`). -/
noncomputable def odds (p : ℝ) : ℝ := p / (1 - p)

/-- Probability `o / (1 + o)` with odds `o` (meaningful for `o ≥ 0`). -/
noncomputable def oddsToProb (o : ℝ) : ℝ := o / (1 + o)

theorem ppv_eq_postProb (π se sp : ℝ) : ppv π se sp = postProb π se (1 - sp) := rfl

theorem postNeg_eq_postProb (π se sp : ℝ) : postNeg π se sp = postProb π (1 - se) sp := rfl

theorem npv_eq_postProb (π se sp : ℝ) : npv π se sp = postProb (1 - π) sp (1 - se) := by
  unfold npv postProb; ring_nf

/-! ## Elementary bounds -/

private lemma den_pos {π a b : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1) (ha : 0 ≤ a) (hb : 0 < b) :
    0 < π * a + (1 - π) * b := by
  have : 0 < (1 - π) * b := mul_pos (by linarith) hb
  nlinarith [mul_nonneg hπ0 ha]

theorem postProb_nonneg {π a b : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ postProb π a b := by
  unfold postProb
  have h1 : 0 ≤ π * a := mul_nonneg hπ0 ha
  have h2 : 0 ≤ (1 - π) * b := mul_nonneg (by linarith) hb
  exact div_nonneg h1 (by linarith)

theorem postProb_le_one {π a b : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    postProb π a b ≤ 1 := by
  unfold postProb
  have h1 : 0 ≤ π * a := mul_nonneg hπ0 ha
  have h2 : 0 ≤ (1 - π) * b := mul_nonneg (by linarith) hb
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Complement of the post-test probability (denominator nonzero). -/
theorem one_sub_postProb {π a b : ℝ} (h : π * a + (1 - π) * b ≠ 0) :
    1 - postProb π a b = (1 - π) * b / (π * a + (1 - π) * b) := by
  unfold postProb; field_simp; ring

/-- `1 − NPV` is the probability of disease after a negative result (denominator nonzero). -/
theorem one_sub_npv {π se sp : ℝ} (h : π * (1 - se) + (1 - π) * sp ≠ 0) :
    1 - npv π se sp = postNeg π se sp := by
  have h' : (1 - π) * sp + π * (1 - se) ≠ 0 := by rwa [add_comm]
  unfold npv postNeg; field_simp; ring

/-! ## Odds and Bayes' rule in odds form -/

/-- Odds to probability undoes probability to odds (`p ≠ 1`). -/
theorem oddsToProb_odds {p : ℝ} (hp : p ≠ 1) : oddsToProb (odds p) = p := by
  have h : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  unfold oddsToProb odds; field_simp; ring_nf

/-- Probability to odds undoes odds to probability (`o ≠ −1`). -/
theorem odds_oddsToProb {o : ℝ} (ho : o ≠ -1) : odds (oddsToProb o) = o := by
  have h : 1 + o ≠ 0 := by intro h; apply ho; linarith
  unfold oddsToProb odds
  have h2 : 1 - o / (1 + o) = 1 / (1 + o) := by field_simp; ring
  rw [h2]; field_simp

/-- Odds are strictly increasing on probabilities in `[0, 1)`. -/
theorem odds_lt_odds_iff {p q : ℝ} (hp : p < 1) (hq : q < 1) : odds p < odds q ↔ p < q := by
  unfold odds
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- Bayes' rule in odds form: post-test odds = pre-test odds × `a / b`
(`0 ≤ π < 1`, `a ≥ 0`, `b > 0`). -/
theorem odds_postProb {π a b : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1) (ha : 0 ≤ a) (hb : 0 < b) :
    odds (postProb π a b) = odds π * (a / b) := by
  have hD := den_pos hπ0 hπ1 ha hb
  have h1 : 1 - π ≠ 0 := by linarith
  unfold odds
  rw [one_sub_postProb hD.ne']
  unfold postProb
  field_simp

/-- After a positive result: post-test odds = pre-test odds × LR+
(`0 ≤ π < 1`, `se ≥ 0`, `sp < 1`). -/
theorem odds_ppv {π se sp : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1) (hse : 0 ≤ se) (hsp : sp < 1) :
    odds (ppv π se sp) = odds π * lrPos se sp :=
  odds_postProb hπ0 hπ1 hse (by linarith)

/-- After a negative result: post-test odds = pre-test odds × LR−
(`0 ≤ π < 1`, `se ≤ 1`, `sp > 0`). -/
theorem odds_postNeg {π se sp : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1) (hse : se ≤ 1) (hsp : 0 < sp) :
    odds (postNeg π se sp) = odds π * lrNeg se sp :=
  odds_postProb hπ0 hπ1 (by linarith) hsp

/-- For `0 ≤ π < 1`, `a ≥ 0`, `b > 0`: the post-test probability is read off the post-test
odds (Fagan nomogram form). -/
theorem postProb_eq_oddsToProb {π a b : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1) (ha : 0 ≤ a)
    (hb : 0 < b) : postProb π a b = oddsToProb (odds π * (a / b)) := by
  have hD := den_pos hπ0 hπ1 ha hb
  rw [← odds_postProb hπ0 hπ1 ha hb, oddsToProb_odds]
  intro h
  have h2 : postProb π a b < 1 := by
    unfold postProb
    rw [div_lt_one hD]
    nlinarith [mul_pos (show (0:ℝ) < 1 - π by linarith) hb]
  linarith

/-! ## Monotonicity in the prevalence -/

/-- The post-test probability is non-decreasing in `π` on `[0, 1]` (`a, b ≥ 0`). This is a
statement about the total function `postProb`: where the result cannot occur (`a = b = 0`,
`π = 0` with `b = 0`, or `π = 1` with `a = 0`), the value 0 is only the Lean value of `0 / 0`,
not a clinical post-test probability. -/
theorem monotoneOn_postProb {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    MonotoneOn (fun π => postProb π a b) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  simp only [postProb]
  have hDx : 0 ≤ x * a + (1 - x) * b := by
    nlinarith [mul_nonneg hx0 ha, mul_nonneg (show (0:ℝ) ≤ 1 - x by linarith) hb]
  have hDy : 0 ≤ y * a + (1 - y) * b := by
    nlinarith [mul_nonneg hy0 ha, mul_nonneg (show (0:ℝ) ≤ 1 - y by linarith) hb]
  rcases hDx.eq_or_lt with hDx0 | hDx0
  · rw [← hDx0, div_zero]
    exact div_nonneg (mul_nonneg hy0 ha) hDy
  rcases hDy.eq_or_lt with hDy0 | hDy0
  · -- `y a + (1 - y) b = 0` with `y > x ≥ 0` forces `a = 0`
    have hya : y * a = 0 := by
      nlinarith [mul_nonneg hy0 ha, mul_nonneg (show (0:ℝ) ≤ 1 - y by linarith) hb]
    have hy0' : 0 < y := lt_of_le_of_lt hx0 (lt_of_le_of_ne hxy (by
      intro h; subst h; linarith))
    have ha0 : a = 0 := by
      rcases mul_eq_zero.mp hya with h | h
      · linarith
      · exact h
    simp [ha0]
  rw [div_le_div_iff₀ hDx0 hDy0]
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hxy)]

/-- The post-test probability is strictly increasing in `π` on `[0, 1]` (`a, b > 0`). -/
theorem strictMonoOn_postProb {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (fun π => postProb π a b) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  simp only [postProb]
  have hDx : 0 < x * a + (1 - x) * b := by
    rcases hx1.lt_or_eq with h | h
    · exact den_pos hx0 h ha.le hb
    · subst h; simp [ha]
  have hDy : 0 < y * a + (1 - y) * b := by
    rcases hy1.lt_or_eq with h | h
    · exact den_pos hy0 h ha.le hb
    · subst h; simp [ha]
  rw [div_lt_div_iff₀ hDx hDy]
  nlinarith [mul_pos (mul_pos ha hb) (sub_pos.mpr hxy)]

/-- PPV is non-decreasing in the prevalence on `[0, 1]` (`se ≥ 0`, `sp ≤ 1`). This is a
statement about the total function `ppv`: where a positive result cannot occur (`π = 0` with
`sp = 1`, `π = 1` with `se = 0`, or `se = 0` with `sp = 1`), the value 0 is only the Lean value of
`0 / 0`, not a clinical PPV. -/
theorem monotoneOn_ppv {se sp : ℝ} (hse : 0 ≤ se) (hsp : sp ≤ 1) :
    MonotoneOn (fun π => ppv π se sp) (Set.Icc 0 1) :=
  monotoneOn_postProb hse (by linarith)

/-- PPV is strictly increasing in the prevalence on `[0, 1]` (`se > 0`, `sp < 1`). -/
theorem strictMonoOn_ppv {se sp : ℝ} (hse : 0 < se) (hsp : sp < 1) :
    StrictMonoOn (fun π => ppv π se sp) (Set.Icc 0 1) :=
  strictMonoOn_postProb hse (by linarith)

private lemma one_sub_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 1 - x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- NPV is non-increasing in the prevalence on `[0, 1]` (`sp ≥ 0`, `se ≤ 1`). This is a
statement about the total function `npv`: where a negative result cannot occur (`π = 0` with
`sp = 0`, `π = 1` with `se = 1`, or `se = 1` with `sp = 0`), the value 0 is only the Lean value of
`0 / 0`, not a clinical NPV. -/
theorem antitoneOn_npv {se sp : ℝ} (hse : se ≤ 1) (hsp : 0 ≤ sp) :
    AntitoneOn (fun π => npv π se sp) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  simp only [npv_eq_postProb]
  exact monotoneOn_postProb hsp (by linarith) (one_sub_mem_Icc hy) (one_sub_mem_Icc hx)
    (by linarith)

/-- NPV is strictly decreasing in the prevalence on `[0, 1]` (`sp > 0`, `se < 1`). -/
theorem strictAntiOn_npv {se sp : ℝ} (hse : se < 1) (hsp : 0 < sp) :
    StrictAntiOn (fun π => npv π se sp) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  simp only [npv_eq_postProb]
  exact strictMonoOn_postProb hsp (by linarith) (one_sub_mem_Icc hy) (one_sub_mem_Icc hx)
    (by linarith)

/-! ## When does a result change the probability, and in which direction? -/

/-- For `0 < π < 1` and `a, b ≥ 0`: the result raises the probability iff `b < a`. This is a
statement about the total function `postProb`: for `a = b = 0` the result cannot occur, both
sides are false, and `postProb π 0 0 = 0` is only the Lean value of `0 / 0`. -/
theorem lt_postProb_iff {π a b : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    π < postProb π a b ↔ b < a := by
  unfold postProb
  have h1 : 0 ≤ π * a := mul_nonneg hπ0.le ha
  have h2 : 0 ≤ (1 - π) * b := mul_nonneg (by linarith) hb
  rcases (add_nonneg h1 h2).eq_or_lt with hD | hD
  · rw [← hD, div_zero]
    have ha0 : a = 0 := by
      have : π * a = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    constructor
    · intro h; linarith
    · intro h; linarith
  rw [lt_div_iff₀ hD]
  have hp : 0 < π * (1 - π) := mul_pos hπ0 (by linarith)
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- For `0 < π < 1`, `a ≥ 0` and `b > 0`: the result lowers the probability iff `a < b`. -/
theorem postProb_lt_iff {π a b : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (ha : 0 ≤ a) (hb : 0 < b) :
    postProb π a b < π ↔ a < b := by
  have hD := den_pos hπ0.le hπ1 ha hb
  unfold postProb
  rw [div_lt_iff₀ hD]
  have hp : 0 < π * (1 - π) := mul_pos hπ0 (by linarith)
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- `π < PPV ⟺ se + sp > 1` (`0 < π < 1`, `se ≥ 0`, `sp ≤ 1`). This is a statement about the
total function `ppv`: for `se = 0`, `sp = 1` a positive result cannot occur, both sides are
false, and `ppv π 0 1 = 0` is only the Lean value of `0 / 0`. -/
theorem lt_ppv_iff {π se sp : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hse : 0 ≤ se) (hsp : sp ≤ 1) :
    π < ppv π se sp ↔ 1 < se + sp := by
  rw [ppv_eq_postProb, lt_postProb_iff hπ0 hπ1 hse (by linarith)]
  constructor <;> intro h <;> linarith

/-- `LR+ > 1 ⟺ se + sp > 1` (`sp < 1`). -/
theorem one_lt_lrPos_iff {se sp : ℝ} (hsp : sp < 1) : 1 < lrPos se sp ↔ 1 < se + sp := by
  unfold lrPos
  rw [one_lt_div (by linarith)]
  constructor <;> intro h <;> linarith

/-- `π < PPV ⟺ LR+ > 1` (`0 < π < 1`, `se ≥ 0`, `sp < 1`). -/
theorem lt_ppv_iff_one_lt_lrPos {π se sp : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hse : 0 ≤ se)
    (hsp : sp < 1) : π < ppv π se sp ↔ 1 < lrPos se sp := by
  rw [lt_ppv_iff hπ0 hπ1 hse hsp.le, one_lt_lrPos_iff hsp]

/-- A negative result lowers the probability iff `se + sp > 1`
(`0 < π < 1`, `se ≤ 1`, `sp > 0`). -/
theorem postNeg_lt_iff {π se sp : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hse : se ≤ 1) (hsp : 0 < sp) :
    postNeg π se sp < π ↔ 1 < se + sp := by
  rw [postNeg_eq_postProb, postProb_lt_iff hπ0 hπ1 (by linarith) hsp]
  constructor <;> intro h <;> linarith

/-- NPV form of the same criterion: `NPV > 1 − π ⟺ se + sp > 1`
(`0 < π < 1`, `se ≤ 1`, `sp ≥ 0`). This is a statement about the total function `npv`: for
`se = 1`, `sp = 0` a negative result cannot occur, both sides are false, and `npv π 1 0 = 0` is
only the Lean value of `0 / 0`. -/
theorem one_sub_lt_npv_iff {π se sp : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hse : se ≤ 1)
    (hsp : 0 ≤ sp) : 1 - π < npv π se sp ↔ 1 < se + sp := by
  rw [npv_eq_postProb, lt_postProb_iff (by linarith) (by linarith) hsp (by linarith)]
  constructor <;> intro h <;> linarith

/-- `LR− < 1 ⟺ se + sp > 1` (`sp > 0`). -/
theorem lrNeg_lt_one_iff {se sp : ℝ} (hsp : 0 < sp) : lrNeg se sp < 1 ↔ 1 < se + sp := by
  unfold lrNeg
  rw [div_lt_one hsp]
  constructor <;> intro h <;> linarith

/-! ## Upper bounds on the PPV -/

/-- `PPV ≤ odds(π) · LR+` (`0 ≤ π < 1`, `se ≥ 0`, `sp < 1`). -/
theorem ppv_le_odds_mul_lrPos {π se sp : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1) (hse : 0 ≤ se)
    (hsp : sp < 1) : ppv π se sp ≤ odds π * lrPos se sp := by
  rw [← odds_ppv hπ0 hπ1 hse hsp]
  have hD := den_pos hπ0 hπ1 hse (show 0 < 1 - sp by linarith)
  have h0 : 0 ≤ ppv π se sp := div_nonneg (mul_nonneg hπ0 hse) hD.le
  have h1 : ppv π se sp < 1 := by
    unfold ppv; rw [div_lt_one hD]
    nlinarith [mul_pos (show (0:ℝ) < 1 - π by linarith) (show (0:ℝ) < 1 - sp by linarith)]
  unfold odds
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- `PPV ≤ LR+ · π` when `se + sp ≥ 1` (`π ≥ 0`, `se ≥ 0`, `sp < 1`). Without `se + sp ≥ 1`
it can fail (see `DiagTest.Witnesses.ppv_gt_lrPos_mul`). -/
theorem ppv_le_lrPos_mul {π se sp : ℝ} (hπ0 : 0 ≤ π) (hse : 0 ≤ se) (hsp : sp < 1)
    (h : 1 ≤ se + sp) : ppv π se sp ≤ lrPos se sp * π := by
  unfold ppv lrPos
  have hb : 0 < 1 - sp := by linarith
  have hD : 1 - sp ≤ π * se + (1 - π) * (1 - sp) := by nlinarith
  rw [div_mul_eq_mul_div, mul_comm se π]
  exact div_le_div_of_nonneg_left (mul_nonneg hπ0 hse) hb hD

/-! ## Bridge to the 2×2 count table -/

/-- With counts `TP, FP, FN, TN` (real numbers; nonnegativity is not needed for the identity),
`TP + FN > 0` (diseased), `FP + TN > 0` (non-diseased) and a positive total `N`, the PPV computed
from the prevalence `(TP + FN) / N`, sensitivity `TP / (TP + FN)` and specificity
`TN / (FP + TN)` of the same table equals `TP / (TP + FP)`. This is an identity of the
formulas: a clinical PPV also needs `TP + FP > 0` (someone tests positive), which the hypotheses
do not imply; with `TP = FP = 0` both sides are 0 by `x / 0 = 0`. If the proportion of diseased
in the table differs from the prevalence of the population of interest (for example in a
case-control sample), `TP / (TP + FP)` need not be the PPV in that population: 100 diseased and
100 non-diseased with `TP = 90`, `FP = 10` give `9/10`, while the PPV at prevalence 1 % with the
same `se = sp = 9/10` is `1/12`. -/
theorem ppv_counts {tp fp fn tn : ℝ} (hD : 0 < tp + fn) (hN : 0 < fp + tn)
    (hn : 0 < tp + fp + fn + tn) :
    ppv ((tp + fn) / (tp + fp + fn + tn)) (tp / (tp + fn)) (tn / (fp + tn)) = tp / (tp + fp) := by
  have e1 : (tp + fn) / (tp + fp + fn + tn) * (tp / (tp + fn)) = tp / (tp + fp + fn + tn) := by
    field_simp
  have e2 : (1 - (tp + fn) / (tp + fp + fn + tn)) * (1 - tn / (fp + tn))
      = fp / (tp + fp + fn + tn) := by
    field_simp; ring
  unfold ppv
  rw [e1, e2, ← add_div, div_div_div_cancel_right₀ hn.ne']

/-- Same bridge for the NPV, under the same hypotheses (`TP + FN > 0`, `FP + TN > 0`, positive
total; prevalence, sensitivity and specificity computed from the same table):
`NPV = TN / (TN + FN)`. A clinical NPV also needs `TN + FN > 0` (someone tests negative),
which the hypotheses do not imply; with `TN = FN = 0` both sides are 0 by `x / 0 = 0`. As for
the PPV, `TN / (TN + FN)` need not be the NPV in a population whose prevalence differs from the
proportion of diseased in the table (in the example of `ppv_counts`, `9/10` from the table and
`891/892` at prevalence 1 %). -/
theorem npv_counts {tp fp fn tn : ℝ} (hD : 0 < tp + fn) (hN : 0 < fp + tn)
    (hn : 0 < tp + fp + fn + tn) :
    npv ((tp + fn) / (tp + fp + fn + tn)) (tp / (tp + fn)) (tn / (fp + tn)) = tn / (tn + fn) := by
  have e1 : (1 - (tp + fn) / (tp + fp + fn + tn)) * (tn / (fp + tn))
      = tn / (tp + fp + fn + tn) := by
    field_simp; ring
  have e2 : (tp + fn) / (tp + fp + fn + tn) * (1 - tp / (tp + fn))
      = fn / (tp + fp + fn + tn) := by
    field_simp; ring
  unfold npv
  rw [e1, e2, ← add_div, div_div_div_cancel_right₀ hn.ne']

/-! ## Two tests that are conditionally independent given disease status -/

/-- Identity of real numbers behind the product rule for two positive results:
`se₁ se₂ / ((1 − sp₁)(1 − sp₂)) = LR₁+ · LR₂+`. Read clinically, the left side is the likelihood
ratio of "both positive" under conditional independence given disease status, which needs
`sp₁, sp₂ < 1`. The identity holds for all real numbers; for example with `sp₁ = 1` both sides
are 0 by `x / 0 = 0`, which is not a clinical likelihood ratio. -/
theorem lrPos_mul (se₁ sp₁ se₂ sp₂ : ℝ) :
    (se₁ * se₂) / ((1 - sp₁) * (1 - sp₂)) = lrPos se₁ sp₁ * lrPos se₂ sp₂ := by
  unfold lrPos; rw [mul_div_mul_comm]

/-- Using the post-test probability of one result as the pre-test probability of the next
equals the joint update with the products `a₁ a₂`, `b₁ b₂` (`0 ≤ π ≤ 1`, `a₁, b₁ ≥ 0`). This is an
identity of total functions and needs no independence. Read clinically, `a₁`, `b₁` are the
probabilities of the first result in the diseased and in the non-diseased. To obtain the joint
probability in each group, multiply the probability of the first result (`a₁` or `b₁`) by the
probability of the second result given the first (`a₂` or `b₂`), if the first result has positive
probability in that group. If the first result has probability 0 in a group, the joint
probability there is 0, and the corresponding input `a₂` or `b₂` can be any value in `[0, 1]`;
it does not represent a conditional probability. If instead `a₂`, `b₂` are the single-test
probabilities of the second result, the products `a₁ a₂`, `b₁ b₂` are the joint probabilities
when the two results are conditionally independent given disease status, and not in general. Under one of these readings
the clinical sequential update needs both results to be possible, `π a₁ a₂ + (1 − π) b₁ b₂ > 0`
(so that both results, in particular the first, can occur); otherwise both sides are only Lean
values (for example `π = 1`, `a₁ = 0`, `b₁ = a₂ = b₂ = 1/2`: the first post-test probability and
the right side are 0 by `x / 0 = 0`, so both sides are 0). Without such a reading a positive
product does not mean that both results can occur: if in both groups each of two tests is
positive with probability `1/2` but always exactly one of them is positive, the products of the
single-test probabilities are `1/4`, yet the probability that both are positive is 0. -/
theorem postProb_postProb {π a₁ b₁ : ℝ} (a₂ b₂ : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (ha : 0 ≤ a₁)
    (hb : 0 ≤ b₁) :
    postProb (postProb π a₁ b₁) a₂ b₂ = postProb π (a₁ * a₂) (b₁ * b₂) := by
  have h1 : 0 ≤ π * a₁ := mul_nonneg hπ0 ha
  have h2 : 0 ≤ (1 - π) * b₁ := mul_nonneg (by linarith) hb
  rcases (add_nonneg h1 h2).eq_or_lt with hD | hD
  · have e1 : π * a₁ = 0 := by linarith
    have e2 : (1 - π) * b₁ = 0 := by linarith
    have hl : postProb π a₁ b₁ = 0 := by unfold postProb; rw [e1, zero_div]
    rw [hl]
    unfold postProb
    rw [show π * (a₁ * a₂) = (π * a₁) * a₂ by ring, e1]
    simp
  have hD' := hD.ne'
  unfold postProb
  rw [show 1 - π * a₁ / (π * a₁ + (1 - π) * b₁) = (1 - π) * b₁ / (π * a₁ + (1 - π) * b₁) by
    field_simp; ring]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_div_div_cancel_right₀ hD']
  ring_nf

/-- Sequential use of PPVs under conditional independence (for `0 ≤ π ≤ 1`, `se₁ ≥ 0`,
`sp₁ ≤ 1`): the PPV of the second test, with the PPV of the first test as prior, is the joint
posterior after two positive results. This is an identity of total functions. Read as a clinical
sequential update it needs two positive results to be possible,
`P(both +) = π se₁ se₂ + (1 − π)(1 − sp₁)(1 − sp₂) > 0` (so that both positive results can
occur, in particular the first). For example `π = 1`, `se₁ = 0`, `se₂ = 1/2`, `sp₁ = sp₂ = 1/2`
satisfies the hypotheses, but the first test cannot be positive; the PPV of the first test and the
right side are 0 by `x / 0 = 0`, so both sides are 0. -/
theorem ppv_ppv {π se₁ sp₁ : ℝ} (se₂ sp₂ : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hse : 0 ≤ se₁)
    (hsp : sp₁ ≤ 1) :
    ppv (ppv π se₁ sp₁) se₂ sp₂ = postProb π (se₁ * se₂) ((1 - sp₁) * (1 - sp₂)) :=
  postProb_postProb se₂ (1 - sp₂) hπ0 hπ1 hse (by linarith)

/-- Under conditional independence the post-test odds after two positive results ("both
positive") are the pre-test odds times `LR₁+ · LR₂+` (`0 ≤ π < 1`, `se_i ≥ 0`, `sp_i < 1`, so
both false-positive rates are positive). -/
theorem odds_postProb_indep {π se₁ sp₁ se₂ sp₂ : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1)
    (hse₁ : 0 ≤ se₁) (hsp₁ : sp₁ < 1) (hse₂ : 0 ≤ se₂) (hsp₂ : sp₂ < 1) :
    odds (postProb π (se₁ * se₂) ((1 - sp₁) * (1 - sp₂)))
      = odds π * lrPos se₁ sp₁ * lrPos se₂ sp₂ := by
  rw [odds_postProb hπ0 hπ1 (mul_nonneg hse₁ hse₂)
    (mul_pos (by linarith) (by linarith)), lrPos_mul, mul_assoc]

end DiagTest

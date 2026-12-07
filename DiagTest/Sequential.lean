module

public import DiagTest.Combination

/-!
# Multiplying likelihood ratios of two tests: how far off can it be?

Two binary tests are both positive. With pre-test probability `π`, the post-test probability is
the Bayes form of `DiagTest.Basic`,

`postProb π a b = π a / (π a + (1 − π) b)`,

with `a = P(both + | disease)` and `b = P(both + | no disease)`. Multiplying the two likelihood
ratios (`LR₁+ · LR₂+`) is exact when the tests are independent *within the diseased and within
the non-diseased separately* (conditional independence) and both false-positive rates
`1 − sp₁`, `1 − sp₂` are positive: then `a = se₁ se₂`, `b = (1 − sp₁)(1 − sp₂) > 0`, and for
`0 ≤ π < 1` the post-test odds are the pre-test odds times `LR₁+ · LR₂+`
(`odds_bothPos_of_indep`). In general `a` and `b` are only known to lie in their Fréchet ranges
(`DiagTest.Combination`), and

* for `0 ≤ π ≤ 1` and `a, b ≥ 0`, `postProb π a b` is non-decreasing in `a` and
  non-increasing in `b` (strictly, under the hypotheses stated below);
* hence, for `0 ≤ π ≤ 1`, the post-test probability lies between
  `postProb π (max(0, se₁ + se₂ − 1)) (min(f₁, f₂))` and
  `postProb π (min(se₁, se₂)) (max(0, f₁ + f₂ − 1))`, where `f_i = 1 − sp_i`
  (false-positive rates): Fréchet lower and upper bounds of the total function `bothPos`
  (`bothPos_mem_Icc`). They are bounds: the theorems do not say that every value between them
  occurs (see the example at the end of this item). For rates in `[0, 1]` both ends are attained
  by some pair of tables as values of `bothPos`, which is 0 when
  `P(both +) = π a + (1 − π) b = 0`. The proofs of `exists_bothPos_eq_lower` /
  `exists_bothPos_eq_upper` build, for the lower end, tables with `a = max(0, se₁ + se₂ − 1)`
  and `b = min(f₁, f₂)`, and for the upper end, tables with `a = min(se₁, se₂)` and
  `b = max(0, f₁ + f₂ − 1)` (the statements record only the marginals and the value). If
  `P(both +) > 0` on the tables for an end (and `0 ≤ π ≤ 1`), that end is a clinical post-test
  probability; if it is 0, they give only the Lean value 0, but another pair of tables with the
  same single-test values may give the same number with `P(both +) > 0`. By contrast, for
  `π = 1/2`, `se₁ = se₂ = 1/2`, `f₁ = f₂ = 0` the bounds are 0 and 1, and the lower end is only
  the Lean value 0: every pair of tables with `P(both +) > 0` gives 1, so `bothPos` takes only the
  values 0 and 1, and no value strictly between the bounds occurs;
* when the sensitivities and false-positive rates are nonzero and `b > 0`, the true likelihood
  ratio of "both positive" is `a / b = LR₁+ · LR₂+ · (a / (se₁ se₂)) / (b / (f₁ f₂))`: the product of
  the likelihood ratios times the ratio of the dependence factors in the diseased and in the
  non-diseased. The Lean identity also holds for `b = 0`, where both sides are 0 by
  `x / 0 = 0`; that 0 is not a clinical likelihood ratio.

Writing the bounds through `postProb` (instead of through odds) keeps every denominator explicit:
`π a + (1 − π) b` is positive as soon as `0 ≤ π < 1`, `a ≥ 0` and `b > 0`.

Worked example (`DiagTest.Witnesses`): `π = 1/10`, `se = sp = 9/10` for both tests. Conditional
independence gives 90 %, complete dependence (each test copies the other in both groups) 50 %,
and the Fréchet bounds are `8/17` and `1` (about 47 % and 100 %); the independence value 90 % lies
between them.
-/

@[expose] public section

namespace DiagTest

/-! ## Monotonicity of the posterior in `a` and `b` -/

/-- The posterior is non-decreasing in `a` and non-increasing in `b`:
`0 ≤ π ≤ 1`, `0 ≤ a ≤ a'`, `0 ≤ b' ≤ b` ⇒ `postProb π a b ≤ postProb π a' b'`. As for
`monotoneOn_postProb`, this is a statement about the total function `postProb`: where the result
cannot occur (`a = b = 0`, `π = 0` with `b = 0`, or `π = 1` with `a = 0`; likewise for `a'`,
`b'`), the value 0 is only the Lean value of `0 / 0`, not a clinical post-test probability. -/
theorem postProb_le_postProb {π a a' b b' : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (ha : 0 ≤ a)
    (haa : a ≤ a') (hb' : 0 ≤ b') (hbb : b' ≤ b) : postProb π a b ≤ postProb π a' b' := by
  unfold postProb
  have h1π : 0 ≤ 1 - π := by linarith
  have hD : 0 ≤ π * a + (1 - π) * b := add_nonneg (mul_nonneg hπ0 ha) (mul_nonneg h1π (by linarith))
  have hD' : 0 ≤ π * a' + (1 - π) * b' :=
    add_nonneg (mul_nonneg hπ0 (by linarith)) (mul_nonneg h1π hb')
  rcases hD.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact div_nonneg (mul_nonneg hπ0 (by linarith)) hD'
  rcases hD'.eq_or_lt with h0' | h0'
  · have e : π * a' = 0 := by nlinarith [mul_nonneg hπ0 (show 0 ≤ a' by linarith), mul_nonneg h1π hb']
    have e2 : π * a = 0 := by nlinarith [mul_nonneg hπ0 ha, mul_le_mul_of_nonneg_left haa hπ0]
    rw [e2, zero_div, e, zero_div]
  rw [div_le_div_iff₀ h0 h0']
  have hk : a * b' ≤ a' * b := mul_le_mul haa hbb hb' (by linarith)
  nlinarith [mul_nonneg (mul_nonneg hπ0 h1π) (sub_nonneg.mpr hk)]

/-- Strictly increasing in `a ≥ 0` (`0 < π < 1`, `b > 0`). -/
theorem strictMonoOn_postProb_left {π b : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hb : 0 < b) :
    StrictMonoOn (fun a => postProb π a b) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  simp only [postProb]
  have hDx : 0 < π * x + (1 - π) * b := by nlinarith [mul_nonneg hπ0.le hx, mul_pos (show (0:ℝ) < 1 - π by linarith) hb]
  have hDy : 0 < π * y + (1 - π) * b := by nlinarith [mul_nonneg hπ0.le hy, mul_pos (show (0:ℝ) < 1 - π by linarith) hb]
  rw [div_lt_div_iff₀ hDx hDy]
  nlinarith [mul_pos (mul_pos (mul_pos hπ0 (show (0:ℝ) < 1 - π by linarith)) hb) (sub_pos.mpr hxy)]

/-- Strictly decreasing in `b ≥ 0` (`0 < π < 1`, `a > 0`). -/
theorem strictAntiOn_postProb_right {π a : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (ha : 0 < a) :
    StrictAntiOn (fun b => postProb π a b) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  simp only [postProb]
  have h1 : 0 < 1 - π := by linarith
  have hDx : 0 < π * a + (1 - π) * x := by nlinarith [mul_pos hπ0 ha, mul_nonneg h1.le hx]
  have hDy : 0 < π * a + (1 - π) * y := by nlinarith [mul_pos hπ0 ha, mul_nonneg h1.le hy]
  rw [div_lt_div_iff₀ hDy hDx]
  nlinarith [mul_pos (mul_pos (mul_pos hπ0 h1) ha) (sub_pos.mpr hxy)]

/-- Bounds from ranges of `a` and `b`: `a ∈ [aLo, aHi]`, `b ∈ [bLo, bHi]`, `aLo, bLo ≥ 0` ⇒
`postProb π aLo bHi ≤ postProb π a b ≤ postProb π aHi bLo` (`0 ≤ π ≤ 1`). As in
`postProb_le_postProb`, these are values of the total function `postProb`: at a pair where the
result cannot occur, the value 0 is only the Lean value of `0 / 0`. -/
theorem postProb_mem_Icc {π a b aLo aHi bLo bHi : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (haLo : 0 ≤ aLo) (hbLo : 0 ≤ bLo) (ha : a ∈ Set.Icc aLo aHi) (hb : b ∈ Set.Icc bLo bHi) :
    postProb π a b ∈ Set.Icc (postProb π aLo bHi) (postProb π aHi bLo) :=
  ⟨postProb_le_postProb hπ0 hπ1 haLo ha.1 (by linarith [hb.1]) hb.2,
   postProb_le_postProb hπ0 hπ1 (by linarith [ha.1]) ha.2 hbLo hb.1⟩

/-! ## Two tests both positive -/

/-- Post-test probability after two positive results: `d` is the table of the two tests'
positive results in the diseased, `n` in the non-diseased. A total function: when two positive
results have probability `π · d.p₁₁ + (1 − π) · n.p₁₁ = 0`, its value is 0 by `x / 0 = 0`,
which is not a clinical post-test probability. -/
noncomputable def bothPos (π : ℝ) (d n : Table2) : ℝ := postProb π d.p11 n.p11

/-- Lower Fréchet bound of `bothPos`, in terms of the sensitivities `se₁, se₂` and the
false-positive rates `f₁ = 1 − sp₁`, `f₂ = 1 − sp₂`. -/
noncomputable def bothPosLower (π se₁ se₂ f₁ f₂ : ℝ) : ℝ :=
  postProb π (max 0 (se₁ + se₂ - 1)) (min f₁ f₂)

/-- Upper Fréchet bound of `bothPos`. -/
noncomputable def bothPosUpper (π se₁ se₂ f₁ f₂ : ℝ) : ℝ :=
  postProb π (min se₁ se₂) (max 0 (f₁ + f₂ - 1))

/-- For `0 ≤ π ≤ 1`: Fréchet bounds of the total function `bothPos` (the post-test probability
after two positive results), `bothPosLower ≤ bothPos ≤ bothPosUpper`. These are lower and upper
bounds; the theorem does not say that every value between them occurs. For example, for
`π = 1/2`, `se₁ = se₂ = 1/2`, `f₁ = f₂ = 0` the bounds are 0 and 1, but every pair of tables gives
0 or 1, and only 1 is a clinical post-test probability (the value 0 needs `P(both +) = 0`). -/
theorem bothPos_mem_Icc {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (d n : Table2) :
    bothPos π d n ∈ Set.Icc (bothPosLower π d.pA d.pB n.pA n.pB)
      (bothPosUpper π d.pA d.pB n.pA n.pB) :=
  postProb_mem_Icc hπ0 hπ1 (le_max_left _ _) (le_max_left _ _)
    ⟨d.max_le_p11, d.p11_le_min⟩ ⟨n.max_le_p11, n.p11_le_min⟩

private lemma frechet_nonempty {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    max 0 (x + y - 1) ≤ min x y :=
  max_le (le_min hx.1 hy.1) (le_min (by linarith [hy.2]) (by linarith [hx.2]))

/-- The lower end is attained: for sensitivities and false-positive rates in `[0, 1]` there
are tables with these marginals whose posterior is `bothPosLower`. This is an equality of Lean
values. The proof builds tables with `d.p₁₁ = max(0, se₁ + se₂ − 1)` and
`n.p₁₁ = min(f₁, f₂)` (the statement records only the marginals and the value; other tables
with the same marginals and value can have another `P(both +)`). On the tables built here
`P(both +) = π · max(0, se₁ + se₂ − 1) + (1 − π) · min(f₁, f₂)`; when it is positive (and
`0 ≤ π ≤ 1`) the lower end is a clinical post-test probability; when it is 0, these tables give
only the Lean value 0. -/
theorem exists_bothPos_eq_lower (π : ℝ) {se₁ se₂ f₁ f₂ : ℝ} (h₁ : se₁ ∈ Set.Icc (0:ℝ) 1)
    (h₂ : se₂ ∈ Set.Icc (0:ℝ) 1) (g₁ : f₁ ∈ Set.Icc (0:ℝ) 1) (g₂ : f₂ ∈ Set.Icc (0:ℝ) 1) :
    ∃ d n : Table2, d.pA = se₁ ∧ d.pB = se₂ ∧ n.pA = f₁ ∧ n.pB = f₂ ∧
      bothPos π d n = bothPosLower π se₁ se₂ f₁ f₂ := by
  obtain ⟨d, hd1, hd2, hd3⟩ := (Table2.exists_table_iff se₁ se₂ (max 0 (se₁ + se₂ - 1))).2
    ⟨le_rfl, frechet_nonempty h₁ h₂⟩
  obtain ⟨n, hn1, hn2, hn3⟩ := (Table2.exists_table_iff f₁ f₂ (min f₁ f₂)).2
    ⟨frechet_nonempty g₁ g₂, le_rfl⟩
  exact ⟨d, n, hd1, hd2, hn1, hn2, by rw [bothPos, hd3, hn3, bothPosLower]⟩

/-- The upper end is attained (sensitivities and false-positive rates in `[0, 1]`), as an
equality of Lean values. The proof builds tables with `d.p₁₁ = min(se₁, se₂)` and
`n.p₁₁ = max(0, f₁ + f₂ − 1)` (the statement records only the marginals and the value). On the
tables built here `P(both +) = π · min(se₁, se₂) + (1 − π) · max(0, f₁ + f₂ − 1)`; when it is
positive (and `0 ≤ π ≤ 1`) the upper end is a clinical post-test probability; when it is 0,
these tables give only the Lean value 0, but another pair of tables with the same marginals
may give the same number as a clinical post-test probability (for `π = 1/2`, `se₁ = 0`,
`se₂ = f₁ = f₂ = 1/2` the upper end is 0, and the pair of tables with `a = 0`, `b = 1/4` gives
0 with `P(both +) = 1/8`). -/
theorem exists_bothPos_eq_upper (π : ℝ) {se₁ se₂ f₁ f₂ : ℝ} (h₁ : se₁ ∈ Set.Icc (0:ℝ) 1)
    (h₂ : se₂ ∈ Set.Icc (0:ℝ) 1) (g₁ : f₁ ∈ Set.Icc (0:ℝ) 1) (g₂ : f₂ ∈ Set.Icc (0:ℝ) 1) :
    ∃ d n : Table2, d.pA = se₁ ∧ d.pB = se₂ ∧ n.pA = f₁ ∧ n.pB = f₂ ∧
      bothPos π d n = bothPosUpper π se₁ se₂ f₁ f₂ := by
  obtain ⟨d, hd1, hd2, hd3⟩ := (Table2.exists_table_iff se₁ se₂ (min se₁ se₂)).2
    ⟨frechet_nonempty h₁ h₂, le_rfl⟩
  obtain ⟨n, hn1, hn2, hn3⟩ := (Table2.exists_table_iff f₁ f₂ (max 0 (f₁ + f₂ - 1))).2
    ⟨le_rfl, frechet_nonempty g₁ g₂⟩
  exact ⟨d, n, hd1, hd2, hn1, hn2, by rw [bothPos, hd3, hn3, bothPosUpper]⟩

/-- Conditional independence (`c_D = c_N = 0`) gives the product formula for "both positive":
the post-test odds are the pre-test odds times `LR₁+ · LR₂+`, with `sp_i = 1 − f_i`
(`0 ≤ π < 1`, false-positive rates `n.pA, n.pB > 0`). -/
theorem odds_bothPos_of_indep {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1) {d n : Table2}
    (hd : d.cov = 0) (hn : n.cov = 0) (hf₁ : 0 < n.pA) (hf₂ : 0 < n.pB) :
    odds (bothPos π d n) = odds π * lrPos d.pA (1 - n.pA) * lrPos d.pB (1 - n.pB) := by
  have ea : d.p11 = d.pA * d.pB := by unfold Table2.cov at hd; linarith
  have eb : n.p11 = (1 - (1 - n.pA)) * (1 - (1 - n.pB)) := by unfold Table2.cov at hn; linarith
  rw [bothPos, ea, eb]
  exact odds_postProb_indep hπ0 hπ1 d.pA_mem_Icc.1 (by linarith) d.pB_mem_Icc.1 (by linarith)

/-- The true likelihood ratio of "both positive" is the product of the two likelihood ratios
times the ratio of the dependence factors `a / (se₁ se₂)` (diseased) and `b / (f₁ f₂)`
(non-diseased). Real-number form, with `se₁, se₂, f₁, f₂ ≠ 0`. It is an identity of real
numbers and also holds for `b = 0`: then both sides are 0 by `x / 0 = 0`, and this 0 is not a
clinical likelihood ratio (for `a > 0` the ratio `a / b` would be `+∞`, for `a = 0` it is
undefined). Read clinically it needs `b > 0`. -/
theorem div_eq_lr_mul_lr_mul {a b se₁ se₂ f₁ f₂ : ℝ} (hs₁ : se₁ ≠ 0) (hs₂ : se₂ ≠ 0)
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    a / b = (se₁ / f₁) * (se₂ / f₂) * ((a / (se₁ * se₂)) / (b / (f₁ * f₂))) := by
  rcases eq_or_ne b 0 with hb | hb
  · simp [hb]
  field_simp

/-- Table form: `P(both + | D) / P(both + | no D) = LR₁+ · LR₂+ · ρ_D / ρ_N`, with
`ρ_D = d.p₁₁ / (se₁ se₂)`, `ρ_N = n.p₁₁ / (f₁ f₂)` (sensitivities and false-positive rates
nonzero). Also an identity of real numbers that holds for `n.p₁₁ = 0`; there both sides are 0 by
`x / 0 = 0`, which is not a clinical likelihood ratio. Read clinically it needs `n.p₁₁ > 0`
(as in `odds_bothPos`). -/
theorem jointLR_eq (d n : Table2) (hs₁ : d.pA ≠ 0) (hs₂ : d.pB ≠ 0) (hf₁ : n.pA ≠ 0)
    (hf₂ : n.pB ≠ 0) :
    d.p11 / n.p11 = lrPos d.pA (1 - n.pA) * lrPos d.pB (1 - n.pB) *
      ((d.p11 / (d.pA * d.pB)) / (n.p11 / (n.pA * n.pB))) := by
  simp only [lrPos, sub_sub_cancel]
  exact div_eq_lr_mul_lr_mul hs₁ hs₂ hf₁ hf₂

/-- Odds form of the deviation: post-test odds = pre-test odds × `LR₁+ · LR₂+ · ρ_D / ρ_N`
(`0 ≤ π < 1`, `n.p₁₁ > 0`, sensitivities and false-positive rates nonzero). -/
theorem odds_bothPos (d n : Table2) {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1) (hb : 0 < n.p11)
    (hs₁ : d.pA ≠ 0) (hs₂ : d.pB ≠ 0) (hf₁ : n.pA ≠ 0) (hf₂ : n.pB ≠ 0) :
    odds (bothPos π d n) = odds π * (lrPos d.pA (1 - n.pA) * lrPos d.pB (1 - n.pB) *
      ((d.p11 / (d.pA * d.pB)) / (n.p11 / (n.pA * n.pB)))) := by
  rw [bothPos, odds_postProb hπ0 hπ1 d.h11 hb, jointLR_eq d n hs₁ hs₂ hf₁ hf₂]

/-- Lower bound for the likelihood ratio of "both positive":
`max(0, se₁ + se₂ − 1) / min(f₁, f₂) ≤ P(both + | D) / P(both + | no D)` (`n.p₁₁ > 0`). -/
theorem jointLR_ge (d n : Table2) (hb : 0 < n.p11) :
    max 0 (d.pA + d.pB - 1) / min n.pA n.pB ≤ d.p11 / n.p11 :=
  div_le_div₀ d.h11 d.max_le_p11 hb n.p11_le_min

end DiagTest

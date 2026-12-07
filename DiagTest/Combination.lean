module

public import DiagTest.Basic

/-!
# Combining two tests: serial ("both positive") and parallel ("either positive") rules

Two binary events `A`, `B` (for example "test 1 positive", "test 2 positive" within the
diseased) are described by the four cells of their 2×2 table (`Table2`): nonnegative numbers
`p₁₁ = P(A ∩ B)`, `p₁₀ = P(A ∩ Bᶜ)`, `p₀₁ = P(Aᶜ ∩ B)`, `p₀₀ = P(Aᶜ ∩ Bᶜ)` that add up to 1. The
marginals are `P(A) = p₁₁ + p₁₀`, `P(B) = p₁₁ + p₀₁`, and the covariance of the indicators is
`c = p₁₁ − P(A) P(B)`.

* Fréchet bounds: `max(0, P(A) + P(B) − 1) ≤ p₁₁ ≤ min(P(A), P(B))`, and every value in this
  range is the `p₁₁` of a table with the given marginals (`exists_table_iff`).
* With a table `d` for the diseased (test-positive events) and a table `n` for the
  non-diseased, the sensitivities are `se₁ = d.pA`, `se₂ = d.pB` and the specificities are
  `sp₁ = 1 − n.pA`, `sp₂ = 1 − n.pB`. The serial rule (call positive only if both tests are
  positive) has sensitivity `d.p₁₁` and specificity `1 − n.p₁₁`; the parallel rule (positive if
  either is positive) has sensitivity `P(A ∪ B)` in `d` and specificity `n.p₀₀`.
* Exact deviations from the values computed under conditional independence:
  serial sensitivity = `se₁ se₂ + c_D`, parallel sensitivity = `1 − (1 − se₁)(1 − se₂) − c_D`,
  serial specificity = `1 − (1 − sp₁)(1 − sp₂) − c_N`, parallel specificity = `sp₁ sp₂ + c_N`,
  where `c_D`, `c_N` are the covariances of the positive results in the diseased and in the
  non-diseased. Positive dependence among the diseased (`c_D > 0`) therefore makes the serial
  rule more sensitive and the parallel rule less sensitive than the independence formulas say;
  positive dependence among the non-diseased (`c_N > 0`) makes the serial rule less specific and
  the parallel rule more specific.
* Fréchet ranges of the four quantities (sharp: for the serial sensitivity `exists_table_iff`
  directly, for the parallel sensitivity `exists_parallelSens`; for the two specificities it
  follows from `exists_table_iff` by a change of variables, not stated as a separate theorem).
* Many items (for example `n` laboratory values each judged against its reference range): for
  finitely many measurable events `A_i` (at least one) in a probability space,
  `1 − Σ (1 − P(A_i)) ≤ P(⋂ A_i) ≤ min P(A_i)`. Only these
  inequalities are proved; no numerical example is formalised.
-/

@[expose] public section

namespace DiagTest

/-- Joint distribution of two binary events, given by the four cells of the 2×2 table. -/
structure Table2 where
  /-- `P(A ∩ B)` -/
  p11 : ℝ
  /-- `P(A ∩ Bᶜ)` -/
  p10 : ℝ
  /-- `P(Aᶜ ∩ B)` -/
  p01 : ℝ
  /-- `P(Aᶜ ∩ Bᶜ)` -/
  p00 : ℝ
  h11 : 0 ≤ p11
  h10 : 0 ≤ p10
  h01 : 0 ≤ p01
  h00 : 0 ≤ p00
  sum_eq : p11 + p10 + p01 + p00 = 1

namespace Table2

variable (t : Table2)

/-- `P(A)` -/
def pA : ℝ := t.p11 + t.p10
/-- `P(B)` -/
def pB : ℝ := t.p11 + t.p01
/-- `P(A ∪ B)` -/
def pOr : ℝ := t.p11 + t.p10 + t.p01
/-- Covariance of the indicators of `A` and `B`: `P(A ∩ B) − P(A) P(B)`. -/
def cov : ℝ := t.p11 - t.pA * t.pB

theorem pA_mem_Icc : t.pA ∈ Set.Icc (0:ℝ) 1 := by
  have := t.sum_eq; have := t.h11; have := t.h10; have := t.h01; have := t.h00
  constructor <;> unfold pA <;> linarith

theorem pB_mem_Icc : t.pB ∈ Set.Icc (0:ℝ) 1 := by
  have := t.sum_eq; have := t.h11; have := t.h10; have := t.h01; have := t.h00
  constructor <;> unfold pB <;> linarith

/-- `P(A ∪ B) = P(A) + P(B) − P(A ∩ B)`. -/
theorem pOr_eq : t.pOr = t.pA + t.pB - t.p11 := by unfold pOr pA pB; ring

/-- `P(Aᶜ ∩ Bᶜ) = 1 − P(A) − P(B) + P(A ∩ B)`. -/
theorem p00_eq : t.p00 = 1 - t.pA - t.pB + t.p11 := by
  have := t.sum_eq; unfold pA pB; linarith

/-- The complements have the same covariance: `P(Aᶜ ∩ Bᶜ) = (1 − P(A))(1 − P(B)) + c`. -/
theorem p00_eq_add_cov : t.p00 = (1 - t.pA) * (1 - t.pB) + t.cov := by
  rw [p00_eq]; unfold cov; ring

/-- Fréchet upper bound `P(A ∩ B) ≤ min(P(A), P(B))`. -/
theorem p11_le_min : t.p11 ≤ min t.pA t.pB := by
  have := t.h10; have := t.h01
  exact le_min (by unfold pA; linarith) (by unfold pB; linarith)

/-- Fréchet lower bound `max(0, P(A) + P(B) − 1) ≤ P(A ∩ B)`. -/
theorem max_le_p11 : max 0 (t.pA + t.pB - 1) ≤ t.p11 := by
  have := t.h00; have := t.p00_eq
  exact max_le t.h11 (by linarith)

/-- Fréchet bounds for the union: `max(P(A), P(B)) ≤ P(A ∪ B) ≤ min(1, P(A) + P(B))`. -/
theorem pOr_mem_Icc : t.pOr ∈ Set.Icc (max t.pA t.pB) (min 1 (t.pA + t.pB)) := by
  have := t.h11; have := t.h10; have := t.h01; have := t.h00; have := t.sum_eq
  refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩ <;> simp only [pOr, pA, pB] <;> linarith

/-- Every value in the Fréchet range occurs: there is a table with marginals `a`, `b` and
`P(A ∩ B) = x` iff `max(0, a + b − 1) ≤ x ≤ min(a, b)`. -/
theorem exists_table_iff (a b x : ℝ) :
    (∃ t : Table2, t.pA = a ∧ t.pB = b ∧ t.p11 = x) ↔
      max 0 (a + b - 1) ≤ x ∧ x ≤ min a b := by
  constructor
  · rintro ⟨t, ha, hb, hx⟩
    subst ha hb hx
    exact ⟨t.max_le_p11, t.p11_le_min⟩
  · rintro ⟨hlo, hhi⟩
    have h0 : 0 ≤ x := le_trans (le_max_left _ _) hlo
    have h1 : a + b - 1 ≤ x := le_trans (le_max_right _ _) hlo
    have ha : x ≤ a := le_trans hhi (min_le_left _ _)
    have hb : x ≤ b := le_trans hhi (min_le_right _ _)
    refine ⟨⟨x, a - x, b - x, 1 - a - b + x, h0, by linarith, by linarith, by linarith,
      by ring⟩, ?_, ?_, rfl⟩ <;> simp [pA, pB]

open MeasureTheory in
/-- The 2×2 table of two measurable events `A`, `B` in a probability space. -/
noncomputable def ofEvents {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) : Table2 where
  p11 := μ.real (A ∩ B)
  p10 := μ.real (A \ B)
  p01 := μ.real (Aᶜ ∩ B)
  p00 := μ.real (Aᶜ \ B)
  h11 := measureReal_nonneg
  h10 := measureReal_nonneg
  h01 := measureReal_nonneg
  h00 := measureReal_nonneg
  sum_eq := by
    have e1 := measureReal_inter_add_sdiff (μ := μ) (s := A) hB
    have e2 := measureReal_inter_add_sdiff (μ := μ) (s := Aᶜ) hB
    have e3 := probReal_compl_eq_one_sub (μ := μ) hA
    linarith

open MeasureTheory in
/-- The marginals and the covariance of `ofEvents` are `P(A)`, `P(B)` and
`P(A ∩ B) − P(A) P(B)`. -/
theorem ofEvents_spec {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (ofEvents μ hA hB).pA = μ.real A ∧ (ofEvents μ hA hB).pB = μ.real B ∧
      (ofEvents μ hA hB).cov = μ.real (A ∩ B) - μ.real A * μ.real B := by
  have e1 := measureReal_inter_add_sdiff (μ := μ) (s := A) hB
  have e2 := measureReal_inter_add_sdiff (μ := μ) (s := B) hA
  have e3 : μ.real (Aᶜ ∩ B) = μ.real (B \ A) := by
    rw [Set.sdiff_eq, Set.inter_comm]
  have e4 : μ.real (B ∩ A) = μ.real (A ∩ B) := by rw [Set.inter_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [pA, ofEvents]; linarith
  · simp only [pB, ofEvents]; linarith
  · simp only [cov, pA, pB, ofEvents]
    rw [show μ.real (A ∩ B) + μ.real (A \ B) = μ.real A by linarith,
      show μ.real (A ∩ B) + μ.real (Aᶜ ∩ B) = μ.real B by linarith]

end Table2

/-! ## Serial and parallel rules -/

/-- Sensitivity of the serial rule (positive only if both tests are positive): `d.p₁₁`. -/
def serialSens (d : Table2) : ℝ := d.p11
/-- Sensitivity of the parallel rule (positive if either test is positive): `P(A ∪ B)` in `d`. -/
def parallelSens (d : Table2) : ℝ := d.pOr
/-- Specificity of the serial rule: `1 − n.p₁₁` (not both positive among the non-diseased). -/
def serialSpec (n : Table2) : ℝ := 1 - n.p11
/-- Specificity of the parallel rule: `n.p₀₀` (both negative among the non-diseased). -/
def parallelSpec (n : Table2) : ℝ := n.p00

/-- Serial sensitivity = independence value `se₁ se₂` + covariance in the diseased. -/
theorem serialSens_eq (d : Table2) : serialSens d = d.pA * d.pB + d.cov := by
  unfold serialSens Table2.cov; ring

/-- Parallel sensitivity = independence value `1 − (1 − se₁)(1 − se₂)` − covariance. -/
theorem parallelSens_eq (d : Table2) :
    parallelSens d = 1 - (1 - d.pA) * (1 - d.pB) - d.cov := by
  unfold parallelSens; rw [d.pOr_eq]; unfold Table2.cov; ring

/-- Serial specificity = independence value `1 − (1 − sp₁)(1 − sp₂)` − covariance of the
positive results in the non-diseased (`sp₁ = 1 − n.pA`, `sp₂ = 1 − n.pB`). -/
theorem serialSpec_eq (n : Table2) :
    serialSpec n = 1 - (1 - (1 - n.pA)) * (1 - (1 - n.pB)) - n.cov := by
  unfold serialSpec Table2.cov; ring

/-- Parallel specificity = independence value `sp₁ sp₂` + covariance in the non-diseased. -/
theorem parallelSpec_eq (n : Table2) :
    parallelSpec n = (1 - n.pA) * (1 - n.pB) + n.cov := n.p00_eq_add_cov

/-- Direction: the serial sensitivity is at least the independence value iff `c_D ≥ 0`. -/
theorem le_serialSens_iff (d : Table2) : d.pA * d.pB ≤ serialSens d ↔ 0 ≤ d.cov := by
  rw [serialSens_eq]; constructor <;> intro h <;> linarith

/-- Direction: the parallel sensitivity is at most the independence value iff `c_D ≥ 0`. -/
theorem parallelSens_le_iff (d : Table2) :
    parallelSens d ≤ 1 - (1 - d.pA) * (1 - d.pB) ↔ 0 ≤ d.cov := by
  rw [parallelSens_eq]; constructor <;> intro h <;> linarith

/-- Fréchet range of the serial sensitivity: `[max(0, se₁ + se₂ − 1), min(se₁, se₂)]`. -/
theorem serialSens_mem_Icc (d : Table2) :
    serialSens d ∈ Set.Icc (max 0 (d.pA + d.pB - 1)) (min d.pA d.pB) :=
  ⟨d.max_le_p11, d.p11_le_min⟩

/-- Fréchet range of the parallel sensitivity: `[max(se₁, se₂), min(1, se₁ + se₂)]`. -/
theorem parallelSens_mem_Icc (d : Table2) :
    parallelSens d ∈ Set.Icc (max d.pA d.pB) (min 1 (d.pA + d.pB)) := d.pOr_mem_Icc

/-- Fréchet range of the serial specificity: `[max(sp₁, sp₂), min(1, sp₁ + sp₂)]`. -/
theorem serialSpec_mem_Icc (n : Table2) :
    serialSpec n ∈ Set.Icc (max (1 - n.pA) (1 - n.pB)) (min 1 ((1 - n.pA) + (1 - n.pB))) := by
  have h1 := n.max_le_p11; have h2 := n.p11_le_min
  have := n.h11
  unfold serialSpec
  refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩
  · linarith [min_le_left n.pA n.pB]
  · linarith [min_le_right n.pA n.pB]
  · linarith
  · linarith [le_max_right 0 (n.pA + n.pB - 1)]

/-- Fréchet range of the parallel specificity: `[max(0, sp₁ + sp₂ − 1), min(sp₁, sp₂)]`. -/
theorem parallelSpec_mem_Icc (n : Table2) :
    parallelSpec n ∈ Set.Icc (max 0 ((1 - n.pA) + (1 - n.pB) - 1)) (min (1 - n.pA) (1 - n.pB)) := by
  have h1 := n.max_le_p11; have h2 := n.p11_le_min
  have := n.h00; have := n.p00_eq
  unfold parallelSpec
  refine ⟨max_le n.h00 ?_, le_min ?_ ?_⟩
  · linarith [le_max_left 0 (n.pA + n.pB - 1)]
  · linarith [le_max_right 0 (n.pA + n.pB - 1), min_le_right n.pA n.pB, n.pB_mem_Icc.2]
  · linarith [le_max_right 0 (n.pA + n.pB - 1), min_le_left n.pA n.pB, n.pA_mem_Icc.2]

/-- The parallel-sensitivity range is sharp: every value in
`[max(se₁, se₂), min(1, se₁ + se₂)]` is attained by a table with marginals `se₁`, `se₂`. -/
theorem exists_parallelSens {se₁ se₂ y : ℝ}
    (hy : y ∈ Set.Icc (max se₁ se₂) (min 1 (se₁ + se₂))) :
    ∃ d : Table2, d.pA = se₁ ∧ d.pB = se₂ ∧ parallelSens d = y := by
  obtain ⟨hlo, hhi⟩ := hy
  have h := (Table2.exists_table_iff se₁ se₂ (se₁ + se₂ - y)).2
    ⟨max_le (by linarith [min_le_right 1 (se₁ + se₂)]) (by linarith [min_le_left 1 (se₁ + se₂)]),
     le_min (by linarith [le_max_right se₁ se₂]) (by linarith [le_max_left se₁ se₂])⟩
  obtain ⟨d, ha, hb, hx⟩ := h
  refine ⟨d, ha, hb, ?_⟩
  unfold parallelSens; rw [d.pOr_eq, ha, hb, hx]; ring

/-! ## Many items: all within range -/

open MeasureTheory in
/-- The probability that all of the events `A_i` (`i ∈ s`) occur is at most that of each one. -/
theorem measureReal_biInter_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ι → Set Ω) (s : Finset ι) {i : ι} (hi : i ∈ s) :
    μ.real (⋂ j ∈ s, A j) ≤ μ.real (A i) :=
  measureReal_mono (Set.biInter_subset_of_mem hi)

open MeasureTheory in
/-- Lower bound (Boole–Fréchet): `P(⋂ A_i) ≥ 1 − Σ (1 − P(A_i))` for measurable events. With
`n` items each in range with probability `q`, at least `1 − n (1 − q)` (possibly negative,
then only the trivial bound 0 remains); if the events are mutually independent, the
probability would be `qⁿ` (a remark, not a formalized statement). -/
theorem one_sub_sum_le_measureReal_biInter {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ι → Set Ω) (s : Finset ι) (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    1 - ∑ i ∈ s, (1 - μ.real (A i)) ≤ μ.real (⋂ i ∈ s, A i) := by
  have hm : MeasurableSet (⋂ i ∈ s, A i) := Finset.measurableSet_biInter s hA
  have hc : (⋂ i ∈ s, A i)ᶜ = ⋃ i ∈ s, (A i)ᶜ := by simp [Set.compl_iInter]
  have h1 : μ.real (⋂ i ∈ s, A i)ᶜ = 1 - μ.real (⋂ i ∈ s, A i) := probReal_compl_eq_one_sub hm
  have h2 : μ.real (⋃ i ∈ s, (A i)ᶜ) ≤ ∑ i ∈ s, μ.real (A i)ᶜ :=
    measureReal_biUnion_finset_le s _
  have h3 : ∑ i ∈ s, μ.real (A i)ᶜ = ∑ i ∈ s, (1 - μ.real (A i)) :=
    Finset.sum_congr rfl (fun i hi => probReal_compl_eq_one_sub (hA i hi))
  rw [hc] at h1
  linarith

end DiagTest

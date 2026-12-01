/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Outer
public import NavierStokes.Nonuniqueness.ExactCert.Strain.FourthNodes
public import NavierStokes.Nonuniqueness.Exact.Compensation.GradientFourthChecks
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2CellModel

/-!
# The fourth differences of the frame matrix of `∇Ū` at the nodes of the mesh

## Motivation

Inside the ball the bound (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) takes the
second derivatives of the six entries of the symmetric part of the frame matrix of `∇Ū` on a
cell from second differences at its corners. The error holds the derivatives `∂β⁴`, `∂θ⁴` and
`∂β² ∂θ²`, and the closure of Section 7.3 bounds them on the plane from centred differences at
the nodes. Do passing tests on the stored rows bound these differences at every node of the
quarter period?

## The idea

Yes. A centred fourth difference at a node is a combination of five values of the entry, with
the weights `1, -4, 6, -4, 1`, and a mixed difference is a combination of nine values. Each
value of an entry at a node is within `10⁻¹¹ / 44` of its slot (`abs_eval_sub_slotValue_le`).
Near the ends of the quarter period the stencil leaves it by up to two steps, and the parities
of the entry give these values. All six entries are even in `β` about `0` and `π/2`. In `θ`
the sign is that of `evenAtAxis` and `evenAtEquator`, and this is what `thetaAt` reads. A
passing test bounds the same combination of the integers in the slots. The weights of each
stencil add up to `16` in absolute value, so the combination of the entries is at most the bound
of the test plus `16 · 10⁻¹¹`, over `44`. Division by the fourth power of the step gives the
centred difference.

## Main results

* `eval_sub_two_steps`, `eval_add_two_steps`, `eval_theta_at` (one example, the November
  profile): the six entries two steps beyond the ends of the quarter period, in `β` and in `θ`.
* `abs_eval_theta_at_sub_le` (one example): the entries of a row against the values
  `thetaAtValue`. Conditional: the tests `rowTest` of all rows are a hypothesis.
* `abs_fourthStencil_le`, `abs_mixedStencil_le` (all real numbers and all integers): a stencil
  of values from the stencil of integers that they are close to.
* `fourthBeta`, `fourthTheta`, `mixed` (definitions): the bounds of the three differences at
  the nodes, from the bounds of the tests.
* `abs_centralDiff_four_beta_le`, `abs_centralDiff_four_theta_le`, `abs_centralDiff_mixed_le`
  (one example): the centred fourth differences in `β` and in `θ` and the mixed differences of
  the six entries at every node `(i π / 2820, n π / 2820)`, `i, n ≤ 1410`. Conditional: the tests
  `rowTest j` and `fourthTest j` of all rows `j ≤ 1410` are hypotheses.

## Relations

The tests are `fourthTest` of `Strain/FourthNodes.lean`, with the specifications
`rowFourthBeta_spec`, `rowFourthTheta_spec`, `rowMixed_spec` of
`Compensation/GradientFourthChecks.lean`. The two hypotheses are the statements of `rowTest_all`
(`Strain/Rows.lean`) and of `fourthTest_all` (`Strain/FourthRows.lean`). The slots against the
entries (`abs_eval_sub_slotValue_le`), the reflections by one step (`eval_sub_step`,
`eval_add_step`) and `abs_signed_sub_le` are those of `Strain/Outer.lean`. The parities are
`symGradientTrig_parityAtβ_zero` and its three companions. `centralDiff_four` and
`centralDiff_two_centralDiff_two` are those of `TrigPoly2CellModel` (staged for PDEAtlas). The
three bounds at the nodes are the hypotheses that the closure of Section 7.3 asks for at order
four and for the mixed derivative; `Strain/Model.lean` applies it. `Strain/InnerPoints.lean`
uses `abs_eval_theta_at_sub_le` for the readers of the rows.

## What stays open

Nothing for (4.71): the bounds of the fourth derivatives on the plane are in
`Strain/Model.lean`. The two stencil lemmas are stated for the two stencils that are used, not
for a stencil with arbitrary integer weights.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

open NavierStokes.SpectralProfile CAS.Numerics PDE.Analysis PDE.Analysis.Approximation

/-! ### The tests of a row -/

/-- The tests of the fourth differences of the row `j` are tests on the numbers of the rows
`j - 2, …, j + 2`, with the reflected rows beyond the ends: the definition of `fourthTest`. -/
theorem fourthInner_of_fourthTest {j : ℕ} (h : fourthTest j = true) :
    fourthInner (rowPack (prevRow2 j)) (rowPack (prevRow j)) (rowPack j) (rowPack (nextRow j))
      (rowPack (nextRow2 j)) = true :=
  h

/-- The three parts of `fourthInner`: the fourth differences across the five rows, the fourth
differences along the row, and the mixed differences on the three middle rows. The test is
their conjunction, by definition. -/
theorem fourthInner_parts {A₂ A₁ J C₁ C₂ : ℕ} (h : fourthInner A₂ A₁ J C₁ C₂ = true) :
    rowFourthBeta 1410 fourthBetaBound (packRow 1410 A₂) (packRow 1410 A₁) (packRow 1410 J)
        (packRow 1410 C₁) (packRow 1410 C₂) = true ∧
      rowFourthTheta 1410 fourthThetaBound evenAtAxis evenAtEquator (packRow 1410 J) = true ∧
      rowMixed 1410 mixedBound evenAtAxis evenAtEquator (packRow 1410 A₁) (packRow 1410 J)
        (packRow 1410 C₁) = true := by
  have e : fourthInner A₂ A₁ J C₁ C₂ = (rowFourthBeta 1410 fourthBetaBound (packRow 1410 A₂)
      (packRow 1410 A₁) (packRow 1410 J) (packRow 1410 C₁) (packRow 1410 C₂) &&
      rowFourthTheta 1410 fourthThetaBound evenAtAxis evenAtEquator (packRow 1410 J) &&
      rowMixed 1410 mixedBound evenAtAxis evenAtEquator (packRow 1410 A₁) (packRow 1410 J)
        (packRow 1410 C₁)) := rfl
  rw [e] at h
  obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h1
  exact ⟨h1, h2, h3⟩

/-! ### The rows two steps away -/

/-- The row two below the rows `0` and `1` is the reflected row `2 - i`. -/
theorem prevRow2_of_lt {i : ℕ} (hi : i < 2) : prevRow2 i = 2 - i := by
  have hb : Nat.blt i 2 = true := Nat.blt_eq.mpr hi
  unfold prevRow2
  rw [hb]
  rfl

/-- The row two below a row `i ≥ 2` is the row `i - 2`. -/
theorem prevRow2_of_le {i : ℕ} (hi : 2 ≤ i) : prevRow2 i = i - 2 := by
  have hb : Nat.blt i 2 = false :=
    Bool.eq_false_iff.mpr fun h ↦ not_lt.mpr hi (Nat.blt_eq.mp h)
  unfold prevRow2
  rw [hb]
  rfl

/-- The row two above a row `i > 1408` is the reflected row `2820 - (i + 2)`. -/
theorem nextRow2_of_lt {i : ℕ} (hi : 1408 < i) : nextRow2 i = 2820 - (i + 2) := by
  have hb : Nat.blt 1408 i = true := Nat.blt_eq.mpr hi
  unfold nextRow2
  rw [hb]
  rfl

/-- The row two above a row `i ≤ 1408` is the row `i + 2`. -/
theorem nextRow2_of_le {i : ℕ} (hi : i ≤ 1408) : nextRow2 i = i + 2 := by
  have hb : Nat.blt 1408 i = false :=
    Bool.eq_false_iff.mpr fun h ↦ not_lt.mpr hi (Nat.blt_eq.mp h)
  unfold nextRow2
  rw [hb]
  rfl

/-- The row two below a row of the mesh is a row of the mesh. -/
theorem prevRow2_le {i : ℕ} (hi : i ≤ 1410) : prevRow2 i ≤ 1410 := by
  by_cases h : i < 2
  · rw [prevRow2_of_lt h]
    omega
  · rw [prevRow2_of_le (not_lt.mp h)]
    omega

/-- The row two above any row is a row of the mesh. -/
theorem nextRow2_le (i : ℕ) : nextRow2 i ≤ 1410 := by
  by_cases h : 1408 < i
  · rw [nextRow2_of_lt h]
    omega
  · rw [nextRow2_of_le (not_lt.mp h)]
    omega

/-- Two steps below the node `i` in `β` the entry has its value at the row `prevRow2 i`: for
`i = 0` and `i = 1` by the parity about `β = 0`. -/
theorem eval_sub_two_steps (e : Fin 6) (i : ℕ) (θ : ℝ) :
    (entryTable e).eval (i * meshStep - 2 * meshStep) θ =
      (entryTable e).eval ((prevRow2 i : ℕ) * meshStep) θ := by
  by_cases h : i < 2
  · have hp := profile.symGradientTrig_parityAtβ_zero e θ (((2 - i : ℕ) : ℝ) * meshStep)
    have e1 : 2 * 0 - ((2 - i : ℕ) : ℝ) * meshStep = i * meshStep - 2 * meshStep := by
      rw [Nat.cast_sub h.le]
      push_cast
      ring
    rw [e1, Bool.cond_true, one_mul] at hp
    rw [prevRow2_of_lt h]
    exact hp
  · have e1 : (i : ℝ) * meshStep - 2 * meshStep = ((i - 2 : ℕ) : ℝ) * meshStep := by
      rw [Nat.cast_sub (not_lt.mp h)]
      push_cast
      ring
    rw [prevRow2_of_le (not_lt.mp h), e1]

/-- Two steps above the node `i` in `β` the entry has its value at the row `nextRow2 i`, for
every `i ≤ 2818`: for `i > 1408` by the parity about `β = π/2`. -/
theorem eval_add_two_steps (e : Fin 6) {i : ℕ} (hi : i + 2 ≤ 2820) (θ : ℝ) :
    (entryTable e).eval (i * meshStep + 2 * meshStep) θ =
      (entryTable e).eval ((nextRow2 i : ℕ) * meshStep) θ := by
  by_cases h : 1408 < i
  · have hp := profile.symGradientTrig_parityAtβ_pi_div_two e θ
      (((2820 - (i + 2) : ℕ) : ℝ) * meshStep)
    have e1 : 2 * (Real.pi / 2) - ((2820 - (i + 2) : ℕ) : ℝ) * meshStep =
        i * meshStep + 2 * meshStep := by
      rw [Nat.cast_sub hi, ← meshStep_mul]
      push_cast
      ring
    rw [e1, Bool.cond_true, one_mul] at hp
    rw [nextRow2_of_lt h]
    exact hp
  · have e1 : (i : ℝ) * meshStep + 2 * meshStep = ((i + 2 : ℕ) : ℝ) * meshStep := by
      push_cast
      ring
    rw [nextRow2_of_le (not_lt.mp h), e1]

/-! ### The nodes of a row, two steps beyond its ends -/

/-- **The entry at the node `m - 2` of a row**, for every index `m ≤ 2 · 1410 + 2`, as `thetaAt`
reads the slots: for `m < 2` the value at the reflected node `2 - m` with the sign of the parity
about the axis, for `m > 1412` the value at the reflected node `2822 - m` with the sign of the
parity about the equator, and the value at the node `m - 2` otherwise. -/
theorem eval_theta_at (e : Fin 6) (β : ℝ) {m : ℕ} (hm : m ≤ 2 * 1410 + 2) :
    (entryTable e).eval β (m * meshStep - 2 * meshStep) =
      if m < 2 then
        cond (evenAtAxis e) 1 (-1) * (entryTable e).eval β (((2 - m : ℕ) : ℝ) * meshStep)
      else if 1410 + 2 < m then
        cond (evenAtEquator e) 1 (-1) *
          (entryTable e).eval β (((2 * 1410 + 2 - m : ℕ) : ℝ) * meshStep)
      else (entryTable e).eval β (((m - 2 : ℕ) : ℝ) * meshStep) := by
  by_cases h0 : m < 2
  · have hp := profile.symGradientTrig_parityAtθ_zero e β (((2 - m : ℕ) : ℝ) * meshStep)
    have e1 : 2 * 0 - ((2 - m : ℕ) : ℝ) * meshStep = m * meshStep - 2 * meshStep := by
      rw [Nat.cast_sub h0.le]
      push_cast
      ring
    rw [e1] at hp
    rw [ite_eq_left h0]
    exact hp
  · rw [ite_eq_right h0]
    by_cases h1 : 1410 + 2 < m
    · have hp := profile.symGradientTrig_parityAtθ_pi_div_two e β
        (((2 * 1410 + 2 - m : ℕ) : ℝ) * meshStep)
      have e1 : 2 * (Real.pi / 2) - ((2 * 1410 + 2 - m : ℕ) : ℝ) * meshStep =
          m * meshStep - 2 * meshStep := by
        rw [Nat.cast_sub hm, ← meshStep_mul]
        push_cast
        ring
      rw [e1] at hp
      rw [ite_eq_left h1]
      exact hp
    · have e1 : (m : ℝ) * meshStep - 2 * meshStep = ((m - 2 : ℕ) : ℝ) * meshStep := by
        rw [Nat.cast_sub (not_lt.mp h0)]
        push_cast
        ring
      rw [ite_eq_right h1, e1]

/-- **The entries of a row against the values `thetaAtValue`.** If the tests of all rows pass,
the entry `e` on the row `i ≤ 1410` at the point `y = m π / 2820 - 2 π / 2820`, the node `m - 2`,
is within `10⁻¹¹ / 44` of `thetaAtValue` of the stored row at the index `m`, over `44 · 2^430`,
for every `m ≤ 2 · 1410 + 2`. The reflected node is a node of the row, and the sign passes to
the slot (`abs_signed_sub_le`). -/
theorem abs_eval_theta_at_sub_le (h : ∀ j ≤ 1410, rowTest j = true) (e : Fin 6) {i m : ℕ}
    (hi : i ≤ 1410) (hm : m ≤ 2 * 1410 + 2) {y : ℝ} (hy : y = m * meshStep - 2 * meshStep) :
    |(entryTable e).eval (i * meshStep) y -
      (thetaAtValue 1410 evenAtAxis evenAtEquator (packRow 1410 (rowPack i)) e m : ℝ) /
        (44 * 2 ^ 430)| ≤ 1 / (44 * 10 ^ 11) := by
  subst hy
  rw [eval_theta_at e _ hm]
  -- `unfold` leaves the conditions `m < 2`, `1410 + 2 < m` and the nodes `2 - m`,
  -- `2 * 1410 + 2 - m`, `m - 2` as `eval_theta_at` states them (as `thetaNextValue` in `Outer`).
  unfold thetaAtValue
  by_cases h0 : m < 2
  · have key := abs_eval_sub_slotValue_le h hi (show 2 - m ≤ 1410 by omega) e
    unfold slotValue at key
    rw [ite_eq_left h0, ite_eq_left h0]
    exact abs_signed_sub_le key
  · by_cases h1 : 1410 + 2 < m
    · have key := abs_eval_sub_slotValue_le h hi (show 2 * 1410 + 2 - m ≤ 1410 by omega) e
      unfold slotValue at key
      rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left h1, ite_eq_left h1]
      exact abs_signed_sub_le key
    · have key := abs_eval_sub_slotValue_le h hi (show m - 2 ≤ 1410 by omega) e
      unfold slotValue at key
      rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h1, ite_eq_right h1]
      exact key

/-! ### Stencils of values from stencils of integers -/

/-- **The stencil of a fourth difference.** If five real numbers are within `δ` of five integers
over `K > 0`, and the fourth difference of the integers is at most `H` in absolute value, then
the fourth difference of the real numbers is at most `H / K + 16 δ`: the weights
`1, -4, 6, -4, 1` add up to `16` in absolute value. -/
theorem abs_fourthStencil_le {K δ : ℝ} (hK : 0 < K) {H : ℕ} {x₀ x₁ x₂ x₃ x₄ : ℝ}
    {z₀ z₁ z₂ z₃ z₄ : ℤ} (h₀ : |x₀ - z₀ / K| ≤ δ) (h₁ : |x₁ - z₁ / K| ≤ δ)
    (h₂ : |x₂ - z₂ / K| ≤ δ) (h₃ : |x₃ - z₃ / K| ≤ δ) (h₄ : |x₄ - z₄ / K| ≤ δ)
    (hz : |z₀ + z₄ + 6 * z₂ - 4 * (z₁ + z₃)| ≤ (H : ℤ)) :
    |x₀ - 4 * x₁ + 6 * x₂ - 4 * x₃ + x₄| ≤ H / K + 16 * δ := by
  have hr : |(z₀ : ℝ) + z₄ + 6 * z₂ - 4 * ((z₁ : ℝ) + z₃)| ≤ (H : ℝ) := by exact_mod_cast hz
  have e : (z₀ : ℝ) / K + z₄ / K + 6 * (z₂ / K) - 4 * ((z₁ : ℝ) / K + z₃ / K) =
      ((z₀ : ℝ) + z₄ + 6 * z₂ - 4 * ((z₁ : ℝ) + z₃)) / K := by ring
  have hq : |(z₀ : ℝ) / K + z₄ / K + 6 * (z₂ / K) - 4 * ((z₁ : ℝ) / K + z₃ / K)| ≤ H / K := by
    rw [e, abs_div, abs_of_pos hK]
    exact div_le_div_of_nonneg_right hr hK.le
  have a₀ := abs_le.mp h₀
  have a₁ := abs_le.mp h₁
  have a₂ := abs_le.mp h₂
  have a₃ := abs_le.mp h₃
  have a₄ := abs_le.mp h₄
  have aq := abs_le.mp hq
  rw [abs_le]
  constructor <;>
    linarith [a₀.1, a₀.2, a₁.1, a₁.2, a₂.1, a₂.2, a₃.1, a₃.2, a₄.1, a₄.2, aq.1, aq.2]

/-- **The stencil of a mixed difference.** If nine real numbers `x`, `y`, `w` (three rows of
three) are within `δ` of nine integers `a`, `m`, `c` over `K > 0`, and the mixed difference of
the integers is at most `H` in absolute value, then the mixed difference of the real numbers is
at most `H / K + 16 δ`: the products of the weights `1, -2, 1` add up to `16` in absolute
value. -/
theorem abs_mixedStencil_le {K δ : ℝ} (hK : 0 < K) {H : ℕ}
    {x₀ x₁ x₂ y₀ y₁ y₂ w₀ w₁ w₂ : ℝ} {a₀ a₁ a₂ m₀ m₁ m₂ c₀ c₁ c₂ : ℤ}
    (ha₀ : |x₀ - a₀ / K| ≤ δ) (ha₁ : |x₁ - a₁ / K| ≤ δ) (ha₂ : |x₂ - a₂ / K| ≤ δ)
    (hm₀ : |y₀ - m₀ / K| ≤ δ) (hm₁ : |y₁ - m₁ / K| ≤ δ) (hm₂ : |y₂ - m₂ / K| ≤ δ)
    (hc₀ : |w₀ - c₀ / K| ≤ δ) (hc₁ : |w₁ - c₁ / K| ≤ δ) (hc₂ : |w₂ - c₂ / K| ≤ δ)
    (hz : |(a₀ + c₀ - 2 * m₀) + (a₂ + c₂ - 2 * m₂) - 2 * (a₁ + c₁ - 2 * m₁)| ≤ (H : ℤ)) :
    |(x₀ - 2 * x₁ + x₂) - 2 * (y₀ - 2 * y₁ + y₂) + (w₀ - 2 * w₁ + w₂)| ≤ H / K + 16 * δ := by
  have hr : |((a₀ : ℝ) + c₀ - 2 * m₀) + ((a₂ : ℝ) + c₂ - 2 * m₂) -
      2 * ((a₁ : ℝ) + c₁ - 2 * m₁)| ≤ (H : ℝ) := by exact_mod_cast hz
  have e : ((a₀ : ℝ) / K - 2 * (a₁ / K) + a₂ / K) - 2 * ((m₀ : ℝ) / K - 2 * (m₁ / K) + m₂ / K) +
        ((c₀ : ℝ) / K - 2 * (c₁ / K) + c₂ / K) =
      (((a₀ : ℝ) + c₀ - 2 * m₀) + ((a₂ : ℝ) + c₂ - 2 * m₂) - 2 * ((a₁ : ℝ) + c₁ - 2 * m₁)) /
        K := by ring
  have hq : |((a₀ : ℝ) / K - 2 * (a₁ / K) + a₂ / K) -
        2 * ((m₀ : ℝ) / K - 2 * (m₁ / K) + m₂ / K) +
      ((c₀ : ℝ) / K - 2 * (c₁ / K) + c₂ / K)| ≤ H / K := by
    rw [e, abs_div, abs_of_pos hK]
    exact div_le_div_of_nonneg_right hr hK.le
  have ba₀ := abs_le.mp ha₀
  have ba₁ := abs_le.mp ha₁
  have ba₂ := abs_le.mp ha₂
  have bm₀ := abs_le.mp hm₀
  have bm₁ := abs_le.mp hm₁
  have bm₂ := abs_le.mp hm₂
  have bc₀ := abs_le.mp hc₀
  have bc₁ := abs_le.mp hc₁
  have bc₂ := abs_le.mp hc₂
  have bq := abs_le.mp hq
  rw [abs_le]
  constructor <;>
    linarith [ba₀.1, ba₀.2, ba₁.1, ba₁.2, ba₂.1, ba₂.2, bm₀.1, bm₀.2, bm₁.1, bm₁.2, bm₂.1,
      bm₂.2, bc₀.1, bc₀.2, bc₁.1, bc₁.2, bc₂.1, bc₂.2, bq.1, bq.2]

/-- The bound of a stencil on the scale `44 X` of the slots plus `16` slot errors `10⁻¹¹ / 44`
is the bound on the scale `X` plus `16 · 10⁻¹¹`, over `44`. -/
theorem stencilBound_eq (B X : ℝ) :
    B / (44 * X) + 16 * (1 / (44 * 10 ^ 11)) = (B / X + 16 / 10 ^ 11) / 44 := by
  ring

/-! ### The fourth differences and the mixed differences at the nodes -/

/-- The bound of the centred fourth differences in `β` of the entry `e` at the nodes. -/
def fourthBeta (e : Fin 6) : ℝ :=
  ((fourthBetaBound e : ℝ) / 2 ^ 430 + 16 / 10 ^ 11) / (44 * meshStep ^ 4)

/-- The bound of the centred fourth differences in `θ` of the entry `e` at the nodes. -/
def fourthTheta (e : Fin 6) : ℝ :=
  ((fourthThetaBound e : ℝ) / 2 ^ 430 + 16 / 10 ^ 11) / (44 * meshStep ^ 4)

/-- The bound of the mixed differences of the entry `e` at the nodes. -/
def mixed (e : Fin 6) : ℝ :=
  ((mixedBound e : ℝ) / 2 ^ 430 + 16 / 10 ^ 11) / (44 * meshStep ^ 4)

/-- **The fourth differences in `β` at the nodes.** If the tests of all rows pass, the centred
fourth difference in `β` of the entry `e` at the node `(i π / 2820, n π / 2820)`, `i, n ≤ 1410`,
is at most `fourthBeta e` in absolute value. The five values are those of the rows
`i - 2, …, i + 2`, with the reflected rows beyond the ends. Each is within `10⁻¹¹ / 44` of its
slot, and `rowFourthBeta_spec` bounds the fourth difference of the slots. -/
theorem abs_centralDiff_four_beta_le (h : ∀ j ≤ 1410, rowTest j = true)
    (h4 : ∀ j ≤ 1410, fourthTest j = true) (e : Fin 6) {i n : ℕ} (hi : i ≤ 1410)
    (hn : n ≤ 1410) :
    |centralDiff meshStep 4 (fun z ↦ (entryTable e).eval z (n * meshStep)) (i * meshStep)| ≤
      fourthBeta e := by
  have hi2 : i + 2 ≤ 2820 := by omega
  have ha₂ := abs_eval_sub_slotValue_le h (prevRow2_le hi) hn e
  have ha₁ := abs_eval_sub_slotValue_le h (prevRow_le hi) hn e
  have hm := abs_eval_sub_slotValue_le h hi hn e
  have hc₁ := abs_eval_sub_slotValue_le h (nextRow_le hi) hn e
  have hc₂ := abs_eval_sub_slotValue_le h (nextRow2_le i) hn e
  unfold slotValue at ha₂ ha₁ hm hc₁ hc₂
  have hb := rowFourthBeta_spec (fourthInner_parts (fourthInner_of_fourthTest (h4 i hi))).1 hn e
  have hK : (0 : ℝ) < 44 * 2 ^ 430 := by positivity
  have key := abs_fourthStencil_le hK ha₂ ha₁ hm hc₁ hc₂ hb
  have hh := pow_pos meshStep_pos 4
  rw [centralDiff_four, eval_sub_two_steps, eval_sub_step, eval_add_step,
    eval_add_two_steps e hi2, abs_div, abs_of_pos hh, fourthBeta]
  refine (div_le_div_of_nonneg_right ?_ hh.le).trans_eq (div_div _ _ _)
  exact key.trans_eq (stencilBound_eq _ _)

/-- **The fourth differences in `θ` at the nodes.** If the tests of all rows pass, the centred
fourth difference in `θ` of the entry `e` at the node `(i π / 2820, n π / 2820)`, `i, n ≤ 1410`,
is at most `fourthTheta e` in absolute value. The five values are those of the nodes
`n - 2, …, n + 2` of the row, each within `10⁻¹¹ / 44` of `thetaAtValue` at the indices
`n, …, n + 4`, and `rowFourthTheta_spec` bounds the fourth difference of these integers. -/
theorem abs_centralDiff_four_theta_le (h : ∀ j ≤ 1410, rowTest j = true)
    (h4 : ∀ j ≤ 1410, fourthTest j = true) (e : Fin 6) {i n : ℕ} (hi : i ≤ 1410)
    (hn : n ≤ 1410) :
    |centralDiff meshStep 4 (fun z ↦ (entryTable e).eval (i * meshStep) z) (n * meshStep)| ≤
      fourthTheta e := by
  have t₀ := abs_eval_theta_at_sub_le h e hi (m := n) (by omega)
    (y := n * meshStep - 2 * meshStep) rfl
  have t₁ := abs_eval_theta_at_sub_le h e hi (m := n + 1) (by omega)
    (y := n * meshStep - meshStep) (by push_cast; ring)
  have t₂ := abs_eval_theta_at_sub_le h e hi (m := n + 2) (by omega) (y := n * meshStep)
    (by push_cast; ring)
  have t₃ := abs_eval_theta_at_sub_le h e hi (m := n + 3) (by omega)
    (y := n * meshStep + meshStep) (by push_cast; ring)
  have t₄ := abs_eval_theta_at_sub_le h e hi (m := n + 4) (by omega)
    (y := n * meshStep + 2 * meshStep) (by push_cast; ring)
  have hb := rowFourthTheta_spec (fourthInner_parts (fourthInner_of_fourthTest (h4 i hi))).2.1
    hn e
  have hK : (0 : ℝ) < 44 * 2 ^ 430 := by positivity
  have key := abs_fourthStencil_le hK t₀ t₁ t₂ t₃ t₄ hb
  have hh := pow_pos meshStep_pos 4
  rw [centralDiff_four, abs_div, abs_of_pos hh, fourthTheta]
  refine (div_le_div_of_nonneg_right ?_ hh.le).trans_eq (div_div _ _ _)
  exact key.trans_eq (stencilBound_eq _ _)

/-- **The mixed differences at the nodes.** If the tests of all rows pass, the centred second
difference in `β` of the centred second difference in `θ` of the entry `e` at the node
`(i π / 2820, n π / 2820)`, `i, n ≤ 1410`, is at most `mixed e` in absolute value. The nine
values are those of the nodes `n - 1, n, n + 1` of the rows `i - 1, i, i + 1`, with the
reflected rows beyond the ends. Each is within `10⁻¹¹ / 44` of `thetaAtValue` of its row, and
`rowMixed_spec` bounds the mixed difference of these integers. -/
theorem abs_centralDiff_mixed_le (h : ∀ j ≤ 1410, rowTest j = true)
    (h4 : ∀ j ≤ 1410, fourthTest j = true) (e : Fin 6) {i n : ℕ} (hi : i ≤ 1410)
    (hn : n ≤ 1410) :
    |centralDiff meshStep 2
        (fun z ↦ centralDiff meshStep 2 (fun y ↦ (entryTable e).eval z y) (n * meshStep))
        (i * meshStep)| ≤ mixed e := by
  have hA := prevRow_le hi
  have hC := nextRow_le hi
  -- the three nodes of the row below
  have a₀ := abs_eval_theta_at_sub_le h e hA (m := n + 1) (by omega)
    (y := n * meshStep - meshStep) (by push_cast; ring)
  have a₁ := abs_eval_theta_at_sub_le h e hA (m := n + 2) (by omega) (y := n * meshStep)
    (by push_cast; ring)
  have a₂ := abs_eval_theta_at_sub_le h e hA (m := n + 3) (by omega)
    (y := n * meshStep + meshStep) (by push_cast; ring)
  -- of the row itself
  have m₀ := abs_eval_theta_at_sub_le h e hi (m := n + 1) (by omega)
    (y := n * meshStep - meshStep) (by push_cast; ring)
  have m₁ := abs_eval_theta_at_sub_le h e hi (m := n + 2) (by omega) (y := n * meshStep)
    (by push_cast; ring)
  have m₂ := abs_eval_theta_at_sub_le h e hi (m := n + 3) (by omega)
    (y := n * meshStep + meshStep) (by push_cast; ring)
  -- and of the row above
  have c₀ := abs_eval_theta_at_sub_le h e hC (m := n + 1) (by omega)
    (y := n * meshStep - meshStep) (by push_cast; ring)
  have c₁ := abs_eval_theta_at_sub_le h e hC (m := n + 2) (by omega) (y := n * meshStep)
    (by push_cast; ring)
  have c₂ := abs_eval_theta_at_sub_le h e hC (m := n + 3) (by omega)
    (y := n * meshStep + meshStep) (by push_cast; ring)
  have hb := rowMixed_spec (fourthInner_parts (fourthInner_of_fourthTest (h4 i hi))).2.2 hn e
  have hK : (0 : ℝ) < 44 * 2 ^ 430 := by positivity
  have key := abs_mixedStencil_le hK a₀ a₁ a₂ m₀ m₁ m₂ c₀ c₁ c₂ hb
  have hh := pow_pos meshStep_pos 4
  have e4 : meshStep ^ 2 * meshStep ^ 2 = meshStep ^ 4 := by ring
  -- `rw` unifies the pattern `fun z ↦ centralDiff k 2 (fun y ↦ f z y) c` of
  -- `centralDiff_two_centralDiff_two` with the goal, with `f := (entryTable e).eval`
  rw [centralDiff_two_centralDiff_two, eval_sub_step, eval_sub_step, eval_sub_step,
    eval_add_step, eval_add_step, eval_add_step, e4, abs_div, abs_of_pos hh, mixed]
  refine (div_le_div_of_nonneg_right ?_ hh.le).trans_eq (div_div _ _ _)
  exact key.trans_eq (stencilBound_eq _ _)

end NavierStokes.Nonuniqueness.Exact.November.Strain

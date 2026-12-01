/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.ColumnSums
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientColumnSums
public import NavierStokes.Nonuniqueness.Exact.OddFields.StageSlots

/-!
# The exact rows of the gradient programs of a stored odd field

## Motivation

The gradient programs (`Exact/OddFields/GradientPrograms.lean`) have five first-stage rows per
field and node `β`, for the gradient bounds of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, p. 43). A row is a sum over its terms `k` of a data row times a number of the
mode `k`. Which numbers of the field are these sums, if the numbers of the modes are exact?

## The idea

A slot `l` of a data row is a numerator of the radial or the swirl array, so the sum over the
terms is `2^D` times the array of the column `l` against the numbers of the modes
(`sum_signedSlot_stageData_mul`, for any numbers). With `d ρ = sin β (cos β ρ' - sin β ρ)`:

* for a mode `t`, `8t - fourDivergence = -4 d t`, by the addition formulas, so the flow rows
  are `-4 d` of the radial and of the swirl column sum;
* the polar column sum is `-1/(4μ_l)` times the radial array against `fourDivergence`, a
  trigonometric sum that is differentiated term by term, and `4 d` of a sine or cosine of
  frequency `g` is `(g+1) t(g+2) - (g-1) t(g-2) - 2 t(g)`. So sixteen times `d` of the
  divergence of a mode is the combination of five words `sixteenSlope`, and the slope row is
  `-16 μ_l d` of the polar column sum.

`gradRadialRow c l β` is `d` of the column sum of the component `c` over the scale `s`.

## Main results

* `eight_mul_radialMode_sub_fourDivergence` (scope: all columns, all modes, all `β`):
  `8t - fourDivergence = -4 sin β (cos β t' - sin β t)` for a radial mode `t`.
* `fourDivergenceSlope`, `hasDerivAt_fourDivergence` (all modes, all `β`): the derivative of
  `fourDivergence`.
* `sixteenSlope`, `four_mul_slopeFactor_fourDivergence` (all modes, all `β`): the five words
  are `4 sin β (cos β F' - sin β F)` for `F = fourDivergence`.
* `slopeMode` (definition, all `M`, `k`, `β`): the number of the term `k` of the slope row.
* `CandidateCoefficients.sum_radial_mul_flow`, `sum_swirl_mul_flow`,
  `sum_radial_mul_sixteenSlope`, `scale_mul_gradRadialRow` (all stored odd fields, all columns,
  all `β`; the last for a scale that is not zero): the arrays against these numbers.
* `sum_signedSlot_stageData_mul`, `sum_signedSlot_stageData_two_mul` (all fields with
  `FieldRows`, all `M`, all columns, all numbers `g k` of the modes): the data rows against
  any numbers.
* `stageMode_false_sin`, `stageMode_false_cos`, `stageMode_false_one_lt`,
  `stageMode_false_one_ge` (all `N`, `M`, nodes, terms): the numbers `stageMode` at
  `last = false`, written out.
* `sum_stageData_mul_stageMode_zero`, `sum_stageData_mul_stageMode_two` (all fields with
  `FieldRows`, all `N`, `M`, all nodes `a π/(2N)`, all columns): the rows `A` and `C` of
  triple `1` are `2^D` times the column sum over `2^10`, with `last = false` at every node.
* `sum_stageData_mul_flow`, `sum_stageData_mul_swirlFlow` (the same scope, scale not zero):
  the rows of triple `0` are `2^D` times `-(4 s / 2^11) gradRadialRow c l β`, `c = 0` and `2`.
* `sum_stageData_mul_slopeMode` (all fields with `FieldRows`, all `M`, columns and `β`, scale
  not zero): the slope row is `2^D` times `-(μ_l s / 2^18) gradRadialRow 1 l β`.

## Relations

Uses `columnValue_one_eq`, `four_mul_radialDivergence_radialMode` (`ColumnSums.lean`),
`columnSlope`, `gradRadialRow`, `hasDerivAt_columnValue_columnSlope`
(`GradientColumnSums.lean`), `signedSlot_stageData` (`StageSlots.lean`), `FieldRows`,
`stageMode`, `fourDivergence` (`StageValues.lean`). The twin for the mass rows is
`sum_stageData_mul_stageMode` (`StageSound.lean`), which ties `last` to the row `303`; its
three cases are instances of the two statements for any numbers here, and it is not rewritten
through them. The numbers of the rows are those of the module docstring of
`GradientPrograms.lean`: `4 stageMode 0 - stageMode 1` for the flow rows, the five words over
`2^22` for the slope row.

## What stays open

The rows are stated with `stageMode` and `slopeMode`. `GradientCoefs.lean` uses `sixteenSlope`,
`slopeMode` and the four lemmas on `stageMode` at `last = false` from here, and
`GradientModeRows.lean` restates the five rows with `gradientMode`. The bound of the numbers
of the slope row is `abs_slopeCoef_sub_le` (`GradientSlopeCoefs.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open Finset

/-! ### The factor `4 sin β (cos β t' - sin β t)` of one frequency -/

/-- For a sine of frequency `g`: `4 sin β (cos β · g cos(gβ) - sin β sin(gβ)) =
(g+1) sin((g+2)β) - (g-1) sin((g-2)β) - 2 sin(gβ)`. -/
private theorem four_mul_slopeFactor_sin (g β : ℝ) :
    4 * (Real.sin β * (Real.cos β * (g * Real.cos (g * β)) - Real.sin β * Real.sin (g * β))) =
      (g + 1) * Real.sin ((g + 2) * β) - (g - 1) * Real.sin ((g - 2) * β) -
        2 * Real.sin (g * β) := by
  have h1 := Real.sin_add (g * β) (2 * β)
  have h2 := Real.sin_sub (g * β) (2 * β)
  have hs := Real.sin_two_mul β
  have hc := Real.cos_two_mul β
  have hsq := Real.sin_sq_add_cos_sq β
  rw [show g * β + 2 * β = (g + 2) * β by ring] at h1
  rw [show g * β - 2 * β = (g - 2) * β by ring] at h2
  linear_combination (-(g + 1)) * h1 + (g - 1) * h2 - 2 * g * Real.cos (g * β) * hs -
    2 * Real.sin (g * β) * hc - 4 * Real.sin (g * β) * hsq

/-- For a cosine of frequency `g`: `4 sin β (cos β · (-g sin(gβ)) - sin β cos(gβ)) =
(g+1) cos((g+2)β) - (g-1) cos((g-2)β) - 2 cos(gβ)`. -/
private theorem four_mul_slopeFactor_cos (g β : ℝ) :
    4 * (Real.sin β * (Real.cos β * (-(g * Real.sin (g * β))) -
        Real.sin β * Real.cos (g * β))) =
      (g + 1) * Real.cos ((g + 2) * β) - (g - 1) * Real.cos ((g - 2) * β) -
        2 * Real.cos (g * β) := by
  have h1 := Real.cos_add (g * β) (2 * β)
  have h2 := Real.cos_sub (g * β) (2 * β)
  have hs := Real.sin_two_mul β
  have hc := Real.cos_two_mul β
  have hsq := Real.sin_sq_add_cos_sq β
  rw [show g * β + 2 * β = (g + 2) * β by ring] at h1
  rw [show g * β - 2 * β = (g - 2) * β by ring] at h2
  linear_combination (-(g + 1)) * h1 + (g - 1) * h2 + 2 * g * Real.sin (g * β) * hs -
    2 * Real.cos (g * β) * hc - 4 * Real.cos (g * β) * hsq

/-! ### The flow of a radial mode -/

/-- For a mode of the later columns, `8 sin((2m+2)β) - fourDivergence` is
`-4 sin β (cos β t' - sin β t)` with `t = sin((2m+2)β)`, for every `m` and `β`. -/
theorem fourDivergence_false_flow (m : ℕ) (β : ℝ) :
    8 * Real.sin ((2 * (m : ℝ) + 2) * β) - fourDivergence false m β =
      -4 * (Real.sin β * (Real.cos β * ((2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 2) * β)) -
        Real.sin β * Real.sin ((2 * (m : ℝ) + 2) * β))) := by
  have h := four_mul_slopeFactor_sin (2 * (m : ℝ) + 2) β
  rw [show (2 * (m : ℝ) + 2 + 2) * β = (2 * (m : ℝ) + 4) * β by ring,
    show (2 * (m : ℝ) + 2 - 2) * β = 2 * (m : ℝ) * β by ring] at h
  rw [fourDivergence, ite_eq_right (by decide : ¬false = true)]
  linear_combination h

/-- For a mode of the first column, `8 cos((2m+1)β) - fourDivergence` is
`-4 sin β (cos β t' - sin β t)` with `t = cos((2m+1)β)`, for every `m` and `β`. -/
theorem fourDivergence_true_flow (m : ℕ) (β : ℝ) :
    8 * Real.cos ((2 * (m : ℝ) + 1) * β) - fourDivergence true m β =
      -4 * (Real.sin β * (Real.cos β *
          (-((2 * (m : ℝ) + 1) * Real.sin ((2 * (m : ℝ) + 1) * β))) -
        Real.sin β * Real.cos ((2 * (m : ℝ) + 1) * β))) := by
  have h := four_mul_slopeFactor_cos (2 * (m : ℝ) + 1) β
  rw [show (2 * (m : ℝ) + 1 + 2) * β = (2 * (m : ℝ) + 3) * β by ring,
    show (2 * (m : ℝ) + 1 - 2) * β = (2 * (m : ℝ) - 1) * β by ring] at h
  rw [fourDivergence, ite_eq_left (rfl : true = true)]
  linear_combination h

/-- **The flow of a radial mode.** For every column `l`, every `m` and every `β`,
`8 t - fourDivergence = -4 sin β (cos β t' - sin β t)` for the radial mode `t = radialMode l m`
and its derivative: `2t - Div t = -d t`, times four. -/
theorem eight_mul_radialMode_sub_fourDivergence (l m : ℕ) (β : ℝ) :
    8 * radialMode l m β - fourDivergence (decide (l = 0)) m β =
      -4 * (Real.sin β * (Real.cos β * radialModeDerivative l m β -
        Real.sin β * radialMode l m β)) := by
  by_cases hl : l = 0
  · rw [radialMode, ite_eq_left hl, radialModeDerivative, ite_eq_left hl, decide_eq_true hl,
      oddCosineMode]
    linear_combination fourDivergence_true_flow m β
  · rw [radialMode, ite_eq_right hl, radialModeDerivative, ite_eq_right hl, decide_eq_false hl,
      evenSineMode]
    linear_combination fourDivergence_false_flow m β

/-! ### The slope of the divergence of a radial mode -/

/-- The `β`-derivative of `fourDivergence first m` at `β`, term by term. -/
def fourDivergenceSlope (first : Bool) (m : ℕ) (β : ℝ) : ℝ :=
  if first then
    6 * -((2 * (m : ℝ) + 1) * Real.sin ((2 * (m : ℝ) + 1) * β)) +
        (2 * (m : ℝ) + 2) * -((2 * (m : ℝ) + 3) * Real.sin ((2 * (m : ℝ) + 3) * β)) -
      2 * (m : ℝ) * -((2 * (m : ℝ) - 1) * Real.sin ((2 * (m : ℝ) - 1) * β))
  else
    6 * ((2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 2) * β)) +
        (2 * (m : ℝ) + 3) * ((2 * (m : ℝ) + 4) * Real.cos ((2 * (m : ℝ) + 4) * β)) -
      (2 * (m : ℝ) + 1) * (2 * (m : ℝ) * Real.cos (2 * (m : ℝ) * β))

/-- Sixteen times `sin β (cos β F' - sin β F)` for the compactified divergence `F` of a radial
mode of frequency `f`, as five words: `(f+1)(f+3) t(f+4) + 4(f+1) t(f+2) - (2f²+14) t(f) -
4(f-1) t(f-2) + (f-1)(f-3) t(f-4)`, with `t = cos`, `f = 2m+1` for the first column and
`t = sin`, `f = 2m+2` for the later ones. -/
def sixteenSlope (first : Bool) (m : ℕ) (β : ℝ) : ℝ :=
  if first then
    (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 4) * Real.cos ((2 * (m : ℝ) + 5) * β) +
          4 * (2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 3) * β) -
        (2 * (2 * (m : ℝ) + 1) ^ 2 + 14) * Real.cos ((2 * (m : ℝ) + 1) * β) -
      4 * (2 * (m : ℝ)) * Real.cos ((2 * (m : ℝ) - 1) * β) +
      2 * (m : ℝ) * (2 * (m : ℝ) - 2) * Real.cos ((2 * (m : ℝ) - 3) * β)
  else
    (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 5) * Real.sin ((2 * (m : ℝ) + 6) * β) +
          4 * (2 * (m : ℝ) + 3) * Real.sin ((2 * (m : ℝ) + 4) * β) -
        (2 * (2 * (m : ℝ) + 2) ^ 2 + 14) * Real.sin ((2 * (m : ℝ) + 2) * β) -
      4 * (2 * (m : ℝ) + 1) * Real.sin (2 * (m : ℝ) * β) +
      (2 * (m : ℝ) + 1) * (2 * (m : ℝ) - 1) * Real.sin ((2 * (m : ℝ) - 2) * β)

/-- The number that the term `k` of the slope row of a field with `M` radial modes stands for
at `β`: `sixteenSlope` over `2^22`, of the later columns for `k < M` and of the first column
for `k ≥ M`. -/
def slopeMode (M k : ℕ) (β : ℝ) : ℝ :=
  (if k < M then sixteenSlope false k β else sixteenSlope true (k - M) β) / 2 ^ 22

/-- `sin(c t)` has the derivative `c cos(c β)` at `β`. -/
private theorem hasDerivAt_sin_const_mul (c β : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (c * t)) (c * Real.cos (c * β)) β :=
  (((hasDerivAt_id' β).const_mul c).sin).congr_deriv (by ring)

/-- `cos(c t)` has the derivative `-(c sin(c β))` at `β`. -/
private theorem hasDerivAt_cos_const_mul (c β : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (c * t)) (-(c * Real.sin (c * β))) β :=
  (((hasDerivAt_id' β).const_mul c).cos).congr_deriv (by ring)

/-- **`fourDivergence` has the derivative `fourDivergenceSlope`**, for both kinds of modes,
every `m` and every `β`: its three terms are differentiated one by one. -/
theorem hasDerivAt_fourDivergence (first : Bool) (m : ℕ) (β : ℝ) :
    HasDerivAt (fourDivergence first m) (fourDivergenceSlope first m β) β := by
  cases first
  · have hf : fourDivergence false m = fun t : ℝ ↦
        6 * Real.sin ((2 * (m : ℝ) + 2) * t) +
            (2 * (m : ℝ) + 3) * Real.sin ((2 * (m : ℝ) + 4) * t) -
          (2 * (m : ℝ) + 1) * Real.sin (2 * (m : ℝ) * t) := by
      funext t
      rw [fourDivergence, ite_eq_right (by decide : ¬false = true)]
    rw [hf, fourDivergenceSlope, ite_eq_right (by decide : ¬false = true)]
    exact (((hasDerivAt_sin_const_mul _ β).const_mul _).fun_add
      ((hasDerivAt_sin_const_mul _ β).const_mul _)).fun_sub
      ((hasDerivAt_sin_const_mul _ β).const_mul _)
  · have hf : fourDivergence true m = fun t : ℝ ↦
        6 * Real.cos ((2 * (m : ℝ) + 1) * t) +
            (2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 3) * t) -
          2 * (m : ℝ) * Real.cos ((2 * (m : ℝ) - 1) * t) := by
      funext t
      rw [fourDivergence, ite_eq_left (rfl : true = true)]
    rw [hf, fourDivergenceSlope, ite_eq_left (rfl : true = true)]
    exact (((hasDerivAt_cos_const_mul _ β).const_mul _).fun_add
      ((hasDerivAt_cos_const_mul _ β).const_mul _)).fun_sub
      ((hasDerivAt_cos_const_mul _ β).const_mul _)

/-- **The five words.** For both kinds of modes, every `m` and every `β`,
`4 sin β (cos β F' - sin β F) = sixteenSlope` for `F = fourDivergence` and its derivative
`F' = fourDivergenceSlope`: the factor of one frequency `g` is
`(g+1) t(g+2) - (g-1) t(g-2) - 2 t(g)`, at the three frequencies of `fourDivergence`. -/
theorem four_mul_slopeFactor_fourDivergence (first : Bool) (m : ℕ) (β : ℝ) :
    4 * (Real.sin β * (Real.cos β * fourDivergenceSlope first m β -
      Real.sin β * fourDivergence first m β)) = sixteenSlope first m β := by
  cases first
  · have h0 := four_mul_slopeFactor_sin (2 * (m : ℝ) + 2) β
    have hp := four_mul_slopeFactor_sin (2 * (m : ℝ) + 4) β
    have hm := four_mul_slopeFactor_sin (2 * (m : ℝ)) β
    rw [show (2 * (m : ℝ) + 2 + 2) * β = (2 * (m : ℝ) + 4) * β by ring,
      show (2 * (m : ℝ) + 2 - 2) * β = 2 * (m : ℝ) * β by ring] at h0
    rw [show (2 * (m : ℝ) + 4 + 2) * β = (2 * (m : ℝ) + 6) * β by ring,
      show (2 * (m : ℝ) + 4 - 2) * β = (2 * (m : ℝ) + 2) * β by ring] at hp
    rw [fourDivergenceSlope, ite_eq_right (by decide : ¬false = true), fourDivergence,
      ite_eq_right (by decide : ¬false = true), sixteenSlope,
      ite_eq_right (by decide : ¬false = true)]
    linear_combination 6 * h0 + (2 * (m : ℝ) + 3) * hp - (2 * (m : ℝ) + 1) * hm
  · have h0 := four_mul_slopeFactor_cos (2 * (m : ℝ) + 1) β
    have hp := four_mul_slopeFactor_cos (2 * (m : ℝ) + 3) β
    have hm := four_mul_slopeFactor_cos (2 * (m : ℝ) - 1) β
    rw [show (2 * (m : ℝ) + 1 + 2) * β = (2 * (m : ℝ) + 3) * β by ring,
      show (2 * (m : ℝ) + 1 - 2) * β = (2 * (m : ℝ) - 1) * β by ring] at h0
    rw [show (2 * (m : ℝ) + 3 + 2) * β = (2 * (m : ℝ) + 5) * β by ring,
      show (2 * (m : ℝ) + 3 - 2) * β = (2 * (m : ℝ) + 1) * β by ring] at hp
    rw [show (2 * (m : ℝ) - 1 + 2) * β = (2 * (m : ℝ) + 1) * β by ring,
      show (2 * (m : ℝ) - 1 - 2) * β = (2 * (m : ℝ) - 3) * β by ring] at hm
    rw [fourDivergenceSlope, ite_eq_left (rfl : true = true), fourDivergence,
      ite_eq_left (rfl : true = true), sixteenSlope, ite_eq_left (rfl : true = true)]
    linear_combination 6 * h0 + (2 * (m : ℝ) + 2) * hp - 2 * (m : ℝ) * hm

namespace CandidateCoefficients

variable {M L : ℕ} (B : CandidateCoefficients M L)

/-! ### The arrays against the numbers of the modes -/

/-- **The radial array against the flow of the radial modes**, for every stored odd field,
every column `l` and every `β`: `∑ₘ a_{ml} (8 t_m - fourDivergence_m) = -4 d A_l` with the
radial column sum `A_l` and `d ρ = sin β (cos β ρ' - sin β ρ)`. Term by term it is
`eight_mul_radialMode_sub_fourDivergence`. -/
theorem sum_radial_mul_flow (l : Fin L) (β : ℝ) :
    ∑ m : Fin M, B.radial m l *
        (8 * radialMode l m β - fourDivergence (decide ((l : ℕ) = 0)) m β) =
      -4 * (Real.sin β * (Real.cos β * B.columnSlope 0 l β -
        Real.sin β * B.columnValue 0 l β)) := by
  have hv : B.columnValue 0 l β = ∑ m : Fin M, B.radial m l * radialMode l m β := by
    change radialEvaluation M l β (fun m ↦ B.radial m l) = _
    simp only [radialEvaluation, LinearMap.coe_mk, AddHom.coe_mk]
  have hs : B.columnSlope 0 l β =
      ∑ m : Fin M, B.radial m l * radialModeDerivative l m β := rfl
  rw [hv, hs, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [eight_mul_radialMode_sub_fourDivergence]
  ring

/-- **The swirl array against the flow of the even sines**, for every stored odd field, every
column `l` and every `β`: `∑ₘ c_{ml} (8 sin((2m+2)β) - fourDivergence false m β) = -4 d C_l`
with the swirl column sum `C_l`. Term by term it is `fourDivergence_false_flow`. -/
theorem sum_swirl_mul_flow (l : Fin L) (β : ℝ) :
    ∑ m : Fin M, B.swirl m l * (8 * evenSineMode m β - fourDivergence false m β) =
      -4 * (Real.sin β * (Real.cos β * B.columnSlope 2 l β -
        Real.sin β * B.columnValue 2 l β)) := by
  have hv : B.columnValue 2 l β = ∑ m : Fin M, B.swirl m l * evenSineMode m β := rfl
  have hs : B.columnSlope 2 l β = ∑ m : Fin M, B.swirl m l *
      ((2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 2) * β)) := rfl
  rw [hv, hs, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  have h := fourDivergence_false_flow m β
  rw [evenSineMode]
  linear_combination B.swirl m l * h

/-- The cancellation of `μ` in the slope of the polar column sum. -/
private theorem slope_cancel (μ a b s c : ℝ) (hμ : μ ≠ 0) :
    4 * (s * (c * a - s * b)) =
      -(16 * μ) * (s * (c * (-μ⁻¹ * (a / 4)) - s * (-μ⁻¹ * (b / 4)))) := by
  have h := mul_inv_cancel₀ hμ
  linear_combination (-4 * (s * (c * a - s * b))) * h

/-- **The radial array against the five words**, for every stored odd field, every column `l`
and every `β`: `∑ₘ a_{ml} sixteenSlope_m = -16 μ_l d P_l` with the polar column sum `P_l` and
`μ_l = (2l+1)(2l+2)`. The polar column sum is `-1/(4μ_l)` times the radial array against
`fourDivergence` (`columnValue_one_eq`), its slope is the same combination of the derivatives,
because a derivative is unique, and term by term the five words are
`four_mul_slopeFactor_fourDivergence`. -/
theorem sum_radial_mul_sixteenSlope (l : Fin L) (β : ℝ) :
    ∑ m : Fin M, B.radial m l * sixteenSlope (decide ((l : ℕ) = 0)) m β =
      -(16 * angularEigenvalue l) * (Real.sin β * (Real.cos β * B.columnSlope 1 l β -
        Real.sin β * B.columnValue 1 l β)) := by
  have hμ : angularEigenvalue l ≠ 0 := by
    unfold angularEigenvalue
    positivity
  have h4 : ∀ t : ℝ, ∑ m : Fin M, B.radial m l * fourDivergence (decide ((l : ℕ) = 0)) m t =
      4 * ∑ m : Fin M, B.radial m l * radialDivergence (radialMode l m) t := fun t ↦ by
    rw [mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← four_mul_radialDivergence_radialMode]
    ring
  have hval : ∀ t : ℝ, B.columnValue 1 l t = -(angularEigenvalue l)⁻¹ *
      ((∑ m : Fin M, B.radial m l * fourDivergence (decide ((l : ℕ) = 0)) m t) / 4) :=
    fun t ↦ by
      rw [B.columnValue_one_eq l t, h4 t]
      ring
  have hd : HasDerivAt
      (fun t : ℝ ↦ ∑ m : Fin M, B.radial m l * fourDivergence (decide ((l : ℕ) = 0)) m t)
      (∑ m : Fin M, B.radial m l * fourDivergenceSlope (decide ((l : ℕ) = 0)) m β) β :=
    HasDerivAt.fun_sum fun (m : Fin M) _ ↦
      (hasDerivAt_fourDivergence (decide ((l : ℕ) = 0)) m β).const_mul (B.radial m l)
  have hd1 : HasDerivAt (fun t : ℝ ↦ B.columnValue 1 l t) (-(angularEigenvalue l)⁻¹ *
      ((∑ m : Fin M, B.radial m l * fourDivergenceSlope (decide ((l : ℕ) = 0)) m β) / 4)) β := by
    have hfun : (fun t : ℝ ↦ B.columnValue 1 l t) = fun t : ℝ ↦ -(angularEigenvalue l)⁻¹ *
        ((∑ m : Fin M, B.radial m l * fourDivergence (decide ((l : ℕ) = 0)) m t) / 4) :=
      funext hval
    rw [hfun]
    exact (hd.div_const 4).const_mul (-(angularEigenvalue l)⁻¹)
  have hslope : B.columnSlope 1 l β = -(angularEigenvalue l)⁻¹ *
      ((∑ m : Fin M, B.radial m l * fourDivergenceSlope (decide ((l : ℕ) = 0)) m β) / 4) :=
    (B.hasDerivAt_columnValue_columnSlope 1 l β).unique hd1
  have hsum : ∑ m : Fin M, B.radial m l * sixteenSlope (decide ((l : ℕ) = 0)) m β =
      4 * (Real.sin β * (Real.cos β *
          (∑ m : Fin M, B.radial m l * fourDivergenceSlope (decide ((l : ℕ) = 0)) m β) -
        Real.sin β * ∑ m : Fin M, B.radial m l * fourDivergence (decide ((l : ℕ) = 0)) m β)) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← four_mul_slopeFactor_fourDivergence]
    ring
  rw [hslope, hval β, hsum]
  exact slope_cancel _ _ _ _ _ hμ

/-- For a scale that is not zero, `s · gradRadialRow c l β = sin β (cos β X' - sin β X)` with
the column sum `X` of the component `c` and its slope, for every column and every `β`. -/
theorem scale_mul_gradRadialRow (hs : B.scale ≠ 0) (c : Fin 3) (l : Fin L) (β : ℝ) :
    B.scale * B.gradRadialRow c l β =
      Real.sin β * (Real.cos β * B.columnSlope c l β - Real.sin β * B.columnValue c l β) := by
  rw [gradRadialRow, ← mul_assoc, mul_one_div, div_self hs, one_mul]

end CandidateCoefficients

end NavierStokes.SpectralProfile.Eigenpair

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics Finset
open NavierStokes.SpectralProfile.Eigenpair

/-! ### The data rows against any numbers of the modes -/

/-- **The radial data rows against any numbers.** For a field with `FieldRows`, a component
`c ≠ 2`, every column `l` and all numbers `g k` of the terms, the sum over the `2M` terms of
the slot `l` of the data row times `g k` is `2^D` times the radial array of the column `l`
against `g m` for `l ≥ 1` and against `g (M + m)` for `l = 0`: the terms `k < M` carry the
columns `l ≥ 1` and the terms `k ≥ M` the column `0`. -/
theorem sum_signedSlot_stageData_mul {M : ℕ} {B : CandidateCoefficients M 150} {D w d : ℕ}
    {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) {c : ℕ} (hc : c ≠ 2) (l : Fin 150)
    (g : ℕ → ℝ) :
    ∑ k ∈ range (2 * M), (signedSlot w l (stageData w M rad sw c k) : ℝ) * g k =
      2 ^ D * ∑ m : Fin M, B.radial m l * (if (l : ℕ) = 0 then g (M + m) else g m) := by
  have h2D : (2 : ℝ) ^ D ≠ 0 := by positivity
  have hrad : ∀ m : Fin M, (signedSlot w l (rad m) : ℝ) = 2 ^ D * B.radial m l := fun m ↦ by
    rw [hB.rad_eq m l]
    field_simp
  rw [two_mul, sum_range_add, mul_sum,
    ← Fin.sum_univ_eq_sum_range
      (fun k ↦ (signedSlot w l (stageData w M rad sw c k) : ℝ) * g k) M,
    ← Fin.sum_univ_eq_sum_range
      (fun k ↦ (signedSlot w l (stageData w M rad sw c (M + k)) : ℝ) * g (M + k)) M,
    ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [signedSlot_stageData l.isLt, ite_eq_right hc, ite_eq_left m.isLt,
    signedSlot_stageData l.isLt, ite_eq_right hc, ite_eq_right (by omega : ¬M + (m : ℕ) < M),
    Nat.add_sub_cancel_left]
  by_cases hl0 : (l : ℕ) = 0
  · have hr := hrad m
    rw [hl0] at hr
    rw [ite_eq_left hl0, ite_eq_left hl0, ite_eq_left hl0, hr, Int.cast_zero]
    ring
  · rw [ite_eq_right hl0, ite_eq_right hl0, ite_eq_right hl0, hrad m, Int.cast_zero]
    ring

/-- **The swirl data rows against any numbers.** For a field with `FieldRows`, every column
`l` and all numbers `g k` of the terms, the sum over the `M` terms of the slot `l` of the swirl
row times `g k` is `2^D` times the swirl array of the column `l` against `g`. -/
theorem sum_signedSlot_stageData_two_mul {M : ℕ} {B : CandidateCoefficients M 150}
    {D w d : ℕ} {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (l : Fin 150) (g : ℕ → ℝ) :
    ∑ k ∈ range M, (signedSlot w l (stageData w M rad sw 2 k) : ℝ) * g k =
      2 ^ D * ∑ m : Fin M, B.swirl m l * g m := by
  have h2D : (2 : ℝ) ^ D ≠ 0 := by positivity
  have hsw : ∀ m : Fin M, (signedSlot w l (sw m) : ℝ) = 2 ^ D * B.swirl m l := fun m ↦ by
    rw [hB.sw_eq m l]
    field_simp
  rw [mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun k ↦ (signedSlot w l (stageData w M rad sw 2 k) : ℝ) * g k) M]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [signedSlot_stageData (c := 2) l.isLt, ite_eq_left (rfl : (2 : ℕ) = 2), hsw m]
  ring

/-! ### The numbers `stageMode` at `last = false` -/

/-- At `last = false` the number of a term of the later kind of the radial component or of
the swirl is `sin((2k+2)β) / 2^10` at the node `β = a π/(2N)`. -/
theorem stageMode_false_sin {N M a c k : ℕ} (hc : c ≠ 1) (hk : c = 2 ∨ k < M) :
    stageMode N M a false c k = evenSineMode k (a * Real.pi / (2 * N)) / 2 ^ 10 := by
  rw [stageMode, ite_eq_right hc, ite_eq_left hk, ite_eq_right (by decide : ¬false = true),
    evenSineMode]

/-- At `last = false` the number of a term `k ≥ M` of the radial component is
`cos((2(k-M)+1)β) / 2^10` at the node `β = a π/(2N)`. -/
theorem stageMode_false_cos {N M a c k : ℕ} (hc : c ≠ 1) (hc2 : c ≠ 2) (hk : M ≤ k) :
    stageMode N M a false c k = oddCosineMode (k - M) (a * Real.pi / (2 * N)) / 2 ^ 10 := by
  rw [stageMode, ite_eq_right hc, ite_eq_right (by omega : ¬(c = 2 ∨ k < M)),
    ite_eq_right (by decide : ¬false = true), oddCosineMode]

/-- At `last = false` the number of a term `k < M` of the polar component is
`fourDivergence false k β / 2^11` at the node `β = a π/(2N)`. -/
theorem stageMode_false_one_lt {N M a k : ℕ} (hk : k < M) :
    stageMode N M a false 1 k = fourDivergence false k (a * Real.pi / (2 * N)) / 2 ^ 11 := by
  rw [stageMode, ite_eq_left (rfl : (1 : ℕ) = 1), ite_eq_right (by decide : ¬false = true),
    ite_eq_left hk]

/-- At `last = false` the number of a term `k ≥ M` of the polar component is
`fourDivergence true (k - M) β / 2^11` at the node `β = a π/(2N)`. -/
theorem stageMode_false_one_ge {N M a k : ℕ} (hk : M ≤ k) :
    stageMode N M a false 1 k =
      fourDivergence true (k - M) (a * Real.pi / (2 * N)) / 2 ^ 11 := by
  rw [stageMode, ite_eq_left (rfl : (1 : ℕ) = 1), ite_eq_right (by decide : ¬false = true),
    ite_eq_right (by omega : ¬k < M)]

/-! ### The five rows -/

/-- **The row `A` of triple `1`.** For a field with `FieldRows`, every node `β = a π/(2N)`
and every column `l`, the sum over the terms of the radial data row times
`stageMode N M a false 0 k` is `2^D` times the radial column sum over `2^10`. No node is
special: `last = false` at every `a`. -/
theorem sum_stageData_mul_stageMode_zero {M : ℕ} {B : CandidateCoefficients M 150}
    {D w d : ℕ} {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (N a : ℕ) (l : Fin 150) :
    ∑ k ∈ range (stageCount M 0), (signedSlot w l (stageData w M rad sw 0 k) : ℝ) *
        stageMode N M a false 0 k =
      2 ^ D * (B.columnValue 0 l (a * Real.pi / (2 * N)) / 2 ^ 10) := by
  have hcount : stageCount M 0 = 2 * M := rfl
  have hv : B.columnValue 0 l (a * Real.pi / (2 * N)) =
      ∑ m : Fin M, B.radial m l * radialMode l m (a * Real.pi / (2 * N)) := by
    change radialEvaluation M l _ (fun m ↦ B.radial m l) = _
    simp only [radialEvaluation, LinearMap.coe_mk, AddHom.coe_mk]
  have hg : ∀ m : Fin M, (if (l : ℕ) = 0 then stageMode N M a false 0 (M + m)
      else stageMode N M a false 0 m) = radialMode l m (a * Real.pi / (2 * N)) / 2 ^ 10 :=
    fun m ↦ by
      by_cases hl0 : (l : ℕ) = 0
      · rw [ite_eq_left hl0,
          stageMode_false_cos (c := 0) (by decide) (by decide) (Nat.le_add_right M m),
          Nat.add_sub_cancel_left, radialMode, ite_eq_left hl0]
      · rw [ite_eq_right hl0, stageMode_false_sin (c := 0) (by decide) (Or.inr m.isLt),
          radialMode, ite_eq_right hl0]
  have hsum : ∑ m : Fin M, B.radial m l * (if (l : ℕ) = 0 then stageMode N M a false 0 (M + m)
      else stageMode N M a false 0 m) =
      (∑ m : Fin M, B.radial m l * radialMode l m (a * Real.pi / (2 * N))) * (1 / 2 ^ 10) := by
    rw [sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [hg m]
    ring
  rw [hcount, sum_signedSlot_stageData_mul hB (c := 0) (by decide) l (stageMode N M a false 0),
    hv, hsum]
  ring

/-- **The row `C` of triple `1`.** For a field with `FieldRows`, every node `β = a π/(2N)`
and every column `l`, the sum over the terms of the swirl data row times
`stageMode N M a false 2 k` is `2^D` times the swirl column sum over `2^10`. -/
theorem sum_stageData_mul_stageMode_two {M : ℕ} {B : CandidateCoefficients M 150}
    {D w d : ℕ} {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (N a : ℕ) (l : Fin 150) :
    ∑ k ∈ range (stageCount M 2), (signedSlot w l (stageData w M rad sw 2 k) : ℝ) *
        stageMode N M a false 2 k =
      2 ^ D * (B.columnValue 2 l (a * Real.pi / (2 * N)) / 2 ^ 10) := by
  have hcount : stageCount M 2 = M := rfl
  have hv : B.columnValue 2 l (a * Real.pi / (2 * N)) =
      ∑ m : Fin M, B.swirl m l * evenSineMode m (a * Real.pi / (2 * N)) := rfl
  have hsum : ∑ m : Fin M, B.swirl m l * stageMode N M a false 2 m =
      (∑ m : Fin M, B.swirl m l * evenSineMode m (a * Real.pi / (2 * N))) * (1 / 2 ^ 10) := by
    rw [sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [stageMode_false_sin (c := 2) (by decide) (Or.inl rfl)]
    ring
  rw [hcount, sum_signedSlot_stageData_two_mul hB l (stageMode N M a false 2), hv, hsum]
  ring

/-- **The flow row of the radial rows (triple `0`, `c = 0` and `c = 1`).** For a field with
`FieldRows` and a scale `s ≠ 0`, a component `c ≠ 2`, every node `β = a π/(2N)` and every
column `l`, the sum over the `2M` terms of the radial data row times
`4 stageMode 0 - stageMode 1` is `2^D` times `-(4 s / 2^11) gradRadialRow 0 l β`: the number of
a term is `(8t - fourDivergence) / 2^11`, and `∑ₘ a_{ml} (8 t_m - fourDivergence_m)` is
`-4 s · gradRadialRow 0 l β` (`sum_radial_mul_flow`). -/
theorem sum_stageData_mul_flow {M : ℕ} {B : CandidateCoefficients M 150} {D w d : ℕ}
    {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (hs : B.scale ≠ 0) {c : ℕ} (hc : c ≠ 2)
    (N a : ℕ) (l : Fin 150) :
    ∑ k ∈ range (2 * M), (signedSlot w l (stageData w M rad sw c k) : ℝ) *
        (4 * stageMode N M a false 0 k - stageMode N M a false 1 k) =
      2 ^ D * (-(4 * B.scale / 2 ^ 11) * B.gradRadialRow 0 l (a * Real.pi / (2 * N))) := by
  have hg : ∀ m : Fin M,
      (if (l : ℕ) = 0 then
          4 * stageMode N M a false 0 (M + m) - stageMode N M a false 1 (M + m)
        else 4 * stageMode N M a false 0 m - stageMode N M a false 1 m) =
      (8 * radialMode l m (a * Real.pi / (2 * N)) -
        fourDivergence (decide ((l : ℕ) = 0)) m (a * Real.pi / (2 * N))) / 2 ^ 11 := fun m ↦ by
    by_cases hl0 : (l : ℕ) = 0
    · rw [ite_eq_left hl0,
        stageMode_false_cos (c := 0) (by decide) (by decide) (Nat.le_add_right M m),
        stageMode_false_one_ge (Nat.le_add_right M m), Nat.add_sub_cancel_left, radialMode,
        ite_eq_left hl0, decide_eq_true hl0]
      ring
    · rw [ite_eq_right hl0, stageMode_false_sin (c := 0) (by decide) (Or.inr m.isLt),
        stageMode_false_one_lt m.isLt, radialMode, ite_eq_right hl0, decide_eq_false hl0]
      ring
  have hsum : ∑ m : Fin M, B.radial m l *
      (if (l : ℕ) = 0 then
          4 * stageMode N M a false 0 (M + m) - stageMode N M a false 1 (M + m)
        else 4 * stageMode N M a false 0 m - stageMode N M a false 1 m) =
      (∑ m : Fin M, B.radial m l * (8 * radialMode l m (a * Real.pi / (2 * N)) -
        fourDivergence (decide ((l : ℕ) = 0)) m (a * Real.pi / (2 * N)))) * (1 / 2 ^ 11) := by
    rw [sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [hg m]
    ring
  rw [sum_signedSlot_stageData_mul hB hc l
      (fun k ↦ 4 * stageMode N M a false 0 k - stageMode N M a false 1 k),
    hsum, B.sum_radial_mul_flow l, ← B.scale_mul_gradRadialRow hs 0 l]
  ring

/-- **The flow row of the swirl rows (triple `0`, `c = 2`).** For a field with `FieldRows` and
a scale `s ≠ 0`, every node `β = a π/(2N)` and every column `l`, the sum over the `M` terms of
the swirl data row times `4 stageMode 2 - stageMode 1` is `2^D` times
`-(4 s / 2^11) gradRadialRow 2 l β`. For `k < M` the number `stageMode 1` is
`fourDivergence false k β / 2^11`, the divergence of the even sine. -/
theorem sum_stageData_mul_swirlFlow {M : ℕ} {B : CandidateCoefficients M 150} {D w d : ℕ}
    {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (hs : B.scale ≠ 0) (N a : ℕ)
    (l : Fin 150) :
    ∑ k ∈ range M, (signedSlot w l (stageData w M rad sw 2 k) : ℝ) *
        (4 * stageMode N M a false 2 k - stageMode N M a false 1 k) =
      2 ^ D * (-(4 * B.scale / 2 ^ 11) * B.gradRadialRow 2 l (a * Real.pi / (2 * N))) := by
  have hsum : ∑ m : Fin M, B.swirl m l *
      (4 * stageMode N M a false 2 m - stageMode N M a false 1 m) =
      (∑ m : Fin M, B.swirl m l * (8 * evenSineMode m (a * Real.pi / (2 * N)) -
        fourDivergence false m (a * Real.pi / (2 * N)))) * (1 / 2 ^ 11) := by
    rw [sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [stageMode_false_sin (c := 2) (by decide) (Or.inl rfl), stageMode_false_one_lt m.isLt]
    ring
  rw [sum_signedSlot_stageData_two_mul hB l
      (fun k ↦ 4 * stageMode N M a false 2 k - stageMode N M a false 1 k),
    hsum, B.sum_swirl_mul_flow l, ← B.scale_mul_gradRadialRow hs 2 l]
  ring

/-- **The slope row (triple `1`, `c = 1`).** For a field with `FieldRows` and a scale `s ≠ 0`,
a component `c ≠ 2`, every column `l` and every `β`, the sum over the `2M` terms of the radial
data row times `slopeMode M k β` is `2^D` times `-(μ_l s / 2^18) gradRadialRow 1 l β`,
`μ_l = (2l+1)(2l+2)`: the five words are sixteen times the slope factor of the divergence of a
mode, and `∑ₘ a_{ml} sixteenSlope_m = -16 μ_l s · gradRadialRow 1 l β`
(`sum_radial_mul_sixteenSlope`). -/
theorem sum_stageData_mul_slopeMode {M : ℕ} {B : CandidateCoefficients M 150} {D w d : ℕ}
    {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (hs : B.scale ≠ 0) {c : ℕ} (hc : c ≠ 2)
    (l : Fin 150) (β : ℝ) :
    ∑ k ∈ range (2 * M), (signedSlot w l (stageData w M rad sw c k) : ℝ) * slopeMode M k β =
      2 ^ D * (-(angularEigenvalue l * B.scale / 2 ^ 18) * B.gradRadialRow 1 l β) := by
  have hg : ∀ m : Fin M, (if (l : ℕ) = 0 then slopeMode M (M + m) β else slopeMode M m β) =
      sixteenSlope (decide ((l : ℕ) = 0)) m β / 2 ^ 22 := fun m ↦ by
    by_cases hl0 : (l : ℕ) = 0
    · rw [ite_eq_left hl0, slopeMode, ite_eq_right (by omega : ¬M + (m : ℕ) < M),
        Nat.add_sub_cancel_left, decide_eq_true hl0]
    · rw [ite_eq_right hl0, slopeMode, ite_eq_left m.isLt, decide_eq_false hl0]
  have hsum : ∑ m : Fin M, B.radial m l *
      (if (l : ℕ) = 0 then slopeMode M (M + m) β else slopeMode M m β) =
      (∑ m : Fin M, B.radial m l * sixteenSlope (decide ((l : ℕ) = 0)) m β) *
        (1 / 2 ^ 22) := by
    rw [sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [hg m]
    ring
  rw [sum_signedSlot_stageData_mul hB hc l (fun k ↦ slopeMode M k β), hsum,
    B.sum_radial_mul_sixteenSlope l, ← B.scale_mul_gradRadialRow hs 1 l]
  ring

end NavierStokes.Nonuniqueness.Exact.OddFields

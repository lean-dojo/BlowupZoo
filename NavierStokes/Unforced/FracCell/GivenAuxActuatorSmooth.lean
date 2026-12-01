/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.GivenAuxActuatorOpen

/-!
# A compactly supported field given by chart data is continuously differentiable

## Motivation

The actuators and the pin potentials of the fractional cell system are fields `fieldOf P D β`
whose splines vanish beyond a break. This module sums the smoothness of the single modes to the
smoothness of the whole field.
It serves the step from a cell system to the certificate in the analogue with fractional
dissipation, and the cell layer of the unforced equations uses it too (question `unforced`).

## The idea

`fieldOf P D β` is by definition the real part of a finite sum over the modes of `D`, taken
component by component. The real part and the map from components to a vector are additive, so
the field is the sum of the mode fields `modeFieldOf P D β n`. Each mode field is `C¹` on `ℝ³`
by the imported module, separately for `n ≠ 0` and `n = 0`. A finite sum of `C¹` maps is `C¹`.

## Main results

* **all** `Breakdown.CellCert.GivenFields.fieldOf_eq_sum_modes`: for all chart parameters and
  field data, `fieldOf P D β y = ∑ n ∈ D.modes, modeFieldOf P D β n y`.
* **all** `Breakdown.CellCert.GivenFields.fieldOf_contDiff_of_compact`: for valid chart
  parameters and `IsCompactFieldData P e tb D` with `0 < tb`, the field `fieldOf P D β` is `C¹`
  on `ℝ³`.

One private lemma states that `ofComponents` commutes with finite sums.

* **general lemma** `Breakdown.CellCert.GivenFields.field_modes`, in the last section of the file:
  basic facts that several modules use. Each has its own docstring.

## Relations

The module uses `Breakdown.CellCert.GivenFields.modeFieldOf_contDiff_wave` and
`Breakdown.CellCert.GivenFields.modeFieldOf_contDiff_mean` of
`NavierStokes.Unforced.FracCell.GivenAuxActuatorOpen`. The second result is used by
`NavierStokes.Unforced.FracCell.GivenAuxActuator`,
`NavierStokes.Unforced.FracCell.GivenAuxInverseSquareModes` and
`NavierStokes.Unforced.FracCell.GivenAuxPinSmooth`; the first by
`NavierStokes.Unforced.FracCell.GivenAuxPinSmoothLocal`.

## What stays open

Nothing: both lemmas are proved as stated. The result is for compact field data only; fields
that decay without compact support are treated in
`NavierStokes.Unforced.FracCell.GivenAuxAdjointCore`.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenFields

open SteadyCert

theorem ofComponents_sum (s : Finset ℤ) (w : ℤ → Fin 3 → ℝ) :
    ofComponents (fun i => ∑ n ∈ s, w n i) = ∑ n ∈ s, ofComponents (w n) := by
  ext j
  fin_cases j <;> simp [ofComponents]

theorem fieldOf_eq_sum_modes (P : ChartParams) (D : FieldData) (β : ℝ) :
    fieldOf P D β = fun y => ∑ n ∈ D.modes, modeFieldOf P D β n y := by
  funext y
  unfold fieldOf modeFieldOf
  rw [← ofComponents_sum]
  congr 1
  funext i
  rw [Finset.mul_sum, Complex.re_sum]

theorem fieldOf_contDiff_of_compact (P : ChartParams) (hP : IsChartParams P) {e : ℕ} {tb : ℝ} {D : FieldData}
    (hc : IsCompactFieldData P e tb D) (hpos : 0 < tb) (β : ℝ) : ContDiff ℝ 1 (fieldOf P D β) := by
  rw [fieldOf_eq_sum_modes]
  apply ContDiff.sum
  intro n hn
  by_cases h0 : n = 0
  · subst h0
    exact modeFieldOf_contDiff_mean P hP hc hpos β hn
  · exact modeFieldOf_contDiff_wave P hP hc hpos β n hn h0

end GivenFields

end CellCert

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.GivenFields

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- The field `fieldOf P D β` is the sum of its mode fields: for every `y`,
`fieldOf P D β y = ∑ n ∈ D.modes, (1 : ℝ) • modeFieldOf P D β n y`. The sum over the modes
commutes with taking real parts and with `ofComponents`. -/
theorem field_modes (P : ChartParams) (D : FieldData) (β : ℝ) :
    fieldOf P D β = fun y => ∑ n ∈ D.modes, (1 : ℝ) • modeFieldOf P D β n y := by
  funext y
  simp only [one_smul]
  unfold fieldOf modeFieldOf
  rw [← ofComponents_sum]
  congr 1
  funext i
  rw [Finset.mul_sum, Complex.re_sum]

end Breakdown.CellCert.GivenFields

/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.StSpectral
public import PDE.Analysis.Scalar.Definitions
public import PDE.Analysis.Calculus.Clamp

/-!
# The smoothing value of a polynomial on `[-1, 1]` decreases in the parameter

## Motivation

The cell system certifies the smoothing value `∫ intervalSmoothed μ p · p` for finitely many
parameters `μ` only (the interval certificates of the spectral data). To use a certificate
for a parameter `ν` at every larger parameter, the value must decrease in the parameter.
This module proves that. It serves the analogue with fractional dissipation (question
`unforced`), in the spectral bound of the cell system.

## The idea

The value at `μ` is the minimum of `∫ (p - w)² + μ⁻¹ ∫ w'²` over Lipschitz `w` with
`w(±1) = 0`, and it is attained at the resolvent. For `0 < ν ≤ μ` take as `w` the resolvent
`u` of the parameter `ν`, extended outside `[-1, 1]` by its boundary values so that it is
Lipschitz on the line. Then the value at `μ` is at most
`∫ (p - u)² + μ⁻¹ ∫ u'² ≤ ∫ (p - u)² + ν⁻¹ ∫ u'²`, since `μ⁻¹ ≤ ν⁻¹`, and the right side is
the value at `ν` by the energy identity.

## Main results

* **all** `Breakdown.CellCert.Spectral.intervalMonotone_of`: if `IntervalIdentityStatement`
  and `IntervalMinimalStatement` hold, then `IntervalMonotoneStatement` holds: for
  `0 < ν ≤ μ` and every real polynomial `p`,
  `∫_{-1}^{1} intervalSmoothed μ p · p ≤ ∫_{-1}^{1} intervalSmoothed ν p · p`.

The module has 6 private lemmas on the extension by boundary values.

## Relations

The statements are in `NavierStokes.Unforced.FracCell.StSpectral`; the two hypotheses are
proved in `NavierStokes.Unforced.FracCell.IntervalIdentity` and
`NavierStokes.Unforced.FracCell.IntervalMinimal`. The theorem is used by
`NavierStokes.Unforced.FracCell.SpectralAssembly` and
`NavierStokes.Unforced.FracCell.FieldWitness`.

## What stays open

Nothing inside the module. The two hypotheses are propositions that the library proves.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Polynomial
open scoped Interval

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

theorem intervalMonotone_of (h1 : IntervalIdentityStatement) (h2 : IntervalMinimalStatement) :
    IntervalMonotoneStatement := by
  intro ν μ p hν hνμ
  have hμ : 0 < μ := hν.trans_le hνμ
  obtain ⟨hC, hm1, hp1, hid⟩ := h1 ν p hν
  set u := intervalResolvent ν p with hu_def
  set w : ℝ → ℝ := fun y => u (clampUnit y) with hw_def
  have hwL : ∃ K, LipschitzWith K w := exists_lipschitzWith_comp_clampUnit u hC
  have hwm1 : w (-1) = 0 := by
    simp only [hw_def]; rw [clampUnit_eq_self (by norm_num)]; exact hm1
  have hwp1 : w 1 = 0 := by
    simp only [hw_def]; rw [clampUnit_eq_self (by norm_num)]; exact hp1
  have hmin := h2 μ p hμ w hwL hwm1 hwp1
  have hsq : (∫ x in (-1 : ℝ)..1, (p.eval x - w x) ^ 2) = ∫ x in (-1 : ℝ)..1, (p.eval x - u x) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only [hw_def]
    rw [clampUnit_eq_self hx]
  have hder : (∫ x in (-1 : ℝ)..1, deriv w x ^ 2) = ∫ x in (-1 : ℝ)..1, deriv u x ^ 2 := by
    apply intervalIntegral.integral_congr_ae'
    · filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hx1 hx
      rw [deriv_comp_clampUnit u ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩]
    · exact Filter.Eventually.of_forall fun x hx => absurd (hx.1.trans_le hx.2) (by norm_num)
  have hnn : 0 ≤ ∫ x in (-1 : ℝ)..1, deriv u x ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => sq_nonneg _
  have hinv : μ⁻¹ ≤ ν⁻¹ := inv_anti₀ hν hνμ
  calc (∫ x in (-1 : ℝ)..1, intervalSmoothed μ p x * p.eval x)
      ≤ (∫ x in (-1 : ℝ)..1, (p.eval x - w x) ^ 2) + μ⁻¹ * (∫ x in (-1 : ℝ)..1, deriv w x ^ 2) := hmin
    _ = (∫ x in (-1 : ℝ)..1, (p.eval x - u x) ^ 2) + μ⁻¹ * (∫ x in (-1 : ℝ)..1, deriv u x ^ 2) := by
      rw [hsq, hder]
    _ ≤ (∫ x in (-1 : ℝ)..1, (p.eval x - u x) ^ 2) + ν⁻¹ * (∫ x in (-1 : ℝ)..1, deriv u x ^ 2) := by
      gcongr
    _ = ∫ x in (-1 : ℝ)..1, intervalSmoothed ν p x * p.eval x := hid

end Spectral

end CellCert

end Breakdown

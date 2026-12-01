/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceDensityBase
public import PDE.Analysis.Scalar.Inequalities.Composite

/-!
# A pointwise bound for the base density of one mode

The base density of a mode is a quadratic form in the five amplitudes of the mode.
`Breakdown.Coercive.Internal.PieceDensityPassageRestBase.base_pointwise` gives, for admissible piece
weights and a bounded weight `w`, a constant `K ≥ 0` such that its absolute value is at most `K
(secondDerivAmp² + vortGradAmp² + gradAmp² + vortAmp² + (velAmp/(1 + |y|))²)`. The constant is the
same for all fields, all modes and all points.
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageRestSum` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePassageRest` use the bound.

## Motivation

The rest term of a mode contains the value of the base density at the five amplitudes of the
mode. To show that the rest terms have a finite integral one needs a bound of this value by
the squares of the amplitudes, with one constant for all modes and all points. This module
proves it for piece weights. It serves the coercive estimate of a certificate
(question `unforced`); the coercive and cell chains reach it.

## The idea

The base density is a quadratic form in five amplitudes with the coefficients `convD - c`,
`1 - convD`, `1/4 - convZ`, `convZ - |∇²convD| - c w` and `-|∇²convZ|`, where `convD` and
`convZ` are the two auxiliary functions of the class of the mode. For admissible weights
`convD` and `convZ` are bounded uniformly over the classes, the second derivative of `convD`
is bounded, and `|∇²convZ| (1 + |y|)²` is bounded. The weight `w` is bounded by hypothesis. So
the first four coefficients are bounded, and the fifth is bounded by a constant over
`(1 + |y|)²`. That factor turns the square of the velocity amplitude into the square of the
velocity amplitude divided by `1 + |y|`.

## Main results

The module has one public theorem and two private lemmas.

* **all** `Breakdown.Coercive.Internal.PieceDensityPassageRestBase.base_pointwise`: for
  admissible piece weights and a bounded weight `w` there is `K ≥ 0` such that, for all fields
  `v`, `G`, `H`, every mode and every `(σ, y)`, the absolute value of the base density at the
  five amplitudes is at most `K` times
  `secondDerivAmp² + vortGradAmp² + gradAmp² + vortAmp² + (velAmp/(1 + |y|))²`.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveSmoothPieceDensityBase`. The bound is
used in `NavierStokes.Unforced.Cert.CoercivePieceDensityPassageRestSum` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePassageRest`.

## What stays open

The bound is for given piece weights. That the weights are admissible is a hypothesis, which
a certificate supplies.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.PieceDensityPassageRestBase

/-- For admissible piece weights and a bounded weight `w` there is `K ≥ 0` that bounds the base
density of every mode by `K` times the squared amplitudes. Precisely, for all fields `v`, `G`, `H`,
every mode `ι` and every `(σ, y)`, the absolute value of the base density at the five amplitudes is
at most `K (secondDerivAmp² + vortGradAmp² + gradAmp² + vortAmp² + (velAmp/(1 + |y|))²)`. Admissible
means `m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio`, and bounded means `w y ≤ B` for all `y`.
-/
theorem base_pointwise {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds)
    (w : Space → ℝ) (W : ℝ → Space → Space) {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio) (hwb : ∃ B, ∀ y, w y ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
      (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (ι : ℤ × ℤ) (σ : ℝ) (y : Space),
      |modeVals v G H ι σ y (baseDensity m.convD m.convZ (m.classOf ι) m.c w y)| ≤
        K * (secondDerivAmp H ι σ y ^ 2 + vortGradAmp H ι σ y ^ 2 + gradAmp G ι σ y ^ 2 + vortAmp G ι σ y ^ 2
          + (velAmp v ι σ y / (1 + ‖y‖)) ^ 2) := by
  obtain ⟨Bd, hBd⟩ := hm.convD_decay
  obtain ⟨Bz, hBz⟩ := hm.convZ_decay
  obtain ⟨Bw, hBw⟩ := hwb
  obtain ⟨K1, hK10, hK1⟩ := Internal.SmoothPieceDensity.secondDerivNorm_convD_bound_base m P h w W hm
  have hBd0 : 0 ≤ Bd := le_trans (by positivity) (hBd (m.classOf 0) 0 0 (by norm_num))
  have hBz0 : 0 ≤ Bz := le_trans (by positivity) (hBz (m.classOf 0) 0 0 (by norm_num))
  have hBw0 : 0 ≤ Bw := le_trans (hm.weight_pos.le.trans (hm.weight_lower 0)) (hBw 0)
  have hcD : ∀ c y, |m.convD c y| ≤ Bd := fun c y => by
    have := hBd c y 0 (by norm_num)
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using this
  have hcZ : ∀ c y, |m.convZ c y| ≤ Bz := fun c y => by
    have := hBz c y 0 (by norm_num)
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using this
  have hc := hm.c_pos
  refine ⟨Bd + m.c + (1 + Bd) + (1 / 4 + Bz) + (Bz + K1 + m.c * Bw) + Bz, by positivity, ?_⟩
  intro v G H ι σ y
  unfold modeVals baseDensity
  exact abs_sum_five_mul_sq_le (hcD (m.classOf ι) y) (hcZ (m.classOf ι) y) (norm_nonneg _) (hK1 (m.classOf ι) y)
    (norm_nonneg _) (by simpa [ModeWeights.secondDerivNorm] using hBz (m.classOf ι) y 2 le_rfl)
    (by positivity) hc (hm.weight_pos.le.trans (hm.weight_lower y)) (hBw y)

end Internal.PieceDensityPassageRestBase

end Coercive

end Breakdown

/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveSmoothEpsAssembly
public import PDE.Analysis.Scalar.Inequalities

/-!
# The setting and the integrands of the eps estimate for mode weights

## Motivation

The modules of the eps estimate for mode weights share one list of hypotheses and a few
integrands. This module defines them and records their signs. It serves the coercive
estimate of a certificate (question `unforced`). The chains coercive and cell reach it.

## The idea

`EpsSetting` collects the hypotheses of the node: admissible mode weights, valid flow bounds,
a divergence-free periodic profile `W` of class `C²` with decay, a bounded weight function,
and a smooth perturbation `v`. For a mode `ι` let `ω_ι(f)` be the curl of the gradient mode of
a field `f` and `ε_ι` the weight `epsW` of the class of `ι`. The integrand is
`I_ι(f) = Re(i ε_ι ω_ι(v) · conj(ω_ι(f)))`, and the eps pairing of `v` with `f` is the sum over
the modes of its integral over one period. The term `epsGradTerm = ‖∇ε_ι‖ |∇ω_ι| |ω_ι|` is the
price of the gradient of the weight in the viscous term.

## Main results

* **definition** `Breakdown.Coercive.SmoothEpsInternal.EpsSetting`: the eight hypotheses.
* **definition** `Breakdown.Coercive.SmoothEpsInternal.epsIntegrand`,
  `Breakdown.Coercive.SmoothEpsInternal.epsModeTerm`: the integrand `I_ι(f)` and its integral
  over one period.
* **general lemma** `Breakdown.Coercive.SmoothEpsInternal.epsPairing_eq_tsum`: the eps pairing with
  the weights `epsW` is the sum over the modes of `epsModeTerm`; this holds by definition.
* **definition** `Breakdown.negSumSecondPartials` (in
  `NavierStokes.Unforced.Cert.CoerciveStatementLemmas`),
  `Breakdown.Coercive.SmoothEpsInternal.epsGradTerm`: the field `−Δv`, written as minus the trace of
  the second derivative, and the gradient term.
* **all** `Breakdown.Coercive.SmoothEpsInternal.modeEpsRest_nonpos`,
  `Breakdown.Coercive.SmoothEpsInternal.modeEpsPos_nonneg`,
  `Breakdown.Coercive.SmoothEpsInternal.epsGradTerm_nonneg`: for all weights and fields,
  `modeEpsRest ≤ 0`, `modeEpsPos ≥ 0` and `epsGradTerm ≥ 0`.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveSmoothEpsAssembly`. The densities
`Breakdown.Coercive.modeEpsPos` and `Breakdown.Coercive.modeEpsRest` and the pairing
`Breakdown.Coercive.epsPairing` are defined in `NavierStokes.Unforced.Cert.CoerciveNodes`.
Ten modules use the setting, among them `NavierStokes.Unforced.Cert.CoerciveSmoothEps`.

The module uses the shared lemmas `PDE.Analysis.neg_sum_five_nonpos` of
`PDE.Analysis.Scalar.Inequalities`.

## What stays open

Nothing is estimated here: the module has definitions and three signs.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace SmoothEpsInternal

structure EpsSetting {C : Type} (m : ModeWeights C) (P : ℝ) (b : FlowBounds C) (w : Space → ℝ)
    (W : ℝ → Space → Space) (w₀ epsSup epsGradSup ratio : ℝ) (v : ℝ → Space → Space) : Prop where
  admissible : m.IsAdmissible P b w w₀ epsSup epsGradSup ratio
  valid : b.IsValid m W
  flow_smooth : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)
  flow_periodic : IsTimePeriodic W
  flow_div : ∀ σ y, divergenceAt (W σ) y = 0
  flow_decay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1)
  weight_bounded : ∃ B, ∀ y, w y ≤ B
  smooth : IsSmoothPerturbation P v

def epsIntegrand {C : Type} (m : ModeWeights C) (v f : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  (Complex.I * (m.epsW (m.classOf ι) y : ℂ) * cdot (curlOfGrad (modeGrad ι (gradField v) σ y))
    (curlOfGrad (modeGrad ι (gradField f) σ y))).re

def epsModeTerm {C : Type} (m : ModeWeights C) (v f : ℝ → Space → Space) (ι : ℤ × ℤ) : ℝ :=
  ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, epsIntegrand m v f ι σ y

theorem epsPairing_eq_tsum {C : Type} (m : ModeWeights C) (v f : ℝ → Space → Space) :
    epsPairing (fun ι y => m.epsW (m.classOf ι) y) v f = ∑' ι, epsModeTerm m v f ι := rfl

def epsGradTerm {C : Type} (m : ModeWeights C) (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  m.epsGrad ι y * vortGradAmp (secondDerivField v) ι σ y * vortAmp (gradField v) ι σ y

theorem modeEpsRest_nonpos {C : Type} (m : ModeWeights C) (W v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : modeEpsRest m W v G H ι σ y ≤ 0 := by
  unfold modeEpsRest ModeWeights.eps ModeWeights.epsGrad velAmp gradAmp vortAmp vortGradAmp
  exact neg_sum_five_nonpos (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)

theorem modeEpsPos_nonneg {C : Type} (m : ModeWeights C) (P : ℝ) (G : ℝ → Space → (Space →L[ℝ] Space))
    (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : 0 ≤ modeEpsPos m P G ι σ y := by
  unfold modeEpsPos ModeWeights.eps
  positivity

theorem epsGradTerm_nonneg {C : Type} (m : ModeWeights C) (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ)
    (y : Space) : 0 ≤ epsGradTerm m v ι σ y := by
  unfold epsGradTerm ModeWeights.epsGrad vortGradAmp vortAmp
  positivity

end SmoothEpsInternal

end Coercive

end Breakdown

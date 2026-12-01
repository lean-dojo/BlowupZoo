/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveFrequencySeminormTransportModes
import PDE.Analysis.Complex.Numbers

/-!
# The transport relation of a perturbation in squared norm, for each mode

For a perturbation the field `g` is `(1/P) ∂_σ v + ½ v + ½ (y·∇) v` in the weak sense, which for the
mode `ι = (m, n)` reads `g_ι = (2π i m/P + ½) v_ι + ½ G_ι y`.
`Breakdown.Coercive.FrequencySeminorm.Internal.transport_mode_normSq` takes squared norms: for a
period `P > 0`, at almost every `(σ, y)`, `((2π m/P)² + ¼) |v_ι|² = |g_ι - ½ G_ι y|²`. Its statement
also carries three node propositions on the modes, which the proof does not use.
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminorm` and
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminormBound` use it.

## Motivation

The frequency seminorm of a perturbation weighs the square of each velocity mode by a
frequency. To show that it is finite one needs the size of each velocity mode in terms of
fields that are square integrable. This module states that relation for one mode. It serves
the coercive estimate of a certificate (question `unforced`); the certificate, coercive and
cell chains reach it.

## The idea

For a perturbation the field `g` is `(1/P) ∂_σ v + ½ v + ½ (y·∇) v` in the weak sense. Take the
mode `ι = (m, n)`, the Fourier coefficient in the time (period one) and in the angle of rotation
about the axis. The time derivative becomes the factor `2π i m`, so
`g_ι = (2π i m/P + ½) v_ι + ½ G_ι y` almost everywhere, where `G_ι y` is the mode of the
gradient applied to the position vector. This is `ae_transportDefect` of the module of the
modes, at time zero. A shift of the time multiplies each mode by a phase of modulus one, so
the relation holds at almost every `(σ, y)`. Since `|2π i m/P + ½|² = (2π m/P)² + ¼`, taking
squared norms gives the identity.

## Main results

The module has one declaration.

* **all** `Breakdown.Coercive.FrequencySeminorm.Internal.transport_mode_normSq`: for a
  perturbation with period `P > 0` and every mode `ι = (m, n)`, at almost every `(σ, y)`,
  `((2π m/P)² + ¼) |v_ι|² = |g_ι - ½ G_ι y|²`. The statement also has the propositions
  `ModeSquareSumHolds`, `ModeDerivativeHolds` and `ModeRotationHolds` as hypotheses; the proof
  does not use them.

## Relations

The proof uses `Breakdown.Coercive.FrequencySeminorm.Internal.ae_transportDefect`,
`Breakdown.Coercive.FrequencySeminorm.Internal.modeVel_shift` and
`Breakdown.Coercive.FrequencySeminorm.Internal.modeGrad_shift` of
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminormTransportModes`. The identity is used in
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminorm` and in
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminormBound`.

## What stays open

Nothing: the identity is proved for every perturbation with a positive period.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace FrequencySeminorm

namespace Internal

/-- If `ModeSquareSumHolds`, `ModeDerivativeHolds` and `ModeRotationHolds` hold, then
`((2π m/P)² + ¼) |v_ι|² = |g_ι - ½ G_ι y|²` at almost every `(σ, y)`. This is for a perturbation
`(v, G, H, g)` with period `P > 0` and every mode `ι = (m, n)`, where `v_ι`, `g_ι` and `G_ι` are the
modes `modeVel ι v`, `modeVel ι g` and `modeGrad ι G`. The three propositions are hypotheses of the
statement, but the proof does not use them. -/
theorem transport_mode_normSq (_hP : ModeSquareSumHolds) (_hD : ModeDerivativeHolds)
    (_hR : ModeRotationHolds) {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) (hP0 : 0 < P) (ι : ℤ × ℤ) :
    ∀ᵐ z : ℝ × Space, ((2 * Real.pi * ι.1 / P) ^ 2 + 1 / 4) * cnormSq (modeVel ι v z.1 z.2) =
      cnormSq (fun i => modeVel ι g z.1 z.2 i
        - (1 / 2 : ℂ) * ∑ j : Fin 3, modeGrad ι G z.1 z.2 (i, j) * ((z.2 j : ℝ) : ℂ)) := by
  have h0 := ae_transportDefect hv hP0 ι 0
  have h1 : ∀ᵐ z : ℝ × Space, transportDefect P ι v G g 0 z.2 = 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure Space))).ae h0
  filter_upwards [h1] with z hz
  set e : ℂ := Complex.exp (((2 * Real.pi * ι.1 * z.1 : ℝ) : ℂ) * Complex.I) with he
  have hen : ‖e‖ = 1 := by rw [he, Complex.norm_exp_ofReal_mul_I]
  set c : ℂ := ((2 * Real.pi * ι.1 / P : ℝ) : ℂ) * Complex.I + 1 / 2 with hc
  have key : (fun i => modeVel ι g z.1 z.2 i
        - (1 / 2 : ℂ) * ∑ j : Fin 3, modeGrad ι G z.1 z.2 (i, j) * ((z.2 j : ℝ) : ℂ)) =
      fun i => c * modeVel ι v z.1 z.2 i := by
    funext i
    have hi := congrFun hz i
    simp only [transportDefect, Pi.zero_apply] at hi
    rw [modeVel_shift ι hv.periodic_derivative z.1 z.2, modeVel_shift ι hv.periodic_velocity z.1 z.2,
      modeGrad_shift ι hv.periodic_gradient z.1 z.2]
    simp only
    have e2 : ∑ j : Fin 3, e * modeGrad ι G 0 z.2 (i, j) * ((z.2 j : ℝ) : ℂ) =
        e * ∑ j : Fin 3, modeGrad ι G 0 z.2 (i, j) * ((z.2 j : ℝ) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [e2]
    linear_combination (-e) * hi
  rw [key, cnormSq_smul, hc, norm_sq_ofReal_mul_I_add_half]

end Internal

end FrequencySeminorm

end Coercive

end Breakdown

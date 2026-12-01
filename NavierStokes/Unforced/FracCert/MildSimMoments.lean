/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCert.StMildProfile
public import NavierStokes.Unforced.Frac.RDilation
public import NavierStokes.Unforced.FreqTr.Rotation
public import PDE.Analysis.Complex.Coef
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers

/-!
# The self-similar maps keep the moments on the Fourier side finite

## Motivation

The moments of a weak rotating profile are obtained at a rescaled copy of the profile. This
module carries them back: if `|ξ|ᵏ` times the symbol of `x` is in `L²` for every `k ≥ 1`, the
same holds for `simOp α a μ x`. It serves the step "a weak rotating profile is a profile" of
the analogue with fractional dissipation (question `unforced`).

## The idea

On the Fourier side `simOp α a μ x` is, almost everywhere, a constant times a rotation of the
value of `x` at a rotated and dilated frequency. A rotation does not change norms, and the
change of variables `ξ ↦ R(s ξ)` multiplies an integral by `|s|⁻³`. So each moment of
`simOp α a μ x` is a constant, depending on `μ` and `k`, times the moment of `x`.

## Main results

* **all** `Breakdown.FracCert.simOpMoments`: for `α > 1`, `μ > 0` and every `a`, if
  `HasAllMoments x` then `HasAllMoments (simOp α a μ x)` (`SimOpMomentsStatement`).
* **all** `Breakdown.FracCert.FracInternal.SimMoments.simOp_ae`: the formula for the symbol of
  `simOp α a μ x`, almost everywhere, for `μ > 0`.
* **general lemma** `Breakdown.FracCert.FracInternal.SimMoments.lintegral_comp_rot_smul`: for a
  linear isometry `R` of `ℝ³` and `s ≠ 0`, `∫ G(R(s ξ)) dξ = |s⁻³| ∫ G`.

There are 2 further lemmas.

## Relations

`simOp` is defined in `NavierStokes.Unforced.FracCert.StWeak`, `HasAllMoments` in
`NavierStokes.Unforced.FracCert.StatementsSmooth`. The proof uses the dilation of
`NavierStokes.Unforced.Frac.RDilation` and `NavierStokes.Unforced.FreqTr.Rotation`.
`NavierStokes.Unforced.FracCert.Main` passes the theorem to
`Breakdown.FracCert.profileMoments_of`.

## What stays open

Nothing: the statement is proved for all `x` in `X` with all moments.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.SmoothFlow

namespace FracInternal.SimMoments

open Breakdown.Freq.Internal.Rotation Breakdown.Freq.FracInternal.Dilation

theorem simOp_ae {α a μ : ℝ} (hμ : 0 < μ) (x : X) :
    (((simOp α a μ x : X) : L2C) : Space → Coef) =ᵐ[volume] fun ξ =>
      ((μ⁻¹) ^ (1 - 3 / (2 * α))) • rotC (axialRotation (a * Real.log μ))
        ((x : L2C) ((axialRotation (a * Real.log μ)).symm (((μ⁻¹) ^ (-(1 / (2 * α)))) • ξ))) := by
  set R := axialRotation (a * Real.log μ) with hR
  have hsim : simOp α a μ x = fracDilX α μ⁻¹ (rotX R x) := rfl
  have hc : (μ⁻¹) ^ (-(1 / (2 * α))) ≠ 0 := (Real.rpow_pos_of_pos (inv_pos.2 hμ) _).ne'
  rw [hsim, fracDilX_coe (inv_pos.2 hμ)]
  filter_upwards [fracDilL2_ae (α := α) (inv_pos.2 hμ) ((rotX R x : X) : L2C),
    ae_comp (MeasureTheory.Measure.quasiMeasurePreserving_smul MeasureTheory.volume hc) (Freq.rotL2_realized fieldOpRealized R (x : L2C))] with ξ h1 h2
  rw [h1, rotX_coe fieldOpRealized R x]
  rw [h2]

theorem lintegral_comp_rot_smul (R : Space ≃ₗᵢ[ℝ] Space) {s : ℝ} (hs : s ≠ 0) (G : Space → ℝ≥0∞) :
    ∫⁻ ξ, G (R (s • ξ)) = ENNReal.ofReal (|(s ^ Module.finrank ℝ Space)⁻¹|) * ∫⁻ η, G η := by
  have h1 : ∫⁻ ξ, G (R (s • ξ)) = ∫⁻ η, G (R η) ∂(Measure.map (s • ·) volume) := by
    rw [← MeasurableEquiv.coe_smul₀ hs, lintegral_map_equiv]
    rfl
  rw [h1, Measure.map_addHaar_smul volume hs, lintegral_smul_measure,
    (LinearIsometryEquiv.measurePreserving R).lintegral_comp_emb R.toHomeomorph.measurableEmbedding]
  rfl

end FracInternal.SimMoments

open FracInternal.SimMoments Breakdown.Freq.Internal.Rotation in
theorem simOpMoments : SimOpMomentsStatement := by
  intro α a μ _ hμ x hx k hk
  set R := axialRotation (a * Real.log μ) with hR
  set s : ℝ := (μ⁻¹) ^ (-(1 / (2 * α))) with hsdef
  set c : ℝ := (μ⁻¹) ^ (1 - 3 / (2 * α)) with hcdef
  have hs : 0 < s := Real.rpow_pos_of_pos (inv_pos.2 hμ) _
  have hc : 0 < c := Real.rpow_pos_of_pos (inv_pos.2 hμ) _
  set G : Space → ℝ≥0∞ := fun η => ENNReal.ofReal (‖η‖ ^ (2 * k)) * ‖symbolX x η‖ₑ ^ 2 with hG
  set K : ℝ := c ^ 2 * s ^ 2 / s ^ (2 * k) with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : (fun ξ => ENNReal.ofReal (‖ξ‖ ^ (2 * k)) * ‖symbolX (simOp α a μ x) ξ‖ₑ ^ 2) =ᵐ[volume]
      fun ξ => ENNReal.ofReal K * G (R.symm (s • ξ)) := by
    filter_upwards [simOp_ae (α := α) (a := a) hμ x] with ξ hξ
    simp only [hG, symbolX]
    rw [hξ, ofReal_mul_enorm_sq_coef (by positivity), ofReal_mul_enorm_sq_coef (by positivity),
      ← ENNReal.ofReal_mul hK0]
    congr 1
    rw [norm_smul, norm_smul, norm_smul, norm_rotC, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hc, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs]
    exact pow_mul_abs_inv_mul_sq_eq k hk hs (norm_nonneg ξ)
  have hfin : homNormSq k (symbolX x) < ⊤ := hx k hk
  unfold homNormSq at hfin ⊢
  rw [lintegral_congr_ae hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_rot_smul R.symm hs.ne' G]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

end Breakdown.FracCert

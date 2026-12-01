/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeTraceStatements
public import NavierStokes.Unforced.CertCell.PeriodicSecondOrder
public import NavierStokes.Unforced.CertCell.VelocitySixthIntegral
public import NavierStokes.Unforced.CertCell.SixthPower
public import NavierStokes.Unforced.CertCell.HarmonicProfiles
public import NavierStokes.Unforced.CertCell.LocalModeIntegrable
import PDE.Analysis.MeasureTheory.AlmostEverywhere

/-!
# The modes of the velocity and of the gradient of a perturbation are integrable up to the axis

On a cell that touches the axis some data are integrals of modes without the weight `r`, which needs
more than local integrability. The main result is
`Breakdown.CertCell.SideTrace.modeAxisPlainIntegrable`: if `Bridge.HessianEnergyIdentityHolds`
holds, then for every perturbation `planeVelocity ξ v a` and `planeGrad ξ G a b` are integrable on
`[0, R] × [z₁, z₂]`, for `R > 0` and `z₁ < z₂`. `NavierStokes.Unforced.CertCell.CellLayerClosed`
uses it.

## Motivation

On a cell that touches the axis some data are integrals of modes without the weight `r`. For
the velocity and the gradient this needs more than local integrability, because the modes
are averages over circles that shrink to a point. This module proves the integrability from
the result for the time harmonics of the perturbation. It serves the match between the data
of the cells and the perturbation in the cell layer (question `unforced`).

## The idea

A perturbation is a periodic field of second order: its second derivative is square
integrable over a period by the Hessian energy identity, and its velocity has a finite
`L⁶` integral. Its cosine and sine harmonics in time of index `ν` are then local fields of
second order. At almost every point of the half plane the mode `(ν, k)` of the perturbation
is the angular mode `k` of the cosine harmonic plus `i` times that of the sine harmonic. For
a local field of second order the angular modes of the velocity and of the gradient are
integrable on `[0, R] × [z₁, z₂]` without weight, because the gradient is locally in `L⁶`.

## Main results

* **all** `Breakdown.CertCell.SideTrace.modeAxisPlainIntegrable`: the proposition
  `ModeAxisPlainIntegrableHolds`, under the hypothesis `Bridge.HessianEnergyIdentityHolds`.
  For every perturbation, every `ξ`, components `a`, `b` and `R > 0`, `z₁ < z₂`, the functions
  `planeVelocity ξ v a` and `planeGrad ξ G a b` are integrable on `[0, R] × [z₁, z₂]`.
* **all** `Breakdown.CertCell.SideTrace.Internal.AxisPlain.plane_lift`: for a periodic field
  of second order and integers `ν`, `k`, at almost every `p` with `r > 0` the modes
  `modeVel (ν, k) v 0 (planePoint p)` and `modeGrad (ν, k) G 0 (planePoint p)` are the angular
  modes of order `k` of `harmonicCos ν` plus `i` times those of `harmonicSin ν`.

## Relations

The statement is `Breakdown.CertCell.SideTrace.ModeAxisPlainIntegrableHolds` of
`NavierStokes.Unforced.CertCell.BridgeTraceStatements`. The proof uses
`Breakdown.CertCell.CellCalculus.periodicSecondOrder_of_perturbation`, the `L⁶` bound of
`NavierStokes.Unforced.CertCell.VelocitySixthIntegral` and
`NavierStokes.Unforced.CertCell.SixthPower`, the harmonics of
`NavierStokes.Unforced.CertCell.HarmonicProfiles` and
`Breakdown.CertCell.LocalField.localModeStripIntegrable`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` uses the end theorem.

The module uses the shared lemmas `PDE.Analysis.ae_restrict_Icc_prod_Icc_fst_pos` of
`PDE.Analysis.MeasureTheory.AlmostEverywhere`.

## What stays open

The Hessian energy identity is a hypothesis of the end theorem; it is a statement about
perturbations that `NavierStokes.Unforced.CertCell.SecondDerivEnergyIdentity` proves. The
second derivative is not covered here: for it this folder has the weighted statement of
`NavierStokes.Unforced.CertCell.ModeAxisIntegrable`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace SideTrace

namespace Internal.AxisPlain

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy
  LocalField CellCalculus CellCalculus.Internal.HarmonicProfiles

/-- For a periodic field of second order `(v, G, H)`, the modes of label `(ν, k)` at points with
`r > 0` come from the cosine and sine time harmonics `ν`. At almost every `p` with `p.1 > 0`,
`modeVel (ν, k) v 0 (planePoint p)` equals `modeVec 1 k (harmonicCos ν v)` plus `i` times
`modeVec 1 k (harmonicSin ν v)` at `p`. Likewise `modeGrad (ν, k) G 0 (planePoint p)` equals
`gradMode 1 k (harmonicCos ν G)` plus `i` times `gradMode 1 k (harmonicSin ν G)` at `p`. -/
theorem plane_lift (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (hv : IsPeriodicSecondOrder v G H) (ν k : ℤ) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), 0 < p.1 →
      (∀ a, modeVel (ν, k) v 0 (planePoint p) a
          = modeVec 1 k (harmonicCos ν v) p.1 p.2 a + Complex.I * modeVec 1 k (harmonicSin ν v) p.1 p.2 a) ∧
      (∀ a b, modeGrad (ν, k) G 0 (planePoint p) (a, b)
          = gradMode 1 k (harmonicCos ν G) a b p + Complex.I * gradMode 1 k (harmonicSin ν G) a b p) := by
  have hlab : ((ν, k) : ℤ × ℤ) = (ν, k * ((1 : ℕ) : ℤ)) := by simp
  filter_upwards [ae_integrable_orbit (fun z : ℝ × Space => v z.1 z.2) hv.measurable_velocity
      (box_velocity v G H hv),
    ae_integrable_orbit (fun z : ℝ × Space => G z.1 z.2) hv.measurable_gradient (box_gradient v G H hv)]
    with p hpv hpG hp0
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · have h := mode_split _ (hpv hp0) (fun τ θ => by simp only [axialRot_add_two_pi]) (velFun a)
      (continuous_velFun a) (velFun_bound a) (velFun_periodic a) ν (k * ((1 : ℕ) : ℤ))
    rw [hlab]
    simp only [modeVel, modeAverage, modeVec, zero_add, rot_neg_apply, frameVec_eq, cylPoint_eq_rot,
      harmonicCos, harmonicSin, azimuth]
    simp only [velFun, innerSL_apply_apply, Coercive.Internal.ModeRotation.expFactor] at h
    push_cast at h ⊢
    exact h
  · have : CompleteSpace (Space →L[ℝ] Space) := complete_of_proper
    have h := mode_split _ (hpG hp0) (fun τ θ => by simp only [axialRot_add_two_pi]) (gradFun a b)
      (continuous_gradFun a b) (gradFun_bound a b) (gradFun_periodic a b) ν (k * ((1 : ℕ) : ℤ))
    rw [hlab]
    simp only [modeGrad, modeAverage, zero_add, rot_unitVector, rot_neg_apply, gradMode, modeMat, frameMat_eq,
      cylPoint_eq_rot, harmonicCos, harmonicSin, azimuth]
    simp only [gradFun, velFun, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply, Coercive.Internal.ModeRotation.expFactor] at h
    push_cast at h ⊢
    exact h

end Internal.AxisPlain

open Internal.AxisPlain CellCalculus in
/-- If `Bridge.HessianEnergyIdentityHolds` holds, the proposition `ModeAxisPlainIntegrableHolds`
holds. For every perturbation, every `ξ`, components `a`, `b` and `R > 0`, `z₁ < z₂`, the functions
`planeVelocity ξ v a` and `planeGrad ξ G a b` are integrable on `[0, R] × [z₁, z₂]`. -/
theorem modeAxisPlainIntegrable (hE : Bridge.HessianEnergyIdentityHolds) : ModeAxisPlainIntegrableHolds := by
  intro Γ P v G H g hp ξ a b hi zlo zhi _ _
  have hV : Bridge.VelocitySixthIntegralHolds :=
    Bridge.velocitySixthIntegral ⟨_, sixthPowerGradientBound_four_thirds⟩
  have hP : IsPeriodicSecondOrder v G H := periodicSecondOrder_of_perturbation hV hE Γ P v G H g hp
  have hL := harmonic_local v G H hP ξ.1
  have hC := LocalField.localModeStripIntegrable 1 _ _ _ hL.1 ξ.2 hi zlo zhi
  have hS := LocalField.localModeStripIntegrable 1 _ _ _ hL.2 ξ.2 hi zlo zhi
  have hlift := ae_restrict_of_ae (s := Set.Icc (0 : ℝ) hi ×ˢ Set.Icc zlo zhi) (plane_lift v G H hP ξ.1 ξ.2)
  have hpos := ae_restrict_Icc_prod_Icc_fst_pos hi zlo zhi
  refine ⟨((hC.1 a).add ((hS.1 a).const_mul Complex.I)).congr ?_,
    ((hC.2 a b).add ((hS.2 a b).const_mul Complex.I)).congr ?_⟩
  · filter_upwards [hlift, hpos] with p h1 h2
    simp only [Pi.add_apply, planeVelocity]
    rw [(h1 h2).1 a]
  · filter_upwards [hlift, hpos] with p h1 h2
    simp only [Pi.add_apply, planeGrad]
    rw [(h1 h2).2 a b]

end SideTrace

end CertCell

end Breakdown

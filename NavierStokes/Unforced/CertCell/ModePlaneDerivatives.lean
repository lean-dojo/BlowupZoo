/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeTraceStatements
public import NavierStokes.Unforced.CertCell.ModeHeightDerivative
import PDE.Analysis.MeasureTheory.Integral

/-!
# The modes of a perturbation have weak derivatives on rectangles of the half plane

On a rectangle `[lo, hi] × [zlo, zhi]` of the half plane with `lo > 0`, a velocity mode of a
perturbation, its two first derivatives and its mixed derivative are related by weak derivatives.
`Breakdown.CertCell.SideTrace.modePlaneDerivs` proves this, `ModePlaneDerivsHolds`, under the
hypothesis `Bridge.HessianEnergyIdentityHolds`, which its proof does not use. The four functions,
`planeVelocity ξ v a`, `planeGrad ξ G a 0`, `planeGrad ξ G a 2` and `planeSlope ξ H a 0 2`, satisfy
`HasWeakPlaneDerivsOn` there and enter the corner moments of a cell.
`NavierStokes.Unforced.CertCell.CellLayerClosed` uses the theorem.

## Motivation

The moments of a mode at a corner of a cell are defined by integrals over the cell of the
mode, its two first derivatives and its mixed derivative. To show that they do not depend on
the cell used, the four functions must be related by weak derivatives on rectangles away
from the axis. This module proves it for the velocity modes, with integrability of all
modes of the gradient and of the second derivative. It serves the match between the data of
the cells and the perturbation in the cell layer (question `unforced`).

## The idea

Each mode on the half plane is `1/2π` times an average over time and circles of a frame
component (`waveAvg`). For the entry `(a, b)` of the gradient the functional evaluates the
matrix at the rotated unit vector `b` and takes the component `a` in the rotated frame; it is
smooth in the point of the circle. Averages of locally integrable fields are integrable on
rectangles `[lo, hi] × [zlo, zhi]` with `lo > 0`. The weak gradient of `v` and the weak
derivative of `G` give the weak derivatives of the averages against test functions supported
in the interior of the rectangle: `∂_r` and `∂_z` of the velocity mode, and `∂_z` of the mode
`(a, 0)` of the gradient, which is the mixed derivative.

## Main results

* **all** `Breakdown.CertCell.SideTrace.modePlaneDerivs`: the proposition
  `ModePlaneDerivsHolds`, under the hypothesis `Bridge.HessianEnergyIdentityHolds`. For every
  perturbation, `ξ`, component `a` and rectangle `[lo, hi] × [zlo, zhi]` with `0 < lo < hi`,
  `zlo < zhi`: the functions `planeVelocity ξ v a`, `planeGrad ξ G a 0`, `planeGrad ξ G a 2`,
  `planeSlope ξ H a 0 2` satisfy `HasWeakPlaneDerivsOn` on the rectangle, and all
  `planeGrad ξ G a b` and `planeSlope ξ H a b c` are integrable on it.
* **all** `Breakdown.CertCell.SideTrace.Internal.PlaneDerivs.grad_rep`,
  `Breakdown.CertCell.SideTrace.Internal.PlaneDerivs.slope_rep` and
  `Breakdown.CertCell.SideTrace.Internal.PlaneDerivs.mixed_rep`: every mode of `G` and of `H`
  at a plane point is `1/2π` times `waveAvg` with the functionals `gradEval`, `slopeEval`,
  and the mixed entry `(a, 2, 0)` is the average with `axialL (gradEval a 0)`.
* **definition** `Breakdown.CertCell.SideTrace.Internal.PlaneDerivs.gradEval` and
  `Breakdown.CertCell.SideTrace.Internal.PlaneDerivs.slopeEval`: the functionals on matrices
  and on bilinear maps that give the frame components at a point of the circle.
* **all** `Breakdown.CertCell.SideTrace.Internal.PlaneDerivs.first_weak`: for a perturbation,
  at almost every time `v` is locally integrable, the columns of `G` are locally integrable
  and `G` is the weak gradient of `v` in the form used by the averaging lemma.

There are 5 further declarations on smoothness of the functionals.

## Relations

The statement is `Breakdown.CertCell.SideTrace.ModePlaneDerivsHolds` of
`NavierStokes.Unforced.CertCell.BridgeTraceStatements`. The proof uses
`Breakdown.CertCell.Bridge.Internal.HeightOrbit.plane_weak` and the representations of
`NavierStokes.Unforced.CertCell.ModeHeightDerivative`.
`NavierStokes.Unforced.CertCell.CellLayerClosed` uses the end theorem.

The module uses the shared lemmas `PDE.Analysis.setIntegral_mul_eq_neg_of_support_subset` of
`PDE.Analysis.MeasureTheory.Integral`.

## What stays open

Nothing for the perturbation, away from the axis. The hypothesis
`Bridge.HessianEnergyIdentityHolds` is part of the statement of the end theorem, and the
proof in this module does not refer to it.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff Topology ENNReal
open MeasureTheory Set Filter

noncomputable section

namespace Breakdown.CertCell.SideTrace

namespace Internal.PlaneDerivs

open CellCert.CellAnalysis (cylPoint axialUnit)
open Breakdown.CertCell.Bridge.Internal.HeightOrbit Breakdown.CertCell.Bridge.Internal.HeightModes

def rotAt (q : ℝ × ℝ) (u : Space) : Space :=
  (q.1 * u 0 - q.2 * u 1) • unitVector 0 + (q.2 * u 0 + q.1 * u 1) • unitVector 1 + u 2 • unitVector 2

theorem rotAt_angle (θ : ℝ) (u : Space) : rotAt (Real.cos θ, Real.sin θ) u = axialRot θ u := rfl

theorem rotAt_smooth (u : Space) : ContDiff ℝ ∞ (fun q : ℝ × ℝ => rotAt q u) := by
  unfold rotAt
  fun_prop

def gradEval (a b : Fin 3) (q : ℝ × ℝ) : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  (frameCoord a q).comp (ContinuousLinearMap.apply ℝ Space (rotAt q (unitVector b)))

def slopeEval (a b c : Fin 3) (q : ℝ × ℝ) : (Space →L[ℝ] Space →L[ℝ] Space) →L[ℝ] ℝ :=
  (gradEval a b q).comp (ContinuousLinearMap.apply ℝ (Space →L[ℝ] Space) (rotAt q (unitVector c)))

theorem gradEval_smooth (a b : Fin 3) : ContDiff ℝ ∞ (gradEval a b) :=
  (frameCoord_smooth a).clm_comp ((ContinuousLinearMap.apply ℝ Space).contDiff.comp (rotAt_smooth _))

theorem slopeEval_smooth (a b c : Fin 3) : ContDiff ℝ ∞ (slopeEval a b c) :=
  (gradEval_smooth a b).clm_comp
    ((ContinuousLinearMap.apply ℝ (Space →L[ℝ] Space)).contDiff.comp (rotAt_smooth _))

theorem grad_rep (ξ : ℤ × ℤ) (G : ℝ → Space → (Space →L[ℝ] Space)) (a b : Fin 3) (p : ℝ × ℝ) :
    modeGrad ξ G 0 (planePoint p) (a, b) =
      (1 / (2 * Real.pi) : ℂ) * waveAvg G (gradEval a b) ξ.1 ξ.2 p :=
  mode_eq ξ _ (a, b) G (gradEval a b) p fun τ θ => by
    simp only [zero_add, rot_plane, gradEval, rotAt_angle, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, frameCoord_apply]

theorem slope_rep (ξ : ℤ × ℤ) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a b c : Fin 3)
    (p : ℝ × ℝ) :
    modeSecondDeriv ξ H 0 (planePoint p) (a, c, b) =
      (1 / (2 * Real.pi) : ℂ) * waveAvg H (slopeEval a b c) ξ.1 ξ.2 p :=
  mode_eq ξ _ (a, c, b) H (slopeEval a b c) p fun τ θ => by
    simp only [zero_add, rot_plane, slopeEval, gradEval, rotAt_angle,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, frameCoord_apply]

theorem mixed_rep (ξ : ℤ × ℤ) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a : Fin 3) (p : ℝ × ℝ) :
    modeSecondDeriv ξ H 0 (planePoint p) (a, 2, 0) =
      (1 / (2 * Real.pi) : ℂ) * waveAvg H (axialL (gradEval a 0)) ξ.1 ξ.2 p :=
  mode_eq ξ _ (a, 2, 0) H (axialL (gradEval a 0)) p fun τ θ => by
    simp only [zero_add, rot_plane, axialRot_third, axialL, gradEval, rotAt_angle,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, frameCoord_apply]

/-- For a perturbation, at almost every time `τ` the field `v τ` and the columns of `G τ` are
locally integrable and `G τ` is the weak gradient of `v τ`. The last means that `∫ y, fderiv ℝ φ y
(unitVector j) • v τ y = -∫ y, φ y • G τ y (unitVector j)` for every `φ` with
`SteadyCert.IsTestScalar φ` and every `j`. -/
theorem first_weak {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hp : IsPerturbation Γ P v G H g) :
    ∀ᵐ τ, LocallyIntegrable (v τ) volume ∧
      (∀ j : Fin 3, LocallyIntegrable (fun y => G τ y (unitVector j)) volume) ∧
      ∀ φ : Space → ℝ, SteadyCert.IsTestScalar φ → ∀ j : Fin 3,
        ∫ y, fderiv ℝ φ y (unitVector j) • v τ y = -∫ y, φ y • G τ y (unitVector j) := by
  filter_upwards [hp.weak_gradient] with τ hτ
  exact ⟨hτ.1, fun j => col_loc hτ.2.1 j, fun φ hφ j => by rw [hτ.2.2 φ hφ j, neg_neg]⟩

theorem second_weak {Γ : Set Symmetry} {P : ℝ} {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hp : IsPerturbation Γ P v G H g) :
    ∀ᵐ τ, LocallyIntegrable (G τ) volume ∧
      (∀ j : Fin 3, LocallyIntegrable (fun y => H τ y (unitVector j)) volume) ∧
      ∀ φ : Space → ℝ, SteadyCert.IsTestScalar φ → ∀ j : Fin 3,
        ∫ y, fderiv ℝ φ y (unitVector j) • G τ y = -∫ y, φ y • H τ y (unitVector j) := by
  filter_upwards [hp.weak_gradient, hp.weak_secondDeriv, hp.measurable_secondDeriv.prodMk_left] with τ h1 h2 h3
  have hH : LocallyIntegrable (H τ) volume := flip_loc h3 fun i => (h2 i).2.1
  exact ⟨h1.2.1, fun j => col_loc hH j, grad_weak_op h1.2.1 hH h2⟩

end Internal.PlaneDerivs

open Internal.PlaneDerivs Breakdown.CertCell.Bridge.Internal.HeightOrbit
  Breakdown.CertCell.Bridge.Internal.HeightModes in
/-- The modes of a perturbation have weak derivatives on rectangles of the half plane away from the
axis. This is `ModePlaneDerivsHolds`: for `0 < lo < hi` and `zlo < zhi`, the functions
`planeVelocity ξ v a`, `planeGrad ξ G a 0`, `planeGrad ξ G a 2` and `planeSlope ξ H a 0 2` satisfy
`HasWeakPlaneDerivsOn` on `[lo, hi] × [zlo, zhi]`, and every `planeGrad ξ G a b` and
`planeSlope ξ H a b c` is integrable there. The proof does not use the hypothesis
`Bridge.HessianEnergyIdentityHolds`: it writes each mode as `1/2π` times `waveAvg` and applies
`Bridge.Internal.HeightOrbit.plane_weak` to `(v, G)` and `(G, H)`, with `waveAvg_integrableOn` for
the integrability. -/
theorem modePlaneDerivs (_hE : Bridge.HessianEnergyIdentityHolds) : ModePlaneDerivsHolds := by
  intro Γ P v G H g hp ξ a lo hi zlo zhi hlo hlh hz
  obtain ⟨lv, lG, lH⟩ := Coercive.perturbationLocalIntegrabilityHolds_proof Γ P v G H g hp
  have eV : planeVelocity ξ v a = fun p => (1 / (2 * Real.pi) : ℂ) * waveAvg v (frameCoord a) ξ.1 ξ.2 p :=
    funext fun p => vel_rep ξ v a p
  have eG : ∀ b, planeGrad ξ G a b = fun p => (1 / (2 * Real.pi) : ℂ) * waveAvg G (gradEval a b) ξ.1 ξ.2 p :=
    fun b => funext fun p => grad_rep ξ G a b p
  have eS : ∀ b c, planeSlope ξ H a b c =
      fun p => (1 / (2 * Real.pi) : ℂ) * waveAvg H (slopeEval a b c) ξ.1 ξ.2 p :=
    fun b c => funext fun p => slope_rep ξ H a b c p
  have eGr : planeGrad ξ G a 0 =
      fun p => (1 / (2 * Real.pi) : ℂ) * waveAvg G (radialL (frameCoord a)) ξ.1 ξ.2 p :=
    funext fun p => gradr_rep ξ G a p
  have eGz : planeGrad ξ G a 2 =
      fun p => (1 / (2 * Real.pi) : ℂ) * waveAvg G (axialL (frameCoord a)) ξ.1 ξ.2 p :=
    funext fun p => gradz_rep ξ G a p
  have eSm : planeSlope ξ H a 0 2 =
      fun p => (1 / (2 * Real.pi) : ℂ) * waveAvg H (axialL (gradEval a 0)) ξ.1 ξ.2 p :=
    funext fun p => mixed_rep ξ H a p
  have iV : IntegrableOn (planeVelocity ξ v a) (Icc lo hi ×ˢ Icc zlo zhi) := by
    rw [eV]
    exact (waveAvg_integrableOn v lv _ (frameCoord_smooth a).continuous _ _ hlo).const_mul _
  have iG : ∀ b, IntegrableOn (planeGrad ξ G a b) (Icc lo hi ×ˢ Icc zlo zhi) := fun b => by
    rw [eG]
    exact (waveAvg_integrableOn G lG _ (gradEval_smooth a b).continuous _ _ hlo).const_mul _
  have iS : ∀ b c, IntegrableOn (planeSlope ξ H a b c) (Icc lo hi ×ˢ Icc zlo zhi) := fun b c => by
    rw [eS]
    exact (waveAvg_integrableOn H lH _ (slopeEval_smooth a b c).continuous _ _ hlo).const_mul _
  refine ⟨⟨iV, iG 0, iG 2, iS 0 2, fun ψ hψ hc hsub => ?_⟩, fun b c => ⟨iG b, iS b c⟩⟩
  have hout : ∀ p, p ∉ Icc lo hi ×ˢ Icc zlo zhi → p ∉ tsupport ψ := fun p hp h => hp (interior_subset (hsub h))
  have hpos : ∀ p ∈ tsupport ψ, 0 < p.1 := fun p h => lt_of_lt_of_le hlo (interior_subset (hsub h)).1.1
  have z0 : ∀ p, p ∉ Icc lo hi ×ˢ Icc zlo zhi → ψ p = 0 := fun p h => image_eq_zero_of_notMem_tsupport (hout p h)
  have z1 : ∀ u : ℝ × ℝ, ∀ p, p ∉ Icc lo hi ×ˢ Icc zlo zhi → fderiv ℝ ψ p u = 0 := fun u p h => by
    have h0 : fderiv ℝ ψ p = 0 := by
      by_contra hne
      exact hout p h (support_fderiv_subset ℝ hne)
    simp [h0]
  have A := plane_weak v G lv lG (first_weak hp) (frameCoord a) (frameCoord_smooth a) ξ.1 ξ.2 ψ hψ hc hpos
  have : CompleteSpace (Space →L[ℝ] Space) := complete_of_proper
  have B := plane_weak G H lG lH (second_weak hp) (gradEval a 0) (gradEval_smooth a 0) ξ.1 ξ.2 ψ hψ hc hpos
  refine ⟨setIntegral_mul_eq_neg_of_support_subset z0 (z1 _) ?_, setIntegral_mul_eq_neg_of_support_subset z0 (z1 _) ?_, setIntegral_mul_eq_neg_of_support_subset z0 (z1 _) ?_⟩
  · rw [eV, eGr]
    exact integral_mul_const_mul_eq_neg _ A.1
  · rw [eV, eGz]
    exact integral_mul_const_mul_eq_neg _ A.2
  · rw [eG 0, eSm]
    exact integral_mul_const_mul_eq_neg _ B.2

end Breakdown.CertCell.SideTrace

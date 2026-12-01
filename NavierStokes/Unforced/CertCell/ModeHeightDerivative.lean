/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ModeHeightOrbitAverage
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core
public import PDE.Analysis.Calculus.ContDiff
public import PDE.Analysis.Calculus.FDeriv
public import PDE.Analysis.MeasureTheory.Integral

/-!
# On almost every vertical line the modes of a perturbation have weak derivatives in height

For almost every `r > 0`, the modes of a perturbation on the vertical line through `r` have weak
derivatives in the height `z`. `Breakdown.CertCell.Bridge.modeHeightDeriv` proves this,
`ModeHeightDerivHolds`, under the hypothesis `HessianEnergyIdentityHolds`, which its proof does not
use. On every `(-h, h)`, `planeVel ξ v a r` has the weak derivative `planeVelHeight ξ G a r`, and
this one has `planeVelHeight2 ξ H a r`. The traces of the modes on the faces of the cells are
defined line by line and need this, and `Breakdown.CertCell.modeHeightDeriv_closed` discharges the
hypothesis.

## Motivation

The traces of the modes on the plane `z = 0` and on the faces `z = const` of the cells are
defined line by line: for a fixed radius `r`, by an integral in `z` of a mode and of its
derivative. This needs that, for almost every `r`, the mode restricted to the vertical line
has a weak derivative. This module proves it for the velocity and for two entries of the
gradient. It serves the match between the data of the cells and the perturbation in the cell
layer (question `unforced`).

## The idea

A mode at a point `(r, z)` of the half plane is `1/2π` times an average over time and over
the circle (`waveAvg`) of a component of the field in the rotated frame. The frame
coefficients are smooth functions of the point on the unit circle. For such averages the
weak gradient of the field gives weak derivatives in `r` and in `z` against test functions
with compact support in `r > 0`. Applied to `(v, G)` and to `(G, H)` this gives
`∂_z` of the mode of `v_a`, `∂_z` of the mode `(a, 2)` of `G`, and, with the symmetry of
second derivatives of the test function, `∂_z` of the mode `(a, 0)` of `G`. A slicing lemma
turns each identity on the half plane into a weak derivative on almost every vertical line,
on every interval `(-h, h)`.

## Main results

* **all** `Breakdown.CertCell.Bridge.modeHeightDeriv`: the proposition `ModeHeightDerivHolds`,
  under the hypothesis `HessianEnergyIdentityHolds`. For every perturbation, every `ξ` and
  every component `a`, for almost every `r > 0` and every `h > 0`: on `(-h, h)` the function
  `planeVel ξ v a r` has the weak derivative `planeVelHeight ξ G a r`, this one has the weak
  derivative `planeVelHeight2 ξ H a r`, and the mode `(a, 0)` of `G` has the weak derivative
  given by the mode `(a, 0, 2)` of `H`.
* **definition** `Breakdown.CertCell.Bridge.Internal.HeightModes.frameCoord`: the linear
  functional that gives the component `a` of a vector in the frame rotated to the point `q`
  of the unit circle; `Breakdown.CertCell.Bridge.Internal.HeightModes.frameCoord_smooth` says
  that it is smooth in `q`.
* **all** `Breakdown.CertCell.Bridge.Internal.HeightModes.vel_rep`,
  `Breakdown.CertCell.Bridge.Internal.HeightModes.gradz_rep`,
  `Breakdown.CertCell.Bridge.Internal.HeightModes.gradr_rep`,
  `Breakdown.CertCell.Bridge.Internal.HeightModes.secondDerivzz_rep` and
  `Breakdown.CertCell.Bridge.Internal.HeightModes.secondDerivrz_rep`: the modes of `v`, of the
  entries `(a, 2)` and `(a, 0)` of `G` and of the entries `(a, 2, 2)` and `(a, 0, 2)` of `H`
  at a plane point are `1/2π` times `waveAvg` with the matching functionals.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.HeightModes.mode_eq`: a mode average whose
  integrand is a functional of the field on the circle is `1/2π` times `waveAvg`.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.HeightModes.grad_weak_op`: if each column of
  `G` has the weak gradient given by `H`, then `G` has the weak derivative `H` as a field of
  linear maps.
* **general lemma** `PDE.Analysis.fderiv_fderiv_apply_comm_of_contDiff` (in `PDE.Analysis.Calculus.FDeriv`) and
  `PDE.Analysis.contDiff_and_hasCompactSupport_fderiv_apply` (in `PDE.Analysis.Calculus.ContDiff`):
  second derivatives of a smooth function on the plane commute, and a directional derivative of a
  test function with support in `r > 0` is again such a test function.

There are 13 further declarations on local integrability of columns and on rotations of
unit vectors.

## Relations

The statement is `Breakdown.CertCell.Bridge.ModeHeightDerivHolds` of
`NavierStokes.Unforced.CertCell.BridgeStatements`. The weak derivatives of orbit averages are
`Breakdown.CertCell.Bridge.Internal.HeightOrbit.plane_weak` of
`NavierStokes.Unforced.CertCell.ModeHeightOrbitAverage`, and the slicing lemma is
`Breakdown.CertCell.Bridge.Internal.HeightLine.slice_weak`. The end theorem is used in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`; the representations are used in
`NavierStokes.Unforced.CertCell.ModePlaneDerivatives`,
`NavierStokes.Unforced.CertCell.StripDataFlipLinks` and
`NavierStokes.Unforced.CertCell.CornerDataFlipLinks`.

## What stays open

Nothing for the perturbation. The hypothesis `HessianEnergyIdentityHolds` is part of the
statement of the end theorem, and the proof in this module does not refer to it.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff Topology ENNReal
open MeasureTheory Set Filter

noncomputable section

namespace Breakdown.CertCell.Bridge

namespace Internal.HeightModes

open CellCert.CellAnalysis (cylPoint axialUnit)
open HeightOrbit

def rotCoeff0 : Fin 3 → (Space →L[ℝ] ℝ) := ![EuclideanSpace.proj 0, EuclideanSpace.proj 1, 0]

def rotCoeff1 : Fin 3 → (Space →L[ℝ] ℝ) := ![EuclideanSpace.proj 1, -EuclideanSpace.proj 0, 0]

def rotCoeff2 : Fin 3 → (Space →L[ℝ] ℝ) := ![0, 0, EuclideanSpace.proj 2]

/-- The linear functional that gives the component `a` of a vector in the frame rotated to the point
`q` of the unit circle. It is `q.1 • rotCoeff0 a + q.2 • rotCoeff1 a + rotCoeff2 a`, so that
`frameCoord a (Real.cos θ, Real.sin θ) u = axialRot (-θ) u a`.
`Breakdown.CertCell.Bridge.Internal.HeightModes.frameCoord_smooth` says that it is smooth in `q`. -/
def frameCoord (a : Fin 3) (q : ℝ × ℝ) : Space →L[ℝ] ℝ := q.1 • rotCoeff0 a + q.2 • rotCoeff1 a + rotCoeff2 a

theorem frameCoord_smooth (a : Fin 3) : ContDiff ℝ ∞ (frameCoord a) :=
  ((contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)).add contDiff_const

theorem frameCoord_apply (a : Fin 3) (θ : ℝ) (u : Space) :
    frameCoord a (Real.cos θ, Real.sin θ) u = axialRot (-θ) u a := by
  fin_cases a <;> simp [frameCoord, rotCoeff0, rotCoeff1, rotCoeff2, axialRot, unitVector, Real.cos_neg,
    Real.sin_neg]
  ring

theorem axialRot_first (φ : ℝ) : axialRot φ (unitVector 0) = unitAt (Real.cos φ, Real.sin φ) := by
  ext i
  fin_cases i <;> simp [axialRot, unitAt, unitVector]

theorem axialRot_third (φ : ℝ) : axialRot φ (unitVector 2) = axialUnit := by
  ext i
  fin_cases i <;> simp [axialRot, axialUnit, unitVector]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A mode average whose integrand is a functional of the field on the circle is `1 / (2 * Real.pi)`
times `waveAvg`. If `f' τ θ b = Λ (Real.cos θ, Real.sin θ) (h τ (cylPoint p.1 θ p.2))` for all `τ`,
`θ`, then `modeAverage ξ f' b = (1 / (2 * Real.pi)) * waveAvg h Λ ξ.1 ξ.2 p`. -/
theorem mode_eq {β : Type*} (ξ : ℤ × ℤ) (f' : ℝ → ℝ → β → ℝ) (b : β) (h : ℝ → Space → E)
    (Λ : ℝ × ℝ → (E →L[ℝ] ℝ)) (p : ℝ × ℝ)
    (hpt : ∀ τ θ, f' τ θ b = Λ (Real.cos θ, Real.sin θ) (h τ (cylPoint p.1 θ p.2))) :
    modeAverage ξ f' b = (1 / (2 * Real.pi) : ℂ) * waveAvg h Λ ξ.1 ξ.2 p := by
  unfold modeAverage waveAvg wave timeFactor
  congr 1
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [hpt τ θ]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  unfold CellCert.CellAnalysis.azimuth
  push_cast
  ring

theorem vel_rep (ξ : ℤ × ℤ) (v : ℝ → Space → Space) (a : Fin 3) (p : ℝ × ℝ) :
    modeVel ξ v 0 (planePoint p) a = (1 / (2 * Real.pi) : ℂ) * waveAvg v (frameCoord a) ξ.1 ξ.2 p :=
  mode_eq ξ _ a v (frameCoord a) p fun τ θ => by
    rw [zero_add, rot_plane, frameCoord_apply]

theorem gradz_rep (ξ : ℤ × ℤ) (G : ℝ → Space → (Space →L[ℝ] Space)) (a : Fin 3) (p : ℝ × ℝ) :
    modeGrad ξ G 0 (planePoint p) (a, 2) =
      (1 / (2 * Real.pi) : ℂ) * waveAvg G (axialL (frameCoord a)) ξ.1 ξ.2 p :=
  mode_eq ξ _ (a, 2) G (axialL (frameCoord a)) p fun τ θ => by
    simp only [zero_add, rot_plane, axialRot_third, axialL, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, frameCoord_apply]

theorem gradr_rep (ξ : ℤ × ℤ) (G : ℝ → Space → (Space →L[ℝ] Space)) (a : Fin 3) (p : ℝ × ℝ) :
    modeGrad ξ G 0 (planePoint p) (a, 0) =
      (1 / (2 * Real.pi) : ℂ) * waveAvg G (radialL (frameCoord a)) ξ.1 ξ.2 p :=
  mode_eq ξ _ (a, 0) G (radialL (frameCoord a)) p fun τ θ => by
    simp only [zero_add, rot_plane, axialRot_first, radialL, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, frameCoord_apply]

theorem secondDerivzz_rep (ξ : ℤ × ℤ) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a : Fin 3) (p : ℝ × ℝ) :
    modeSecondDeriv ξ H 0 (planePoint p) (a, 2, 2) =
      (1 / (2 * Real.pi) : ℂ) * waveAvg H (axialL (axialL (frameCoord a))) ξ.1 ξ.2 p :=
  mode_eq ξ _ (a, 2, 2) H (axialL (axialL (frameCoord a))) p fun τ θ => by
    simp only [zero_add, rot_plane, axialRot_third, axialL, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, frameCoord_apply]

theorem secondDerivrz_rep (ξ : ℤ × ℤ) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a : Fin 3) (p : ℝ × ℝ) :
    modeSecondDeriv ξ H 0 (planePoint p) (a, 0, 2) =
      (1 / (2 * Real.pi) : ℂ) * waveAvg H (radialL (axialL (frameCoord a))) ξ.1 ξ.2 p :=
  mode_eq ξ _ (a, 0, 2) H (radialL (axialL (frameCoord a))) p fun τ θ => by
    simp only [zero_add, rot_plane, axialRot_first, axialRot_third, axialL, radialL,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, frameCoord_apply]


theorem col_loc {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Space → (Space →L[ℝ] X)}
    (hA : LocallyIntegrable A volume) (j : Fin 3) : LocallyIntegrable (fun y => A y (unitVector j)) volume :=
  hA.mono (hA.aestronglyMeasurable.apply_continuousLinearMap _) (Eventually.of_forall fun y => by
    refine ((A y).le_opNorm _).trans (le_of_eq ?_)
    rw [unitVector, PiLp.norm_single, norm_one, mul_one])

theorem flip_loc {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Space → (Space →L[ℝ] Space →L[ℝ] X)}
    (hm : AEStronglyMeasurable B volume) (hc : ∀ i : Fin 3, LocallyIntegrable (fun y => (B y).flip (unitVector i)) volume) :
    LocallyIntegrable B volume := by
  have hs : LocallyIntegrable (fun y => ‖(B y).flip (unitVector 0)‖ + ‖(B y).flip (unitVector 1)‖
      + ‖(B y).flip (unitVector 2)‖) volume := ((loc_norm (hc 0)).add (loc_norm (hc 1))).add (loc_norm (hc 2))
  refine hs.mono hm (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← ContinuousLinearMap.opNorm_flip]
  simpa [Fin.sum_univ_three] using norm_le_cols (B y).flip

/-- For locally integrable `G` and `H`, if each column of `G` has the weak gradient given by `H`,
then `G` has the weak derivative `H` as a field of linear maps. That is, if `IsWeakGradient (fun y
=> G y (unitVector i)) (fun y => (H y).flip (unitVector i))` for every `i`, then `∫ y, fderiv ℝ φ y
(unitVector j) • G y = -∫ y, φ y • H y (unitVector j)` for every `φ` with
`SteadyCert.IsTestScalar φ` and every `j`. -/
theorem grad_weak_op {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hG : LocallyIntegrable G volume) (hH : LocallyIntegrable H volume)
    (hw : ∀ i : Fin 3, IsWeakGradient (fun y => G y (unitVector i)) (fun y => (H y).flip (unitVector i)))
    (φ : Space → ℝ) (hφ : SteadyCert.IsTestScalar φ) (j : Fin 3) :
    ∫ y, fderiv ℝ φ y (unitVector j) • G y = -∫ y, φ y • H y (unitVector j) := by
  have hd : Continuous (fun y => fderiv ℝ φ y (unitVector j)) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun y => fderiv ℝ φ y (unitVector j) • G y) :=
    hG.integrable_smul_left_of_hasCompactSupport hd (hφ.2.fderiv_apply (𝕜 := ℝ) _)
  have i2 : Integrable (fun y => φ y • H y (unitVector j)) :=
    (col_loc hH j).integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2
  have key : ∀ i, (∫ y, fderiv ℝ φ y (unitVector j) • G y) (unitVector i) =
      (-∫ y, φ y • H y (unitVector j)) (unitVector i) := by
    intro i
    rw [show (-∫ y, φ y • H y (unitVector j)) (unitVector i) = -((∫ y, φ y • H y (unitVector j)) (unitVector i))
      from rfl, ContinuousLinearMap.integral_apply i1, ContinuousLinearMap.integral_apply i2]
    have := (hw i).2.2 φ hφ j
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.flip_apply] at this ⊢
    rw [this, neg_neg]
  refine ContinuousLinearMap.ext fun u => ?_
  rw [vec_expand u]
  simp only [map_sum, map_smul, key]

end Internal.HeightModes

open Internal.HeightLine Internal.HeightOrbit Internal.HeightModes in
/-- On almost every vertical line the modes of a perturbation have weak derivatives in height. This
is `ModeHeightDerivHolds`: for every perturbation, `ξ` and `a`, for almost every `r > 0` and every
`h > 0`, `planeVel ξ v a r` has on `(-h, h)` the weak derivative `planeVelHeight ξ G a r`, this one
has `planeVelHeight2 ξ H a r`, and the mode `(a, 0)` of `G` has the mode `(a, 0, 2)` of `H`. The
proof does not use the hypothesis `HessianEnergyIdentityHolds`: it writes the modes as `1/2π` times
`waveAvg`, takes the weak derivatives on the half plane from `Internal.HeightOrbit.plane_weak`, and
passes to almost every line with `Internal.HeightLine.slice_weak`. -/
theorem modeHeightDeriv (_hE : HessianEnergyIdentityHolds) : ModeHeightDerivHolds := by
  intro Γ P v G H g hp ξ a
  obtain ⟨lv, lG, lH⟩ := Coercive.perturbationLocalIntegrabilityHolds_proof Γ P v G H g hp
  have hslice : ∀ᵐ τ, AEStronglyMeasurable (H τ) volume := hp.measurable_secondDeriv.prodMk_left
  have w1 : ∀ᵐ τ, LocallyIntegrable (v τ) volume ∧
      (∀ j : Fin 3, LocallyIntegrable (fun y => G τ y (unitVector j)) volume) ∧
      ∀ φ : Space → ℝ, SteadyCert.IsTestScalar φ → ∀ j : Fin 3,
        ∫ y, fderiv ℝ φ y (unitVector j) • v τ y = -∫ y, φ y • G τ y (unitVector j) := by
    filter_upwards [hp.weak_gradient] with τ hτ
    refine ⟨hτ.1, fun j => col_loc hτ.2.1 j, fun φ hφ j => ?_⟩
    rw [hτ.2.2 φ hφ j, neg_neg]
  have w2 : ∀ᵐ τ, LocallyIntegrable (G τ) volume ∧
      (∀ j : Fin 3, LocallyIntegrable (fun y => H τ y (unitVector j)) volume) ∧
      ∀ φ : Space → ℝ, SteadyCert.IsTestScalar φ → ∀ j : Fin 3,
        ∫ y, fderiv ℝ φ y (unitVector j) • G τ y = -∫ y, φ y • H τ y (unitVector j) := by
    filter_upwards [hp.weak_gradient, hp.weak_secondDeriv, hslice] with τ h1 h2 h3
    have hHl : LocallyIntegrable (H τ) volume := flip_loc h3 fun i => (h2 i).2.1
    exact ⟨h1.2.1, fun j => col_loc hHl j, fun φ hφ j => grad_weak_op h1.2.1 hHl h2 φ hφ j⟩
  have L1s := frameCoord_smooth a
  have L2s : ContDiff ℝ ∞ (axialL (frameCoord a)) := L1s.clm_comp contDiff_const
  have L1c := L1s.continuous
  have L2c := L2s.continuous
  set c : ℂ := (1 / (2 * Real.pi) : ℂ)
  have iU : ∀ a₁ b₁ c₁ d₁ : ℝ, 0 < a₁ →
      IntegrableOn (fun p => modeVel ξ v 0 (planePoint p) a) (Icc a₁ b₁ ×ˢ Icc c₁ d₁) := fun _ _ _ _ h0 => by
    simp only [vel_rep]
    exact (waveAvg_integrableOn v lv _ L1c _ _ h0).const_mul c
  have iUz : ∀ a₁ b₁ c₁ d₁ : ℝ, 0 < a₁ →
      IntegrableOn (fun p => modeGrad ξ G 0 (planePoint p) (a, 2)) (Icc a₁ b₁ ×ˢ Icc c₁ d₁) := fun _ _ _ _ h0 => by
    simp only [gradz_rep]
    exact (waveAvg_integrableOn G lG _ (axialL_cont L1c) _ _ h0).const_mul c
  have iUr : ∀ a₁ b₁ c₁ d₁ : ℝ, 0 < a₁ →
      IntegrableOn (fun p => modeGrad ξ G 0 (planePoint p) (a, 0)) (Icc a₁ b₁ ×ˢ Icc c₁ d₁) := fun _ _ _ _ h0 => by
    simp only [gradr_rep]
    exact (waveAvg_integrableOn G lG _ (radialL_cont L1c) _ _ h0).const_mul c
  have iWzz : ∀ a₁ b₁ c₁ d₁ : ℝ, 0 < a₁ →
      IntegrableOn (fun p => modeSecondDeriv ξ H 0 (planePoint p) (a, 2, 2)) (Icc a₁ b₁ ×ˢ Icc c₁ d₁) :=
    fun _ _ _ _ h0 => by
      simp only [secondDerivzz_rep]
      exact (waveAvg_integrableOn H lH _ (axialL_cont L2c) _ _ h0).const_mul c
  have iWrz : ∀ a₁ b₁ c₁ d₁ : ℝ, 0 < a₁ →
      IntegrableOn (fun p => modeSecondDeriv ξ H 0 (planePoint p) (a, 0, 2)) (Icc a₁ b₁ ×ˢ Icc c₁ d₁) :=
    fun _ _ _ _ h0 => by
      simp only [secondDerivrz_rep]
      exact (waveAvg_integrableOn H lH _ (radialL_cont L2c) _ _ h0).const_mul c
  have P1 : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ p ∈ tsupport ψ, 0 < p.1) →
      (∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * modeVel ξ v 0 (planePoint p) a =
        -∫ p, ((ψ p : ℝ) : ℂ) * modeGrad ξ G 0 (planePoint p) (a, 0)) ∧
      (∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * modeVel ξ v 0 (planePoint p) a =
        -∫ p, ((ψ p : ℝ) : ℂ) * modeGrad ξ G 0 (planePoint p) (a, 2)) := by
    intro ψ hψ hc hpos
    have h := plane_weak v G lv lG w1 (frameCoord a) L1s ξ.1 ξ.2 ψ hψ hc hpos
    simp only [vel_rep, gradr_rep, gradz_rep]
    exact ⟨integral_mul_const_mul_eq_neg c h.1, integral_mul_const_mul_eq_neg c h.2⟩
  have P2 : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ p ∈ tsupport ψ, 0 < p.1) →
      (∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * modeGrad ξ G 0 (planePoint p) (a, 2) =
        -∫ p, ((ψ p : ℝ) : ℂ) * modeSecondDeriv ξ H 0 (planePoint p) (a, 0, 2)) ∧
      (∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * modeGrad ξ G 0 (planePoint p) (a, 2) =
        -∫ p, ((ψ p : ℝ) : ℂ) * modeSecondDeriv ξ H 0 (planePoint p) (a, 2, 2)) := by
    intro ψ hψ hc hpos
    have : CompleteSpace (Space →L[ℝ] Space) := complete_of_proper
    have h := plane_weak G H lG lH w2 (axialL (frameCoord a)) L2s ξ.1 ξ.2 ψ hψ hc hpos
    simp only [gradz_rep, secondDerivrz_rep, secondDerivzz_rep]
    exact ⟨integral_mul_const_mul_eq_neg c h.1, integral_mul_const_mul_eq_neg c h.2⟩
  have P3 : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ p ∈ tsupport ψ, 0 < p.1) →
      ∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * modeGrad ξ G 0 (planePoint p) (a, 0) =
        -∫ p, ((ψ p : ℝ) : ℂ) * modeSecondDeriv ξ H 0 (planePoint p) (a, 0, 2) := by
    intro ψ hψ hc hpos
    obtain ⟨z1, z2, z3⟩ := contDiff_and_hasCompactSupport_fderiv_apply hψ hc hpos (0, 1)
    obtain ⟨r1, r2, r3⟩ := contDiff_and_hasCompactSupport_fderiv_apply hψ hc hpos (1, 0)
    have A := (P1 _ z1 z2 z3).1
    have B := (P1 _ r1 r2 r3).2
    have C := (P2 ψ hψ hc hpos).1
    have e : (fun p => ((fderiv ℝ (fun q => fderiv ℝ ψ q (0, 1)) p (1, 0) : ℝ) : ℂ) * modeVel ξ v 0 (planePoint p) a) =
        fun p => ((fderiv ℝ (fun q => fderiv ℝ ψ q (1, 0)) p (0, 1) : ℝ) : ℂ) * modeVel ξ v 0 (planePoint p) a :=
      funext fun p => by rw [fderiv_fderiv_apply_comm_of_contDiff hψ]
    rw [e, B] at A
    rw [← C, ← neg_eq_iff_eq_neg.2 A.symm, neg_neg]
  have S1 := slice_weak _ _ iU iUz fun ψ hψ hc hpos => (P1 ψ hψ hc hpos).2
  have S2 := slice_weak _ _ iUz iWzz fun ψ hψ hc hpos => (P2 ψ hψ hc hpos).2
  have S3 := slice_weak _ _ iUr iWrz P3
  filter_upwards [S1, S2, S3] with r h1 h2 h3 h h0
  exact ⟨h1 h h0, h2 h h0, h3 h h0⟩

end Breakdown.CertCell.Bridge

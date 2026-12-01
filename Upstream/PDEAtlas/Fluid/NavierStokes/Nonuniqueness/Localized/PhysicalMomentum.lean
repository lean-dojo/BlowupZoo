/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalMomentum
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.PhysicalLerayForm

/-!
# The momentum equation of the physical velocity

## Motivation

Hou, Wang and Yang (arXiv:2509.25116v3, p. 17) set up the correction so that
`u = ũ + u_cut + u_cor` solves the Navier–Stokes equations. PDEAtlas proves for its family that
`u` and its Riesz pressure `p` satisfy the unforced momentum equation with unit viscosity at
every point of `(0, 1) × ℝ³`, and that `u` is divergence free there. Is this so for every
localization and every correction?

## The idea

Yes. The time derivative of `u(t, x)` is computed part by part, for `t ∈ (0, 1)`. The profile
part `ũ(t) = a Ũ(a ·)`, `a = t^{-1/2}`, has `∂ₜũ = -½ a³ (Ũ + ξ·∇Ũ)(a ·)`. The cutoff part
`-e^{tΔ} w` solves the heat equation at every point, because `w` is bounded and continuous. The
correction part satisfies `∂ₜ u_cor = Δ u_cor + Π g` at every point
(`hasDerivAt_physicalCorrectionField`). With `Δũ = a³ ΔŨ(a ·)` the sum is

`∂ₜu - Δu = -a³ (½ (Ũ + ξ·∇Ũ) + ΔŨ)(a ·) + Π g`,

and by `physical_lerayForm` the right side is `-(u·∇)u - ∇p`. The function `u` is smooth on
`(0, 1) × ℝ³`, so its time and space derivatives in `ℝ⁴` are those of the slices. The
divergence of `u` at `(t, x)` is that of the slice `u(t)` at `x`, which vanishes.

## Main results

All for **all** localizations `L` of the far field of an unstable profile.

* `hasDerivAt_physicalCutoffField` (**all** `t > 0`, all `x`, all components): the cutoff part
  solves the heat equation, `∂ₜ u_cut = Δ u_cut`.
* `hasDerivAt_physicalVelocity_time` (**all** corrections, all `t ∈ (0, 1)`, all `x`, all
  components): the time derivative of `u(t, x)` is the sum of those of the three parts.
* `momentumEquationAt_physical` (**all** corrections, all points of `(0, 1) × ℝ³`): the
  physical velocity and the physical pressure satisfy `MomentumEquationAt` for the problem
  `unforcedProblem L.datum hu₀`, that is `∂ₜu + (u·∇)u + ∇p = Δu`. Here `hu₀` is any proof that
  the datum is divergence free in distributions, and a localization carries one.
* `divergenceFreeAt_physical` (**all** corrections, all points of `(0, 1) × ℝ³`): the physical
  velocity is divergence free at the point.

## Relations

These are the general form of PDEAtlas's `hasDerivAt_physicalCutoffField`,
`hasDerivAt_physicalVelocity_time`, `momentumEquationAt_physical` and
`divergenceFreeAt_physical`. The proofs are those of PDEAtlas, with its remainder and datum
replaced by those of `L` and its path replaced by `U_cor`. PDEAtlas's objects are the case
`UnstableProfile.explicitLocalization` and the path `ancientLift η (ancientCorrection D R s)`.
Uses PDEAtlas's `hasDerivAt_physicalProfileField` and `laplacian_dilateField`, and
`physical_lerayForm` and `physical_time_regularity` of this folder. Used by `PhysicalSolution`.

## What stays open

The equation is proved on the open slab `(0, 1) × ℝ³`. The initial condition and the energy
class are proved in `PhysicalSolution`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Common
open scoped NNReal ENNReal Sobolev Laplacian

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable {D : UnstableProfile} {L : D.Localization} {Uc : ℝ → VectorH 3 3}

/-- **The cutoff part solves the heat equation** at positive times. -/
theorem hasDerivAt_physicalCutoffField {t : ℝ} (ht : 0 < t) (x : ℝ^3) (j : Fin 3) :
    HasDerivAt (fun t' ↦ physicalCutoffField L t' x j)
      (PDE.laplacian (fun y ↦ physicalCutoffField L t y j) x) t := by
  set W := L.remainder with hWdef
  have hW := L.contDiff_remainder
  have hW4 := L.memLp_four_remainder
  have hWj : Continuous (fun y ↦ W y j) := (PiLp.continuous_apply 2 _ j).comp hW.continuous
  obtain ⟨M, hM⟩ := L.exists_bound_iteratedFDeriv_remainder 0
  have hbdd : ∃ M, ∀ y, |W y j| ≤ M := ⟨M, fun y ↦ by
    rw [← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ j).trans ?_
    simpa [norm_iteratedFDeriv_zero] using hM y⟩
  have hslice (t' : ℝ) (ht' : 0 < t') : (fun y ↦ physicalCutoffField L t' y j) =
      fun y ↦ -HeatEquation.initialValueSolution (fun y ↦ W y j) y t' := by
    funext y
    rw [physicalCutoffField_eq ht', Pi.neg_apply, PiLp.neg_apply,
      gaussianFlow_component t' (by norm_num) hW4 y j, initialValueSolution_eq_gaussianFlow]
  have hev : (fun t' ↦ physicalCutoffField L t' x j) =ᶠ[𝓝 t]
      fun t' ↦ -HeatEquation.initialValueSolution (fun y ↦ W y j) x t' := by
    filter_upwards [Ioi_mem_nhds ht] with t' ht'
    exact congrFun (hslice t' ht') x
  have hd := HeatEquation.hasDerivAt_initialValueSolution_time (fun y ↦ W y j) x t ht hWj hbdd
  have hderiv := HeatEquation.deriv_initialValueSolution_time_eq_laplacian (fun y ↦ W y j) x t ht
    hWj hbdd
  have hd' : HasDerivAt (fun s ↦ HeatEquation.initialValueSolution (fun y ↦ W y j) x s)
      (PDE.laplacian (fun x' ↦ HeatEquation.initialValueSolution (fun y ↦ W y j) x' t) x) t := by
    rw [← hderiv]
    exact hd.differentiableAt.hasDerivAt
  refine (hd'.neg.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hslice t ht]
  exact (PDE.laplacian_neg _ x).symm

/-- **The time derivative of the physical velocity.** For every correction and `t ∈ (0, 1)`, each
component of the physical velocity is differentiable in time, with derivative the sum of the
derivatives of the profile, cutoff and correction parts. -/
theorem hasDerivAt_physicalVelocity_time (hUc : L.IsCorrection Uc)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : ℝ^3) (j : Fin 3) :
    HasDerivAt (fun t' ↦ physicalVelocity L Uc (timeSpaceCons t' x) j)
      ((-(1 / 2) * physicalFactor (Real.log t) ^ 3) *
          SpectralProfile.velocityDrift D.U (physicalFactor (Real.log t) • x) j +
        PDE.laplacian (fun y ↦ physicalCutoffField L t y j) x +
        (Δ (fun y ↦ physicalCorrectionField Uc t y j) x +
          classicalRepresentativeCLM (three_lt_two_mul_succ_sub_one (by norm_num : (3 : ℝ) <
            2 * ((3 : ℕ) : ℝ))) (leraySobolev 3 (3 + 1) (physicalForcing L Uc 3
              (by norm_num) t) j) x)) t := by
  have hP := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_physicalProfileField (D := D) ht.1 x)
  have hC := hasDerivAt_physicalCutoffField (L := L) ht.1 x j
  have hK := hasDerivAt_physicalCorrectionField hUc ht x j
  have hev : (fun t' ↦ physicalVelocity L Uc (timeSpaceCons t' x) j) =ᶠ[𝓝 t]
      fun t' ↦ physicalProfileField D t' x j + physicalCutoffField L t' x j +
        physicalCorrectionField Uc t' x j := by
    filter_upwards [Ioi_mem_nhds ht.1] with t' ht'
    have h := congrFun (velocitySlice_physicalVelocity_eq_add (D := D) (L := L) (Uc := Uc) ht') x
    rw [velocitySlice] at h
    rw [h]
    rfl
  refine ((hP.add hC).add hK).congr_of_eventuallyEq hev |>.congr_deriv ?_
  change (-(1 / 2) * physicalFactor (Real.log t) ^ 3) •
      SpectralProfile.velocityDrift D.U (physicalFactor (Real.log t) • x) j + _ + _ = _
  rw [smul_eq_mul]
  rfl

/-- **The momentum equation.** For every correction, the physical
velocity and pressure satisfy the unforced Navier–Stokes momentum equation with unit viscosity at
every point of `(0, 1) × ℝ³`. Here `hu₀` is any proof that the datum is divergence free in
distributions; `L.divergenceFree_datum` is one.

Why it matters: with the divergence-free condition this is the Navier–Stokes system for `u` and
its Riesz pressure, at every point and not only in distributions.
Proof idea: the time derivative of `u` is the sum of those of its three parts
(`hasDerivAt_physicalVelocity_time`), so `∂ₜu - Δu` is the profile term
`-a³ (½ (Ũ + ξ·∇Ũ) + ΔŨ)(a ·)` plus the projected forcing `Π g`, and `physical_lerayForm` says
that this sum is `-(u·∇)u - ∇p`. -/
theorem momentumEquationAt_physical (hUc : L.IsCorrection Uc)
    (hu₀ : DistributionallyDivergenceFree L.datum)
    {z : ℝ^(3 + 1)} (hz : z ∈ finiteTimeDomain 3 1) :
    MomentumEquationAt (unforcedProblem L.datum hu₀)
      (physicalVelocity L Uc) (physicalPressure L Uc) z := by
  have ht : z 0 ∈ Ioo (0 : ℝ) 1 := ⟨hz.1, hz.2⟩
  have hu := (physical_time_regularity L Uc hUc).2 z hz
  have hp := contDiffAt_physicalPressure hUc hz
  rw [← timeSpaceCons_spatialPart z] at hu hp ⊢
  set t := z 0
  set x := spatialPart z
  set v := velocitySlice (physicalVelocity L Uc) t with hvdef
  set a := physicalFactor (Real.log t) with hadef
  have huj (j : Fin 3) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ physicalVelocity L Uc y j)
      (timeSpaceCons t x) := (contDiffAt_piLp 2).mp hu j
  have hdu (j : Fin 3) : DifferentiableAt ℝ (fun y ↦ physicalVelocity L Uc y j)
      (timeSpaceCons t x) := (huj j).differentiableAt (by simp)
  have hvs := contDiff_velocitySlice_physicalVelocity hUc ht.1 ht.2.le
  have hvd : Differentiable ℝ v := hvs.differentiable (by simp)
  refine PiLp.ext fun j ↦ ?_
  simp only [PiLp.add_apply, materialDerivative_apply, PDE.spatialGradient_apply, viscousTerm_apply,
    spatialVectorLaplacian_apply, unforcedProblem_forcing, unforcedProblem_kinematicViscosity,
    add_zero, one_mul]
  -- the time derivative
  rw [PDE.partialDeriv_timeSpaceCons_eq_deriv _ x t (hdu j),
    (hasDerivAt_physicalVelocity_time hUc ht x j).deriv]
  -- the spatial derivatives
  have hsp (i : Fin 3) : (∂[i.succ] (fun y ↦ physicalVelocity L Uc y j)) (timeSpaceCons t x) =
      ∂[i] (fun y ↦ v y j) x := (PDE.partialDeriv_timeSpaceCons_spatial i _ t x (hdu j)).symm
  have hval (i : Fin 3) : physicalVelocity L Uc (timeSpaceCons t x) i = v x i := rfl
  simp_rw [hsp, hval]
  -- the pressure gradient
  have hpz : (∂[j.succ] (physicalPressure L Uc)) (timeSpaceCons t x) =
      ∂[j] (rieszPressure v) x := by
    rw [← PDE.partialDeriv_timeSpaceCons_spatial j _ t x (hp.differentiableAt (by simp))]
    congr 1
    funext y
    exact physicalPressure_timeSpaceCons L Uc ht.1 y
  rw [hpz]
  -- the Laplacian
  rw [spatialLaplacian_timeSpaceCons_of_contDiffAt ((huj j).of_le (by simp))]
  have hvP := (contDiff_physicalProfileField (D := D) t)
  have hvC := (contDiff_physicalCutoffField (D := D) (L := L) t)
  have hvK : ContDiff ℝ (⊤ : ℕ∞) (physicalCorrectionField Uc t) :=
    contDiff_physicalCorrectionField hUc ht.1 ht.2.le
  have hcomp {F : ℝ^3 → ℝ^3} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
      ContDiffAt ℝ 2 (fun y ↦ F y j) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hF).contDiffAt.of_le (by simp)
  have hlap : PDE.laplacian (fun y ↦ physicalVelocity L Uc (timeSpaceCons t y) j) x =
      a ^ 3 * PDE.laplacian D.U (a • x) j +
        PDE.laplacian (fun y ↦ physicalCutoffField L t y j) x +
        Δ (fun y ↦ physicalCorrectionField Uc t y j) x := by
    have hsl : (fun y ↦ physicalVelocity L Uc (timeSpaceCons t y) j) = fun y ↦
        (physicalProfileField D t y j + physicalCutoffField L t y j) +
          physicalCorrectionField Uc t y j := by
      funext y
      have h := congrFun (velocitySlice_physicalVelocity_eq_add (D := D) (L := L) (Uc := Uc) ht.1) y
      rw [velocitySlice] at h
      rw [h]
      rfl
    rw [hsl, PDE.laplacian_add _ _ x ((hcomp hvP).add (hcomp hvC)) (hcomp hvK),
      PDE.laplacian_add _ _ x (hcomp hvP) (hcomp hvC),
      (hcomp hvK).coordinate_laplacian_eq_laplacian,
      ← PDE.laplacian_apply_of_contDiff (hvP.of_le (by simp)) x j, physicalProfileField,
      laplacian_dilateField D.contDiff_U, PiLp.smul_apply, smul_eq_mul]
  rw [hlap]
  -- the convection
  have hadv : PDE.advectiveDerivative v v x j = ∑ i : Fin 3, v x i * ∂[i] (fun y ↦ v y j) x := by
    rw [PDE.advectiveDerivative, ContinuousLinearMap.apply_eq_sum_mul_apply_single]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← PDE.partialDeriv_apply i j (hvd x)]
    rfl
  have hLF := physical_lerayForm hUc ht.1 ht.2.le x j
  rw [hadv] at hLF
  linarith

/-- **Incompressibility.** For every correction, the physical
velocity is divergence free at every point of `(0, 1) × ℝ³`. -/
theorem divergenceFreeAt_physical (hUc : L.IsCorrection Uc)
    {z : ℝ^(3 + 1)} (hz : z ∈ finiteTimeDomain 3 1) :
    DivergenceFreeAt (physicalVelocity L Uc) z := by
  have hu := (physical_time_regularity L Uc hUc).2 z hz
  rw [← timeSpaceCons_spatialPart z] at hu ⊢
  rw [DivergenceFreeAt, ← spatialFieldDivergence_velocitySlice _ _ (hu.differentiableAt (by simp))]
  exact divergence_velocitySlice_physicalVelocity hUc hz.1 hz.2.le _

end NavierStokes.Nonuniqueness.UnstableProfile.Localization

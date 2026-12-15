/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Interfaces.Statements
public import EulerBlowup.Boundary.Normalization.Rescaling
public import EulerBlowup.Boundary.LocalTheory.WellPosednessUniqueness
public import PDE.Fluid.Boussinesq.VorticityStream.DynamicRescaling.ClockUniqueness
import BoussinesqBlowup.Boundary.WellPosedness.Uniqueness
import BoussinesqBlowup.Boundary.WellPosedness.Reconstruction
import BoussinesqBlowup.Boundary.FiniteRank.Operator
import EulerBlowup.Boundary.LocalTheory.WallLawVelocity
import EulerBlowup.Boundary.LocalTheory.NearWallVelocitySize
import EulerBlowup.Boundary.DynamicRescaling
import PDE.Analysis.Evolution.ODE.Linear.OffCountable
import PDE.FDeriv.PartialDeriv.ClosedHalfSpace
import PDE.FDeriv.PartialDeriv.Dilation

/-!
# Uniqueness of the rescaled solution near the wall

## Motivation

Is the solution of the rescaled system (6.13) of Part I, Theorem 5, the only one from its data
at its initial scale `C_l(0)`? The scale `C_l(0)` is a parameter of (6.13) (footnote 89), so
the question is asked for solutions with the same `C_l(0)`, in the class `IsRescaledSolutionOn`
with the control `HasWallControlOn` that the solution of the proof has.

## The idea

Undo the rescaling. On `[0, q]` the rates of a solution are continuous, and the rescaling
`ofRates C_l(0) c_l c_ω`, with the rates extended to the line by their values at the ends of
`[0, q]`, has the spatial scale `C_l` of the solution: both solve `C' = -c_l C` from `C_l(0)`.
Its reconstruction `P` solves the physical system near the wall, (6.7) in the wall coordinates,
on `[0, t(q))`, with
data `(ω₀(C_l(0)⁻¹ y), C_l(0) θ₀(C_l(0)⁻¹ y))` and supports in the disk of radius `ρ < 1/16`,
since the residuals of the rescaled fields are the residuals of `P` times positive factors. For
two solutions the vorticities and the temperatures of the two reconstructions agree on `H̄` up to
the smaller end time
(`IsWallSolutionOn.eq_of_hasWallSupportsOn`), so their normalization rates (6.69) agree; the rates
of each solution are these rates times its vorticity scale, so the clocks, the vorticity scales
(`eqOn_physicalTime_vorticityScale_ofRates`), the rates and the scales agree on `[0, q]`.
Undoing the rescaling at `t < q` gives the claim.

## Main results

* `IsRescaledSolutionOn.eq_of_hasWallControlOn`: two solutions of `IsRescaledSolutionOn` with
  `HasWallControlOn`, the same data and the same initial scale have the same scale and rates and
  the same vorticity and temperature on `H̄` at every common time (**all** pairs of such
  solutions).
* `isUniqueWallRescaledSolution`: a global solution of the class is
  `IsUniqueWallRescaledSolution`, the uniqueness clause of `StabilityAt`.
* `isWallSolutionOn_wallReconstruction`, `hasWallSupportsOn_wallReconstruction`,
  `hasInitialData_wallReconstruction`, `rates_wallReconstruction`: the reconstruction of a
  solution of the class on `[0, q]` solves the physical system near the wall with supports below
  `1/16`, from the data `(ω₀(C_l(0)⁻¹ y), C_l(0) θ₀(C_l(0)⁻¹ y))`, and the rates of the solution
  are its normalization rates times the vorticity scale.
* `wallRates_eq_of_eqOn`: fields whose vorticity and temperature agree on `H̄`, with `C¹`
  vorticity, `C²` temperature and a
  stream function of the cell, have the same normalization rates (6.69).

## Relations

The Boussinesq analogue is `eq_of_normalizedRescaledSolutionOn`
(`BoussinesqBlowup/Boundary/WellPosedness/Uniqueness.lean`), which this module follows step by
step with the half-plane class replaced by the physical system near the wall. The residuals of
the rescaled fields are `temperatureResidual_dynamicallyRescaledFields` and
`vorticityResidual_dynamicallyRescaledFields` (`DynamicRescaling.lean`); the regularity of the
reconstruction is `hasClassicalVorticityStreamRegularityOn_reconstructedFields`
(`WellPosedness/Reconstruction.lean`). `Stability/GlobalSolution.lean` uses
`isUniqueWallRescaledSolution` for `IsGlobalWallSolution.isUniqueWallRescaledSolution`, the
uniqueness clause of `StabilityAt` (`Stability/Closing.lean`) and of `BlowsUpInCylinder`
(`Blowup/Physical.lean`).

## What stays open

Uniqueness is in the class `IsRescaledSolutionOn` with `HasWallControlOn`; the clauses of
`HasWallControlOn` (continuous rates, `C²` temperature slices, supports below `1/16` after the
rescaling is undone) are not in the printed class of Theorem 5, which is stated for the solution
of the proof. Other classes are not treated.

## References

* J. Chen and T. Y. Hou, "Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis", the version of 9 December 2026, Section 6,
  (6.11)-(6.13), (6.69), Theorem 5 and footnote 89.
-/

@[expose] public noncomputable section

open PDE (advectiveDerivative contDiff_const_mul_comp_smul partialDeriv_eq_of_eqOn_halfSpace
  partialDeriv_partialDeriv_eq_of_eqOn_halfSpace)

namespace Euler.BoundaryBlowup

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup Boussinesq.DynamicRescalingData
  PDE.Common PDE.Analysis
open Boussinesq.HalfPlane (lifeSpan)
open scoped Topology NNReal ENNReal

set_option linter.missingDocs true

/-- The dynamic rescaling `ofRates l₀ c_l c_ω` with the rates of a rescaled solution on `[0, q]`,
extended to the line by their values at the ends of `[0, q]`. -/
def wallClampedRescaling (l₀ : ℝ) (cl cω : ℝ → ℝ) (q : ℝ) : DynamicRescalingData :=
  ofRates l₀ (fun σ ↦ cl (max 0 (min σ q))) (fun σ ↦ cω (max 0 (min σ q)))

/-- The physical fields near the wall of a rescaled solution on `[0, q]`: the rescaling
`wallClampedRescaling l₀ c_l c_ω q` undone on the fields reflected across `τ = 0`. -/
def wallReconstruction (sol : VorticityStreamFields) (l₀ : ℝ) (cl cω : ℝ → ℝ) (q : ℝ) :
    VorticityStreamFields :=
  reconstructedFields (wallClampedRescaling l₀ cl cω q) sol.reflectTimeZero

/-- Two solutions of `y' = r y` on `[0, q]` with the same value at `0`, the second never zero,
are equal on `[0, q]`. -/
private theorem eqOn_of_hasDerivAt_mul {f g r : ℝ → ℝ} {q : ℝ}
    (hf : ∀ σ ∈ Icc 0 q, HasDerivAt f (r σ * f σ) σ)
    (hg : ∀ σ ∈ Icc 0 q, HasDerivAt g (r σ * g σ) σ) (hg0 : ∀ σ ∈ Icc 0 q, g σ ≠ 0)
    (h0 : f 0 = g 0) : ∀ σ ∈ Icc 0 q, f σ = g σ := by
  have hd : ∀ σ ∈ Icc 0 q, HasDerivAt (fun s ↦ f s / g s) 0 σ := fun σ hσ ↦
    (HasDerivAt.div (hf σ hσ) (hg σ hσ) (hg0 σ hσ)).congr_deriv (by
      rw [div_eq_zero_iff]; left; ring)
  have hc : ContinuousOn (fun s ↦ f s / g s) (Icc 0 q) := fun σ hσ ↦
    (hd σ hσ).continuousAt.continuousWithinAt
  have hconst := PDE.Analysis.Evolution.eqOn_const_of_hasDerivAt_zero hc
    fun σ hσ ↦ hd σ (Ioo_subset_Icc_self hσ)
  intro σ hσ
  have h : f σ / g σ = f 0 / g 0 := hconst σ hσ
  have hq : (0 : ℝ) ∈ Icc 0 q := ⟨le_rfl, hσ.1.trans hσ.2⟩
  rw [h0, div_self (hg0 0 hq)] at h
  rwa [div_eq_one_iff_eq (hg0 σ hσ)] at h

section Reconstruction

variable {sol : VorticityStreamFields} {scale cl cω cθ : ℝ → ℝ} {T : ℝ≥0∞} {q : ℝ}
  (h : IsRescaledSolutionOn sol scale cl cω cθ (lifeSpan T))
  (hc : HasWallControlOn sol scale cl cω T) (hqT : q ∈ lifeSpan T)

include h hqT in
private theorem scale_zero_pos : 0 < scale 0 :=
  h.scale_pos 0 (Boussinesq.HalfPlane.Icc_subset_lifeSpan hqT ⟨le_rfl, hqT.1⟩)

include hc hqT in
private theorem continuous_wallSpatialRate : Continuous (fun σ ↦ cl (max 0 (min σ q))) :=
  continuous_clamp hqT.1
    (hc.spatialRate_continuousOn.mono (Boussinesq.HalfPlane.Icc_subset_lifeSpan hqT))

include hc hqT in
private theorem continuous_wallVorticityRate : Continuous (fun σ ↦ cω (max 0 (min σ q))) :=
  continuous_clamp hqT.1
    (hc.vorticityRate_continuousOn.mono (Boussinesq.HalfPlane.Icc_subset_lifeSpan hqT))

include hc hqT in
private theorem rescaledTime_wallClampedRescaling (l₀ σ : ℝ) :
    (wallClampedRescaling l₀ cl cω q).rescaledTime
      ((wallClampedRescaling l₀ cl cω q).physicalTime σ) = σ :=
  rescaledTime_ofRates_physicalTime _ (continuous_wallVorticityRate hc hqT) σ

include hc hqT in
/-- The reconstructed vorticity at the physical time `t(σ)`, `σ ≥ 0`:
`C_ω(σ)⁻¹ ω(C_l(σ)⁻¹ y, σ)`. -/
theorem wallReconstruction_vorticity (l₀ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (y : ℝ^2) :
    (wallReconstruction sol l₀ cl cω q).vorticity y
        ((wallClampedRescaling l₀ cl cω q).physicalTime σ) =
      ((wallClampedRescaling l₀ cl cω q).vorticityScale σ)⁻¹ *
        sol.vorticity (((wallClampedRescaling l₀ cl cω q).spatialScale σ)⁻¹ • y) σ := by
  simp only [wallReconstruction, reconstructedFields,
    rescaledTime_wallClampedRescaling hc hqT l₀ σ, sol.reflectTimeZero_vorticity hσ]

include hc hqT in
/-- The reconstructed temperature at the physical time `t(σ)`, `σ ≥ 0`:
`C_θ(σ)⁻¹ θ(C_l(σ)⁻¹ y, σ)`. -/
theorem wallReconstruction_temperature (l₀ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (y : ℝ^2) :
    (wallReconstruction sol l₀ cl cω q).temperature y
        ((wallClampedRescaling l₀ cl cω q).physicalTime σ) =
      ((wallClampedRescaling l₀ cl cω q).temperatureScale σ)⁻¹ *
        sol.temperature (((wallClampedRescaling l₀ cl cω q).spatialScale σ)⁻¹ • y) σ := by
  simp only [wallReconstruction, reconstructedFields,
    rescaledTime_wallClampedRescaling hc hqT l₀ σ, sol.reflectTimeZero_temperature hσ]

include hc hqT in
/-- The reconstructed stream function at the physical time `t(σ)`:
`C_l(σ)² / C_ω(σ) ψ(C_l(σ)⁻¹ y, σ)`. -/
theorem wallReconstruction_streamFunction (l₀ σ : ℝ) (y : ℝ^2) :
    (wallReconstruction sol l₀ cl cω q).streamFunction y
        ((wallClampedRescaling l₀ cl cω q).physicalTime σ) =
      (wallClampedRescaling l₀ cl cω q).spatialScale σ ^ 2 /
          (wallClampedRescaling l₀ cl cω q).vorticityScale σ *
        sol.streamFunction (((wallClampedRescaling l₀ cl cω q).spatialScale σ)⁻¹ • y) σ := by
  simp only [wallReconstruction, reconstructedFields,
    rescaledTime_wallClampedRescaling hc hqT l₀ σ]
  rfl

include h hc hqT in
/-- **The scale of the solution is the spatial scale of the clamped rescaling** on `[0, q]`: both
solve `C' = -c_l C` from `C_l(0)`. -/
theorem scale_eq_wallClampedRescaling {σ : ℝ} (hσ : σ ∈ Icc 0 q) :
    scale σ = (wallClampedRescaling (scale 0) cl cω q).spatialScale σ := by
  have hcl := continuous_wallSpatialRate hc hqT
  refine eqOn_of_hasDerivAt_mul (f := scale)
    (g := (wallClampedRescaling (scale 0) cl cω q).spatialScale) (r := fun σ ↦ -cl σ)
    (fun s hs ↦ h.scale_hasDerivAt s (Boussinesq.HalfPlane.Icc_subset_lifeSpan hqT hs))
    (fun s hs ↦ ?_) (fun s _ ↦ (spatialScale_ofRates_pos (scale_zero_pos h hqT) _ _ s).ne')
    (spatialScale_ofRates_zero _ _ _).symm σ hσ
  have h' := hasDerivAt_spatialScale_ofRates (l₀ := scale 0) (fun σ ↦ cω (max 0 (min σ q))) hcl s
  simp only [clamp_eq hs] at h'
  exact h'

include h hc hqT in
private theorem dynamicallyRescaledFields_wallReconstruction :
    dynamicallyRescaledFields (wallClampedRescaling (scale 0) cl cω q)
      (wallReconstruction sol (scale 0) cl cω q) = sol.reflectTimeZero :=
  dynamicallyRescaledFields_reconstructedFields (scale_zero_pos h hqT)
    (continuous_wallVorticityRate hc hqT) _

include h hc hqT in
/-- The slices of the reconstruction at the physical times of `[0, q]`: `C¹` vorticity, `C²`
temperature and `C²` stream function. -/
theorem contDiff_wallReconstruction {σ : ℝ} (hσ : σ ∈ Icc 0 q) :
    ContDiff ℝ 1 (fun y ↦ (wallReconstruction sol (scale 0) cl cω q).vorticity y
        ((wallClampedRescaling (scale 0) cl cω q).physicalTime σ)) ∧
      ContDiff ℝ 2 (fun y ↦ (wallReconstruction sol (scale 0) cl cω q).temperature y
        ((wallClampedRescaling (scale 0) cl cω q).physicalTime σ)) ∧
      ContDiff ℝ 2 (fun y ↦ (wallReconstruction sol (scale 0) cl cω q).streamFunction y
        ((wallClampedRescaling (scale 0) cl cω q).physicalTime σ)) := by
  have hσT : σ ∈ lifeSpan T := Boussinesq.HalfPlane.Icc_subset_lifeSpan hqT hσ
  refine ⟨?_, ?_, ?_⟩
  · rw [funext (wallReconstruction_vorticity hc hqT (scale 0) hσ.1)]
    exact contDiff_const_mul_comp_smul (h.regularity.vorticity_spatial_contDiff hσT) _ _
  · rw [funext (wallReconstruction_temperature hc hqT (scale 0) hσ.1)]
    exact contDiff_const_mul_comp_smul (hc.temperature_contDiff σ hσT) _ _
  · rw [funext (wallReconstruction_streamFunction hc hqT (scale 0) σ)]
    exact contDiff_const_mul_comp_smul (h.regularity.streamFunction_spatial_contDiff hσT) _ _

include h hc hqT in
/-- The reconstructed stream function at a physical time of `[0, t(q)]` is the stream function of
the cell at the scale one of the reconstructed vorticity. -/
theorem isRescaledStream_wallReconstruction {σ : ℝ} (hσ : σ ∈ Icc 0 q) :
    IsRescaledStream 1 (fun y ↦ (wallReconstruction sol (scale 0) cl cω q).vorticity y
        ((wallClampedRescaling (scale 0) cl cω q).physicalTime σ))
      (fun y ↦ (wallReconstruction sol (scale 0) cl cω q).streamFunction y
        ((wallClampedRescaling (scale 0) cl cω q).physicalTime σ)) := by
  have hσT : σ ∈ lifeSpan T := Boussinesq.HalfPlane.Icc_subset_lifeSpan hqT hσ
  have hA := scale_eq_wallClampedRescaling h hc hqT hσ
  have hL : 0 < (wallClampedRescaling (scale 0) cl cω q).spatialScale σ :=
    spatialScale_ofRates_pos (scale_zero_pos h hqT) _ _ σ
  have hS := (h.stream σ hσT).const_mul_comp_smul (c := 1)
    ((wallClampedRescaling (scale 0) cl cω q).vorticityScale σ)⁻¹ (h.scale_pos σ hσT)
    (inv_pos.2 hL) (by rw [hA]; exact mul_inv_cancel₀ hL.ne')
  have hc2 : ((wallClampedRescaling (scale 0) cl cω q).vorticityScale σ)⁻¹ /
      ((wallClampedRescaling (scale 0) cl cω q).spatialScale σ)⁻¹ ^ 2 =
      (wallClampedRescaling (scale 0) cl cω q).spatialScale σ ^ 2 /
        (wallClampedRescaling (scale 0) cl cω q).vorticityScale σ := by
    rw [inv_pow, div_inv_eq_mul, inv_mul_eq_div]
  rw [hc2] at hS
  rw [funext (wallReconstruction_vorticity hc hqT (scale 0) hσ.1),
    funext (wallReconstruction_streamFunction hc hqT (scale 0) σ)]
  exact hS

include h hc hqT in
/-- **The reconstruction of a rescaled solution on `[0, q]` solves the physical system near the
wall**, (6.7) in the wall coordinates, on `[0, t(q))`. Proof: its residuals at `t(σ)` are the
residuals of the rescaled solution at `σ` divided by positive factors, and these vanish. -/
theorem isWallSolutionOn_wallReconstruction (hq : 0 < q) :
    IsWallSolutionOn (wallReconstruction sol (scale 0) cl cω q)
      (lifeSpan (ENNReal.ofReal ((wallClampedRescaling (scale 0) cl cω q).physicalTime q))) := by
  set D := wallClampedRescaling (scale 0) cl cω q with hD
  set P := wallReconstruction sol (scale 0) cl cω q with hP
  have hl₀ : 0 < scale 0 := scale_zero_pos h hqT
  have hcl : Continuous (fun σ ↦ cl (max 0 (min σ q))) := continuous_wallSpatialRate hc hqT
  have hcω : Continuous (fun σ ↦ cω (max 0 (min σ q))) := continuous_wallVorticityRate hc hqT
  have hmono : StrictMono D.physicalTime := physicalTime_ofRates_strictMono _ hcω
  have hT0 : D.physicalTime 0 = 0 := physicalTime_ofRates_zero _ _ _
  have htq : 0 < D.physicalTime q := hT0.symm.trans_lt (hmono hq)
  have himg : D.physicalTime '' Ico 0 q = Ico 0 (D.physicalTime q) :=
    image_Ico_physicalTime_ofRates hcω hqT.1
  have hIco : Ico 0 q ⊆ lifeSpan T :=
    Ico_subset_Icc_self.trans (Boussinesq.HalfPlane.Icc_subset_lifeSpan hqT)
  have hreg := h.regularity
  have hRω : ContDiffOn ℝ 1 (Function.uncurry sol.reflectTimeZero.vorticity)
      (univ ×ˢ Ico 0 q) :=
    (hreg.vorticity_contDiffOn.mono (prod_mono subset_rfl hIco)).congr fun p hp ↦
      sol.reflectTimeZero_vorticity hp.2.1 p.1
  have hRθ : ContDiffOn ℝ 1 (Function.uncurry sol.reflectTimeZero.temperature)
      (univ ×ˢ Ico 0 q) :=
    (hreg.temperature_contDiffOn.mono (prod_mono subset_rfl hIco)).congr fun p hp ↦
      sol.reflectTimeZero_temperature hp.2.1 p.1
  have hωAt : ∀ τ ∈ Ico 0 q, ∀ x,
      DifferentiableAt ℝ (Function.uncurry sol.reflectTimeZero.vorticity) (x, τ) :=
    fun τ hτ x ↦ PDE.Analysis.differentiableAt_reflectTimeZero_of_Ico
      ((hreg.vorticity_contDiffOn.differentiableOn (by norm_num)).mono
        (prod_mono subset_rfl hIco)) hτ
  have hθAt : ∀ τ ∈ Ico 0 q, ∀ x,
      DifferentiableAt ℝ (Function.uncurry sol.reflectTimeZero.temperature) (x, τ) :=
    fun τ hτ x ↦ PDE.Analysis.differentiableAt_reflectTimeZero_of_Ico
      ((hreg.temperature_contDiffOn.differentiableOn (by norm_num)).mono
        (prod_mono subset_rfl hIco)) hτ
  have hψ : ∀ τ ∈ Ico 0 q, ContDiff ℝ 2 (fun x ↦ sol.reflectTimeZero.streamFunction x τ) :=
    fun τ hτ ↦ hreg.streamFunction_spatial_contDiff (hIco hτ)
  have hreg' : HasClassicalVorticityStreamRegularityOn P (D.physicalTime '' Ico 0 q) :=
    hasClassicalVorticityStreamRegularityOn_reconstructedFields hl₀ hcl hcω hRω hRθ hωAt hθAt hψ
  rw [Boussinesq.HalfPlane.lifeSpan_ofReal htq, ← himg]
  -- At `t(σ)`, the rescaled point `x' = C_l(σ)⁻¹ x` is in the cell of the scale `C_l(σ)`, the
  -- rates of the rescaling are those of the solution, and its residuals vanish.
  have hres : ∀ σ ∈ Ico 0 q, ∀ x ∈ rescaledDomain 1,
      temperatureResidual sol.reflectTimeZero D.spatialScale D.spatialRate D.temperatureRate
          ((D.spatialScale σ)⁻¹ • x) σ = 0 ∧
        vorticityResidual sol.reflectTimeZero D.spatialScale D.spatialRate D.vorticityRate
          ((D.spatialScale σ)⁻¹ • x) σ = 0 := by
    intro σ hσ x hx
    have hσI : σ ∈ Icc 0 q := Ico_subset_Icc_self hσ
    have hσT : σ ∈ lifeSpan T := hIco hσ
    have hA : scale σ = D.spatialScale σ := scale_eq_wallClampedRescaling h hc hqT hσI
    have hL : 0 < D.spatialScale σ := spatialScale_ofRates_pos hl₀ _ _ σ
    have hcancel : D.spatialScale σ • (D.spatialScale σ)⁻¹ • x = x := by
      rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    have hx' : (D.spatialScale σ)⁻¹ • x ∈ rescaledDomain (scale σ) := by
      rw [mem_rescaledDomain_mul_iff one_pos (h.scale_pos σ hσT) (one_mul _), hA, hcancel]
      exact hx
    have hrl : D.spatialRate σ = cl σ := by
      change cl (max 0 (min σ q)) = cl σ
      rw [clamp_eq hσI]
    have hrω : D.vorticityRate σ = cω σ := by
      change cω (max 0 (min σ q)) = cω σ
      rw [clamp_eq hσI]
    have hrθ : D.temperatureRate σ = cθ σ := by
      change cl (max 0 (min σ q)) + 2 * cω (max 0 (min σ q)) = cθ σ
      rw [clamp_eq hσI, (h.normalization σ hσT).2.2.2]
    have htr : (fun y ↦ transportVelocity sol.reflectTimeZero (D.spatialScale σ)
        (D.spatialRate σ) y σ) = fun y ↦ cl σ • y +
          rescaledVelocity (scale σ) (fun z ↦ sol.streamFunction z σ) y := by
      funext y
      rw [← hA, hrl, rescaledVelocity_eq_velocity]
      rfl
    have hrad : radius (D.spatialScale σ) = radius (scale σ) := by rw [hA]
    have hsθ : (fun y ↦ sol.reflectTimeZero.temperature y σ) =
        fun y ↦ sol.temperature y σ := funext fun y ↦ sol.reflectTimeZero_temperature hσ.1 y
    have hsω : (fun y ↦ sol.reflectTimeZero.vorticity y σ) =
        fun y ↦ sol.vorticity y σ := funext fun y ↦ sol.reflectTimeZero_vorticity hσ.1 y
    have hdt : deriv (fun s ↦ sol.reflectTimeZero.temperature ((D.spatialScale σ)⁻¹ • x) s) σ =
        deriv (fun s ↦ sol.temperature ((D.spatialScale σ)⁻¹ • x) s) σ :=
      PDE.Analysis.deriv_reflectTimeZero hσ.1 (h.regularity.temperature_differentiableAt_time hσT)
    have hdω : deriv (fun s ↦ sol.reflectTimeZero.vorticity ((D.spatialScale σ)⁻¹ • x) s) σ =
        deriv (fun s ↦ sol.vorticity ((D.spatialScale σ)⁻¹ • x) s) σ :=
      PDE.Analysis.deriv_reflectTimeZero hσ.1 (h.regularity.vorticity_differentiableAt_time hσT)
    constructor
    · have he := h.temperature_equation σ hσT _ hx'
      change deriv (fun s ↦ sol.reflectTimeZero.temperature ((D.spatialScale σ)⁻¹ • x) s) σ +
          advectiveDerivative (fun y ↦ transportVelocity sol.reflectTimeZero (D.spatialScale σ)
            (D.spatialRate σ) y σ) (fun y ↦ sol.reflectTimeZero.temperature y σ)
            ((D.spatialScale σ)⁻¹ • x) -
          D.temperatureRate σ * sol.reflectTimeZero.temperature ((D.spatialScale σ)⁻¹ • x) σ = 0
      rw [hdt, hsθ, htr, sol.reflectTimeZero_temperature hσ.1, hrθ, he, sub_self]
    · have he := h.vorticity_equation σ hσT _ hx'
      change deriv (fun s ↦ sol.reflectTimeZero.vorticity ((D.spatialScale σ)⁻¹ • x) s) σ +
          advectiveDerivative (fun y ↦ transportVelocity sol.reflectTimeZero (D.spatialScale σ)
            (D.spatialRate σ) y σ) (fun y ↦ sol.reflectTimeZero.vorticity y σ)
            ((D.spatialScale σ)⁻¹ • x) -
          (D.vorticityRate σ * sol.reflectTimeZero.vorticity ((D.spatialScale σ)⁻¹ • x) σ +
            (∂[(0 : Fin 2)] (fun y ↦ sol.reflectTimeZero.temperature y σ))
              ((D.spatialScale σ)⁻¹ • x) /
              radius (D.spatialScale σ) ((D.spatialScale σ)⁻¹ • x) ^ 4) = 0
      rw [hdω, hsω, hsθ, htr, sol.reflectTimeZero_vorticity hσ.1, hrω, hrad, he, sub_self]
  have hR : dynamicallyRescaledFields D P = sol.reflectTimeZero :=
    dynamicallyRescaledFields_wallReconstruction h hc hqT
  have hu : ∀ σ : ℝ, (fun z ↦ transportVelocity P (1 : ℝ) 0 z (D.physicalTime σ)) =
      rescaledVelocity 1 (fun z ↦ P.streamFunction z (D.physicalTime σ)) := by
    intro σ
    rw [rescaledVelocity_eq_velocity]
    funext z
    simp only [transportVelocity, zero_smul, zero_add]
  refine ⟨hreg', ?_, ?_, ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩ x hx
    have hL : 0 < D.spatialScale σ := spatialScale_ofRates_pos hl₀ _ _ σ
    have hlaws : SatisfiesDynamicRescalingLawsAt D σ :=
      satisfiesDynamicRescalingLawsAt_ofRates hl₀ hcl hcω σ
    have hθd : DifferentiableAt ℝ (Function.uncurry P.temperature)
        (dynamicSimilarityPoint D ((D.spatialScale σ)⁻¹ • x) σ, D.physicalTime σ) :=
      differentiableAt_reconstructedFields_temperature hl₀ hcl hcω (hθAt σ hσ _)
    have hψd := ((hreg'.streamFunction_spatial_contDiff ⟨σ, hσ, rfl⟩).differentiable
      (by norm_num)) (dynamicSimilarityPoint D ((D.spatialScale σ)⁻¹ • x) σ)
    have hres' := temperatureResidual_dynamicallyRescaledFields D P ((D.spatialScale σ)⁻¹ • x) σ
      hlaws.toSatisfiesDynamicScaleODEsAt hL.ne' hθd hψd
    have hpt : dynamicSimilarityPoint D ((D.spatialScale σ)⁻¹ • x) σ = x := by
      change D.spatialScale σ • (D.spatialScale σ)⁻¹ • x = x
      rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    rw [hR, (hres σ hσ x hx).1, hpt] at hres'
    have hθS : 0 < D.temperatureScale σ := temperatureScale_ofRates_pos hl₀ _ _ σ
    have hvS : 0 < D.vorticityScale σ := vorticityScale_ofRates_pos _ _ σ
    have hz := (mul_eq_zero.1 hres'.symm).resolve_left (mul_pos hθS hvS).ne'
    have hz' : deriv (fun s ↦ P.temperature x s) (D.physicalTime σ) +
        advectiveDerivative (fun y ↦ transportVelocity P (1 : ℝ) 0 y (D.physicalTime σ))
          (fun y ↦ P.temperature y (D.physicalTime σ)) x -
        0 * P.temperature x (D.physicalTime σ) = 0 := hz
    rw [zero_mul, sub_zero, hu] at hz'
    exact hz'
  · rintro _ ⟨σ, hσ, rfl⟩ x hx
    have hL : 0 < D.spatialScale σ := spatialScale_ofRates_pos hl₀ _ _ σ
    have hlaws : SatisfiesDynamicRescalingLawsAt D σ :=
      satisfiesDynamicRescalingLawsAt_ofRates hl₀ hcl hcω σ
    have hωd : DifferentiableAt ℝ (Function.uncurry P.vorticity)
        (dynamicSimilarityPoint D ((D.spatialScale σ)⁻¹ • x) σ, D.physicalTime σ) :=
      differentiableAt_reconstructedFields_vorticity hl₀ hcl hcω (hωAt σ hσ _)
    have hθs := ((hreg'.temperature_spatial_contDiff ⟨σ, hσ, rfl⟩).differentiable
      (by norm_num)) (dynamicSimilarityPoint D ((D.spatialScale σ)⁻¹ • x) σ)
    have hψd := ((hreg'.streamFunction_spatial_contDiff ⟨σ, hσ, rfl⟩).differentiable
      (by norm_num)) (dynamicSimilarityPoint D ((D.spatialScale σ)⁻¹ • x) σ)
    have hres' := vorticityResidual_dynamicallyRescaledFields D P ((D.spatialScale σ)⁻¹ • x) σ
      hlaws.toSatisfiesDynamicScaleODEsAt hL.ne' hlaws.sourceScale_eq hωd hθs hψd
    have hpt : dynamicSimilarityPoint D ((D.spatialScale σ)⁻¹ • x) σ = x := by
      change D.spatialScale σ • (D.spatialScale σ)⁻¹ • x = x
      rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    rw [hR, (hres σ hσ x hx).2, hpt] at hres'
    have hvS : 0 < D.vorticityScale σ := vorticityScale_ofRates_pos _ _ σ
    have hz := (mul_eq_zero.1 hres'.symm).resolve_left (pow_pos hvS 2).ne'
    have hz' : deriv (fun s ↦ P.vorticity x s) (D.physicalTime σ) +
        advectiveDerivative (fun y ↦ transportVelocity P (1 : ℝ) 0 y (D.physicalTime σ))
          (fun y ↦ P.vorticity y (D.physicalTime σ)) x -
        (0 * P.vorticity x (D.physicalTime σ) +
          (∂[(0 : Fin 2)] (fun y ↦ P.temperature y (D.physicalTime σ))) x / radius 1 x ^ 4) =
        0 := hz
    rw [zero_mul, zero_add, hu] at hz'
    exact sub_eq_zero.mp hz'
  · rintro _ ⟨σ, hσ, rfl⟩
    exact isRescaledStream_wallReconstruction h hc hqT (Ico_subset_Icc_self hσ)

include h hc hqT in
/-- The fields of the reconstruction vanish on `H̄` outside one disk of radius `ρ < 1/16` on
`[0, t(q))`: the support clause of `HasWallControlOn` with the rescaling undone. -/
theorem hasWallSupportsOn_wallReconstruction :
    HasWallSupportsOn (wallReconstruction sol (scale 0) cl cω q)
      (ENNReal.ofReal ((wallClampedRescaling (scale 0) cl cω q).physicalTime q)) := by
  set D := wallClampedRescaling (scale 0) cl cω q with hD
  have hcω : Continuous (fun σ ↦ cω (max 0 (min σ q))) := continuous_wallVorticityRate hc hqT
  obtain ⟨ρ, hρ, hs⟩ := hc.support q hqT
  intro t₀ ht₀
  refine ⟨ρ, hρ, fun t ht x hx hxρ ↦ ?_⟩
  have htq : t ∈ Icc 0 (D.physicalTime q) := by
    refine ⟨ht.1, ?_⟩
    have h1 := (ENNReal.ofReal_le_ofReal ht.2).trans_lt ht₀.2
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1).1 h1).le
  obtain ⟨σ, hσ, rfl⟩ := mem_range_physicalTime_ofRates (l₀ := scale 0)
    (cl := fun σ ↦ cl (max 0 (min σ q))) hcω hqT.1 htq
  have hA : scale σ = D.spatialScale σ := scale_eq_wallClampedRescaling h hc hqT hσ
  have hL : 0 < D.spatialScale σ := spatialScale_ofRates_pos (scale_zero_pos h hqT) _ _ σ
  have hx' : 0 ≤ ((D.spatialScale σ)⁻¹ • x) 1 := by
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_pos.2 hL).le hx
  have hn : ρ / scale σ ≤ ‖(D.spatialScale σ)⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hL).le, hA, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hxρ (inv_pos.2 hL).le
  obtain ⟨h1, h2⟩ := hs σ hσ _ hx' hn
  have a1 : (wallReconstruction sol (scale 0) cl cω q).vorticity x (D.physicalTime σ) =
      (D.vorticityScale σ)⁻¹ * sol.vorticity ((D.spatialScale σ)⁻¹ • x) σ :=
    wallReconstruction_vorticity hc hqT (scale 0) hσ.1 x
  have a2 : (wallReconstruction sol (scale 0) cl cω q).temperature x (D.physicalTime σ) =
      (D.temperatureScale σ)⁻¹ * sol.temperature ((D.spatialScale σ)⁻¹ • x) σ :=
    wallReconstruction_temperature hc hqT (scale 0) hσ.1 x
  change (wallReconstruction sol (scale 0) cl cω q).temperature x (D.physicalTime σ) = 0 ∧
    (wallReconstruction sol (scale 0) cl cω q).vorticity x (D.physicalTime σ) = 0
  rw [a1, a2, h1, h2, mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩

include h hc hqT in
/-- The data of the reconstruction are `(ω₀(C_l(0)⁻¹ y), C_l(0) θ₀(C_l(0)⁻¹ y))`. -/
theorem hasInitialData_wallReconstruction {ω₀ θ₀ : ℝ^2 → ℝ} (hd : HasInitialData sol ω₀ θ₀) :
    HasInitialData (wallReconstruction sol (scale 0) cl cω q) (fun y ↦ ω₀ ((scale 0)⁻¹ • y))
      (fun y ↦ scale 0 * θ₀ ((scale 0)⁻¹ • y)) := by
  intro x hx
  have hcω := continuous_wallVorticityRate hc hqT
  have hl₀ : 0 < scale 0 := scale_zero_pos h hqT
  have h1 := reconstructedFields_vorticity_zero (l₀ := scale 0)
    (cl := fun σ ↦ cl (max 0 (min σ q))) hcω sol.reflectTimeZero x
  have h2 := reconstructedFields_temperature_zero (l₀ := scale 0)
    (cl := fun σ ↦ cl (max 0 (min σ q))) hcω sol.reflectTimeZero x
  change (reconstructedFields (ofRates (scale 0) _ _) sol.reflectTimeZero).vorticity x 0 =
      ω₀ ((scale 0)⁻¹ • x) ∧
    (reconstructedFields (ofRates (scale 0) _ _) sol.reflectTimeZero).temperature x 0 =
      scale 0 * θ₀ ((scale 0)⁻¹ • x)
  rw [h1, h2, sol.reflectTimeZero_vorticity le_rfl, sol.reflectTimeZero_temperature le_rfl]
  have hx' : 0 ≤ ((scale 0)⁻¹ • x) 1 := by
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_pos.2 hl₀).le hx
  obtain ⟨e1, e2⟩ := hd _ hx'
  rw [e1, e2]
  exact ⟨rfl, rfl⟩

include h hc hqT in
/-- **The rates of the rescaled solution are the normalization rates of its reconstruction**:
`c_l(σ) = C_ω(σ) a(t(σ))` and `c_ω(σ) = C_ω(σ) b(t(σ))` on `[0, q]`, with
`a = 2 θ_xx(0)/ω_x(0)` and `b = θ_xx(0)/ω_x(0) + u_x(0)` of the reconstruction
(`wallSpatialRate`, `wallVorticityRate`). Proof: the normalization (6.69) of the rescaled
solution, written with the origin jets of the reconstruction. -/
theorem rates_wallReconstruction {σ : ℝ} (hσ : σ ∈ Icc 0 q) :
    cl σ = (wallClampedRescaling (scale 0) cl cω q).vorticityScale σ *
        wallSpatialRate (wallReconstruction sol (scale 0) cl cω q)
          ((wallClampedRescaling (scale 0) cl cω q).physicalTime σ) ∧
      cω σ = (wallClampedRescaling (scale 0) cl cω q).vorticityScale σ *
        wallVorticityRate (wallReconstruction sol (scale 0) cl cω q)
          ((wallClampedRescaling (scale 0) cl cω q).physicalTime σ) := by
  set D := wallClampedRescaling (scale 0) cl cω q with hD
  set P := wallReconstruction sol (scale 0) cl cω q with hP
  have hσT : σ ∈ lifeSpan T := Boussinesq.HalfPlane.Icc_subset_lifeSpan hqT hσ
  have hl₀ : 0 < scale 0 := scale_zero_pos h hqT
  have hcl : Continuous (fun σ ↦ cl (max 0 (min σ q))) := continuous_wallSpatialRate hc hqT
  have hcω : Continuous (fun σ ↦ cω (max 0 (min σ q))) := continuous_wallVorticityRate hc hqT
  have hA : scale σ = D.spatialScale σ := scale_eq_wallClampedRescaling h hc hqT hσ
  have hL : 0 < D.spatialScale σ := spatialScale_ofRates_pos hl₀ _ _ σ
  have hvS : 0 < D.vorticityScale σ := vorticityScale_ofRates_pos _ _ σ
  have hR : dynamicallyRescaledFields D P = sol.reflectTimeZero :=
    dynamicallyRescaledFields_wallReconstruction h hc hqT
  obtain ⟨hP1, hP2, hP3⟩ := contDiff_wallReconstruction h hc hqT hσ
  have e1' : vorticityXAtOrigin sol.reflectTimeZero σ = vorticityXAtOrigin sol σ := by
    simp only [vorticityXAtOrigin, sol.reflectTimeZero_vorticity hσ.1]
  have e2' : temperatureXXAtOrigin sol.reflectTimeZero σ = temperatureXXAtOrigin sol σ := by
    simp only [temperatureXXAtOrigin, sol.reflectTimeZero_temperature hσ.1]
  have e1 : vorticityXAtOrigin sol σ =
      D.vorticityScale σ * D.spatialScale σ * vorticityXAtOrigin P (D.physicalTime σ) := by
    rw [← e1', ← hR]
    exact vorticityXAtOrigin_dynamicallyRescaledFields D P σ (hP1.differentiable (by norm_num) 0)
  have e2 : temperatureXXAtOrigin sol σ =
      D.temperatureScale σ * D.spatialScale σ * D.spatialScale σ *
        temperatureXXAtOrigin P (D.physicalTime σ) := by
    rw [← e2', ← hR]
    exact temperatureXXAtOrigin_dynamicallyRescaledFields D P σ hP2
  have hθ2 := hc.temperature_contDiff σ hσT
  have hcont : ContinuousAt (∂[(0 : Fin 2)] (∂[(0 : Fin 2)]
      (fun x ↦ sol.temperature x σ))) 0 :=
    (Boussinesq.BoundaryBlowup.contDiff_partialDeriv (n := 0)
      (Boussinesq.BoundaryBlowup.contDiff_partialDeriv (n := 1) hθ2 0) 0).continuous.continuousAt
  have hxx : xxDerivAtOrigin (fun x ↦ sol.temperature x σ) = temperatureXXAtOrigin sol σ := by
    rw [xxDerivAtOrigin, Boussinesq.BoundaryBlowup.originLimit_eq hcont]
    rfl
  have hfun : (fun z ↦ sol.streamFunction z σ) = fun z ↦ D.vorticityScale σ /
      D.spatialScale σ ^ 2 * P.streamFunction (D.spatialScale σ • z) (D.physicalTime σ) := by
    funext z
    have e : P.streamFunction (D.spatialScale σ • z) (D.physicalTime σ) =
        D.spatialScale σ ^ 2 / D.vorticityScale σ *
          sol.streamFunction ((D.spatialScale σ)⁻¹ • D.spatialScale σ • z) σ :=
      wallReconstruction_streamFunction hc hqT (scale 0) σ _
    rw [e, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
    field_simp
  have e3 : (∂[(0 : Fin 2)] (fun x ↦ rescaledVelocity (scale σ)
      (fun z ↦ sol.streamFunction z σ) x 0)) 0 =
      D.vorticityScale σ * wallStrain P (D.physicalTime σ) := by
    have hS := isRescaledStream_wallReconstruction h hc hqT hσ
    rw [hA, hfun]
    exact partialDeriv_rescaledVelocity_const_mul_comp_smul (hP3.differentiable (by norm_num)) _
      hL.ne' (hS.differentiableAt_rescaledVelocity_zero (by simp [radius]))
  obtain ⟨hn0, hn1, hn2, -⟩ := h.normalization σ hσT
  have hX : vorticityXAtOrigin P (D.physicalTime σ) ≠ 0 := by
    intro h0
    apply hn0
    change vorticityXAtOrigin sol σ = 0
    rw [e1, h0, mul_zero]
  have hTS : D.temperatureScale σ * D.spatialScale σ = D.vorticityScale σ ^ 2 :=
    (satisfiesDynamicRescalingLawsAt_ofRates hl₀ hcl hcω σ).sourceScale_eq
  have hθS : D.temperatureScale σ = D.vorticityScale σ ^ 2 / D.spatialScale σ := by
    rw [← hTS]
    field_simp
  have hmax : max (D.physicalTime σ) 0 = D.physicalTime σ :=
    max_eq_left ((physicalTime_ofRates_zero (scale 0) _ _).symm.trans_le
      ((physicalTime_ofRates_strictMono _ hcω).monotone hσ.1))
  have hcl' : cl σ = D.vorticityScale σ * wallSpatialRate P (D.physicalTime σ) := by
    rw [hn1, hxx]
    change 2 * temperatureXXAtOrigin sol σ / vorticityXAtOrigin sol σ = _
    rw [e1, e2, hθS, wallSpatialRate, hmax]
    field_simp
  refine ⟨hcl', ?_⟩
  rw [hn2, e3, hcl', wallVorticityRate, wallSpatialRate, hmax]
  field_simp

end Reconstruction

/-- Two fields whose vorticity and temperature agree on the closed half-plane at time `s ≥ 0`,
with `C¹` vorticity and `C²` temperature slices and stream functions of the cell at the scale one,
have the same normalization rates (6.69) at `s`: the stream functions may differ, but their
velocities agree near the wall point. -/
theorem wallRates_eq_of_eqOn {P P' : VorticityStreamFields} {s : ℝ} (hs : 0 ≤ s)
    (hP : ContDiff ℝ 1 (fun y ↦ P.vorticity y s) ∧ ContDiff ℝ 2 (fun y ↦ P.temperature y s))
    (hP' : ContDiff ℝ 1 (fun y ↦ P'.vorticity y s) ∧ ContDiff ℝ 2 (fun y ↦ P'.temperature y s))
    (hψ : IsRescaledStream 1 (fun y ↦ P.vorticity y s) (fun y ↦ P.streamFunction y s))
    (hψ' : IsRescaledStream 1 (fun y ↦ P'.vorticity y s) (fun y ↦ P'.streamFunction y s))
    (heq : ∀ y : ℝ^2, 0 ≤ y 1 → P.vorticity y s = P'.vorticity y s ∧
      P.temperature y s = P'.temperature y s) :
    wallSpatialRate P s = wallSpatialRate P' s ∧
      wallVorticityRate P s = wallVorticityRate P' s := by
  have h0 : (0 : ℝ) ≤ (0 : ℝ^2) 1 := le_of_eq (by simp)
  have e1 : vorticityXAtOrigin P s = vorticityXAtOrigin P' s :=
    partialDeriv_eq_of_eqOn_halfSpace 0 1 h0 (hP.1.differentiable (by norm_num) 0)
      (hP'.1.differentiable (by norm_num) 0) fun y hy ↦ (heq y hy).1
  have e2 : temperatureXXAtOrigin P s = temperatureXXAtOrigin P' s :=
    partialDeriv_partialDeriv_eq_of_eqOn_halfSpace 0 0 1 h0 hP.2 hP'.2
      fun y hy ↦ (heq y hy).2
  have hψ'' : IsRescaledStream 1 (fun y ↦ P.vorticity y s) (fun y ↦ P'.streamFunction y s) :=
    hψ'.congr_vorticity fun x hx ↦ (heq x hx.2.1.le).1
  have e3 : wallStrain P s = wallStrain P' s := by
    refine partialDeriv_eq_of_eventuallyEq_line
      (hψ.differentiableAt_rescaledVelocity_zero (by simp [radius]))
      (hψ'.differentiableAt_rescaledVelocity_zero (by simp [radius])) ?_
    filter_upwards [ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with r hr
    have hn : ‖(0 : ℝ^2) + r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ≤ 1 / 4 := by
      rw [zero_add, norm_smul]
      simpa using (mem_ball_zero_iff.1 hr).le
    have hx : 0 ≤ ((0 : ℝ^2) + r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 := by simp
    have hcut := cutVelocity_eq_of_isRescaledStream hP.1.continuous.continuousOn hψ hψ'' hx
    simp only [cutVelocity, velocityCutoff_eq_one hn, one_smul] at hcut
    exact congrArg (· 0) hcut
  simp only [wallSpatialRate, wallVorticityRate, max_eq_left hs, e1, e2, e3, and_self]

/-- **Uniqueness of the rescaled solution near the wall.** Two solutions of the rescaled system
(6.13) in the class `IsRescaledSolutionOn` with the control `HasWallControlOn`, the same data and
the same initial scale `C_l(0)` have the same scale and rates and the same vorticity and
temperature on the closed upper half-plane at every common time. Proof: the two reconstructions
solve the physical system near the wall with supports below `1/16` and the same data, so their
vorticities and temperatures agree on the closed half-plane up to the smaller physical end
time; their normalization rates agree, so the clocks, the rates and the scales of the two
rescalings agree on `[0, q]`; undoing the rescaling at `t` gives the fields. -/
theorem IsRescaledSolutionOn.eq_of_hasWallControlOn {ω₀ θ₀ : ℝ^2 → ℝ} {T T' : ℝ≥0∞}
    {sol sol' : VorticityStreamFields} {scale cl cω cθ scale' cl' cω' cθ' : ℝ → ℝ}
    (h : IsRescaledSolutionOn sol scale cl cω cθ (lifeSpan T))
    (hc : HasWallControlOn sol scale cl cω T) (hd : HasInitialData sol ω₀ θ₀)
    (h' : IsRescaledSolutionOn sol' scale' cl' cω' cθ' (lifeSpan T'))
    (hc' : HasWallControlOn sol' scale' cl' cω' T') (hd' : HasInitialData sol' ω₀ θ₀)
    (h0 : scale' 0 = scale 0) :
    ∀ t ∈ lifeSpan (min T T'), scale t = scale' t ∧ cl t = cl' t ∧ cω t = cω' t ∧
      cθ t = cθ' t ∧ ∀ x : ℝ^2, 0 ≤ x 1 →
        sol.vorticity x t = sol'.vorticity x t ∧ sol.temperature x t = sol'.temperature x t := by
  intro t ht
  obtain ⟨q, hq0, htq, hqm⟩ := ENNReal.lt_iff_exists_real_btwn.1 ht.2
  have htq' : t < q := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1).1 htq
  have hq : 0 < q := ht.1.trans_lt htq'
  have hqT : q ∈ lifeSpan T := ⟨hq0, hqm.trans_le (min_le_left _ _)⟩
  have hqT' : q ∈ lifeSpan T' := ⟨hq0, hqm.trans_le (min_le_right _ _)⟩
  set D := wallClampedRescaling (scale 0) cl cω q with hD
  set D' := wallClampedRescaling (scale' 0) cl' cω' q with hD'
  set P := wallReconstruction sol (scale 0) cl cω q with hP
  set P' := wallReconstruction sol' (scale' 0) cl' cω' q with hP'
  have hcω : Continuous (fun σ ↦ cω (max 0 (min σ q))) := continuous_wallVorticityRate hc hqT
  have hcω' : Continuous (fun σ ↦ cω' (max 0 (min σ q))) :=
    continuous_wallVorticityRate hc' hqT'
  have hmono : StrictMono D.physicalTime := physicalTime_ofRates_strictMono _ hcω
  have hmono' : StrictMono D'.physicalTime := physicalTime_ofRates_strictMono _ hcω'
  have hT0 : D.physicalTime 0 = 0 := physicalTime_ofRates_zero _ _ _
  have hT0' : D'.physicalTime 0 = 0 := physicalTime_ofRates_zero _ _ _
  set m := min (D.physicalTime q) (D'.physicalTime q) with hm
  have hTq : 0 < D.physicalTime q := hT0.symm.trans_lt (hmono hq)
  have hTq' : 0 < D'.physicalTime q := hT0'.symm.trans_lt (hmono' hq)
  have hm0 : 0 < m := lt_min hTq hTq'
  have hIm : Ico 0 m ⊆ Ico 0 (D.physicalTime q) := Ico_subset_Ico_right (min_le_left _ _)
  have hIm' : Ico 0 m ⊆ Ico 0 (D'.physicalTime q) := Ico_subset_Ico_right (min_le_right _ _)
  -- the physical solutions agree up to `m`
  have hdP := hasInitialData_wallReconstruction h hc hqT hd
  have hdP' : HasInitialData P' (fun y ↦ ω₀ ((scale 0)⁻¹ • y))
      (fun y ↦ scale 0 * θ₀ ((scale 0)⁻¹ • y)) := by
    rw [← h0]
    exact hasInitialData_wallReconstruction h' hc' hqT' hd'
  have hagree : ∀ s ∈ Ico 0 m, ∀ y : ℝ^2, 0 ≤ y 1 →
      P.vorticity y s = P'.vorticity y s ∧ P.temperature y s = P'.temperature y s := by
    intro s hs y hy
    refine (isWallSolutionOn_wallReconstruction h hc hqT hq).eq_of_hasWallSupportsOn hdP
      (hasWallSupportsOn_wallReconstruction h hc hqT)
      (isWallSolutionOn_wallReconstruction h' hc' hqT' hq) hdP'
      (hasWallSupportsOn_wallReconstruction h' hc' hqT') s ⟨hs.1, lt_min ?_ ?_⟩ y hy
    · exact (ENNReal.ofReal_lt_ofReal_iff hTq).2 (hs.2.trans_le (min_le_left _ _))
    · exact (ENNReal.ofReal_lt_ofReal_iff hTq').2 (hs.2.trans_le (min_le_right _ _))
  -- the reconstructions at the physical times of `[0, q)`
  have hslice : ∀ s ∈ Ico 0 m,
      (ContDiff ℝ 1 (fun y ↦ P.vorticity y s) ∧ ContDiff ℝ 2 (fun y ↦ P.temperature y s)) ∧
        IsRescaledStream 1 (fun y ↦ P.vorticity y s) (fun y ↦ P.streamFunction y s) := by
    intro s hs
    have hs' := hIm hs
    have himg : D.physicalTime '' Ico 0 q = Ico 0 (D.physicalTime q) :=
      image_Ico_physicalTime_ofRates hcω hqT.1
    rw [← himg] at hs'
    obtain ⟨σ, hσ, rfl⟩ := hs'
    obtain ⟨a1, a2, -⟩ := contDiff_wallReconstruction h hc hqT (Ico_subset_Icc_self hσ)
    exact ⟨⟨a1, a2⟩, isRescaledStream_wallReconstruction h hc hqT (Ico_subset_Icc_self hσ)⟩
  have hslice' : ∀ s ∈ Ico 0 m,
      (ContDiff ℝ 1 (fun y ↦ P'.vorticity y s) ∧ ContDiff ℝ 2 (fun y ↦ P'.temperature y s)) ∧
        IsRescaledStream 1 (fun y ↦ P'.vorticity y s) (fun y ↦ P'.streamFunction y s) := by
    intro s hs
    have hs' := hIm' hs
    have himg : D'.physicalTime '' Ico 0 q = Ico 0 (D'.physicalTime q) :=
      image_Ico_physicalTime_ofRates hcω' hqT'.1
    rw [← himg] at hs'
    obtain ⟨σ, hσ, rfl⟩ := hs'
    obtain ⟨a1, a2, -⟩ := contDiff_wallReconstruction h' hc' hqT' (Ico_subset_Icc_self hσ)
    exact ⟨⟨a1, a2⟩, isRescaledStream_wallReconstruction h' hc' hqT' (Ico_subset_Icc_self hσ)⟩
  have hrate : ∀ s ∈ Ico 0 m, wallSpatialRate P s = wallSpatialRate P' s ∧
      wallVorticityRate P s = wallVorticityRate P' s := fun s hs ↦
    wallRates_eq_of_eqOn hs.1 (hslice s hs).1 (hslice' s hs).1 (hslice s hs).2
      (hslice' s hs).2 (hagree s hs)
  -- the clocks agree on `[0, q]`
  have hr : ∀ σ ∈ Icc 0 q, cl σ = D.vorticityScale σ * wallSpatialRate P (D.physicalTime σ) ∧
      cω σ = D.vorticityScale σ * wallVorticityRate P (D.physicalTime σ) :=
    fun σ hσ ↦ rates_wallReconstruction h hc hqT hσ
  have hr' : ∀ σ ∈ Icc 0 q,
      cl' σ = D'.vorticityScale σ * wallSpatialRate P' (D'.physicalTime σ) ∧
        cω' σ = D'.vorticityScale σ * wallVorticityRate P' (D'.physicalTime σ) :=
    fun σ hσ ↦ rates_wallReconstruction h' hc' hqT' hσ
  have hclock : ∀ σ ∈ Icc 0 q,
      D.physicalTime σ = D'.physicalTime σ ∧ D.vorticityScale σ = D'.vorticityScale σ :=
    eqOn_physicalTime_vorticityScale_ofRates hcω hcω' hq
    (β₁ := wallVorticityRate P) (β₂ := wallVorticityRate P')
    (fun σ hσ ↦ by rw [clamp_eq hσ]; exact (hr σ hσ).2)
    (fun σ hσ ↦ by rw [clamp_eq hσ]; exact (hr' σ hσ).2) fun s hs ↦ (hrate s hs).2
  -- the rates agree on `[0, q)`, hence on `[0, q]`
  have hmem {σ : ℝ} (hσ : σ ∈ Ico 0 q) : D.physicalTime σ ∈ Ico 0 m := by
    refine ⟨hT0 ▸ hmono.monotone hσ.1, lt_min (hmono hσ.2) ?_⟩
    rw [(hclock σ (Ico_subset_Icc_self hσ)).1]
    exact hmono' hσ.2
  have hrates : EqOn cl cl' (Ico 0 q) ∧ EqOn cω cω' (Ico 0 q) := by
    refine ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
    · rw [(hr σ (Ico_subset_Icc_self hσ)).1, (hr' σ (Ico_subset_Icc_self hσ)).1,
        ← (hclock σ (Ico_subset_Icc_self hσ)).1, ← (hclock σ (Ico_subset_Icc_self hσ)).2,
        (hrate _ (hmem hσ)).1]
    · rw [(hr σ (Ico_subset_Icc_self hσ)).2, (hr' σ (Ico_subset_Icc_self hσ)).2,
        ← (hclock σ (Ico_subset_Icc_self hσ)).1, ← (hclock σ (Ico_subset_Icc_self hσ)).2,
        (hrate _ (hmem hσ)).2]
  have hcl : ContinuousOn cl (Icc 0 q) :=
    hc.spatialRate_continuousOn.mono (Boussinesq.HalfPlane.Icc_subset_lifeSpan hqT)
  have hcl' : ContinuousOn cl' (Icc 0 q) :=
    hc'.spatialRate_continuousOn.mono (Boussinesq.HalfPlane.Icc_subset_lifeSpan hqT')
  have hcw : ContinuousOn cω (Icc 0 q) :=
    hc.vorticityRate_continuousOn.mono (Boussinesq.HalfPlane.Icc_subset_lifeSpan hqT)
  have hcw' : ContinuousOn cω' (Icc 0 q) :=
    hc'.vorticityRate_continuousOn.mono (Boussinesq.HalfPlane.Icc_subset_lifeSpan hqT')
  have hclosure : Icc 0 q ⊆ closure (Ico 0 q) := by rw [closure_Ico hq.ne]
  have hl := hrates.1.of_subset_closure hcl hcl' Ico_subset_Icc_self hclosure
  have hw := hrates.2.of_subset_closure hcw hcw' Ico_subset_Icc_self hclosure
  have hDD : D' = D := by
    simp only [hD, hD', wallClampedRescaling, h0]
    congr 1 <;> funext σ
    · exact (hl (clamp_mem hq.le σ)).symm
    · exact (hw (clamp_mem hq.le σ)).symm
  -- the scales and the rates at `t`
  have htI : t ∈ Ico 0 q := ⟨ht.1, htq'⟩
  have htC : t ∈ Icc 0 q := Ico_subset_Icc_self htI
  have hst : scale t = scale' t := by
    rw [scale_eq_wallClampedRescaling h hc hqT htC, scale_eq_wallClampedRescaling h' hc' hqT' htC]
    change D.spatialScale t = D'.spatialScale t
    rw [hDD]
  have hlt : cl t = cl' t := hl htC
  have hwt : cω t = cω' t := hw htC
  have hθt : cθ t = cθ' t := by
    rw [(h.normalization t (Boussinesq.HalfPlane.Icc_subset_lifeSpan hqT htC)).2.2.2,
      (h'.normalization t (Boussinesq.HalfPlane.Icc_subset_lifeSpan hqT' htC)).2.2.2, hlt, hwt]
  refine ⟨hst, hlt, hwt, hθt, fun x hx ↦ ?_⟩
  -- undo the rescaling at `t`
  have hL : 0 < D.spatialScale t := spatialScale_ofRates_pos (scale_zero_pos h hqT) _ _ t
  have hC : 0 < D.vorticityScale t := vorticityScale_ofRates_pos _ _ t
  have hCθ : 0 < D.temperatureScale t := temperatureScale_ofRates_pos (scale_zero_pos h hqT) _ _ t
  have hLx : 0 ≤ (D.spatialScale t • x) 1 := by
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg hL.le hx
  have hcancel : (D.spatialScale t)⁻¹ • D.spatialScale t • x = x := by
    rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  obtain ⟨e1, e2⟩ := hagree _ (hmem htI) _ hLx
  have a1 : P.vorticity (D.spatialScale t • x) (D.physicalTime t) =
      (D.vorticityScale t)⁻¹ * sol.vorticity ((D.spatialScale t)⁻¹ • D.spatialScale t • x) t :=
    wallReconstruction_vorticity hc hqT (scale 0) ht.1 _
  have a2 : P.temperature (D.spatialScale t • x) (D.physicalTime t) =
      (D.temperatureScale t)⁻¹ * sol.temperature ((D.spatialScale t)⁻¹ • D.spatialScale t • x) t :=
    wallReconstruction_temperature hc hqT (scale 0) ht.1 _
  have b1 : P'.vorticity (D.spatialScale t • x) (D'.physicalTime t) =
      (D'.vorticityScale t)⁻¹ * sol'.vorticity ((D'.spatialScale t)⁻¹ • D.spatialScale t • x) t :=
    wallReconstruction_vorticity hc' hqT' (scale' 0) ht.1 _
  have b2 : P'.temperature (D.spatialScale t • x) (D'.physicalTime t) =
      (D'.temperatureScale t)⁻¹ *
        sol'.temperature ((D'.spatialScale t)⁻¹ • D.spatialScale t • x) t :=
    wallReconstruction_temperature hc' hqT' (scale' 0) ht.1 _
  rw [hDD, hcancel] at b1 b2
  rw [hcancel] at a1 a2
  rw [a1, b1] at e1
  rw [a2, b2] at e2
  exact ⟨mul_left_cancel₀ (inv_ne_zero hC.ne') e1, mul_left_cancel₀ (inv_ne_zero hCθ.ne') e2⟩

/-- **A global solution of the class of Theorem 5 is the only one from its data at its initial
scale** (`IsUniqueWallRescaledSolution`). Proof: `eq_of_hasWallControlOn` on the life span
`[0, T)` of the other solution. -/
theorem isUniqueWallRescaledSolution {ω₀ θ₀ : ℝ^2 → ℝ} {sol : VorticityStreamFields}
    {scale cl cω cθ : ℝ → ℝ} (h : IsRescaledSolutionOn sol scale cl cω cθ (Ici 0))
    (hc : HasWallControlOn sol scale cl cω ⊤) (hd : HasInitialData sol ω₀ θ₀) :
    IsUniqueWallRescaledSolution sol scale cl cω cθ ω₀ θ₀ := by
  intro T sol' scale' cl' cω' cθ' h' hc' h0 hd' t ht
  have h₀ : IsRescaledSolutionOn sol scale cl cω cθ (lifeSpan ⊤) := by
    rw [Boussinesq.HalfPlane.lifeSpan_top]
    exact h
  exact h'.eq_of_hasWallControlOn hc' hd' h₀ hc hd h0.symm t (by rwa [min_eq_left le_top])

end Euler.BoundaryBlowup

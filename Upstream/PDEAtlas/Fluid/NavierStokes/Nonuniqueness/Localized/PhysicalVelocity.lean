/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalVelocity
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.CorrectionRegularity

/-!
# The physical velocity of a localization and a path

## Motivation

Hou, Wang and Yang (arXiv:2509.25116v3, p. 16) seek the solution as `u = ũ + u_cut + u_cor` and
pass to similarity variables by (2.23). PDEAtlas defines this velocity for its explicit cutoff
at a radius `R` and its fixed point `ancientCorrection D R s`. What does the definition need
from the cutoff and from the correction?

## The idea

A localization `L` and a path `U_cor : ℝ → VectorH 3 3`. No property of the path is used. With
`t = e^τ` and `x = e^{τ/2} ξ`,

`u(t, x) = t^{-1/2} (Ũ + U_cut + U_cor)(log t, x / √t)` for `t > 0`, `u(t, ·) = u_loc` for `t ≤ 0`.

Here `U_cor(τ, ·)` is the continuous representative of the class `U_cor(τ)` when there is one.
In physical variables the cutoff part is `-e^{tΔ} w`, the heat flow of the remainder. At `t = 1`
the two sets of variables agree, so `u(1) = Ũ + U_cut(0) + U_cor(0)`. So two paths whose
velocities agree almost everywhere at time one have the same value at `τ = 0`.

## Main results

All for **all** localizations `L` of the far field of an unstable profile and **all** paths.

* `correctionField` (definition), `correctionField_ae_eq` (**all** `τ`): the field `U_cor(τ, ·)`.
  It equals the components of `U_cor(τ)` almost everywhere, and it depends on the path only.
* `physicalVelocity` (definition), `physicalVelocity_timeSpaceCons` (**all** `t > 0`),
  `velocitySlice_physicalVelocity_zero`: the velocity `u`, its formula, and `u(0) = u_loc`.
* `inv_sqrt_smul_cutoffField`, `physicalVelocity_timeSpaceCons_eq` (**all** `t > 0`): the cutoff
  part is `-e^{tΔ} w`, and `u(t)` is the sum of its three parts.
* `velocitySlice_physicalVelocity_one` (**all** paths): `u(1) = Ũ + U_cut(0) + U_cor(0)`.
* `eq_of_velocitySlice_physicalVelocity_one_ae_eq` (**all** pairs of paths): if the two
  velocities agree almost everywhere at time one, the paths have the same value at `τ = 0`.

## Relations

The definitions and proofs are those of PDEAtlas's `correctionField`, `physicalVelocity`,
`inv_sqrt_smul_cutoffField` and `velocitySlice_physicalVelocity_one`, with its remainder and
datum replaced by those of `L` and its path replaced by `U_cor`. PDEAtlas's
`physicalVelocity D R s` is the case `UnstableProfile.explicitLocalization` and the path
`ancientLift η (ancientCorrection D R s)`, by `physicalVelocity_explicitLocalization` of
`AncientFamily`. PDEAtlas's `eq_of_velocitySlice_physicalVelocity_one_ae_eq` goes on from equal
values at `τ = 0` to `s = s'`, by `injOn_ancientCorrection_terminal`. Uses
`MeasureTheory.continuousRepresentative` and `cutoffField` of this folder. Used by
`CorrectionSmoothness` and most modules after it.

## What stays open

Nothing is assumed about the path, so nothing is proved about the regularity of `u`. That two
corrections differ at `τ = 0` is not proved in this folder: for PDEAtlas's family it is
`injOn_ancientCorrection_terminal`, and for the fixed points of data in the unstable subspace
it follows from `IsLocalization.projection_correction_zero` (`Exact/Leray/Family.lean`). Hou,
Wang and Yang (arXiv:2509.25116v3, p. 19) vary the unstable data, and their solutions are
"distinguished by their projections at τ = 0, i.e., t = 1".
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace HeatEquation.WholeSpace
open PDE.Analysis.Evolution PDE.Common

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable {D : UnstableProfile} (L : D.Localization) (Uc : ℝ → VectorH 3 3)

/-- The correction field `U_cor(τ, ξ)` of a path in similarity variables: the continuous
representative of the Euclidean field of base representatives of the path at `τ`, that is, a
continuous function almost everywhere equal to these components when one exists, and the
components otherwise. -/
def correctionField (τ : ℝ) : ℝ^3 → ℝ^3 :=
  continuousRepresentative volume fun ξ ↦ WithLp.toLp 2 fun j ↦
    baseRepresentative (Uc τ j) ξ

/-- The correction field is almost everywhere equal to the base representatives of the
components of the path. -/
theorem correctionField_ae_eq (τ : ℝ) :
    correctionField Uc τ =ᵐ[volume] fun ξ ↦ WithLp.toLp 2 fun j ↦
      baseRepresentative (Uc τ j) ξ :=
  continuousRepresentative_ae_eq _ _

/-- The physical velocity `u(t, x) = t^{-1/2} (Ũ + U_cut + U_cor)(log t, x / √t)` of the
profile, the cutoff field and the correction at positive times `t`, and the localized
datum `u_loc(x)` at nonpositive times. -/
def physicalVelocity (z : ℝ^(3 + 1)) : ℝ^3 :=
  if 0 < z 0 then
    (Real.sqrt (z 0))⁻¹ • (D.U ((Real.sqrt (z 0))⁻¹ • spatialPart z) +
      cutoffField L (Real.log (z 0)) ((Real.sqrt (z 0))⁻¹ • spatialPart z) +
      correctionField Uc (Real.log (z 0)) ((Real.sqrt (z 0))⁻¹ • spatialPart z))
  else L.datum (spatialPart z)

/-- At a positive time the physical velocity is `t^{-1/2} (Ũ + U_cut + U_cor)(log t, x / √t)`. -/
theorem physicalVelocity_timeSpaceCons {t : ℝ} (ht : 0 < t) (x : ℝ^3) :
    physicalVelocity L Uc (timeSpaceCons t x) =
      (Real.sqrt t)⁻¹ • (D.U ((Real.sqrt t)⁻¹ • x) +
        cutoffField L (Real.log t) ((Real.sqrt t)⁻¹ • x) +
        correctionField Uc (Real.log t) ((Real.sqrt t)⁻¹ • x)) := by
  rw [physicalVelocity, timeSpaceCons_zero, spatialPart_timeSpaceCons, ite_eq_left ht]

/-- At a nonpositive time the physical velocity is the localized datum. -/
theorem physicalVelocity_timeSpaceCons_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : ℝ^3) :
    physicalVelocity L Uc (timeSpaceCons t x) = L.datum x := by
  rw [physicalVelocity, timeSpaceCons_zero, spatialPart_timeSpaceCons, ite_eq_right ht.not_gt]

/-- The physical velocity at time zero is the localized datum. -/
theorem velocitySlice_physicalVelocity_zero :
    IncompressibleFlow.velocitySlice (physicalVelocity L Uc) 0 =
      L.datum :=
  funext fun x ↦ physicalVelocity_timeSpaceCons_of_nonpos L Uc le_rfl x

/-- In physical variables the cutoff field is the heat flow `-e^{tΔ} w` of the localization
remainder: `t^{-1/2} U_cut(log t, x / √t) = -(e^{tΔ} w)(x)`. -/
theorem inv_sqrt_smul_cutoffField {t : ℝ} (ht : 0 < t) (x : ℝ^3) :
    (Real.sqrt t)⁻¹ • cutoffField L (Real.log t) ((Real.sqrt t)⁻¹ • x) =
      -gaussianFlow t L.remainder x := by
  have hs : Real.exp (Real.log t / 2) = Real.sqrt t := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]
    ring_nf
  have hs0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [cutoffField, hs, Real.exp_log ht, smul_inv_smul₀ hs0, smul_neg, inv_smul_smul₀ hs0]

/-- At a positive time the physical velocity is the self-similar profile velocity, minus the heat
flow of the remainder, plus the physical correction. -/
theorem physicalVelocity_timeSpaceCons_eq {t : ℝ} (ht : 0 < t) (x : ℝ^3) :
    physicalVelocity L Uc (timeSpaceCons t x) =
      (Real.sqrt t)⁻¹ • D.U ((Real.sqrt t)⁻¹ • x) -
        gaussianFlow t L.remainder x +
        (Real.sqrt t)⁻¹ • correctionField Uc (Real.log t) ((Real.sqrt t)⁻¹ • x) := by
  rw [physicalVelocity_timeSpaceCons L Uc ht, smul_add, smul_add,
    inv_sqrt_smul_cutoffField L ht, sub_eq_add_neg]

/-- At time one similarity variables are physical: the velocity is `Ũ + U_cut(0) + U_cor(0)`. -/
theorem velocitySlice_physicalVelocity_one :
    IncompressibleFlow.velocitySlice (physicalVelocity L Uc) 1 =
      D.U + cutoffField L 0 + correctionField Uc 0 := by
  funext x
  rw [IncompressibleFlow.velocitySlice, physicalVelocity_timeSpaceCons L Uc one_pos,
    Real.sqrt_one, inv_one, one_smul, one_smul, Real.log_one]
  rfl

variable {L Uc} in
/-- **Two paths with the same velocity at time one agree at `τ = 0`.** If the physical
velocities of two paths agree almost everywhere at time one, the paths have the same value at
`τ = 0`: at time one the velocity is `Ũ + U_cut(0) + U_cor(0)`. -/
theorem eq_of_velocitySlice_physicalVelocity_one_ae_eq {Uc' : ℝ → VectorH 3 3}
    (h : IncompressibleFlow.velocitySlice (physicalVelocity L Uc) 1 =ᵐ[volume]
      IncompressibleFlow.velocitySlice (physicalVelocity L Uc') 1) : Uc 0 = Uc' 0 := by
  rw [velocitySlice_physicalVelocity_one, velocitySlice_physicalVelocity_one] at h
  have hc : correctionField Uc 0 =ᵐ[volume] correctionField Uc' 0 := by
    filter_upwards [h] with ξ hξ
    simpa only [Pi.add_apply, add_right_inj] using hξ
  have hbase := (correctionField_ae_eq Uc 0).symm.trans (hc.trans (correctionField_ae_eq Uc' 0))
  refine PiLp.ext fun j ↦ WkpSpaceOn.ext_of_base_ae isOpen_univ _ _ ?_
  simp only [domainMeasure, Measure.restrict_univ]
  filter_upwards [hbase] with ξ hξ
  exact congrArg (fun v : ℝ^3 ↦ v j) hξ

end NavierStokes.Nonuniqueness.UnstableProfile.Localization

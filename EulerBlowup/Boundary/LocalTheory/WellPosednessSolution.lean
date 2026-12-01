/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.WellPosednessSymmetry
public import PDE.Fluid.HalfPlaneSystem.Lagrangian
public import PDE.Fluid.HalfPlaneSystem.LevelK
public import PDE.Fluid.HalfPlaneSystem.RegularField
public import PDE.Fluid.Boussinesq.HalfPlane.Maximal
import PDE.FDeriv.Laplacian.Congruence

/-!
# Solutions of the wall system and solutions of the physical system near the wall

## Motivation

The general theory solves the half-plane system with the velocity law `wallLaw` and the
coefficient `wallCoefficient` (the wall system). The law is cut off and the coefficient is
modified away from the wall. Why is its solution a solution of the Euler system near the wall,
with the stream function of the cell and the coefficient `r⁻⁴`? (step 1 of the Euler outline,
the local theory near the wall; question `bb-steps`)

## The idea

A solution of the half-plane system with the wall law `wallLaw` and the coefficient
`wallCoefficient`, odd in `x` on the closed upper half-plane `H̄`, gives a solution of the
physical system near the wall: the stream function is the stream function of the cell at every
time (`cellStreamFields`). Near the support, in the disc of radius `1/4`, the wall law is the
velocity of this stream and the coefficient is `r⁻⁴`; elsewhere the fields vanish near the point
and both systems reduce to `0 = 0`. The field of the wall law, extended to second order across
the wall, is a particle field along a regular solution, and the slices of a regular solution
are slices of the local theory.

## Main results

* `cellStreamFields`: the fields of the physical system made from fields of the half-plane
  system (definition).
* `isWallSolutionOn_cellStreamFields`: **all** solutions of the wall system whose vorticity is
  odd in `x` at every time solve the physical system near the wall.
* `isRescaledStream_cellStream_of_isSolutionOn`: at every time the cell stream of the vorticity
  of such a solution is a rescaled stream function of it.
* `isWallParticleField_lawField`: the field of the wall law is a particle field along **all**
  regular solutions of order `k ≥ 1` with odd vorticity.
* `hasWallSlicesOn_cellStreamFields`: the slices of a regular solution are slices of the local
  theory, when the top derivatives are globally Hölder uniformly on compact time intervals (**all**
  regular solutions with these bounds).
* `hasInitialData_cellStreamFields`, `exists_eq_zero_of_isSolutionOn`: the data, and the support
  inside a disc of radius below `1/16` at every time (**all** solutions of the wall system).
* `advectiveDerivative_rescaledVelocity_eq_wallLaw`, `wallCoefficient_mul_eq_div`: transport along
  the velocity of the cell is transport along the wall law, and the forcing is `θ_x / r⁴`, for
  fields supported in a disc of radius below `1/16` (**all** such fields).

## Relations

The law is the velocity of the cell near the support by `wallLaw_eq_cutVelocity`
(`WallLaw.lean`), the coefficient is `r⁻⁴` there by `wallCoefficient_eq`
(`WallCoefficient.lean`), and the stream function exists by
`isRescaledStream_cellStream_of_holder` (`CellStreamLowerHolder.lean`). The properties of the
field of a law along a regular solution are theorems of `RegularField.lean` in the folder
`PDE/Fluid/HalfPlaneSystem`.

`WellPosedness.lean` uses the results for the existence part of `wallWellPosedness`, and
`WellPosednessContinuation.lean` uses the stream function and the support. The converse
direction is in `WellPosednessUniqueness.lean`: a solution of the physical system whose slices
are in the class of the local theory solves the half-plane system
(`IsWallSolutionOn.isSolutionOn`). Its vorticity is odd in `x` on `H̄`, since its stream function
is (`IsRescaledStream.isTangentiallyOdd`), so the velocity of its stream is the wall law near
the support; outside the central cell the fields vanish at all times.

## What stays open

The oddness of the vorticity at every time is a hypothesis here; `WellPosednessSymmetry.lean`
proves it for odd data.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE.Common PDE.Analysis
open scoped Topology NNReal ENNReal

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

set_option quotPrecheck false in
local notation "σ" => coordinateReflection (0 : Fin 2)

/-! ### The velocity and the coefficient near the support -/

/-- Transport along the velocity of a stream of an odd vorticity is transport along the wall law,
at points of the open upper half-plane, for transported fields vanishing on `H̄` outside the disc
of radius `R < 1/16`. -/
theorem advectiveDerivative_rescaledVelocity_eq_wallLaw {ω φ g : ℝ^2 → ℝ}
    (hω : ContinuousOn ω H̄) (hodd : IsTangentiallyOdd ω) {R : ℝ} (hR : R < 1 / 16)
    (hωR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → ω y = 0) (hφ : IsRescaledStream 1 ω φ)
    (hgR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → g y = 0) {x : ℝ^2} (hx : 0 < x 1) :
    PDE.advectiveDerivative (rescaledVelocity 1 φ) g x =
      PDE.advectiveDerivative (wallLaw ω) g x := by
  by_cases hx4 : ‖x‖ ≤ 1 / 4
  · simp only [PDE.advectiveDerivative]
    rw [wallLaw_eq_cutVelocity hω hodd hR.le hωR hφ hx.le, cutVelocity,
      velocityCutoff_eq_one hx4, one_smul]
  · simp only [PDE.advectiveDerivative, fderiv_eq_zero_of_eq_zero hgR hx (by linarith),
      zero_apply]

/-- The forcing of the wall system is `θ_x / r⁴` at points of the open upper half-plane, for `θ`
vanishing on `H̄` outside the disc of radius `R < 1/16`. -/
theorem wallCoefficient_mul_eq_div {θ : ℝ^2 → ℝ} {R : ℝ} (hR : R < 1 / 16)
    (hθR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → θ y = 0) {x : ℝ^2} (hx : 0 < x 1) :
    wallCoefficient x * (∂[(0 : Fin 2)] θ) x = (∂[(0 : Fin 2)] θ) x / radius 1 x ^ 4 := by
  by_cases hx2 : ‖x‖ ≤ 1 / 2
  · rw [wallCoefficient_eq hx2, one_div, inv_mul_eq_div]
  · rw [partialDeriv_eq_zero_of_eq_zero hθR 0 hx (by linarith)]
    simp

/-! ### From the wall system to the physical system -/

/-- The fields of the physical system near the wall of fields of the half-plane system: the
stream function at every time is the stream function of the cell. -/
def cellStreamFields (sol : HalfPlaneSystem.Fields) : VorticityStreamFields where
  vorticity := sol.vorticity
  temperature := sol.temperature
  streamFunction x t := cellStream (fun y ↦ sol.vorticity y t) x

variable {sol : HalfPlaneSystem.Fields} {I : Set ℝ}

/-- At every time the support of a solution of the wall system lies in a disc of radius less
than `1/16`. -/
theorem exists_eq_zero_of_isSolutionOn
    (h : HalfPlaneSystem.IsSolutionOn wallLaw wallCoefficient (1 / 16) sol I) {t : ℝ}
    (ht : t ∈ I) : ∃ R < (1 / 16 : ℝ), ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ →
      sol.vorticity y t = 0 ∧ sol.temperature y t = 0 := by
  obtain ⟨R, hR, hz⟩ := h.support t t (by simpa using ht)
  exact ⟨R, hR, fun y hy hyR ↦ hz t ⟨le_rfl, le_rfl⟩ y hy hyR⟩

/-- The cell stream of an odd slice of a solution of the wall system is a rescaled stream.
Proof: the slice is `C¹` and vanishes on `H̄` outside a disc of radius below `1/16`, hence it is
Hölder there, and the Hölder case of the stream function of the cell applies. -/
theorem isRescaledStream_cellStream_of_isSolutionOn
    (h : HalfPlaneSystem.IsSolutionOn wallLaw wallCoefficient (1 / 16) sol I) {t : ℝ}
    (ht : t ∈ I) (hodd : IsTangentiallyOdd fun x ↦ sol.vorticity x t) :
    IsRescaledStream 1 (fun x ↦ sol.vorticity x t) (cellStream fun x ↦ sol.vorticity x t) := by
  obtain ⟨R, hR, hz⟩ := exists_eq_zero_of_isSolutionOn h ht
  obtain ⟨M, -, -, hM⟩ := exists_abs_le_and_abs_sub_le_of_contDiff (h.contDiff_vorticity ht)
    (fun y hy hyR ↦ (hz y hy hyR).1) (α := 1 / 2) (by norm_num) (by norm_num)
  exact isRescaledStream_cellStream_of_holder (by norm_num) (by norm_num)
    (h.contDiff_vorticity ht).continuous.continuousOn hM hodd (R := 1 / 16) (by norm_num)
    fun y hy hyR ↦ (hz y hy (by linarith)).1

/-- **A solution of the wall system odd in `x` solves the physical system near the wall.** It
turns the solution of the general theory into a solution of the Euler system. Proof: at a point
of the cell, either it lies in the disc of radius `1/4`, where the wall law is the velocity of
the cell stream and the coefficient is `r⁻⁴`, or the transported fields vanish near it and both
equations hold trivially. -/
theorem isWallSolutionOn_cellStreamFields
    (h : HalfPlaneSystem.IsSolutionOn wallLaw wallCoefficient (1 / 16) sol I)
    (hodd : ∀ t ∈ I, IsTangentiallyOdd fun x ↦ sol.vorticity x t) :
    IsWallSolutionOn (cellStreamFields sol) I := by
  have hs := fun t (ht : t ∈ I) ↦ isRescaledStream_cellStream_of_isSolutionOn h ht (hodd t ht)
  refine ⟨⟨h.vorticity_contDiffOn, h.temperature_contDiffOn,
    fun ht ↦ h.vorticity_differentiableAt_time ht, fun ht ↦ h.temperature_differentiableAt_time ht,
    fun {t} ht ↦ (hs t ht).contDiff⟩, fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_, fun t ht ↦ hs t ht⟩
  · obtain ⟨R, hR, hz⟩ := exists_eq_zero_of_isSolutionOn h ht
    have he := h.temperature_equation hx.2.1 ht
    rw [← advectiveDerivative_rescaledVelocity_eq_wallLaw
      (h.contDiff_vorticity ht).continuous.continuousOn (hodd t ht) hR
      (fun y hy hyR ↦ (hz y hy hyR).1) (hs t ht) (fun y hy hyR ↦ (hz y hy hyR).2) hx.2.1] at he
    exact he
  · obtain ⟨R, hR, hz⟩ := exists_eq_zero_of_isSolutionOn h ht
    have he := h.vorticity_equation hx.2.1 ht
    rw [← advectiveDerivative_rescaledVelocity_eq_wallLaw
      (h.contDiff_vorticity ht).continuous.continuousOn (hodd t ht) hR
      (fun y hy hyR ↦ (hz y hy hyR).1) (hs t ht) (fun y hy hyR ↦ (hz y hy hyR).1) hx.2.1,
      wallCoefficient_mul_eq_div hR (fun y hy hyR ↦ (hz y hy hyR).2) hx.2.1] at he
    exact he

/-- The fields of the physical system have the data of the fields of the half-plane system. -/
theorem hasInitialData_cellStreamFields {ω₀ θ₀ : ℝ^2 → ℝ}
    (h : HalfPlaneSystem.HasDataAt sol 0 ω₀ θ₀) : HasInitialData (cellStreamFields sol) ω₀ θ₀ :=
  fun x hx ↦ h x hx

/-- **The field of the wall law is a particle field** along a regular solution of order `k ≥ 1`
of the wall system: the extension of order two of the wall law across the wall. The support
control and the jets at the wall point need it. Proof: the Lipschitz bound, the smoothness and
the tangency are properties of the field of a velocity law along a regular solution; in the
half-disc of radius `1/4` the law is the velocity of the cell stream. -/
theorem isWallParticleField_lawField {k : ℕ} {α : ℝ} (hk : 1 ≤ k) (hα : 0 < α) (hα1 : α < 1)
    {T : ℝ≥0∞}
    (hreg : HalfPlaneSystem.IsRegularSolutionOfOn wallLaw wallCoefficient (1 / 16) k sol
      (Boussinesq.HalfPlane.lifeSpan T) α)
    (hodd : ∀ t ∈ Boussinesq.HalfPlane.lifeSpan T, IsTangentiallyOdd fun x ↦ sol.vorticity x t) :
    IsWallParticleField (cellStreamFields sol)
      (HalfPlaneSystem.lawField wallLaw (fun t x ↦ sol.vorticity x t)) T where
  lipschitz t₁ ht₁ := by
    have hI : Icc 0 t₁ ⊆ Boussinesq.HalfPlane.lifeSpan T := fun s hs ↦
      ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2).trans_lt ht₁.2⟩
    obtain ⟨K, hK⟩ := hreg.exists_isLipschitzFieldOn_lawField isVelocityLaw_wall hk hα hα1 hI
    exact ⟨K, hK⟩
  smooth t₁ ht₁ := by
    have hI : Icc 0 t₁ ⊆ Boussinesq.HalfPlane.lifeSpan T := fun s hs ↦
      ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2).trans_lt ht₁.2⟩
    exact hreg.isSmoothFamilyOn_lawField isVelocityLaw_wall hk hα hα1 hI
  tangent t ht x hx := hreg.toIsSolutionOn.lawField_normal_eq_zero isVelocityLaw_wall ht hx
  eq_velocity t ht x hx hx4 := by
    have h := hreg.toIsSolutionOn
    obtain ⟨R, hR, hz⟩ := exists_eq_zero_of_isSolutionOn h ht
    rw [HalfPlaneSystem.lawField_of_nonneg wallLaw _ t hx,
      wallLaw_eq_cutVelocity (h.contDiff_vorticity ht).continuous.continuousOn (hodd t ht) hR.le
        (fun y hy hyR ↦ (hz y hy hyR).1) (isRescaledStream_cellStream_of_isSolutionOn h ht
          (hodd t ht)) hx, cutVelocity, velocityCutoff_eq_one hx4.le, one_smul]
    rfl

/-- **The slices of a regular solution are slices of the local theory**, when the top
derivatives are globally Hölder uniformly on compact time intervals. -/
theorem hasWallSlicesOn_cellStreamFields {k : ℕ} {α : ℝ≥0} {T : ℝ≥0∞}
    (hreg : HalfPlaneSystem.IsRegularSolutionOfOn wallLaw wallCoefficient (1 / 16) k sol
      (Boussinesq.HalfPlane.lifeSpan T) α)
    (hslice : ∀ t ∈ Boussinesq.HalfPlane.lifeSpan T, ContDiff ℝ k (fun x ↦ sol.vorticity x t) ∧
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun x ↦ sol.temperature x t))
    (hhol : ∀ a b : ℝ, Icc a b ⊆ Boussinesq.HalfPlane.lifeSpan T → ∃ C : ℝ, ∀ t ∈ Icc a b,
      ∀ x x' : ℝ^2,
        ‖iteratedFDeriv ℝ k (fun y ↦ sol.vorticity y t) x -
            iteratedFDeriv ℝ k (fun y ↦ sol.vorticity y t) x'‖ ≤ C * ‖x - x'‖ ^ (α : ℝ) ∧
          ‖iteratedFDeriv ℝ (k + 1) (fun y ↦ sol.temperature y t) x -
            iteratedFDeriv ℝ (k + 1) (fun y ↦ sol.temperature y t) x'‖ ≤
            C * ‖x - x'‖ ^ (α : ℝ)) :
    HasWallSlicesOn k α (cellStreamFields sol) T := by
  intro t₀ ht₀
  have hI : Icc 0 t₀ ⊆ Boussinesq.HalfPlane.lifeSpan T := fun s hs ↦
    ⟨hs.1, (ENNReal.ofReal_le_ofReal hs.2).trans_lt ht₀.2⟩
  obtain ⟨R, hR, N, hRN⟩ := hreg.holderData 0 t₀ hI
  obtain ⟨C, hC⟩ := hhol 0 t₀ hI
  refine ⟨(R + 1 / 16) / 2, by linarith, fun t ht ↦ ⟨?_, ?_, fun x hx hxρ ↦ ?_⟩⟩
  · exact isHolderClass_of_norm_sub_le (hslice t (hI ht)).1 fun x y ↦ (hC t ht x y).1
  · exact isHolderClass_of_norm_sub_le (hslice t (hI ht)).2 fun x y ↦ (hC t ht x y).2
  · obtain ⟨h1, h2⟩ := (hRN t ht).eq_zero x hx (by linarith)
    exact ⟨h1, h2⟩

end Euler.BoundaryBlowup

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.WellPosednessContinuation
public import EulerBlowup.Boundary.LocalTheory.WellPosednessUniqueness
public import EulerBlowup.Boundary.LocalTheory.WallLawHolder
public import PDE.Fluid.HalfPlaneSystem.PersistenceMaximal

/-!
# Local well-posedness in wall coordinates

## Motivation

Are the inviscid, unforced 3D axisymmetric Euler equations with swirl in a periodic cylinder
with a solid wall locally well posed for Hölder data in the axial reflection class supported
near the wall, with a continuation criterion? Chen and Hou use this in Part I,
Section 6; here it is a theorem (step 1 of the Euler outline, the local theory near the wall;
question `bb-steps`).

## The idea

`wallWellPosedness` proves the interface `WallWellPosedness` of Part I, Section 6. The proof is
a reduction to the general local theory of the half-plane vorticity-stream system. Data in the
class of the local theory are data of the half-plane system with the wall law `wallLaw`, a
velocity law with the Schauder estimate for supports in the disc of radius `1/16`, and the
coefficient `wallCoefficient = r⁻⁴` near the wall. The maximal solution of this system keeps the
reflection class, solves the physical system with the stream function of the cell, has slices
in the class, and the field of its law is a particle field; the continuation alternative of the
half-plane system gives that of the physical system. Uniqueness is uniqueness for the
half-plane system.

## Main results

* `wallWellPosedness`: local well-posedness of axisymmetric Euler near the wall, for **all**
  data `ω₀ ∈ C^{k,α}`, `θ₀ ∈ C^{k+1,α}` with `k ≥ 2` and `α ∈ (0, 1)`, `ω₀` odd and `θ₀` even in
  `x`, supported in a half-disc of radius `ρ₀ < 1/16`: existence on a maximal life span with
  slices in the class, a particle field, joint continuity of the spatial derivatives, the
  continuation alternative, and uniqueness in the class.

## Relations

The general theorem is `HalfPlaneSystem.exists_maximalSolutionOf`
(`PDE/Fluid/HalfPlaneSystem`). Its hypotheses are `isVelocityLaw_wall`
(`WallLawRegularity.lean`), `isHolderVelocityLaw_wall` (`WallLawHolder.lean`) and
`isForcingCoefficient_wallCoefficient` (`WallCoefficient.lean`). The passage between the two
systems is in `WellPosednessData.lean` (`IsWallSlice.exists_isHolderDataOf`),
`WellPosednessSolution.lean` (`isWallSolutionOn_cellStreamFields`,
`hasWallSlicesOn_cellStreamFields`, `isWallParticleField_lawField`),
`WellPosednessSymmetry.lean` (`isTangentiallyOdd_and_even_of_isSolutionOn`),
`WellPosednessContinuation.lean` (`wallContinuation`) and `WellPosednessUniqueness.lean`
(`IsWallSolutionOn.eq_of_hasInitialData`).

`Stability/Closing.lean` uses the theorem for the solution that the bootstrap follows, and
`Outline.lean` names it as the theorem of step 1. The Boussinesq counterpart is `wellPosedness`,
built on the theory of PDEAtlas for the Biot-Savart law (`PDE.Fluid.Boussinesq.HalfPlane`).

## What stays open

Nothing in this module: the statement `WallWellPosedness` has no hypothesis. The life span is
not estimated from below, and the theorem is for data supported in a half-disc of radius below
`1/16` at the wall point.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup PDE.Common
open scoped NNReal ENNReal

set_option linter.missingDocs true

/-- **Local well-posedness in the wall reflection class**, Part I, Section 6: Hölder data
in the reflection class supported in a half-disc of radius below `1/16` at the wall point have a
solution on a maximal life span, with slices in the class, a particle field, jointly continuous
spatial derivatives and the continuation alternative, and solutions in the class are unique.

It matters because the bootstrap of the Euler theorem follows this solution and uses the
continuation alternative to make it global. Proof: the maximal solution of the half-plane
system with the velocity law `wallLaw` and the coefficient `wallCoefficient` stays odd in `x`,
so its fields with the stream function of the cell solve the physical system; the properties
of the half-plane solution are transferred one by one, and uniqueness is that of the half-plane
system. -/
theorem wallWellPosedness : WallWellPosedness where
  exists_solution k α ρ₀ ω₀ θ₀ hk hα hα1 hρ₀ hdata := by
    obtain ⟨N, hN⟩ := hdata.toIsWallSlice.exists_isHolderDataOf
    obtain ⟨T, sol, hT, hreg, hd, -, hcont, -, -, hslice, hhol, hjω, hjθ⟩ :=
      HalfPlaneSystem.exists_maximalSolutionOf isVelocityLaw_wall isHolderVelocityLaw_wall
        isForcingCoefficient_wallCoefficient hk (α := (α : ℝ)) (by exact_mod_cast hα)
        (by exact_mod_cast hα1) hρ₀ hN
    have h := hreg.toIsSolutionOn
    have h0 : (0 : ℝ) ∈ Boussinesq.HalfPlane.lifeSpan T := ⟨le_rfl, by simpa using hT⟩
    have hω₀ : IsTangentiallyOdd fun x ↦ sol.vorticity x 0 := fun x hx ↦ by
      change sol.vorticity (coordinateReflection 0 x) 0 = -sol.vorticity x 0
      rw [(hd _ (PDE.Analysis.coordinateReflection_zero_mem hx)).1, (hd x hx).1,
        hdata.vorticity_odd x hx]
    have hθ₀ : IsTangentiallyEven fun x ↦ sol.temperature x 0 := fun x hx ↦ by
      change sol.temperature (coordinateReflection 0 x) 0 = sol.temperature x 0
      rw [(hd _ (PDE.Analysis.coordinateReflection_zero_mem hx)).2, (hd x hx).2,
        hdata.temperature_even x hx]
    have hodd : ∀ t ∈ Boussinesq.HalfPlane.lifeSpan T,
        IsTangentiallyOdd fun x ↦ sol.vorticity x t := fun t ht ↦
      (isTangentiallyOdd_and_even_of_isSolutionOn h (Boussinesq.HalfPlane.ordConnected_lifeSpan T)
        h0 hω₀ hθ₀ ht ht.1).1
    have hN₀ : ∀ x : ℝ^2, 0 ≤ x 1 → |sol.vorticity x 0| ≤ N := fun x hx ↦ by
      rw [(hd x hx).1]
      exact hN.abs_vorticity_le hx
    exact ⟨T, cellStreamFields sol,
      HalfPlaneSystem.lawField wallLaw (fun t x ↦ sol.vorticity x t), hT,
      isWallSolutionOn_cellStreamFields h hodd, hasInitialData_cellStreamFields hd,
      hasWallSlicesOn_cellStreamFields hreg (fun t ht ↦ ⟨(hslice t ht).1, (hslice t ht).2.1⟩)
        hhol,
      isWallParticleField_lawField (by omega) (by exact_mod_cast hα) (by exact_mod_cast hα1) hreg
        hodd, hjω, hjθ, wallContinuation h hodd hN₀ hcont⟩
  unique _ _ _ _ _ _ _ _ _ _ _ hsol hd hs hsol' hd' hs' :=
    hsol.eq_of_hasInitialData hd hs hsol' hd' hs'

end Euler.BoundaryBlowup

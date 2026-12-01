/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.CellStream
public import EulerBlowup.Boundary.Interfaces.WellPosedness
import EulerBlowup.Boundary.LocalTheory.WellPosednessUniqueness

/-!
# Physical stream functions of class `Cⁿ` for the solutions near the wall

## Motivation

The stream function of the cell of the local theory is known to be `C²`. Is it smoother, in the
variables `(r, z)` of the cylinder, when the solution is smoother? The classical solution of the
cylinder asks for a stream function of class `C³` on the whole plane of `(r, z)` (step 1 of the
Euler outline, the local theory near the wall, used in step 6; question `bb-euler`).

## The idea

When the slices of a solution of the physical system near the wall are of class `C^{3n}`,
`n ≥ 2`, its stream function at every time agrees on the closed cell with
`x ↦ φ̃(physicalPoint 1 x)` for a physical stream function `φ̃` of class `Cⁿ` on the plane of
`(r, z)`, odd in `r`, odd in `z` and `2`-periodic in `z`, which is a stream function of the
cylinder. The function `φ̃` is the one built from the weighted reflection of the vorticity
across the wall; it is identified with the stream function of the solution by the uniqueness of
the stream function of the cell. With `n = 3` (slices of class `C⁹`, for instance for smooth
data) these are the globally `C³` stream slices of the physical interface
`IsClassicalAxisymmetricSolutionOn`.

## Main results

* `exists_physicalStream_of_hasWallSlicesOn`: the physical stream function of class `Cⁿ` at
  every time of the life span, for **all** `n ≥ 2`, `k ≥ 3n` and all solutions of the physical
  system near the wall whose slices are in the class of order `k`.

## Relations

The existence of `φ̃` is `exists_physicalStream_of_contDiffOn` (`CellStream.lean`), the
uniqueness on the closed cell is `IsRescaledStream.eqOn` (`StreamExistence.lean`), and the
oddness in `x` of the vorticity of a solution is `IsRescaledStream.isTangentiallyOdd`
(`WellPosednessUniqueness.lean`). The classes `IsWallSolutionOn` and `HasWallSlicesOn` are
defined in `Interfaces/WellPosedness.lean`.

`Blowup/LiftSolution.lean` uses the theorem with `n = 3` for the angular stream function of the
lifted solution of the cylinder.

## What stays open

The count of derivatives is not sharp: `3n` derivatives of the vorticity give `n` derivatives of
the stream function. Nothing else in this module.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup PDE.Common Euler.Cylinder
open SobolevSpace.GraphSpace.HigherOrderReflection
open Boussinesq.HalfPlane (lifeSpan)
open scoped NNReal ENNReal

set_option linter.missingDocs true

/-- **`Cⁿ` physical streams of the solutions near the wall.** For a solution of the physical
system near the wall whose slices are of class `C^k`, `k ≥ 3n`, `n ≥ 2`, at every time of the life
span there is a physical stream function `φ̃` of class `Cⁿ`, odd in `r` and in `z`, a stream
function of the cylinder, whose wall-coordinate form `φ̃(physicalPoint 1 x)` agrees with the stream
function of the solution on the closed cell.

It matters for the lift to the cylinder, whose stream function has to be `C³` on the whole
plane. Proof: the vorticity of the solution at the time `t` is odd in `x` and supported near
the wall, so the existence theorem for vorticities of class `C^{3n}` gives `φ̃`; its rescaling
and the stream function of the solution are two stream functions of the same vorticity, hence
equal on the closed cell. -/
theorem exists_physicalStream_of_hasWallSlicesOn {k n : ℕ} {α : ℝ≥0} {P : VorticityStreamFields}
    {T : ℝ≥0∞} (hn : 2 ≤ n) (hk : 3 * n ≤ k) (hsol : IsWallSolutionOn P (lifeSpan T))
    (hslices : HasWallSlicesOn k α P T) {t : ℝ} (ht : t ∈ lifeSpan T) :
    ∃ φ : ℝ^2 → ℝ, ContDiff ℝ n φ ∧ (∀ p, φ (coordinateReflection 0 p) = -φ p) ∧
      (∀ p, φ (axialReflection p) = -φ p) ∧
      IsStreamFunction 2 (meridianVorticity (periodizeZ two_pos
        (cellProfile 1 (weightedReflectionFun 1 (3 * n) (fun x ↦ P.vorticity x t))))) φ ∧
      EqOn (fun x ↦ P.streamFunction x t) (fun x ↦ φ (physicalPoint 1 x))
        (closedRescaledCell 1) := by
  obtain ⟨ρ, hρ, hs⟩ := hslices t ht
  have hslice := hs t ⟨ht.1, le_rfl⟩
  have hω : ContDiff ℝ k (fun x ↦ P.vorticity x t) := hslice.vorticity_holder.1
  have hωρ : ∀ y : ℝ^2, 0 ≤ y 1 → ρ ≤ ‖y‖ → P.vorticity y t = 0 := fun y hy hyρ ↦
    (hslice.support y hy hyρ).1
  have hodd : IsTangentiallyOdd (fun x ↦ P.vorticity x t) :=
    (hsol.stream t ht).isTangentiallyOdd hω.continuous (by linarith) hωρ
  obtain ⟨φ, hφ, hφr, hφz, hst, hres⟩ := exists_physicalStream_of_contDiffOn one_pos hn
    ((hω.of_le (by exact_mod_cast hk)).contDiffOn) hodd fun y hy hy2 ↦ hωρ y hy (by linarith)
  refine ⟨φ, hφ, hφr, hφz, hst, ?_⟩
  have heq := (hsol.stream t ht).eqOn one_pos hres
  intro x hx
  have := heq hx
  simpa using this

end Euler.BoundaryBlowup

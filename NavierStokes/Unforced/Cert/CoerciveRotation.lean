/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveNodes
public import NavierStokes.Unforced.Cert.CoerciveStatementLemmas

/-!
# The rotation about the vertical axis and its elementary properties

The rotation `axialRot φ y` turns the first two coordinates of `y` by the angle `φ` and keeps the
third. `Breakdown.Coercive.axialRotationHolds_proof` proves the proposition `AxialRotationHolds`:
each rotation is a linear isometry, the rotations add in the angle with period `2π`, and they keep
the cylindrical radius and the third coordinate. The modes of the coercive theorems are Fourier
coefficients in time and in this angle, and `NavierStokes.Unforced.Cert.CoerciveMain` and
`NavierStokes.Unforced.Cert.ExtendedCoerciveMain` pass the proposition to the nodes of these
theorems.

## Motivation

The modes of the coercive theorems are Fourier coefficients in time and in the angle of the
rotation about the third coordinate axis. This module collects the elementary facts about
that rotation. Most modules of the coercive estimate of a certificate use them
(question `unforced`). The chains certificate, coercive, cell and fractional reach it.

## The idea

`axialRot φ y` rotates the first two coordinates of `y` by the angle `φ` and keeps the third.
The module computes its coordinates and proves: the rotation is additive in the angle, it is
the identity for the angle zero, it is linear in `y`, its inverse is the rotation by `−φ`, and
it keeps the norm. It also gives the rotation as a linear map and as a linear isometric
equivalence of `ℝ³`. The proposition `AxialRotationHolds`, which many modules take as a
hypothesis, collects five facts: each rotation is a linear isometry; the group law; the
identity at the angle zero; the period `2π` in the angle; and the invariance of the
cylindrical radius and of the third coordinate.

## Main results

* **general lemma** `Breakdown.Coercive.axialRotationHolds_proof`: the proposition
  `AxialRotationHolds`.
* **general lemma** `Breakdown.Coercive.RotationInternal.axialRot_add`,
  `Breakdown.Coercive.RotationInternal.axialRot_zero`:
  `axialRot (φ + ψ) y = axialRot φ (axialRot ψ y)` and `axialRot 0 y = y`.
* **general lemma** `Breakdown.Coercive.RotationInternal.axialRot_map_add`,
  `Breakdown.axialRot_smul` (in `NavierStokes.Unforced.Cert.CoerciveStatementLemmas`): the rotation
  is linear in `y`.
* **general lemma** `Breakdown.Coercive.RotationInternal.axialRot_neg_self`,
  `Breakdown.Coercive.RotationInternal.axialRot_self_neg`: the rotations by `φ` and by `−φ` are
  inverse to each other.
* **definition** `Breakdown.Coercive.RotationInternal.axialRotLinear`,
  `Breakdown.Coercive.RotationInternal.axialRotEquiv`: the rotation as a linear map and as a
  linear isometric equivalence of `ℝ³`.
* **definition** `Breakdown.axialRotCLM`; **general lemma** `Breakdown.axialRotCLM_apply`, in the
  last section of the file: definitions and basic facts that several modules use. Each has its own
  docstring.

## Relations

`Breakdown.axialRot` is defined in `NavierStokes.Unforced.Cert.CoerciveStatement` and
`Breakdown.Coercive.AxialRotationHolds` in `NavierStokes.Unforced.Cert.CoerciveNodes`. The
module is imported by 35 modules, and `Breakdown.Coercive.axialRotationHolds_proof` is used in
49. `NavierStokes.Unforced.Cert.CoerciveMain` and
`NavierStokes.Unforced.Cert.ExtendedCoerciveMain` pass it to the nodes of the coercive
theorems. Modules of the folders `CertCell` and `CellReduction` use the coordinate lemmas, for
example `NavierStokes.Unforced.CellReduction.InstFieldPotentialRotation`.

The module uses the shared lemmas `Breakdown.rot_coord0`, `Breakdown.rot_coord1`,
`Breakdown.rot_coord2` and `Breakdown.rot_norm` of
`NavierStokes.Unforced.Cert.CoerciveStatementLemmas`.

The module uses the shared lemmas `Breakdown.space_ext` of `NavierStokes.Unforced.Space.Coord`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace RotationInternal

theorem axialRot_add (φ ψ : ℝ) (y : Space) :
    axialRot (φ + ψ) y = axialRot φ (axialRot ψ y) := by
  apply space_ext
  · simp only [rot_coord0, rot_coord1, Real.cos_add, Real.sin_add]
    ring
  · simp only [rot_coord0, rot_coord1, Real.cos_add, Real.sin_add]
    ring
  · simp only [rot_coord2]

theorem axialRot_zero (y : Space) : axialRot 0 y = y := by
  apply space_ext
  · simp [rot_coord0]
  · simp [rot_coord1]
  · simp [rot_coord2]

theorem axialRot_map_add (φ : ℝ) (x y : Space) :
    axialRot φ (x + y) = axialRot φ x + axialRot φ y := by
  apply space_ext
  · simp only [rot_coord0, PiLp.add_apply]
    ring
  · simp only [rot_coord1, PiLp.add_apply]
    ring
  · simp only [rot_coord2, PiLp.add_apply]

theorem axialRot_neg_self (φ : ℝ) (y : Space) : axialRot (-φ) (axialRot φ y) = y := by
  rw [← axialRot_add, neg_add_cancel, axialRot_zero]

theorem axialRot_self_neg (φ : ℝ) (y : Space) : axialRot φ (axialRot (-φ) y) = y := by
  rw [← axialRot_add, add_neg_cancel, axialRot_zero]

def axialRotLinear (φ : ℝ) : Space →ₗ[ℝ] Space where
  toFun := axialRot φ
  map_add' := axialRot_map_add φ
  map_smul' := axialRot_smul φ

def axialRotEquiv (φ : ℝ) : Space ≃ₗᵢ[ℝ] Space where
  toLinearEquiv :=
    { axialRotLinear φ with
      invFun := axialRot (-φ)
      left_inv := axialRot_neg_self φ
      right_inv := axialRot_self_neg φ }
  norm_map' := rot_norm φ

end RotationInternal

open RotationInternal in
/-- The rotation `axialRot φ` about the axis is a linear isometry of `ℝ³`, additive in the angle `φ`
and of period `2π` in it. That is, `axialRot (φ + ψ) = axialRot φ ∘ axialRot ψ` and
`axialRot 0 = id`, and the rotation keeps the distance `cylRadius y` to the axis and the third
coordinate of `y`. This is the proposition `AxialRotationHolds`. -/
theorem axialRotationHolds_proof : AxialRotationHolds := by
  refine ⟨fun φ => ⟨axialRotEquiv φ, fun y => rfl⟩, axialRot_add, axialRot_zero, ?_, ?_⟩
  · intro φ y
    apply space_ext
    · simp only [rot_coord0, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · simp only [rot_coord1, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · simp only [rot_coord2]
  · intro φ y
    refine ⟨?_, rot_coord2 φ y⟩
    unfold cylRadius
    congr 1
    rw [rot_coord0, rot_coord1]
    linear_combination (y 0 ^ 2 + y 1 ^ 2) * Real.sin_sq_add_cos_sq φ

end Coercive

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory in
open scoped ContDiff RealInnerProductSpace Topology in
/-- The axial rotation of `ℝ³` by the angle `φ` as a continuous linear map: the map of the linear
equivalence `Coercive.RotationInternal.axialRotEquiv φ`. -/
def axialRotCLM (φ : ℝ) : Space →L[ℝ] Space := ((Coercive.RotationInternal.axialRotEquiv φ).toContinuousLinearEquiv : Space →L[ℝ] Space)

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory in
open scoped ContDiff RealInnerProductSpace Topology in
/-- The continuous linear map `axialRotCLM φ` acts as the rotation `axialRot φ`:
`axialRotCLM φ y = axialRot φ y`. -/
theorem axialRotCLM_apply (φ : ℝ) (y : Space) : axialRotCLM φ y = axialRot φ y := rfl

end Breakdown

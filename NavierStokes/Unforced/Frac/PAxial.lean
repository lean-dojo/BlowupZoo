/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StProfile

/-!
# The rotation about the third axis: formula, group law and derivative in the angle

## Motivation

The hypothesis of the fractional theorems is a profile that is steady in a frame rotating
about the third axis. The self-similar solution turns the profile by an angle that grows with
the logarithm of the time to the singular time. This module supplies the calculus of that
rotation. It serves the step from a rotating profile to an orbit, in the analogue with
fractional dissipation (question `unforced`). The cell layer of the unforced equations also
reaches it.

## The idea

`axialRotationFormula θ y` is `(cos θ y₁ - sin θ y₂, sin θ y₁ + cos θ y₂, y₃)`. The linear
isometry `axialRotation θ` is defined by choice: it is some isometry with that formula if one
exists, and the identity otherwise. The module shows that the formula is additive in `θ`,
linear in `y` and keeps the norm, so it defines a linear isometric equivalence, and the choice
is the formula. The derivative in the angle is computed from the split
`cos θ • (y₁, y₂, 0) + sin θ • (-y₂, y₁, 0) + (0, 0, y₃)`: it is `axialTurn` applied to the
rotated vector, where `axialTurn y = (-y₂, y₁, 0)`.

## Main results

* **general lemma** `Breakdown.axialRotationSpec`: `AxialRotationSpec`: `axialRotation θ y` equals
  the formula; `axialRotation 0` is the identity; `axialRotation (θ + θ')` is the composition; the
  inverse of `axialRotation θ` is `axialRotation (-θ)`; `θ ↦ axialRotation θ y` is continuous and
  has the derivative `axialTurn (axialRotation θ y)`.
* **general lemma** `Breakdown.FracInternal.Axial.axialRotation_eq_formula`: `axialRotation θ y` is
  `axialRotationFormula θ y`.
* **general lemma** `Breakdown.FracInternal.Axial.axialRotation_hasDerivAt`: the derivative in `θ`.
* **general lemma** `Breakdown.FracInternal.Axial.axialFormula_zero_coord`,
  `Breakdown.FracInternal.Axial.axialFormula_one_coord`,
  `Breakdown.FracInternal.Axial.axialFormula_two_coord`: the three coordinates of the formula.
* **general lemma** `Breakdown.FracInternal.Axial.turn_zero_coord`,
  `Breakdown.FracInternal.Axial.turn_one_coord`, `Breakdown.FracInternal.Axial.turn_two_coord`:
  the three coordinates of `axialTurn y`.
* **definition** `Breakdown.FracInternal.Axial.axialFormulaEquiv`: the formula as a linear
  isometric equivalence of `ℝ³`.

The other 11 public declarations are the group law, linearity and norm of the formula, the
formula as a linear map, and the split into a cosine part, a sine part and the axis part.

## Relations

`Breakdown.axialRotation`, `Breakdown.axialRotationFormula` and `Breakdown.AxialRotationSpec`
are defined in `NavierStokes.Unforced.Frac.StProfile`; `Breakdown.axialTurn` in
`NavierStokes.Unforced.Frac.Defs`. `axialRotationSpec` is used in 18 other modules, among them
`NavierStokes.Unforced.Frac.PBlowup`, `NavierStokes.Unforced.Frac.POrbit` and
`NavierStokes.Unforced.Frac.PSlice`. The coordinate lemmas are used by
`NavierStokes.Unforced.Frac.PMomentum` and by modules of the folder `FracCell`.

The module uses the shared lemma `Breakdown.space_ext` of `NavierStokes.Unforced.Space.Coord`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace FracInternal

namespace Axial

theorem axialFormula_zero_coord (θ : ℝ) (y : Space) :
    axialRotationFormula θ y 0 = Real.cos θ * y 0 - Real.sin θ * y 1 := by
  simp [axialRotationFormula]

theorem axialFormula_one_coord (θ : ℝ) (y : Space) :
    axialRotationFormula θ y 1 = Real.sin θ * y 0 + Real.cos θ * y 1 := by
  simp [axialRotationFormula]

theorem axialFormula_two_coord (θ : ℝ) (y : Space) : axialRotationFormula θ y 2 = y 2 := by
  simp [axialRotationFormula]

theorem turn_zero_coord (y : Space) : axialTurn y 0 = -(y 1) := by
  simp [axialTurn]

theorem turn_one_coord (y : Space) : axialTurn y 1 = y 0 := by
  simp [axialTurn]

theorem turn_two_coord (y : Space) : axialTurn y 2 = 0 := by
  simp [axialTurn]

theorem axialFormula_add (θ θ' : ℝ) (y : Space) :
    axialRotationFormula (θ + θ') y = axialRotationFormula θ (axialRotationFormula θ' y) := by
  apply space_ext
  · simp only [axialFormula_zero_coord, axialFormula_one_coord, Real.cos_add, Real.sin_add]
    ring
  · simp only [axialFormula_zero_coord, axialFormula_one_coord, Real.cos_add, Real.sin_add]
    ring
  · simp only [axialFormula_two_coord]

theorem axialFormula_map_add (θ : ℝ) (x y : Space) :
    axialRotationFormula θ (x + y) = axialRotationFormula θ x + axialRotationFormula θ y := by
  apply space_ext
  · simp only [axialFormula_zero_coord, PiLp.add_apply]
    ring
  · simp only [axialFormula_one_coord, PiLp.add_apply]
    ring
  · simp only [axialFormula_two_coord, PiLp.add_apply]

theorem axialFormula_neg_self (θ : ℝ) (y : Space) :
    axialRotationFormula (-θ) (axialRotationFormula θ y) = y := by
  rw [← axialFormula_add, neg_add_cancel, rot_zero]

theorem axialFormula_self_neg (θ : ℝ) (y : Space) :
    axialRotationFormula θ (axialRotationFormula (-θ) y) = y := by
  rw [← axialFormula_add, add_neg_cancel, rot_zero]

def axialFormulaLinear (θ : ℝ) : Space →ₗ[ℝ] Space where
  toFun := axialRotationFormula θ
  map_add' := axialFormula_map_add θ
  map_smul' := axialFormula_map_smul θ

def axialFormulaEquiv (θ : ℝ) : Space ≃ₗᵢ[ℝ] Space where
  toLinearEquiv :=
    { axialFormulaLinear θ with
      invFun := axialRotationFormula (-θ)
      left_inv := axialFormula_neg_self θ
      right_inv := axialFormula_self_neg θ }
  norm_map' := axialFormula_norm θ

theorem axialRotation_eq_formula (θ : ℝ) (y : Space) :
    axialRotation θ y = axialRotationFormula θ y := by
  have h : ∃ E : Space ≃ₗᵢ[ℝ] Space, ∀ y, E y = axialRotationFormula θ y :=
    ⟨axialFormulaEquiv θ, fun _ => rfl⟩
  unfold axialRotation
  rw [dite_eq_left h]
  exact h.choose_spec y

def axialCosPart (y : Space) : Space :=
  EuclideanSpace.single 0 (y 0) + EuclideanSpace.single 1 (y 1)

def axialSinPart (y : Space) : Space :=
  EuclideanSpace.single 0 (-(y 1)) + EuclideanSpace.single 1 (y 0)

theorem axialFormula_split (θ : ℝ) (y : Space) :
    axialRotationFormula θ y = (Real.cos θ • axialCosPart y + Real.sin θ • axialSinPart y)
      + EuclideanSpace.single 2 (y 2) := by
  apply space_ext
  · simp [axialFormula_zero_coord, axialCosPart, axialSinPart]
    ring
  · simp [axialFormula_one_coord, axialCosPart, axialSinPart]
    ring
  · simp [axialFormula_two_coord, axialCosPart, axialSinPart]

theorem axialRotation_hasDerivAt (θ : ℝ) (y : Space) :
    HasDerivAt (fun θ' => axialRotation θ' y) (axialTurn (axialRotation θ y)) θ := by
  have hfun : (fun θ' => axialRotation θ' y) = fun θ' =>
      (Real.cos θ' • axialCosPart y + Real.sin θ' • axialSinPart y)
        + EuclideanSpace.single 2 (y 2) := by
    funext θ'
    rw [axialRotation_eq_formula, axialFormula_split]
  rw [hfun]
  have hd := (((Real.hasDerivAt_cos θ).smul_const (axialCosPart y)).add
    ((Real.hasDerivAt_sin θ).smul_const (axialSinPart y))).add_const
      (EuclideanSpace.single 2 (y 2))
  refine hd.congr_deriv ?_
  rw [axialRotation_eq_formula]
  apply space_ext
  · simp [turn_zero_coord, axialFormula_one_coord, axialCosPart, axialSinPart]
    ring
  · simp [turn_one_coord, axialFormula_zero_coord, axialCosPart, axialSinPart]
    ring
  · simp [turn_two_coord, axialCosPart, axialSinPart]

end Axial

end FracInternal

open FracInternal.Axial in
theorem axialRotationSpec : AxialRotationSpec := by
  refine ⟨axialRotation_eq_formula, ?_, ?_, ?_, ?_, axialRotation_hasDerivAt⟩
  · ext y
    rw [axialRotation_eq_formula, rot_zero]
    rfl
  · intro θ θ' y
    simp only [axialRotation_eq_formula, axialFormula_add]
  · intro θ
    refine LinearIsometryEquiv.ext fun y => ?_
    rw [LinearIsometryEquiv.symm_apply_eq, axialRotation_eq_formula, axialRotation_eq_formula,
      axialFormula_self_neg]
  · intro y
    exact continuous_iff_continuousAt.2 fun θ => (axialRotation_hasDerivAt θ y).continuousAt

end Breakdown

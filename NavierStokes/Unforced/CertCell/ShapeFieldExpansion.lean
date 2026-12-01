/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeFieldSecondDerivFlip
public import NavierStokes.Unforced.CertCell.ShapeKeyRotation
public import NavierStokes.Unforced.CertCell.ShapeKeyTime
public import NavierStokes.Unforced.CertCell.ShapeModeOrthogonal
public import NavierStokes.Unforced.Cert.CoerciveRotation
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.GivenShape
import PDE.Analysis.Complex.Numbers

/-!
# The second derivative of a shape field is a finite sum of its modes; the expansion closed

The second derivative of a field defined from shape data is a finite sum, over a symmetric set of
harmonics, of the real parts of its modes. The main result is
`Breakdown.CertCell.GivenShape.fieldHarmonicExpansion_of_spans`: if the field and its gradient have
such expansions, then `FieldHarmonicExpansion` holds, that is `Bridge.IsHarmonicExpansion S
(shapeInfoField P D) (shapeHess P D)`. The part for the second derivative is
`Breakdown.CertCell.GivenShape.Internal.SecondDerivExpand.secondDerivSpan`.
`Breakdown.CertCell.GivenShape.fieldHarmonicExpansion_closed` supplies the two expansions.

## Motivation

The statement that a field defined from shape data has a finite expansion in harmonics
(`FieldHarmonicExpansion`) has three parts: for the field, for its gradient and for its
second derivative. This module proves the third part and assembles the statement. It
serves the given field of the cell layer (question `unforced`).

## The idea

If `f(F x) = V(g x)` for linear isomorphisms `F` of space and `V` of the values, then the
second derivative of `f` at `F y` in the directions `F a`, `F b` is `V` applied to the
second derivative of `g` at `y` in the directions `a`, `b`. Applied to the shift and
rotation rule of a key vector, this shows that the second derivative of a key vector at
time `σ + τ` and at rotated arguments is the second derivative at `(σ, y)`, rotated and
multiplied by the phase `e^{i(2π ν τ + k φ)}`. `shapeHess` is the sum over the keys of the
real parts of these second derivatives, so, rotated back, it is a finite trigonometric
polynomial in `(τ, φ)`, and the computation for the field applies: its value is the sum
over a symmetric finite set of harmonics of the real parts of its modes.

## Main results

* **all** `Breakdown.CertCell.GivenShape.fieldHarmonicExpansion_of_spans`: if for all valid
  `P`, `D` and every finite symmetric set `S` that contains the harmonics of `D` the field
  and its gradient are the sums over `S` of the real parts of their modes, then
  `FieldHarmonicExpansion`: under the same conditions
  `Bridge.IsHarmonicExpansion S (shapeInfoField P D) (shapeHess P D)`.
* **all** `Breakdown.CertCell.GivenShape.Internal.SecondDerivExpand.secondDerivSpan`: for
  valid time field data `D` and such a set `S`,
  `shapeHess P D σ y (e_j) (e_l)` has component `i` equal to the sum over `β ∈ S` of the
  real parts of `modeSecondDeriv β (shapeHess P D) σ y (i, j, l)`.
* **all** `Breakdown.CertCell.GivenShape.Internal.SecondDerivExpand.keySecondDeriv_shift_rot`:
  for a key of valid data, `keyHess` at time `σ + τ` and at arguments rotated by `φ` is
  `phaseRotVec` of the angle of the key applied to `keyHess` at `σ` and the original
  arguments.

The other 16 public declarations are steps: the phase and rotation as a linear
isomorphism, its action on real parts, and the integrand of the mode of the second
derivative.

## Relations

The module uses `Breakdown.CertCell.GivenShape.Internal.SecondDerivFlip.secondDeriv_of_equiv_conj`
of `NavierStokes.Unforced.CertCell.ShapeFieldSecondDerivFlip`, the rotation and time shift
rules of the key vectors, and the modes of a finite sum of waves from
`NavierStokes.Unforced.CertCell.ShapeModeOrthogonal`. The
statement is defined in `NavierStokes.Unforced.CertCell.ShapeStatements`. The first theorem
is used by `NavierStokes.Unforced.CertCell.CellLayerJunctions`, with the spans of
`NavierStokes.Unforced.CertCell.ShapeFieldExpandGrad` as input.

## What stays open

The expansions of the field and of its gradient are hypotheses of the first theorem; the
module named above proves them.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

namespace Internal

namespace SecondDerivExpand

theorem phaseRotVec_inv (θ φ : ℝ) (w : Fin 3 → ℂ) : twistVec (-θ) (-φ) (twistVec θ φ w) = w := by
  have hE : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h1 := Complex.cos_sq_add_sin_sq (φ : ℂ)
  funext i
  fin_cases i <;> simp [twistVec, rotateVec, Real.cos_neg, Real.sin_neg]
  · linear_combination (Complex.cos (φ : ℂ) ^ 2 + Complex.sin (φ : ℂ) ^ 2) * w 0 * hE + w 0 * h1
  · linear_combination (Complex.cos (φ : ℂ) ^ 2 + Complex.sin (φ : ℂ) ^ 2) * w 1 * hE + w 1 * h1
  · linear_combination w 2 * hE

def phaseRotEquiv (θ φ : ℝ) : (Fin 3 → ℂ) ≃L[ℝ] (Fin 3 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := twistVec θ φ
      invFun := twistVec (-θ) (-φ)
      map_add' := fun x z => by
        funext i
        fin_cases i <;> simp [twistVec, rotateVec] <;> ring
      map_smul' := fun c x => by
        funext i
        fin_cases i <;> simp [twistVec, rotateVec] <;> ring
      left_inv := fun x => phaseRotVec_inv θ φ x
      right_inv := fun x => by
        have h := phaseRotVec_inv (-θ) (-φ) x
        simp only [neg_neg] at h
        exact h }

theorem phaseRotEquiv_apply (θ φ : ℝ) (w : Fin 3 → ℂ) : phaseRotEquiv θ φ w = twistVec θ φ w := rfl

def rotEquiv (φ : ℝ) : Space ≃L[ℝ] Space := (Coercive.RotationInternal.axialRotEquiv φ).toContinuousLinearEquiv

theorem rotEquiv_apply (φ : ℝ) (y : Space) : rotEquiv φ y = axialRot φ y := rfl

def keyAngle (m : ℕ) (κ : FieldKey) (τ φ : ℝ) : ℝ :=
  2 * Real.pi * ((labelHarmonic m κ.label).1 : ℝ) * τ + ((labelHarmonic m κ.label).2 : ℝ) * φ

theorem keyVector_shift_rot (P : ShapeParams) (D : TimeFieldData) (hD : IsTimeFieldData D) {κ : FieldKey}
    (hκ : κ ∈ D.keys) (σ τ φ : ℝ) (x : Space) :
    keyVector P κ (D.amp κ) (σ + τ) (rotEquiv φ x) =
      phaseRotEquiv (keyAngle P.azimuthOrder κ τ φ) φ (keyVector P κ (D.amp κ) σ x) := by
  rw [rotEquiv_apply, keyRotation P D κ (σ + τ) φ x hD hκ, keyTimeShift_holds P κ (D.amp κ) σ τ x,
    phaseRotEquiv_apply]
  have hx : Complex.exp (((keyAngle P.azimuthOrder κ τ φ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((labelAzimuth P.azimuthOrder κ.label : ℝ) * φ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((2 * Real.pi * (labelTime κ.label : ℝ) * τ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [keyAngle, labelHarmonic]
    push_cast
    ring
  funext i
  simp only [twistVec, hx]
  fin_cases i <;> simp [rotateVec] <;> ring

/-- The second derivative `keyHess` of a key vector at time `σ + τ` and at arguments rotated by `φ`
is the one at `σ`, rotated and multiplied by a phase. For a key `κ` of valid time field data `D`,
`keyHess P κ (D.amp κ) (σ + τ) (axialRot φ y) (axialRot φ a) (axialRot φ b) = twistVec (keyAngle
P.azimuthOrder κ τ φ) φ (keyHess P κ (D.amp κ) σ y a b)`. Here `twistVec θ φ w` is `exp(i θ)` times
`rotateVec φ w`. -/
theorem keySecondDeriv_shift_rot (P : ShapeParams) (D : TimeFieldData) (hD : IsTimeFieldData D) {κ : FieldKey}
    (hκ : κ ∈ D.keys) (σ τ φ : ℝ) (y a b : Space) :
    keyHess P κ (D.amp κ) (σ + τ) (axialRot φ y) (axialRot φ a) (axialRot φ b) =
      twistVec (keyAngle P.azimuthOrder κ τ φ) φ (keyHess P κ (D.amp κ) σ y a b) :=
  SecondDerivFlip.secondDeriv_of_equiv_conj (rotEquiv φ) (phaseRotEquiv (keyAngle P.azimuthOrder κ τ φ) φ) _ _
    (keyVector_shift_rot P D hD hκ σ τ φ) y a b

theorem rot_realPart (θ φ : ℝ) (w : Fin 3 → ℂ) (i : Fin 3) :
    axialRot (-φ) (realPartVec (twistVec θ φ w)) i = (Complex.exp ((θ : ℂ) * Complex.I) * w i).re := by
  have h1 := Real.cos_sq_add_sin_sq φ
  fin_cases i
  · show axialRot (-φ) (realPartVec (twistVec θ φ w)) 0 = (Complex.exp ((θ : ℂ) * Complex.I) * w 0).re
    rw [rot_coord0, realPartVec_apply, realPartVec_apply]
    simp [twistVec, rotateVec, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    linear_combination (Real.cos θ * (w 0).re - Real.sin θ * (w 0).im) * h1
  · show axialRot (-φ) (realPartVec (twistVec θ φ w)) 1 = (Complex.exp ((θ : ℂ) * Complex.I) * w 1).re
    rw [rot_coord1, realPartVec_apply, realPartVec_apply]
    simp [twistVec, rotateVec, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    linear_combination (Real.cos θ * (w 1).re - Real.sin θ * (w 1).im) * h1
  · show axialRot (-φ) (realPartVec (twistVec θ φ w)) 2 = (Complex.exp ((θ : ℂ) * Complex.I) * w 2).re
    rw [rot_coord2, realPartVec_apply]
    simp [twistVec, rotateVec]

theorem shapeSecondDeriv_apply (P : ShapeParams) (D : TimeFieldData) (σ : ℝ) (y a b : Space) :
    shapeHess P D σ y a b = ∑ κ ∈ D.keys, realPartVec (keyHess P κ (D.amp κ) σ y a b) := by
  simp [shapeHess]

theorem axialRot_sum {α : Type*} (φ : ℝ) (s : Finset α) (v : α → Space) :
    axialRot φ (∑ a ∈ s, v a) = ∑ a ∈ s, axialRot φ (v a) := by
  simp only [← rotEquiv_apply, map_sum]

/-- The second derivative of a shape field, shifted in time and rotated back, is a finite sum of
plane waves. For valid time field data `D`, the component `i` of `axialRot (-φ)` applied to
`shapeHess P D (σ + τ)` at the rotated point and the rotated unit vectors `e_j`, `e_l` is the sum
over the keys `κ` of the real parts of `e^{i(2π ν τ + k φ)}` times the component `i` of
`keyHess P κ (D.amp κ) σ y e_j e_l`, where `(ν, k) = labelHarmonic P.azimuthOrder κ.label`. The
proof writes `shapeHess` as a sum over the keys (`shapeSecondDeriv_apply`) and applies
`keySecondDeriv_shift_rot` and `rot_realPart` to each key. -/
theorem secondDeriv_integrand (P : ShapeParams) (D : TimeFieldData) (hD : IsTimeFieldData D) (σ : ℝ) (y : Space)
    (τ φ : ℝ) (ijl : Fin 3 × Fin 3 × Fin 3) :
    axialRot (-φ) (shapeHess P D (σ + τ) (axialRot φ y) (axialRot φ (unitVector ijl.2.1))
      (axialRot φ (unitVector ijl.2.2))) ijl.1 = ∑ κ ∈ D.keys,
      (Complex.exp (((2 * Real.pi * (((labelHarmonic P.azimuthOrder κ.label).1) : ℝ) * τ +
        (((labelHarmonic P.azimuthOrder κ.label).2) : ℝ) * φ : ℝ) : ℂ) * Complex.I) *
        keyHess P κ (D.amp κ) σ y (unitVector ijl.2.1) (unitVector ijl.2.2) ijl.1).re := by
  rw [shapeSecondDeriv_apply, axialRot_sum, sum_component]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  rw [keySecondDeriv_shift_rot P D hD hκ, rot_realPart]
  rfl

/-- The second derivative of a shape field is the sum over `S` of the real parts of its modes. For
valid time field data `D` and a finite set `S` that contains `harmonicsOf P.azimuthOrder D` and is
closed under negation, the component `i` of `shapeHess P D σ y (e_j) (e_l)` equals `∑ β ∈ S, Re
(modeSecondDeriv β (shapeHess P D) σ y (i, j, l))`. The proof computes each mode from the plane wave
form `secondDeriv_integrand` by `modeSecondDeriv_of_waveSum`: a key contributes half of `keyHess` at
its harmonic and half of the conjugate at the opposite harmonic, and both harmonics lie in `S`. -/
theorem secondDerivSpan (P : ShapeParams) (D : TimeFieldData) (S : Finset (ℤ × ℤ)) (hD : IsTimeFieldData D)
    (hS : harmonicsOf P.azimuthOrder D ⊆ S) (hSy : ∀ β ∈ S, -β ∈ S) (σ : ℝ) (y : Space) (i j l : Fin 3) :
    shapeHess P D σ y (unitVector j) (unitVector l) i =
      ∑ β ∈ S, (modeSecondDeriv β (shapeHess P D) σ y (i, j, l)).re := by
  have hM : ∀ β, modeSecondDeriv β (shapeHess P D) σ y (i, j, l) = ∑ κ ∈ D.keys,
      ((if β = labelHarmonic P.azimuthOrder κ.label then
          keyHess P κ (D.amp κ) σ y (unitVector j) (unitVector l) i / 2 else 0) +
        (if β = -labelHarmonic P.azimuthOrder κ.label then
          starRingEnd ℂ (keyHess P κ (D.amp κ) σ y (unitVector j) (unitVector l) i) / 2 else 0)) :=
    fun β => congrFun (modeSecondDeriv_of_waveSum D.keys (fun κ => labelHarmonic P.azimuthOrder κ.label)
      (fun κ ijl => keyHess P κ (D.amp κ) σ y (unitVector ijl.2.1) (unitVector ijl.2.2) ijl.1)
      (shapeHess P D) σ y (secondDeriv_integrand P D hD σ y) β) (i, j, l)
  simp only [hM, Complex.re_sum]
  rw [Finset.sum_comm, shapeSecondDeriv_apply, sum_component]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  have hν : labelHarmonic P.azimuthOrder κ.label ∈ S := hS (Finset.mem_image_of_mem _ hκ)
  have hν' := hSy _ hν
  simp only [Complex.add_re, Finset.sum_add_distrib, apply_ite Complex.re, Complex.zero_re,
    Finset.sum_ite_eq', ite_eq_left hν, ite_eq_left hν', realPartVec_apply]
  exact (re_half_add_conj_half _).symm

end SecondDerivExpand

end Internal

/-- Expansions of a shape field and of its gradient give the full harmonic expansion. If for all
valid `P`, `D` and every finite symmetric set `S` that contains the harmonics of `D` the field
`shapeInfoField P D` and its gradient are the sums over `S` of the real parts of their modes, then
`FieldHarmonicExpansion` holds: `Bridge.IsHarmonicExpansion S (shapeInfoField P D) (shapeHess P D)`
under the same conditions. The proof takes the two expansions from the hypothesis and adds the one
for the second derivative, `secondDerivSpan`. -/
theorem fieldHarmonicExpansion_of_spans
    (hF : ∀ (P : ShapeParams) (D : TimeFieldData) (S : Finset (ℤ × ℤ)), IsShapeParams P → IsTimeFieldData D →
      harmonicsOf P.azimuthOrder D ⊆ S → (∀ β ∈ S, -β ∈ S) →
        (∀ σ y i, shapeInfoField P D σ y i = ∑ β ∈ S, (modeVel β (shapeInfoField P D) σ y i).re) ∧
        ∀ σ y i j, fderiv ℝ (shapeInfoField P D σ) y (unitVector j) i =
          ∑ β ∈ S, (modeGrad β (gradField (shapeInfoField P D)) σ y (i, j)).re) :
    FieldHarmonicExpansion := by
  intro P D S hP hD hS hSy
  obtain ⟨hf, hg⟩ := hF P D S hP hD hS hSy
  exact ⟨hSy, hf, hg, fun σ y i j l => Internal.SecondDerivExpand.secondDerivSpan P D S hD hS hSy σ y i j l⟩

end GivenShape

end CertCell

end Breakdown

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exact radial stress identities

Lemma 4.3: integrating (4.9) with the cumulative integrals (4.15) gives the formulas (4.16) for
`Q_s` and `N_s`. The profiles and their parameter derivatives enter as independent radial
functions, together with the radial derivative identities the proof uses. Nothing about the
candidate profiles themselves is assumed.

## Main definitions

* `AngularMomentData`, `AxialMomentData`: the differential and initial data of the two
  integrated identities.
* `angularPrimitive`, `axialPrimitive`: the right sides of (4.16).

## Main results

* `angular_integrated_lag`: the angular formula of (4.16).
* `axial_integrated_lag`: the axial formula of (4.16).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 4.3: the integrals (4.15) and the formulas (4.16).
-/

public section

noncomputable section

namespace NavierStokes.StressAlgebra

open MeasureTheory Set

/-- The axial length exponent `D = 1/2 - h` of (4.1). -/
@[expose] def axialExponent (h : ℝ) : ℝ := 1 / 2 - h

/-- The growth exponent `A = 1/2 + h` of (4.1). -/
@[expose] def velocityExponent (h : ℝ) : ℝ := 1 / 2 + h

/-- The coordinate factor `d = 1 - η²`. -/
@[expose] def coordinateFactor (η : ℝ) : ℝ := 1 - η ^ 2

/-- `H S_q`, with radial derivatives written explicitly instead of logarithms. -/
@[expose] def angularSource (h η x W U H Hx Hη : ℝ) : ℝ :=
  -W * x * Hx - h * (1 - 2 * η * U) * H -
    (axialExponent h * η + coordinateFactor η * U) * Hη

/-- `S_n`, with `dot U = x U_x` and `dot P = x P_x`. -/
@[expose] def axialSource (h η x W U Ux Uη P Px Pη : ℝ) : ℝ :=
  -W * x * Ux - velocityExponent h * (1 - 2 * η * U) * U -
    (axialExponent h * η + coordinateFactor η * U) * Uη -
    coordinateFactor η * Pη + 4 * velocityExponent h * η * P + 2 * η * x * Px

/-- The numerator of the angular formula in (4.16), times `X H`. -/
def angularPrimitive (h η : ℝ) (W H I Iη J Jη : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(x * W x * H x) + (1 - h) * I x - axialExponent h * η * Iη x -
    coordinateFactor η * Jη x + 2 * (h - axialExponent h) * η * J x

/-- The axial formula in (4.16), times `X`. -/
def axialPrimitive (h η : ℝ) (W U M Mη S Sη P Pη : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(x * W x * U x) + axialExponent h * (M x - η * Mη x) +
    4 * h * η * S x - coordinateFactor η * Sη x +
    x * (4 * velocityExponent h * η * P x - coordinateFactor η * Pη x)

/-- Data for the angular integrated identity on a specified closed radial interval.
The fields are differential and initial conditions, not an assumed integral identity. -/
structure AngularMomentData (h η X : ℝ) where
  /-- The radial transport coefficient `W`. -/
  W : ℝ → ℝ
  /-- The radial derivative of `W`. -/
  Wx : ℝ → ℝ
  /-- The angular profile `H`. -/
  H : ℝ → ℝ
  /-- The radial derivative of `H`. -/
  Hx : ℝ → ℝ
  /-- The parameter derivative of `H`. -/
  Hη : ℝ → ℝ
  /-- The axial profile `U`. -/
  U : ℝ → ℝ
  /-- The parameter derivative of `U`. -/
  Uη : ℝ → ℝ
  /-- The cumulative integral of `H` from `0`. -/
  I : ℝ → ℝ
  /-- The cumulative integral of `Hη` from `0`. -/
  Iη : ℝ → ℝ
  /-- The cumulative integral of `U H` from `0`. -/
  J : ℝ → ℝ
  /-- The cumulative integral of the parameter derivative of `U H` from `0`. -/
  Jη : ℝ → ℝ
  /-- The radial transport coefficient has derivative `Wx` on the unordered integration
  interval. -/
  W_deriv : ∀ x ∈ uIcc 0 X, HasDerivAt W (Wx x) x
  /-- The angular profile has derivative `Hx` on the unordered integration interval. -/
  H_deriv : ∀ x ∈ uIcc 0 X, HasDerivAt H (Hx x) x
  /-- The angular primitive has derivative `H` on the unordered integration interval. -/
  I_deriv : ∀ x ∈ uIcc 0 X, HasDerivAt I (H x) x
  /-- The parameter primitive has derivative `Hη` on the unordered integration interval. -/
  Iη_deriv : ∀ x ∈ uIcc 0 X, HasDerivAt Iη (Hη x) x
  /-- The mixed primitive has derivative `U H` on the unordered integration interval. -/
  J_deriv : ∀ x ∈ uIcc 0 X, HasDerivAt J (U x * H x) x
  /-- The parameter mixed primitive has derivative `Uη H + U Hη` on the integration interval. -/
  Jη_deriv : ∀ x ∈ uIcc 0 X, HasDerivAt Jη (Uη x * H x + U x * Hη x) x
  /-- The radial transport coefficient satisfies the axial mass-balance identity. -/
  W_balance : ∀ x ∈ uIcc 0 X,
    W x + x * Wx x = 1 - 2 * axialExponent h * η * U x - coordinateFactor η * Uη x
  /-- The angular primitive vanishes at the axis. -/
  I_zero : I 0 = 0
  /-- The angular parameter primitive vanishes at the axis. -/
  Iη_zero : Iη 0 = 0
  /-- The mixed primitive vanishes at the axis. -/
  J_zero : J 0 = 0
  /-- The mixed parameter primitive vanishes at the axis. -/
  Jη_zero : Jη 0 = 0

/-- Differential and initial data required for the axial integrated identity. -/
structure AxialMomentData (h η X : ℝ) where
  /-- The radial transport coefficient `W`. -/
  W : ℝ → ℝ
  /-- The radial derivative of `W`. -/
  Wx : ℝ → ℝ
  /-- The axial profile `U`. -/
  U : ℝ → ℝ
  /-- The radial derivative of `U`. -/
  Ux : ℝ → ℝ
  /-- The parameter derivative of `U`. -/
  Uη : ℝ → ℝ
  /-- The swirl profile `E`. -/
  E : ℝ → ℝ
  /-- The parameter derivative of `E`. -/
  Eη : ℝ → ℝ
  /-- The pressure profile `P`. -/
  P : ℝ → ℝ
  /-- The radial derivative of `P`. -/
  Px : ℝ → ℝ
  /-- The parameter derivative of `P`. -/
  Pη : ℝ → ℝ
  /-- The radial derivative of `Pη`. -/
  Pηx : ℝ → ℝ
  /-- The cumulative integral of `U` from `0`. -/
  M : ℝ → ℝ
  /-- The cumulative integral of `Uη` from `0`. -/
  Mη : ℝ → ℝ
  /-- The cumulative integral of `U² - E²/2` from `0`. -/
  S : ℝ → ℝ
  /-- The cumulative integral of the parameter derivative of `U² - E²/2` from `0`. -/
  Sη : ℝ → ℝ
  /-- The radial transport coefficient has derivative `Wx` on the unordered integration
  interval. -/
  W_deriv : ∀ x ∈ uIcc 0 X, HasDerivAt W (Wx x) x
  /-- The axial profile has derivative `Ux` on the unordered integration interval. -/
  U_deriv : ∀ x ∈ uIcc 0 X, HasDerivAt U (Ux x) x
  /-- The axial mass primitive has derivative `U` on the unordered integration interval. -/
  M_deriv : ∀ x ∈ uIcc 0 X, HasDerivAt M (U x) x
  /-- The parameter mass primitive has derivative `Uη` on the integration interval. -/
  Mη_deriv : ∀ x ∈ uIcc 0 X, HasDerivAt Mη (Uη x) x
  /-- The stress primitive has derivative `U² - E²/2` on the unordered integration interval. -/
  S_deriv : ∀ x ∈ uIcc 0 X, HasDerivAt S (U x ^ 2 - E x ^ 2 / 2) x
  /-- The parameter stress primitive has derivative `2 U Uη - E Eη` on the interval. -/
  Sη_deriv : ∀ x ∈ uIcc 0 X, HasDerivAt Sη (2 * U x * Uη x - E x * Eη x) x
  /-- The pressure has derivative `Px` on the unordered integration interval. -/
  P_deriv : ∀ x ∈ uIcc 0 X, HasDerivAt P (Px x) x
  /-- The parameter pressure derivative has radial derivative `Pηx` on the interval. -/
  Pη_deriv : ∀ x ∈ uIcc 0 X, HasDerivAt Pη (Pηx x) x
  /-- The radial transport coefficient satisfies the axial mass-balance identity. -/
  W_balance : ∀ x ∈ uIcc 0 X,
    W x + x * Wx x = 1 - 2 * axialExponent h * η * U x - coordinateFactor η * Uη x
  /-- On the integration interval, `x * Px = E²/2`. -/
  pressure_balance : ∀ x ∈ uIcc 0 X, x * Px x = E x ^ 2 / 2
  /-- The parameter derivative of the radial pressure balance is satisfied. -/
  pressure_η_balance : ∀ x ∈ uIcc 0 X, x * Pηx x = E x * Eη x
  /-- The axial mass primitive vanishes at the axis. -/
  M_zero : M 0 = 0
  /-- The parameter mass primitive vanishes at the axis. -/
  Mη_zero : Mη 0 = 0
  /-- The stress primitive vanishes at the axis. -/
  S_zero : S 0 = 0
  /-- The parameter stress primitive vanishes at the axis. -/
  Sη_zero : Sη 0 = 0

/-- The angular formula of (4.16).
The left side is the regular primitive definition of `Q_s`. -/
theorem angular_integrated_lag
    {h η X : ℝ} (p : AngularMomentData h η X) (hX : X ≠ 0) (hH : p.H X ≠ 0)
    (hint : IntervalIntegrable
      (fun x ↦ angularSource h η x (p.W x) (p.U x) (p.H x) (p.Hx x) (p.Hη x))
      volume 0 X) :
    intervalIntegral
      (fun x ↦ angularSource h η x (p.W x) (p.U x) (p.H x) (p.Hx x) (p.Hη x))
      0 X volume / (X * p.H X) =
      -p.W X + ((1 - h) * p.I X - axialExponent h * η * p.Iη X -
        coordinateFactor η * p.Jη X + 2 * (h - axialExponent h) * η * p.J X) /
          (X * p.H X) := by
  have hd : ∀ x ∈ uIcc 0 X,
      HasDerivAt (angularPrimitive h η p.W p.H p.I p.Iη p.J p.Jη)
        (angularSource h η x (p.W x) (p.U x) (p.H x) (p.Hx x) (p.Hη x)) x := by
    intro x hx
    have hd := (((((hasDerivAt_id x).mul (p.W_deriv x hx)).mul (p.H_deriv x hx)).neg.add
      ((p.I_deriv x hx).const_mul (1 - h))).sub
        ((p.Iη_deriv x hx).const_mul (axialExponent h * η))).sub
          ((p.Jη_deriv x hx).const_mul (coordinateFactor η))
    refine (hd.add ((p.J_deriv x hx).const_mul (2 * (h - axialExponent h) * η))).congr_deriv ?_
    simp only [Pi.mul_apply, id_eq, angularSource]
    linear_combination -p.H x * p.W_balance x hx
  have hzero : angularPrimitive h η p.W p.H p.I p.Iη p.J p.Jη 0 = 0 := by
    simp [angularPrimitive, p.I_zero, p.Iη_zero, p.J_zero, p.Jη_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, hzero, sub_zero]
  unfold angularPrimitive
  field_simp; ring

/-- The axial formula of (4.16).
The left side is the regular primitive definition of `N_s`. -/
theorem axial_integrated_lag
    {h η X : ℝ} (p : AxialMomentData h η X) (hX : X ≠ 0)
    (hint : IntervalIntegrable
      (fun x ↦ axialSource h η x (p.W x) (p.U x) (p.Ux x) (p.Uη x)
        (p.P x) (p.Px x) (p.Pη x)) volume 0 X) :
    intervalIntegral
      (fun x ↦ axialSource h η x (p.W x) (p.U x) (p.Ux x) (p.Uη x)
        (p.P x) (p.Px x) (p.Pη x)) 0 X volume / X =
      -p.W X * p.U X + axialExponent h * (p.M X - η * p.Mη X) / X +
        (4 * h * η * p.S X - coordinateFactor η * p.Sη X) / X +
        4 * velocityExponent h * η * p.P X - coordinateFactor η * p.Pη X := by
  have hd : ∀ x ∈ uIcc 0 X,
      HasDerivAt (axialPrimitive h η p.W p.U p.M p.Mη p.S p.Sη p.P p.Pη)
        (axialSource h η x (p.W x) (p.U x) (p.Ux x) (p.Uη x) (p.P x) (p.Px x) (p.Pη x)) x := by
    intro x hx
    have hd := (((((hasDerivAt_id x).mul (p.W_deriv x hx)).mul (p.U_deriv x hx)).neg.add
      (((p.M_deriv x hx).sub ((p.Mη_deriv x hx).const_mul η)).const_mul (axialExponent h))).add
        ((p.S_deriv x hx).const_mul (4 * h * η))).sub
          ((p.Sη_deriv x hx).const_mul (coordinateFactor η))
    refine (hd.add ((hasDerivAt_id x).mul
      (((p.P_deriv x hx).const_mul (4 * velocityExponent h * η)).sub
        ((p.Pη_deriv x hx).const_mul (coordinateFactor η))))).congr_deriv ?_
    have hW := p.W_balance x hx
    simp only [Pi.mul_apply, Pi.sub_apply, id_eq, axialSource]
    simp only [axialExponent, velocityExponent, coordinateFactor] at hW ⊢
    linear_combination -p.U x * hW + (4 * h * η) * p.pressure_balance x hx -
      (1 - η ^ 2) * p.pressure_η_balance x hx
  have hzero : axialPrimitive h η p.W p.U p.M p.Mη p.S p.Sη p.P p.Pη 0 = 0 := by
    simp [axialPrimitive, p.M_zero, p.Mη_zero, p.S_zero, p.Sη_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, hzero, sub_zero]
  unfold axialPrimitive
  field_simp; ring

end NavierStokes.StressAlgebra

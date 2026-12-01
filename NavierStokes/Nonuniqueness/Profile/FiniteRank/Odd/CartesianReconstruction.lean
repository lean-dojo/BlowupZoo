/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Candidate
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.CartesianReconstruction
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Cartesian reconstruction of the odd finite-rank fields

The odd spherical meridional modes use the exact angular polynomials of the odd eigenfunction
candidate, and the swirl modes the Chebyshev polynomials `U_{2l+1}` of the second kind, so no
angular coordinate singularity appears. The radial factors are the physical factors of the
layout. The polar overwrite and the physical balance `r F' + 2F + μG = 0` make each meridional
mode divergence free away from the origin, including on the symmetry axis, and each swirl mode
is divergence free by symmetry. The Cartesian field equals the spherical-frame evaluation at
every positive radius. At the origin only the first column contributes, with the constant axial
value `(∑ₘ aₘ₀) e₃`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.FDeriv.Spherical Polynomial
open PDE.CoordinateSystems.Spherical (meridionalField_point azimuthalField_point)
open NavierStokes.SpectralProfile.Eigenpair (angularPolynomial angularPolynomial_eval_cos
  angularPolynomial_derivative_eval_cos angularPolynomial_equation angularPolynomial_first
  angularEigenvalue scalarAngularBasis polarAngularBasis evenSineMode physicalRadialMode
  hasDerivAt_physicalRadialMode)
open scoped BigOperators

namespace OddCoefficients

open PDE

variable {M L : ℕ} (B : OddCoefficients M L)

/-- One odd spherical meridional mode of the finite coefficient field. -/
def cartesianMeridionalMode (l : Fin L) : ℝ^3 → ℝ^3 :=
  meridionalField
    (physicalOddRadialMode B.scale l (fun m ↦ B.radial m l))
    (physicalOddRadialMode B.scale l (oddPolarCoefficients (fun m ↦ B.radial m l) l))
    (fun c ↦ (angularPolynomial L l).eval c)
    (fun c ↦ (angularPolynomial L l).derivative.eval c)

/-- One swirl mode in Cartesian polynomial form. -/
def cartesianAzimuthalMode (l : Fin L) : ℝ^3 → ℝ^3 :=
  azimuthalField (physicalOddRadialMode B.scale vanishingCosineBranch (fun m ↦ B.swirl m l))
    (fun c ↦ (Chebyshev.U ℝ (2 * (l.val : ℤ) + 1)).eval c)

/-- The finite field as a Cartesian field, with its exact polar overwrite.
Only the Euclidean radius is divided by; the symmetry axis is retained. -/
def cartesianVelocity (x : ℝ^3) : ℝ^3 :=
  ∑ l : Fin L, (B.cartesianMeridionalMode l x + B.cartesianAzimuthalMode l x)

/-- The polynomial meridional reconstruction agrees with the angular evaluators. -/
theorem cartesianMeridionalMode_point (l : Fin L) {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.cartesianMeridionalMode l (PDE.CoordinateSystems.Spherical.point r θ φ) =
      (physicalOddRadialMode B.scale l (fun m ↦ B.radial m l) r *
        scalarAngularBasis L l θ) • PDE.CoordinateSystems.Spherical.radialFrame θ φ +
      (physicalOddRadialMode B.scale l (oddPolarCoefficients (fun m ↦ B.radial m l) l) r *
        polarAngularBasis L l θ) • PDE.CoordinateSystems.Spherical.polarFrame θ φ := by
  rw [cartesianMeridionalMode, meridionalField_point hr, angularPolynomial_eval_cos,
    mul_assoc, angularPolynomial_derivative_eval_cos]

/-- The polynomial swirl reconstruction agrees with the angular sine mode. -/
theorem cartesianAzimuthalMode_point (l : Fin L) {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.cartesianAzimuthalMode l (PDE.CoordinateSystems.Spherical.point r θ φ) =
      (physicalOddRadialMode B.scale vanishingCosineBranch (fun m ↦ B.swirl m l) r *
        evenSineMode l θ) • PDE.CoordinateSystems.Spherical.azimuthalFrame φ := by
  rw [cartesianAzimuthalMode, azimuthalField_point hr, mul_assoc, Chebyshev.U_real_cos]
  congr 3
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one,
    mul_eq_mul_right_iff]
  left
  ring

/-- The Cartesian field is the spherical velocity expressed in its frame, including the angular
conversion, the compactification factor and the polar overwrite. -/
theorem cartesianVelocity_point {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.cartesianVelocity (PDE.CoordinateSystems.Spherical.point r θ φ) =
      (B.sphericalVelocity r θ 0) • PDE.CoordinateSystems.Spherical.radialFrame θ φ +
      (B.sphericalVelocity r θ 1) • PDE.CoordinateSystems.Spherical.polarFrame θ φ +
      (B.sphericalVelocity r θ 2) • PDE.CoordinateSystems.Spherical.azimuthalFrame φ := by
  simp only [cartesianVelocity, B.cartesianMeridionalMode_point _ hr,
    B.cartesianAzimuthalMode_point _ hr, Finset.sum_add_distrib, ← Finset.sum_smul]
  congr 2
  · simp only [physicalOddRadialMode_apply, sphericalVelocity, radialComponent,
      Matrix.cons_val_zero, Finset.mul_sum, mul_assoc]
  · simp only [physicalOddRadialMode_apply, sphericalVelocity, polarComponent,
      polar, Matrix.cons_val_one, Matrix.cons_val_zero, Finset.mul_sum, mul_assoc]
  · change (∑ l : Fin L, physicalOddRadialMode B.scale vanishingCosineBranch
      (fun m ↦ B.swirl m l) r * evenSineMode l θ) = Real.cos (Real.arctan (r / B.scale)) *
        (∑ m : Fin M, ∑ l : Fin L, B.swirl m l *
          vanishingCosineMode m (Real.arctan (r / B.scale)) * evenSineMode l θ)
    simp only [physicalOddRadialMode_apply, oddRadialEvaluation,
      oddRadialMode_of_ne_zero vanishingCosineBranch_ne_zero, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro l _
    ring

/-- Each meridional mode is divergence free away from the origin. -/
theorem divergence_cartesianMeridionalMode (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    PDE.divergence (B.cartesianMeridionalMode l) x = 0 := by
  let c := fun m ↦ B.radial m l
  let P := angularPolynomial L l
  have hF := hasDerivAt_physicalRadialMode B.scale 0 (radialCosineCoefficients l c) ‖x‖
  have hG := hasDerivAt_physicalRadialMode B.scale 0
    (radialCosineCoefficients l (oddPolarCoefficients c l)) ‖x‖
  unfold cartesianMeridionalMode
  change PDE.divergence (meridionalField
    (physicalRadialMode B.scale 0 (radialCosineCoefficients l c))
    (physicalRadialMode B.scale 0 (radialCosineCoefficients l (oddPolarCoefficients c l)))
    (fun s ↦ P.eval s) (fun s ↦ P.derivative.eval s)) x = 0
  rw [divergence_meridionalField hx hF hG
    (P.hasDerivAt (polarCosine x)) (P.derivative.hasDerivAt (polarCosine x))]
  have hangular : 2 * polarCosine x * P.derivative.eval (polarCosine x) -
      (1 - polarCosine x ^ 2) * P.derivative.derivative.eval (polarCosine x) =
        angularEigenvalue l * P.eval (polarCosine x) := by
    have h := angularPolynomial_equation L l (polarCosine x)
    linarith only [h]
  rw [hangular]
  have hbal := physicalOddRadialMode_balance B.scale c l ‖x‖
  rw [show physicalOddRadialMode B.scale l c = physicalRadialMode B.scale 0
    (radialCosineCoefficients l c) from rfl, hF.deriv] at hbal
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hfinish (d v w s : ℝ) (h : ‖x‖ * d + 2 * v + angularEigenvalue l * w = 0) :
      (d + 2 * v / ‖x‖) * s + w / ‖x‖ * (angularEigenvalue l * s) = 0 := by
    field_simp
    nlinarith only [congrArg (fun t ↦ t * s) h]
  exact hfinish _ _ _ _ hbal

/-- Each meridional mode is differentiable away from the origin. -/
theorem differentiableAt_cartesianMeridionalMode (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    DifferentiableAt ℝ (B.cartesianMeridionalMode l) x :=
  differentiableAt_meridionalField hx
    (hasDerivAt_physicalRadialMode B.scale 0
      (radialCosineCoefficients l (fun m ↦ B.radial m l)) ‖x‖).differentiableAt
    (hasDerivAt_physicalRadialMode B.scale 0
      (radialCosineCoefficients l (oddPolarCoefficients (fun m ↦ B.radial m l) l))
        ‖x‖).differentiableAt
    (angularPolynomial L l).differentiableAt
    (angularPolynomial L l).derivative.differentiableAt

/-- Each swirl mode is divergence free away from the origin. -/
theorem divergence_cartesianAzimuthalMode (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    PDE.divergence (B.cartesianAzimuthalMode l) x = 0 :=
  divergence_azimuthalField_eq_zero hx
    (hasDerivAt_physicalRadialMode B.scale 0
      (radialCosineCoefficients vanishingCosineBranch (fun m ↦ B.swirl m l)) ‖x‖)
    ((Chebyshev.U ℝ (2 * (l.val : ℤ) + 1)).hasDerivAt (polarCosine x))

/-- Each swirl mode is differentiable away from the origin. -/
theorem differentiableAt_cartesianAzimuthalMode (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    DifferentiableAt ℝ (B.cartesianAzimuthalMode l) x :=
  differentiableAt_azimuthalField hx
    (hasDerivAt_physicalRadialMode B.scale 0
      (radialCosineCoefficients vanishingCosineBranch (fun m ↦ B.swirl m l))
        ‖x‖).differentiableAt
    (Chebyshev.U ℝ (2 * (l.val : ℤ) + 1)).differentiableAt

/-- The full field is differentiable away from the origin, including the symmetry axis. -/
theorem differentiableAt_cartesianVelocity {x : ℝ^3} (hx : x ≠ 0) :
    DifferentiableAt ℝ B.cartesianVelocity x := by
  change DifferentiableAt ℝ (fun y ↦ ∑ l : Fin L,
    (B.cartesianMeridionalMode l y + B.cartesianAzimuthalMode l y)) x
  exact DifferentiableAt.fun_sum fun l _ ↦
    (B.differentiableAt_cartesianMeridionalMode l hx).add
      (B.differentiableAt_cartesianAzimuthalMode l hx)

/-- The finite Cartesian field is divergence free away from the origin, including the symmetry
axis, for every coefficient array. -/
theorem divergence_cartesianVelocity {x : ℝ^3} (hx : x ≠ 0) :
    PDE.divergence B.cartesianVelocity x = 0 := by
  change PDE.divergence (fun y ↦ ∑ l : Fin L,
    (B.cartesianMeridionalMode l y + B.cartesianAzimuthalMode l y)) x = 0
  rw [divergence_sum]
  · apply Finset.sum_eq_zero
    intro l _
    rw [divergence_add ((differentiableAt_piLp 2).mp
      (B.differentiableAt_cartesianMeridionalMode l hx))
      ((differentiableAt_piLp 2).mp (B.differentiableAt_cartesianAzimuthalMode l hx)),
      B.divergence_cartesianMeridionalMode l hx, B.divergence_cartesianAzimuthalMode l hx,
      zero_add]
  · intro l
    exact (B.differentiableAt_cartesianMeridionalMode l hx).add
      (B.differentiableAt_cartesianAzimuthalMode l hx)

/-- The axial value at the origin, the coefficient sum of the first radial column. -/
def originAxialCoefficient : ℝ :=
  ∑ l : Fin L, if l.val = 0 then ∑ m, B.radial m l else 0

/-- The meridional formula keeps the first column's constant axial value at the origin. -/
theorem cartesianMeridionalMode_zero (l : Fin L) :
    B.cartesianMeridionalMode l 0 =
      if l.val = 0 then (∑ m, B.radial m l) • EuclideanSpace.single (2 : Fin 3) 1 else 0 := by
  by_cases hl : l.val = 0
  · have h := physicalOddRadialMode_polar_zero_first B.scale (fun m ↦ B.radial m l) l hl
    rw [hl] at h
    simp [cartesianMeridionalMode, meridionalField, hl, angularPolynomial_first l hl, h]
  · simp [cartesianMeridionalMode, meridionalField, physicalOddRadialMode_zero, hl]

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank

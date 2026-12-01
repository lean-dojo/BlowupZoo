/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Candidate
public import NavierStokes.Nonuniqueness.Profile.CartesianReconstruction
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Cartesian reconstruction of decaying finite-rank fields

The even spherical meridional modes use the profile's exact angular polynomials, and the swirl
modes its Chebyshev polynomials of the second kind, so no angular coordinate singularity
appears. The radial factors are the physical even sine expansions. The polar overwrite and the
physical balance `r F' + 2F + μG = 0` make each meridional mode divergence free away from the
origin, including on the symmetry axis, and each swirl mode is divergence free by symmetry. The
Cartesian field equals the source's spherical-frame evaluation at every positive radius.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.FDeriv.Spherical Polynomial
open PDE.CoordinateSystems.Spherical (meridionalField_point azimuthalField_point)
open NavierStokes.SpectralProfile (angularPolynomial angularPolynomial_eval_cos
  angularPolynomial_derivative_eval_cos angularPolynomial_equation evenAngularEigenvalue
  scalarAngularBasis polarAngularBasis oddSineMode)
open NavierStokes.SpectralProfile.Eigenpair (physicalRadialMode hasDerivAt_physicalRadialMode
  radialEvaluation radialMode_evenSineBranch evenSineMode evenSineBranch)
open scoped BigOperators

namespace DecayingCoefficients

open PDE

variable {M L : ℕ} (B : DecayingCoefficients M L)

/-- One even spherical meridional mode of the finite coefficient field. -/
def cartesianMeridionalMode (l : Fin L) : ℝ^3 → ℝ^3 :=
  meridionalField
    (physicalRadialMode B.scale evenSineBranch (fun m ↦ B.radial m l))
    (physicalEvenSinePolarMode B.scale (fun m ↦ B.radial m l) l)
    (fun c ↦ (angularPolynomial L l).eval c)
    (fun c ↦ (angularPolynomial L l).derivative.eval c)

/-- One odd angular sine swirl mode in Cartesian polynomial form. -/
def cartesianAzimuthalMode (l : Fin L) : ℝ^3 → ℝ^3 :=
  azimuthalField (physicalRadialMode B.scale evenSineBranch (fun m ↦ B.swirl m l))
    (fun c ↦ (Chebyshev.U ℝ (2 * (l.val : ℤ))).eval c)

/-- The finite field as a Cartesian field, with its exact polar overwrite.
Only the Euclidean radius is divided by; the symmetry axis is retained. -/
def cartesianVelocity (x : ℝ^3) : ℝ^3 :=
  ∑ l : Fin L, (B.cartesianMeridionalMode l x + B.cartesianAzimuthalMode l x)

/-- The polynomial meridional reconstruction agrees with the source angular evaluators. -/
theorem cartesianMeridionalMode_point (l : Fin L) {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.cartesianMeridionalMode l (PDE.CoordinateSystems.Spherical.point r θ φ) =
      (physicalRadialMode B.scale evenSineBranch (fun m ↦ B.radial m l) r *
        scalarAngularBasis L l θ) • PDE.CoordinateSystems.Spherical.radialFrame θ φ +
      (physicalEvenSinePolarMode B.scale (fun m ↦ B.radial m l) l r *
        polarAngularBasis L l θ) • PDE.CoordinateSystems.Spherical.polarFrame θ φ := by
  rw [cartesianMeridionalMode, meridionalField_point hr, angularPolynomial_eval_cos,
    mul_assoc, angularPolynomial_derivative_eval_cos]

/-- The polynomial swirl reconstruction agrees with the source's odd angular sine mode. -/
theorem cartesianAzimuthalMode_point (l : Fin L) {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.cartesianAzimuthalMode l (PDE.CoordinateSystems.Spherical.point r θ φ) =
      (physicalRadialMode B.scale evenSineBranch (fun m ↦ B.swirl m l) r * oddSineMode l θ) •
        PDE.CoordinateSystems.Spherical.azimuthalFrame φ := by
  rw [cartesianAzimuthalMode, azimuthalField_point hr, mul_assoc, Chebyshev.U_real_cos]
  congr 3
  simp

/-- The Cartesian field is the source's spherical velocity expressed in its frame.
This includes the angular conversion, physical compactification and polar overwrite. -/
theorem cartesianVelocity_point {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.cartesianVelocity (PDE.CoordinateSystems.Spherical.point r θ φ) =
      (B.sphericalVelocity r θ 0) • PDE.CoordinateSystems.Spherical.radialFrame θ φ +
      (B.sphericalVelocity r θ 1) • PDE.CoordinateSystems.Spherical.polarFrame θ φ +
      (B.sphericalVelocity r θ 2) • PDE.CoordinateSystems.Spherical.azimuthalFrame φ := by
  simp only [cartesianVelocity, B.cartesianMeridionalMode_point _ hr,
    B.cartesianAzimuthalMode_point _ hr, Finset.sum_add_distrib, ← Finset.sum_smul]
  congr 2
  · simp only [physicalRadialMode, sphericalVelocity, radialComponent, Matrix.cons_val_zero,
      Finset.mul_sum, mul_assoc]
  · simp only [physicalEvenSinePolarMode, physicalRadialMode, sphericalVelocity, polarComponent,
      overwrittenPolar, Matrix.cons_val_one, Matrix.cons_val_zero, Finset.mul_sum, mul_assoc]
  · change (∑ l : Fin L, physicalRadialMode B.scale evenSineBranch (fun m ↦ B.swirl m l) r *
      oddSineMode l θ) = Real.cos (Real.arctan (r / B.scale)) *
        (∑ m : Fin M, ∑ l : Fin L, B.swirl m l *
          evenSineMode m (Real.arctan (r / B.scale)) * oddSineMode l θ)
    simp only [physicalRadialMode, radialEvaluation, radialMode_evenSineBranch,
      LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro l _
    ring

/-- Each reconstructed meridional mode is divergence free away from the origin. -/
theorem divergence_cartesianMeridionalMode (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    PDE.divergence (B.cartesianMeridionalMode l) x = 0 := by
  let c := fun m ↦ B.radial m l
  let P := angularPolynomial L l
  have hF := hasDerivAt_physicalRadialMode B.scale evenSineBranch c ‖x‖
  have hG := hasDerivAt_physicalRadialMode B.scale evenSineBranch
    (evenSinePolarCoefficients c l) ‖x‖
  unfold cartesianMeridionalMode
  change PDE.divergence (meridionalField (physicalRadialMode B.scale evenSineBranch c)
    (physicalRadialMode B.scale evenSineBranch (evenSinePolarCoefficients c l))
    (fun s ↦ P.eval s) (fun s ↦ P.derivative.eval s)) x = 0
  rw [divergence_meridionalField hx hF hG
    (P.hasDerivAt (polarCosine x)) (P.derivative.hasDerivAt (polarCosine x))]
  have hangular : 2 * polarCosine x * P.derivative.eval (polarCosine x) -
      (1 - polarCosine x ^ 2) * P.derivative.derivative.eval (polarCosine x) =
        evenAngularEigenvalue l * P.eval (polarCosine x) := by
    have h := angularPolynomial_equation L l (polarCosine x)
    linarith only [h]
  rw [hangular]
  have hbal := physicalEvenSinePolarMode_balance B.scale c l ‖x‖
  rw [hF.deriv] at hbal
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hfinish (d v w s : ℝ) (h : ‖x‖ * d + 2 * v + evenAngularEigenvalue l * w = 0) :
      (d + 2 * v / ‖x‖) * s + w / ‖x‖ * (evenAngularEigenvalue l * s) = 0 := by
    field_simp
    nlinarith only [congrArg (fun t ↦ t * s) h]
  exact hfinish _ _ _ _ hbal

/-- Each reconstructed meridional mode is differentiable away from the origin. -/
theorem differentiableAt_cartesianMeridionalMode (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    DifferentiableAt ℝ (B.cartesianMeridionalMode l) x :=
  differentiableAt_meridionalField hx
    (hasDerivAt_physicalRadialMode B.scale evenSineBranch (fun m ↦ B.radial m l)
      ‖x‖).differentiableAt
    (hasDerivAt_physicalRadialMode B.scale evenSineBranch
      (evenSinePolarCoefficients (fun m ↦ B.radial m l) l) ‖x‖).differentiableAt
    (angularPolynomial L l).differentiableAt
    (angularPolynomial L l).derivative.differentiableAt

/-- Each reconstructed swirl mode is divergence free away from the origin. -/
theorem divergence_cartesianAzimuthalMode (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    PDE.divergence (B.cartesianAzimuthalMode l) x = 0 :=
  divergence_azimuthalField_eq_zero hx
    (hasDerivAt_physicalRadialMode B.scale evenSineBranch (fun m ↦ B.swirl m l) ‖x‖)
    ((Chebyshev.U ℝ (2 * (l.val : ℤ))).hasDerivAt (polarCosine x))

/-- Each reconstructed swirl mode is differentiable away from the origin. -/
theorem differentiableAt_cartesianAzimuthalMode (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    DifferentiableAt ℝ (B.cartesianAzimuthalMode l) x :=
  differentiableAt_azimuthalField hx
    (hasDerivAt_physicalRadialMode B.scale evenSineBranch (fun m ↦ B.swirl m l)
      ‖x‖).differentiableAt
    (Chebyshev.U ℝ (2 * (l.val : ℤ))).differentiableAt

/-- The full finite field is differentiable at every nonzero point. -/
theorem differentiableAt_cartesianVelocity {x : ℝ^3} (hx : x ≠ 0) :
    DifferentiableAt ℝ B.cartesianVelocity x := by
  apply DifferentiableAt.fun_sum
  intro l _
  exact (B.differentiableAt_cartesianMeridionalMode l hx).add
    (B.differentiableAt_cartesianAzimuthalMode l hx)

/-- The finite Cartesian field is divergence free away from the origin, including the
symmetry axis, for every coefficient array. -/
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

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank

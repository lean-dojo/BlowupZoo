/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Eigenpair.AngularPolynomial
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.RadialPhysical
public import NavierStokes.Nonuniqueness.Profile.CartesianReconstruction
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cartesian reconstruction of the odd eigenfunction candidate

The source odd angular polynomials remove spherical coordinate singularities.
The exact mixed radial overwrite gives zero divergence at every nonzero Cartesian
point, including the symmetry axis. The generic meridional formula retains its
axial value at zero; no zero extension is imposed on the first odd harmonic.
The temporal eigenpair equation and numerical residual remain separate obligations.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open PDE PDE.FDeriv.Spherical Polynomial
open PDE.CoordinateSystems.Spherical (meridionalField_point azimuthalField_point)
open scoped BigOperators

/-- One odd spherical meridional mode of the finite coefficient candidate. -/
def CandidateCoefficients.cartesianMeridionalMode {M L : ℕ} (B : CandidateCoefficients M L)
    (l : Fin L) : ℝ^3 → ℝ^3 :=
  meridionalField
    (physicalRadialMode B.scale l (fun m ↦ B.radial m l))
    (physicalPolarMode B.scale (fun m ↦ B.radial m l) l)
    (fun c ↦ (angularPolynomial L l).eval c)
    (fun c ↦ (angularPolynomial L l).derivative.eval c)

/-- One even angular sine swirl mode in Cartesian polynomial form. -/
def CandidateCoefficients.cartesianAzimuthalMode {M L : ℕ} (B : CandidateCoefficients M L)
    (l : Fin L) : ℝ^3 → ℝ^3 :=
  azimuthalField (physicalRadialMode B.scale 1 (fun m ↦ B.swirl m l))
    (fun c ↦ (Chebyshev.U ℝ (2 * (l.val : ℤ) + 1)).eval c)

/-- The finite candidate as a Cartesian field, with its exact polar overwrite.
Only the Euclidean radius is divided by; the symmetry axis is retained. -/
def CandidateCoefficients.cartesianVelocity {M L : ℕ} (B : CandidateCoefficients M L)
    (x : ℝ^3) : ℝ^3 :=
  ∑ l : Fin L, (B.cartesianMeridionalMode l x + B.cartesianAzimuthalMode l x)

/-- Exact axial value contributed by the first source spherical column. -/
def CandidateCoefficients.originAxialCoefficient {M L : ℕ} (B : CandidateCoefficients M L) : ℝ :=
  ∑ l : Fin L, if l.val = 0 then ∑ m, B.radial m l else 0

/-- The meridional formula retains the first column's constant axial value at zero. -/
theorem CandidateCoefficients.cartesianMeridionalMode_zero {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) :
    B.cartesianMeridionalMode l 0 =
      if l.val = 0 then (∑ m, B.radial m l) • EuclideanSpace.single (2 : Fin 3) 1 else 0 := by
  by_cases hl : l.val = 0
  · simp [cartesianMeridionalMode, meridionalField, hl, angularPolynomial_first l hl,
      physicalPolarMode_zero_first B.scale (fun m ↦ B.radial m l) l hl]
  · simp [cartesianMeridionalMode, meridionalField, physicalPolarMode,
      physicalRadialMode_zero, hl]

/-- The polynomial meridional reconstruction agrees with the source angular evaluators. -/
theorem CandidateCoefficients.cartesianMeridionalMode_point {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.cartesianMeridionalMode l (PDE.CoordinateSystems.Spherical.point r θ φ) =
      (physicalRadialMode B.scale l (fun m ↦ B.radial m l) r *
        scalarAngularBasis L l θ) • PDE.CoordinateSystems.Spherical.radialFrame θ φ +
      (physicalPolarMode B.scale (fun m ↦ B.radial m l) l r *
        polarAngularBasis L l θ) • PDE.CoordinateSystems.Spherical.polarFrame θ φ := by
  rw [cartesianMeridionalMode, meridionalField_point hr, angularPolynomial_eval_cos,
    mul_assoc, angularPolynomial_derivative_eval_cos]

/-- The polynomial swirl reconstruction agrees with the source's even angular sine mode. -/
theorem CandidateCoefficients.cartesianAzimuthalMode_point {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.cartesianAzimuthalMode l (PDE.CoordinateSystems.Spherical.point r θ φ) =
      (physicalRadialMode B.scale 1 (fun m ↦ B.swirl m l) r * evenSineMode l θ) •
        PDE.CoordinateSystems.Spherical.azimuthalFrame φ := by
  rw [cartesianAzimuthalMode, azimuthalField_point hr, mul_assoc, Chebyshev.U_real_cos]
  congr 3
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one,
    mul_eq_mul_right_iff]
  left
  ring

/-- The exact Cartesian field is the source's spherical velocity expressed in its frame.
This includes the angular conversion, physical compactification, and polar overwrite. -/
theorem CandidateCoefficients.cartesianVelocity_point {M L : ℕ}
    (B : CandidateCoefficients M L) {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.cartesianVelocity (PDE.CoordinateSystems.Spherical.point r θ φ) =
      (B.sphericalVelocity r θ 0) • PDE.CoordinateSystems.Spherical.radialFrame θ φ +
      (B.sphericalVelocity r θ 1) • PDE.CoordinateSystems.Spherical.polarFrame θ φ +
      (B.sphericalVelocity r θ 2) • PDE.CoordinateSystems.Spherical.azimuthalFrame φ := by
  simp only [cartesianVelocity, B.cartesianMeridionalMode_point _ hr,
    B.cartesianAzimuthalMode_point _ hr, Finset.sum_add_distrib, ← Finset.sum_smul]
  congr 2
  · simp only [physicalRadialMode, sphericalVelocity, radialComponent, Matrix.cons_val_zero,
      Finset.mul_sum, mul_assoc]
  · simp only [physicalPolarMode, physicalRadialMode, sphericalVelocity, polarComponent,
      overwrittenPolar, Matrix.cons_val_one, Matrix.cons_val_zero, Finset.mul_sum, mul_assoc]
  · change (∑ l : Fin L, physicalRadialMode B.scale 1 (fun m ↦ B.swirl m l) r *
      evenSineMode l θ) = Real.cos (Real.arctan (r / B.scale)) *
        (∑ m : Fin M, ∑ l : Fin L, B.swirl m l *
          evenSineMode m (Real.arctan (r / B.scale)) * evenSineMode l θ)
    simp only [physicalRadialMode, radialEvaluation, radialMode, one_ne_zero, ite_false,
      LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro l _
    ring

/-- The exact reconstructed meridional mode is divergence free away from the origin. -/
theorem CandidateCoefficients.divergence_cartesianMeridionalMode {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    PDE.divergence (B.cartesianMeridionalMode l) x = 0 := by
  let c := fun m ↦ B.radial m l
  let P := angularPolynomial L l
  have hF := hasDerivAt_physicalRadialMode B.scale l c ‖x‖
  have hG := hasDerivAt_physicalRadialMode B.scale l (polarCoefficients c l) ‖x‖
  unfold cartesianMeridionalMode
  change PDE.divergence (meridionalField (physicalRadialMode B.scale l c)
    (physicalRadialMode B.scale l (polarCoefficients c l))
    (fun s ↦ P.eval s) (fun s ↦ P.derivative.eval s)) x = 0
  rw [divergence_meridionalField hx hF hG
    (P.hasDerivAt (polarCosine x)) (P.derivative.hasDerivAt (polarCosine x))]
  have hangular : 2 * polarCosine x * P.derivative.eval (polarCosine x) -
      (1 - polarCosine x ^ 2) * P.derivative.derivative.eval (polarCosine x) =
        angularEigenvalue l * P.eval (polarCosine x) := by
    have h := angularPolynomial_equation L l (polarCosine x)
    linarith only [h]
  rw [hangular]
  have hbal := physicalRadialMode_balance B.scale c l ‖x‖
  rw [hF.deriv] at hbal
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hfinish (d v w s : ℝ) (h : ‖x‖ * d + 2 * v + angularEigenvalue l * w = 0) :
      (d + 2 * v / ‖x‖) * s + w / ‖x‖ * (angularEigenvalue l * s) = 0 := by
    field_simp
    nlinarith only [congrArg (fun t ↦ t * s) h]
  exact hfinish _ _ _ _ hbal

/-- Each reconstructed meridional mode is differentiable away from the origin. -/
theorem CandidateCoefficients.differentiableAt_cartesianMeridionalMode {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    DifferentiableAt ℝ (B.cartesianMeridionalMode l) x := by
  exact differentiableAt_meridionalField hx
    (hasDerivAt_physicalRadialMode B.scale l (fun m ↦ B.radial m l) ‖x‖).differentiableAt
    (hasDerivAt_physicalRadialMode B.scale l
      (polarCoefficients (fun m ↦ B.radial m l) l) ‖x‖).differentiableAt
    (angularPolynomial L l).differentiableAt
    (angularPolynomial L l).derivative.differentiableAt

/-- Each reconstructed swirl mode is divergence free away from the origin. -/
theorem CandidateCoefficients.divergence_cartesianAzimuthalMode {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    PDE.divergence (B.cartesianAzimuthalMode l) x = 0 :=
  divergence_azimuthalField_eq_zero hx
    (hasDerivAt_physicalRadialMode B.scale 1 (fun m ↦ B.swirl m l) ‖x‖)
    ((Chebyshev.U ℝ (2 * (l.val : ℤ) + 1)).hasDerivAt (polarCosine x))

/-- Each reconstructed swirl mode is differentiable away from the origin. -/
theorem CandidateCoefficients.differentiableAt_cartesianAzimuthalMode {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    DifferentiableAt ℝ (B.cartesianAzimuthalMode l) x :=
  differentiableAt_azimuthalField hx
    (hasDerivAt_physicalRadialMode B.scale 1 (fun m ↦ B.swirl m l) ‖x‖).differentiableAt
    (Chebyshev.U ℝ (2 * (l.val : ℤ) + 1)).differentiableAt

/-- The exact finite Cartesian candidate is divergence free away from the origin,
including the symmetry axis. This is independent of the numerical coefficient values. -/
theorem CandidateCoefficients.divergence_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) {x : ℝ^3} (hx : x ≠ 0) :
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

end NavierStokes.SpectralProfile.Eigenpair

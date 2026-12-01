/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Eigenpair.HessianRadial
public import PDE.CoordinateSystems.Spherical
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Cartesian pressure of the odd eigenfunction candidate

The exact stored pressure uses odd angular cosines and the mixed radial basis.
Chebyshev evaluation removes the polar coordinate singularity on the axis.
The assigned origin value need not agree with directional limits.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open Polynomial NormedSpace
open scoped BigOperators

/-- The source's odd pressure cosine as a Cartesian polynomial. -/
def pressureAngularKernel (l : ℕ) (x : ℝ^3) : ℝ :=
  (Chebyshev.T ℝ (2 * (l : ℤ) + 1)).eval (x 2)

/-- Every odd angular pressure kernel is smooth. -/
theorem contDiff_pressureAngularKernel (l : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (pressureAngularKernel l) := by
  have hp : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ (Chebyshev.T ℝ (2 * (l : ℤ) + 1)).eval t) := by
    simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
      (Chebyshev.T ℝ (2 * (l : ℤ) + 1)).contDiff_aeval (𝕜 := ℝ) (⊤ : ℕ∞)
  exact hp.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

/-- The odd polynomial kernel reproduces the original angular cosine. -/
theorem pressureAngularKernel_point (l : ℕ) {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    pressureAngularKernel l
      (NormedSpace.normalize (PDE.CoordinateSystems.Spherical.point r θ φ)) =
        Real.cos ((2 * (l : ℝ) + 1) * θ) := by
  have hc : (NormedSpace.normalize
      (PDE.CoordinateSystems.Spherical.point r θ φ)) 2 = Real.cos θ := by
    simp only [NormedSpace.normalize,
      PDE.CoordinateSystems.Spherical.norm_point hr, PiLp.smul_apply]
    change r⁻¹ * (r * Real.cos θ) = Real.cos θ
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  unfold pressureAngularKernel
  rw [hc, Chebyshev.T_real_cos]
  push_cast
  rfl

/-- One complete radial column of the actual Cartesian pressure. -/
def CandidateCoefficients.cartesianPressureMode {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) (x : ℝ^3) : ℝ :=
  physicalRadialMode B.scale l (fun m ↦ B.pressure m l) ‖x‖ *
    pressureAngularKernel l (NormedSpace.normalize x)

/-- The exact odd pressure, with its normalized-coordinate value assigned at zero. -/
def CandidateCoefficients.cartesianPressure {M L : ℕ}
    (B : CandidateCoefficients M L) (x : ℝ^3) : ℝ :=
  ∑ l : Fin L, B.cartesianPressureMode l x

/-- The Cartesian reconstruction equals the original physical spherical formula. -/
theorem CandidateCoefficients.cartesianPressure_point {M L : ℕ}
    (B : CandidateCoefficients M L) {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.cartesianPressure (PDE.CoordinateSystems.Spherical.point r θ φ) =
      B.physicalPressure r θ := by
  simp only [cartesianPressure, cartesianPressureMode,
    PDE.CoordinateSystems.Spherical.norm_point hr, pressureAngularKernel_point _ hr,
    physicalPressure, compactifiedPressure, physicalRadialMode, radialEvaluation,
    LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Each pressure mode is smooth off zero, including at every nonzero axis point. -/
theorem CandidateCoefficients.contDiffAt_cartesianPressureMode {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (B.cartesianPressureMode l) x := by
  have hn : ContDiffAt ℝ (⊤ : ℕ∞) (NormedSpace.normalize : ℝ^3 → ℝ^3) x :=
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  exact ((contDiff_physicalRadialMode_infty B.scale l (fun m ↦ B.pressure m l)).contDiffAt.comp x
    (contDiffAt_norm ℝ hx)).mul ((contDiff_pressureAngularKernel l).contDiffAt.comp x hn)

/-- The full stored pressure is smooth away from its assigned origin value. -/
theorem CandidateCoefficients.contDiffAt_cartesianPressure {M L : ℕ}
    (B : CandidateCoefficients M L) {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) B.cartesianPressure x := by
  apply ContDiffAt.sum
  intro l _
  exact B.contDiffAt_cartesianPressureMode l hx

end NavierStokes.SpectralProfile.Eigenpair

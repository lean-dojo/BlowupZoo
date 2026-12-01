/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.LocalTrajectory.Characteristics
public import PDE.Fluid.DeGregorio.Iteration.JacobianDerivative

/-!
# The derivative equation along the local characteristics

The stretching identity and the differentiated flow Jacobian give an integral
equation for the first vorticity derivative. The stretching terms cancel:
along the flow, the source is `ω uₓₓ`. This argument uses the C¹ vorticity and
C² velocity already constructed by Picard; it does not differentiate the
vorticity equation a second time.

The identity includes both time endpoints. It is the equation to use when
identifying a higher Sobolev solution of the linear derivative equation with
the derivative of the existing trajectory.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis PDE.Common
open scoped Topology Sobolev
open SobolevSpace SobolevSpace.GraphSpace

namespace DeGregorio.Iteration

variable {B : NNReal} {T R : ℝ} {hT : 0 ≤ T}
  {F : C(Icc (0 : ℝ) T,
    supportedHkBaseBall 1 2 univ
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ) ⁻¹' Icc (-R) R) B)}
  {W₀ : W^{2,2}(ℝ^1)} {w₀ : ℝ → ℝ} {c w : ℝ → ℝ → ℝ}

/-- The first derivative satisfies its characteristic integral equation
on the whole closed local interval, without a C² vorticity hypothesis. -/
theorem IsHkFrozenOutput.spatial_deriv_characteristic_eq_integral
    (h : IsHkFrozenOutput hT F F W₀ w₀ c w) (hpos : 0 < T)
    {X : ℝ → ℝ → ℝ} (hchar : HkForwardCharacteristics hT F c X)
    (a : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    deriv (fun x ↦ w x t) (X a t) = deriv w₀ a +
      ∫ s in 0..t, w (X a s) s * deriv (fun x ↦ c x s) (X a s) := by
  have hformula :
      deriv (fun x ↦ w x t) (X a t) =
        deriv w₀ a + w₀ a * ∫ s in 0..t,
          deriv (fun x ↦ c x s) (X a s) *
            Real.exp (∫ r in 0..s, c (X a r) r) := by
    rw [h.spatial_deriv_eq_along_characteristic hpos hchar a ht,
      (hasDerivAt_hkCurve_jacobian hT F hchar a t ht).deriv]
    congr 1
    field_simp [Real.exp_ne_zero (∫ s in 0..t, c (X a s) s)]
  rw [hformula, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [uIcc_of_le ht.1] at hs
  rw [h.vorticity_eq_mul_jacobian hpos hchar a ⟨hs.1, hs.2.trans ht.2⟩]
  ring

end DeGregorio.Iteration

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Strong.Inverse

/-!
# Mean velocity and pressure residual

A strong mean evolution gives the physical velocity `B = F z_t` in Bochner L², its time
derivative, and the residual `f - B_t - MB` of (3.26). The strong projected equation (3.24) puts the
`F`-adjoint of the residual in the L² gradient space.

## Main definitions

* `velocityField`: the physical velocity `B = F z_t`.
* `velocityDerivative`: the product-rule expression for `B_t`.

## Main results

* `physicalPath_h1`: `B` is absolutely continuous in time with derivative `velocityDerivative`.
* `physicalPath_initial`: the initial condition `B(0) = L A z(0)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section


namespace Euler.MeanVariationalInverse.StrongMeanEvolution

open MeasureTheory Set Euler.TimeLp EulerMeanSolenoidal Euler.VolterraConvolution
  Euler.TimeH1FieldProduct

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The physical velocity `B = F z_t` as a Bochner L² field. -/
@[expose] def velocityField : TimeLp T L2 :=
  timeMultiplier T hT (solenoidalFrame T F) s.velocityLp

/-- The continuous representative `t ↦ F(t) z_t(t)` of the physical velocity. -/
@[expose] def physicalPath : ℝ → L2 := fun t ↦ extendPath T hT F t (s.velocity t : L2)

/-- The product-rule expression `F_t z_t + F z_tt` for `B_t`, in Bochner L². -/
@[expose] def velocityDerivative : TimeLp T L2 :=
  fieldProductDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    s.velocityLp s.acceleration

/-- `physicalPath` is an absolutely continuous representative of `B` whose derivative is
`velocityDerivative` for almost every time. -/
theorem physicalPath_h1
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t) :
    AbsolutelyContinuousOnInterval s.physicalPath 0 T ∧
      (s.velocityField : ℝ → L2) =ᵐ[timeMeasure T] s.physicalPath ∧
      ∀ᵐ t ∂timeMeasure T, HasDerivAt s.physicalPath (s.velocityDerivative t) t :=
  fieldProduct_h1 T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    (solenoidalFrame_hasDerivWithinAt T hT F F₁ hF) s.velocityLp s.acceleration
    s.velocity s.velocity_ac s.velocity_ae s.velocity_derivative

/-- When `F(0) = I`, the initial physical velocity is the boundary value `L A z(0)`. -/
theorem physicalPath_initial
    (hF₀ : F ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2) :
    s.physicalPath 0 = L • A (s.label 0 : L2) := by
  change F (projIcc 0 T hT 0) (s.velocity 0 : L2) = _
  rw [projIcc_of_mem hT ⟨le_rfl, hT⟩, hF₀, ContinuousLinearMap.id_apply]
  exact s.initial_velocity

end Euler.MeanVariationalInverse.StrongMeanEvolution

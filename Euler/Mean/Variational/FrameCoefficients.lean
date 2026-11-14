/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Reconstruction.DisplacementRegularity

/-!
# Frame coefficients for the mean solenoidal space

A bounded inverse deformation gives a positive lower frame bound on the solenoidal Hilbert
space. The mean constraint `d·B = 0` of (3.19) gives the range property used to reconstruct
coordinates from the physical field.

## Main definitions

* `meanFrameCoercivity`: the lower frame bound.

## Main results

* `solenoidalFrame_lower`: coercivity of the solenoidal frame.
* `meanPrimitive_in_frame_range`: physical primitives lie in the frame range.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanVariationalInverse

open Set ContinuousLinearMap Euler.TimeLp Euler.TerminalTimePrimitive EulerMeanSolenoidal

variable (T : ℝ) (hT : 0 ≤ T)
  (FInv F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))

/-- The lower frame bound `(‖FInv‖ + 1)⁻²` obtained from the inverse path. -/
@[expose] def meanFrameCoercivity : ℝ := ((‖FInv‖+1)^2)⁻¹

/-- The lower frame bound of the mean solenoidal frame is positive. -/
theorem meanFrameCoercivity_pos : 0 < meanFrameCoercivity T FInv := by
  unfold meanFrameCoercivity
  positivity

/-- Bounded left inversion of F gives coercivity of the solenoidal frame. -/
theorem solenoidalFrame_lower
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
    (t : Icc (0 : ℝ) T) (z : solenoidalSpace) :
    meanFrameCoercivity T FInv * ‖z‖^2 ≤ ‖solenoidalFrame T F t z‖^2 := by
  have hd : 0 < ‖FInv‖+1 := by positivity
  have hn : ‖z‖ ≤ (‖FInv‖+1)*‖solenoidalFrame T F t z‖ := by
    calc
      ‖z‖ = ‖FInv t (F t (z : L2))‖ := by rw [hInv]; rfl
      _ ≤ ‖FInv t‖ * ‖F t (z : L2)‖ := (FInv t).le_opNorm _
      _ ≤ (‖FInv‖+1) * ‖solenoidalFrame T F t z‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (FInv.norm_coe_le_norm t).trans (by linarith)
  have hs := pow_le_pow_left₀ (norm_nonneg z) hn 2
  calc
    meanFrameCoercivity T FInv * ‖z‖^2 = ‖z‖^2 / (‖FInv‖+1)^2 := by
      simp only [meanFrameCoercivity, div_eq_mul_inv]
      ring
    _ ≤ ‖solenoidalFrame T F t z‖^2 := by
      apply (div_le_iff₀ (sq_pos_of_pos hd)).2
      nlinarith only [hs]

/-- The mean constraint and right inversion place every physical
primitive in the range of the solenoidal frame, at every time. -/
theorem meanPrimitive_in_frame_range
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x)
    (u : meanDerivatives T hT FInv) (t : Icc (0 : ℝ) T) :
    ∃ z : solenoidalSpace, solenoidalFrame T F t z = realPrimitive T (u : TimeLp T L2) t := by
  have hz : FInv t (realPrimitive T (u : TimeLp T L2) t) ∈ solenoidalSpace := by
    simpa only [terminalPrimitive_apply] using u.property t
  refine ⟨⟨FInv t (realPrimitive T (u : TimeLp T L2) t), hz⟩, ?_⟩
  exact hRight t _

/-- The deformation ODE descends to its restriction to solenoidal fields. -/
theorem solenoidalFrame_ode
    (F₂ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (hODE : ∀ t, F₂ t = -(H t).comp (F t)) (t : Icc (0 : ℝ) T) :
    solenoidalFrame T F₂ t = -(H t).comp (solenoidalFrame T F t) := by
  apply ContinuousLinearMap.ext
  intro z
  change F₂ t (z : L2) = -(H t (F t (z : L2)))
  simpa only [neg_apply, comp_apply] using congrArg (fun A : L2 →L[ℝ] L2 ↦ A (z : L2)) (hODE t)

end Euler.MeanVariationalInverse

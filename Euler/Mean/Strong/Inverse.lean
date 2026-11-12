/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Strong.Equation

/-!
# Strong regularity of the constructed mean inverse

The strong-coordinate theorem applies to the coercive solve of (3.21). The only analytic input is
the lower bound of the boundary operator on solenoidal fields; for the source coefficients it is
supplied by the scaled cutoff and harmonic localization. The solution, its momentum equation, its
acceleration and the initial condition (3.25) are all derived rather than assumed.

## Main results

* `meanSolver_strong`: the mean solver gives a strong mean evolution.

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

open Set InnerProductSpace Euler.TimeLp EulerMeanSolenoidal Euler.VolterraConvolution

/-- The mean solver gives a strong mean evolution, with the projected equation (3.24) and the
initial condition (3.25). -/
theorem meanSolver_strong (T : ℝ) (hT : 0 ≤ T)
    (FInv F F₁ F₂ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (M0 A : L2 →L[ℝ] L2) (L K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hFInv₀ : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
    (hH : ∀ t z, ⟪H t z, z⟫_ℝ ≤ K * ‖z‖ ^ 2)
    (hboundary : ∀ z : L2, z ∈ solenoidalSpace →
      -B*‖z‖^2 ≤ ⟪M0 z, z⟫_ℝ+L*⟪A z, z⟫_ℝ)
    (hsmall : K*(T^2/2)+B*T ≤ 1/2)
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hF₁ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F₁) (F₂ t) (Icc (0 : ℝ) T) t)
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x)
    (hF₁₀ : F₁ ⟨0, le_rfl, hT⟩ = M0)
    (hODE : ∀ t, F₂ t = -(H t).comp (F t))
    (hAσ : ∀ z : L2, z ∈ solenoidalSpace → A z ∈ solenoidalSpace)
    (f : TimeLp T L2) :
    Nonempty (StrongMeanEvolution T hT FInv F F₁ A L
      (meanSolver T hT FInv H M0 A L K B hK hB hFInv₀ hH hboundary hsmall f) f) :=
  meanWeakSolution_strong T hT FInv F F₁ F₂ H M0 A L hF hF₁ hInv hRight hFInv₀ hF₁₀ hODE hAσ
    (meanSolver T hT FInv H M0 A L K B hK hB hFInv₀ hH hboundary hsmall f) f
    (meanSolver_weak T hT FInv H M0 A L K B hK hB hFInv₀ hH hboundary hsmall f)

end Euler.MeanVariationalInverse

/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux4
import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# Second derivatives of a Newtonian potential at a zero of the source, as an integral

At a point where the source vanishes, the second derivatives of a Newtonian potential are given by
an integral against the second derivatives of the kernel.
`Breakdown.FundSol.secondPartial_potential_eq_integral` says: for `f` smooth with compact support
and `f(x₀) = 0`, `∂ᵢ∂ⱼ (potential f)(x₀) = ∫ kernelSecondDeriv i j (x₀ - y) f(y) dy`.
`NavierStokes.Unforced.Uniqueness.FundSolByParts` and `NavierStokes.Unforced.Uniqueness.StressSplit`
use the formula.

## Motivation

The second derivatives of the kernel are not integrable at the origin, so the second
derivatives of a potential are not given by a convolution in general. At a point where the
source vanishes they are (question `unforced`). This module proves the formula, which the
inversion of the Laplacian and the far part of the pressure term use, for the chain `space`.

## The idea

Let `f` be smooth with compact support and `f(x₀) = 0`. Then `|f(y)| ≤ L |x₀ - y|`, and
`|∂ᵢ∂ⱼ kernel (x₀ - y)| |f(y)| ≤ L |x₀ - y|⁻²`, which is integrable near `x₀`. To prove the
formula, the kernel is replaced by the potential `K_ρ` of the mollifier at the scale `ρ`,
which is smooth and equals the kernel outside the ball of radius `ρ`. For `K_ρ` the two
derivatives can be moved from `f` to the kernel. The two replacements cost at most
`P ρ² + Q ρ`: the first uses the bounds of `∂ᵢ∂ⱼf` and of `K_ρ` in the ball, the second the
slope bound of `f` and the bound `c ρ⁻³` of the second derivatives of `K_ρ` in the ball.
Letting `ρ` tend to zero gives the identity.

## Main results

* **general lemma** `Breakdown.FundSol.secondPartial_potential_eq_integral`: for `f` smooth with
  compact support and `f(x₀) = 0`,
  `∂ᵢ∂ⱼ (potential f)(x₀) = ∫ kernelSecondDeriv i j (x₀ - y) f(y) dy`.

## Relations

The module uses the estimates `Breakdown.FundSol.Internal.near_estimate` and
`Breakdown.FundSol.Internal.far_estimate` of
`NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux4` and
`Breakdown.FundSol.potential_mollifier_eq_kernel` of
`NavierStokes.Unforced.Uniqueness.FundSolMeanValue`. The formula is used by
`NavierStokes.Unforced.Uniqueness.FundSolByParts` and
`NavierStokes.Unforced.Uniqueness.StressSplit`. That the integrand of the formula is
integrable is `Breakdown.FundSol.Internal.integrable_kernelSecondDeriv_mul_aux` of
`NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux3`.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FundSol

/-- For `f` smooth with compact support and `f(x₀) = 0`, `∂ᵢ∂ⱼ (potential f)(x₀) = ∫
kernelSecondDeriv i j (x₀ - y) f(y) dy`. The proof replaces the kernel by the potential of
`mollifier ρ`, which is smooth and equals the kernel for `|z| ≥ ρ`, and moves the two derivatives
from `f` to it with `Breakdown.FundSol.Internal.integral_secondPartial_mul`. By
`Breakdown.FundSol.Internal.near_estimate` and `Breakdown.FundSol.Internal.far_estimate` the two
replacements cost at most `P ρ² + Q ρ` for every `ρ > 0`, so the two sides are equal. -/
theorem secondPartial_potential_eq_integral {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {x₀ : Space} (h0 : f x₀ = 0) (i j : Fin 3) :
    secondPartial (potential f) i j x₀ = ∫ y, kernelSecondDeriv i j (x₀ - y) * f y := by
  obtain ⟨L, hL, hfL⟩ := Internal.exists_slope_bound hf hc h0
  obtain ⟨M, hM⟩ := Internal.exists_secondPartial_bound hf hc i j
  obtain ⟨c₁, hc₁⟩ := Internal.exists_abs_potential_mollifier_le
  obtain ⟨c₂, hc₂⟩ := Internal.exists_abs_secondPartial_potential_mollifier_le
  refine eq_of_abs_sub_le_quadratic
    (P := M * (4 * π)⁻¹ * (3 / 2 * volume.real (Metric.ball (0 : Space) 1)) +
      M * c₁ * volume.real (Metric.ball (0 : Space) 1))
    (Q := L * c₂ * volume.real (Metric.ball (0 : Space) 1) * 8 +
      L * (3 * volume.real (Metric.ball (0 : Space) 1) * 2)) fun ρ hρ => ?_
  have hK := contDiff_potential (contDiff_mollifier_aux ρ) (hasCompactSupport_mollifier hρ)
  have hA : secondPartial (potential f) i j x₀ =
      ∫ y, secondPartial f i j y * kernel (x₀ - y) := by
    rw [secondPartial_potential hf hc, Internal.potential_apply]
  have e₁ := Internal.near_estimate hf hc hK.continuous hρ
    (fun z hz => potential_mollifier_eq_kernel hρ hz) (hc₁ ρ hρ) i j hM x₀
  have e₂ := Internal.far_estimate hf hc (continuous_secondPartial_of_smooth hK j i) h0 hρ hL hfL
    i j (fun z hz => by
      rw [Internal.secondPartial_potential_mollifier_far hρ hz, Internal.kernelSecondDeriv_symm])
    (fun z hz => hc₂ ρ hρ z hz j i)
  rw [Internal.integral_secondPartial_mul hf hc hK x₀ i j] at e₁
  rw [hA]
  refine (abs_sub_le _ _ _).trans ((add_le_add e₁ e₂).trans (le_of_eq ?_))
  field_simp
  ring

end Breakdown.FundSol

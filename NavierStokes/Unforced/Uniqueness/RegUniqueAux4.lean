/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegUniqueAux1
public import PDE.Analysis.Complex.Definitions

/-!
# The advection term is additive in each argument where its integrals converge

## Motivation

The advection term is defined by integrals that need not converge for arbitrary symbols. To write
the difference of two advection terms as an advection term of the difference, one needs additivity
under a convergence condition. This module proves it. It serves the regularity step of the chain
from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

Each component of `A(f, g)(ξ)` is a sum of integrals of `fⱼ(η) 2πi (ξ - η)ⱼ gᵢ(ξ - η)`. The
integrand is bounded by `2π |f(η)| |ξ - η| |g(ξ - η)|`, so it is integrable when the convolution
integral `M(f, g)(ξ)` is finite. The integral of a difference of two integrable functions is
the difference of the integrals.

## Main results

* **general lemma** `Breakdown.SmoothFlow.advectionBilin_sub_left`: for symbols that are measurable
  up to null sets, if `M(f, g)(ξ)` and `M(f', g)(ξ)` are finite, then
  `A(f - f', g)(ξ) = A(f, g)(ξ) - A(f', g)(ξ)`.
* **general lemma** `Breakdown.SmoothFlow.advectionBilin_sub_right`: if `M(f, g)(ξ)` and
  `M(f, g')(ξ)` are finite, then `A(f, g - g')(ξ) = A(f, g)(ξ) - A(f, g')(ξ)`.

## Relations

Uses the definition `Breakdown.SmoothFlow.convMass` of
`NavierStokes.Unforced.Uniqueness.RegUniqueAux1`. Used by
`NavierStokes.Unforced.Uniqueness.RegUniqueAux3`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private theorem norm_advTerm_le (f g : Space → Coef) (ξ η : Space) (i j : Fin 3) :
    ‖f η j * (2 * (π : ℂ) * Complex.I * ((ξ j - η j : ℝ) : ℂ) * g (ξ - η) i)‖ ≤
      2 * π * (‖f η‖ * (‖ξ - η‖ * ‖g (ξ - η)‖)) := by
  have a1 := PiLp.norm_apply_le (f η) j
  have a2 : |ξ j - η j| ≤ ‖ξ - η‖ := by
    have := PiLp.norm_apply_le (ξ - η) j
    simpa [Real.norm_eq_abs] using this
  have a3 := PiLp.norm_apply_le (g (ξ - η)) i
  have e : ‖f η j * (2 * (π : ℂ) * Complex.I * ((ξ j - η j : ℝ) : ℂ) * g (ξ - η) i)‖ =
      2 * π * (‖f η j‖ * (|ξ j - η j| * ‖g (ξ - η) i‖)) := by
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
      abs_of_pos Real.pi_pos]
    ring
  rw [e]
  have hp : 0 ≤ 2 * π := by positivity
  gcongr

private theorem integrable_advTerm {f g : Space → Coef} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (ξ : Space) (h : convMass f g ξ < ⊤) (i j : Fin 3) :
    Integrable (fun η => f η j * (2 * (π : ℂ) * Complex.I * ((ξ j - η j : ℝ) : ℂ) * g (ξ - η) i))
      volume := by
  refine ⟨?_, ?_⟩
  · have h1 : AEStronglyMeasurable (fun η => f η j) volume := by fun_prop
    have h2 : AEStronglyMeasurable (fun η => g (ξ - η)) volume :=
      hg.comp_measurePreserving (Measure.measurePreserving_sub_left volume ξ)
    have key : ∀ u : Space → Coef, AEStronglyMeasurable u volume →
        AEStronglyMeasurable (fun η => u η i) volume := fun u hu => by fun_prop
    have h3 : AEStronglyMeasurable (fun η => g (ξ - η) i) volume := key _ h2
    have h4 : Continuous (fun η : Space => ((ξ j - η j : ℝ) : ℂ)) := by fun_prop
    exact h1.mul ((aestronglyMeasurable_const.mul h4.aestronglyMeasurable).mul h3)
  · unfold HasFiniteIntegral
    calc ∫⁻ η, ‖f η j * (2 * (π : ℂ) * Complex.I * ((ξ j - η j : ℝ) : ℂ) * g (ξ - η) i)‖ₑ
        ≤ ∫⁻ η, ENNReal.ofReal (2 * π) * (‖f η‖ₑ * (‖ξ - η‖ₑ * ‖g (ξ - η)‖ₑ)) := by
          refine lintegral_mono (fun η => ?_)
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
            ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (norm_advTerm_le f g ξ η i j)
      _ = ENNReal.ofReal (2 * π) * convMass f g ξ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

/-- The advection term `advectionBilin` respects differences in its first argument at a frequency
`ξ` where the integrals `convMass` are finite. For symbols `f`, `f'`, `g` that are measurable up to
null sets with `convMass f g ξ` and `convMass f' g ξ` finite, `advectionBilin (f - f') g ξ =
advectionBilin f g ξ - advectionBilin f' g ξ`. -/
theorem advectionBilin_sub_left {f f' g : Space → Coef} (hf : AEStronglyMeasurable f volume)
    (hf' : AEStronglyMeasurable f' volume) (hg : AEStronglyMeasurable g volume) (ξ : Space)
    (h1 : convMass f g ξ < ⊤) (h2 : convMass f' g ξ < ⊤) :
    advectionBilin (f - f') g ξ = advectionBilin f g ξ - advectionBilin f' g ξ := by
  ext i
  simp only [advectionBilin, convC, Pi.sub_apply, PiLp.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [sub_mul]
  exact integral_sub (integrable_advTerm hf hg ξ h1 i j) (integrable_advTerm hf' hg ξ h2 i j)

/-- The advection term `advectionBilin` respects differences in its second argument at a frequency
`ξ` where the integrals `convMass` are finite. For symbols `f`, `g`, `g'` that are measurable up to
null sets with `convMass f g ξ` and `convMass f g' ξ` finite, `advectionBilin f (g - g') ξ =
advectionBilin f g ξ - advectionBilin f g' ξ`. -/
theorem advectionBilin_sub_right {f g g' : Space → Coef} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (hg' : AEStronglyMeasurable g' volume) (ξ : Space)
    (h1 : convMass f g ξ < ⊤) (h2 : convMass f g' ξ < ⊤) :
    advectionBilin f (g - g') ξ = advectionBilin f g ξ - advectionBilin f g' ξ := by
  ext i
  simp only [advectionBilin, convC, Pi.sub_apply, PiLp.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [mul_sub]
  exact integral_sub (integrable_advTerm hf hg ξ h1 i j) (integrable_advTerm hf hg' ξ h2 i j)

end Breakdown.SmoothFlow

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.Notation

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import PDE.Analysis.Integration.ConvolutionL2
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Mollification of scalar L² functions

Convolution of a scalar L² function with a normalized smooth bump on ℝ³ is smooth, square
integrable and contractive in L². Square integrability and the contraction come from LeanPDE's
bounded convolution operator on L², whose norm is at most the L¹ norm of the kernel, here one.

## Main definitions

* `scalarMollification`: convolution with the normalized bump.

## Main results

* `scalarMollification_smooth`: the mollification is smooth.
* `scalarMollification_energy_le`: mollification does not increase the L² norm.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace
open scoped ContDiff Convolution

/-- The convolution of `f` with the normalized bump `φ`. -/
@[expose] def scalarMollification (φ : ContDiffBump (0 : ℝ^3)) (f : ℝ^3 → ℝ) : ℝ^3 → ℝ :=
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

/-- The mollification of an L² function is smooth. -/
theorem scalarMollification_smooth (φ : ContDiffBump (0 : ℝ^3))
    (f : ℝ^3 → ℝ) (hf : MemLp f 2 volume) :
    ContDiff ℝ ∞ (scalarMollification φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.contDiff_normed (hf.locallyIntegrable (by norm_num))

/-- The mollification of an L² function is in L². -/
theorem scalarMollification_memLp (φ : ContDiffBump (0 : ℝ^3))
    (f : ℝ^3 → ℝ) (hf : MemLp f 2 volume) :
    MemLp (scalarMollification φ f) 2 volume :=
  PDE.Analysis.memLp_convolution_two φ.integrable_normed hf

/-- Mollification does not increase the L² norm. -/
theorem scalarMollification_energy_le (φ : ContDiffBump (0 : ℝ^3))
    (f : ℝ^3 → ℝ) (hf : MemLp f 2 volume) :
    lpNorm (scalarMollification φ f) 2 volume ^ 2 ≤ lpNorm f 2 volume ^ 2 := by
  have hk := φ.integrable_normed (μ := (volume : Measure ℝ^3))
  let T := PDE.Analysis.convolutionL2CLM (E := ℝ) (n := 3) _ hk
  have hT : ‖T‖ ≤ 1 := by
    simpa [abs_of_nonneg (φ.nonneg_normed _), φ.integral_normed] using
      PDE.Analysis.norm_convolutionL2CLM_le (E := ℝ) (n := 3) _ hk
  have hae : scalarMollification φ f =ᵐ[volume] T (hf.toLp f) :=
    ((PDE.Analysis.convolutionL2CLM_ae_eq _ hk _).trans (Filter.EventuallyEq.of_eq
      (convolution_congr _ Filter.EventuallyEq.rfl hf.coeFn_toLp))).symm
  have hle : ‖T (hf.toLp f)‖ ≤ ‖hf.toLp f‖ :=
    (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hT)
  rw [Lp.norm_def, ← eLpNorm_congr_ae hae, Lp.norm_toLp] at hle
  exact pow_le_pow_left₀ lpNorm_nonneg hle 2

end EulerMeanHarmonic

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations

public import Euler.Original.Transverse.Fixed.SpaceInverse
import Euler.Analysis.Time.Lp.Coefficient.Map
import Euler.Analysis.Hilbert.Coercive.Parameter

/-!
# Parameter regularity of the transverse inverse

The fixed-space operator of (3.27) is assembled from the coefficient paths and their Bochner
multipliers, and its coercive inverse is the transverse solver. If the coefficients are `C^n` in
a parameter, then so are the operator and the solver.

## Main results

* `contDiff_adjoint`: `x ↦ A(x)ᵀ` is `C^n` when `A` is.
* `contDiff_fixedFrameDerivative`, `contDiff_fixedFramePrimitive`, `contDiff_fixedFrameOperator`:
  regularity of the fixed-space maps.
* `contDiff_fixedFrameSolver`, `contDiff_fixedFrameSolution`: regularity of the solver and of
  the solution for a parameterized forcing.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

open scoped ContDiff

namespace Euler.TransverseParameterRegularity

open Set InnerProductSpace ContinuousLinearMap Euler.TimeLp Euler.TerminalTimePrimitive
  Euler.VolterraConvolution Euler.TimeH1FrameTransport Euler.TimeLpCoefficientMap
  Euler.TransverseVariationalInverse Euler.TransverseGramInverse Euler.TransverseFixedSpaceInverse
  Euler.HilbertCoerciveParameter

variable {P U E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (H : P → C(Icc (0 : ℝ) T, E →L[ℝ] E))
  {n : ℕ∞ω}

/-- If `A` is `C^n` in the parameter, then so is `x ↦ A(x)ᵀ`. -/
theorem contDiff_adjoint {A : P → U →L[ℝ] E} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun x ↦ (A x).adjoint) := by
  have hAdj : ContDiff ℝ n (realAdjoint (U := U) (E := E)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
      (E := U →L[ℝ] E) (F := E →L[ℝ] U) _
  exact hAdj.comp hA

omit [CompleteSpace U] [CompleteSpace E] in
/-- `x ↦ fixedFrameDerivative (Q x) (Q₁ x)` is `C^n` when `Q` and `Q₁` are. -/
theorem contDiff_fixedFrameDerivative (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁) :
    ContDiff ℝ n (fun x ↦ fixedFrameDerivative T hT (Q x) (Q₁ x)) := by
  exact (contDiff_productDerivative T hT Q Q₁ hQ hQ₁).clm_comp contDiff_const

omit [CompleteSpace U] [CompleteSpace E] in
/-- `x ↦ fixedFramePrimitive (Q x) (Q₁ x)` is `C^n` when `Q` and `Q₁` are. -/
theorem contDiff_fixedFramePrimitive (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁) :
    ContDiff ℝ n (fun x ↦ fixedFramePrimitive T hT (Q x) (Q₁ x)) := by
  exact contDiff_const.clm_comp (contDiff_fixedFrameDerivative T hT Q Q₁ hQ hQ₁)

/-- `x ↦ fixedFrameOperator (Q x) (Q₁ x) (H x)` is `C^n` when `Q`, `Q₁` and `H` are. -/
theorem contDiff_fixedFrameOperator (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁)
    (hH : ContDiff ℝ n H) :
    ContDiff ℝ n (fun x ↦ fixedFrameOperator T hT (Q x) (Q₁ x) (H x)) := by
  have hD := contDiff_fixedFrameDerivative T hT Q Q₁ hQ hQ₁
  have hA : ContDiff ℝ n (fun x ↦ dirichletOperator (primitiveTimeLp T hT)
      (timeMultiplier T hT (H x))) := by
    exact contDiff_const.sub
      (contDiff_const.clm_comp ((contDiff_timeMultiplier T hT H hH).clm_comp contDiff_const))
  exact ((realAdjoint (U := zeroTraceDerivatives (U := U) T hT)
    (E := TimeLp T E)).contDiff.comp hD).clm_comp (hA.clm_comp hD)

variable (c : ℝ) (hc : 0 < c)
  (hLower : ∀ x t v, c * ‖v‖ ^ 2 ≤ ‖Q x t v‖ ^ 2)
  (hd : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (Q x)) (Q₁ x t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K)
  (hPotential : ∀ x t v, ⟪H x t v, v⟫_ℝ ≤ K * ‖v‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)

/-- The fixed-space solver is `C^n` in the parameter when `Q`, `Q₁` and `H` are. -/
private theorem contDiff_fixedFrameSolver (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁)
    (hH : ContDiff ℝ n H) :
    ContDiff ℝ n (fun x ↦
      fixedFrameSolver T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
        K hK (hPotential x) hsmall) := by
  have hA := contDiff_fixedFrameOperator T hT Q Q₁ H hQ hQ₁ hH
  have hi := contDiff_coerciveInverse_variable
    (fun x ↦ fixedFrameOperator T hT (Q x) (Q₁ x) (H x))
    (fun x ↦ fixedCoercivity T (Q x) (Q₁ x) c)
    (fun x ↦ fixedCoercivity_pos T hT (Q x) (Q₁ x) c hc)
    (fun x ↦ fixedFrameOperator_coercive T hT (Q x) (Q₁ x) (H x)
      c hc (hLower x) (hd x) K hK (hPotential x) hsmall) hA
  have hZ := contDiff_fixedFramePrimitive T hT Q Q₁ hQ hQ₁
  exact hi.clm_comp (contDiff_adjoint hZ).neg

/-- The solution for a `C^n` forcing `f x` is `C^n` in the parameter. -/
theorem contDiff_fixedFrameSolution (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁)
    (hH : ContDiff ℝ n H) (f : P → TimeLp T E) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦
      fixedFrameSolver T hT (Q x) (Q₁ x) (H x) c hc (hLower x) (hd x)
        K hK (hPotential x) hsmall (f x)) :=
  (contDiff_fixedFrameSolver T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH).clm_apply
      hf

end Euler.TransverseParameterRegularity

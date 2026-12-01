/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Gevrey.Basic
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Uniform-in-time factorial bounds for the strong mean solution

The H¹ reconstruction bounds the continuous coordinate velocity uniformly in time. The
continuous Gram inverse then controls the acceleration and the physical time derivative `B_t`.
These are the uniform-time Gevrey bounds used in Lemma 3.2.

## Main definitions

* `coordinateTraceCost`: the H¹ trace cost for unit jet amplitudes.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4, 8.3 and 8.4.
-/

public section

noncomputable section

namespace Euler.MeanStrongContinuousGevrey



/-- The fixed H¹ trace cost for unit velocity and acceleration jet amplitudes. -/
@[expose] def coordinateTraceCost (T : ℝ) : ℝ := T⁻¹*Real.sqrt T+2*Real.sqrt T

/-- The coordinate trace cost is nonnegative. -/
theorem coordinateTraceCost_nonneg (T : ℝ) (hT : 0 ≤ T) : 0 ≤ coordinateTraceCost T := by cas

end Euler.MeanStrongContinuousGevrey

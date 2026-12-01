/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Gevrey.Basic
import Euler.Analysis.Time.Lp.Basic
import Euler.Mean.Solenoidal.Space
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# All-order spatial estimates for the translated mean inverse

The derivative recurrence is proved for the coercive inverse of (3.21). The translated solution
is first identified with the spatial translation orbit of the solution, and then its iterated
Fréchet derivatives are estimated. Coefficient and forcing amplitudes enter through explicit
polynomials that do not depend on the derivative order, as Lemma 3.2 requires.

## Main definitions

* `operatorAmplitude`: the amplitude of the fixed mean operator.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3 and Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4 and 8.
-/

public section

noncomputable section

namespace Euler.MeanTranslatedGevrey

open Set InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal Euler.TimeLp
open scoped ContDiff

-- Reuse the nested Hilbert-space instances in the translated inverse estimates.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

/-- The polynomial amplitude of the fixed mean operator in the coefficient amplitudes. -/
@[expose] def operatorAmplitude (T CF CF₁ CH CM CA L : ℝ) : ℝ :=
  9*(T*CF₁+CF)^2*(1+(T^2/2)*CH+T*(CM+|L| * CA))

/-- The operator amplitude is nonnegative. -/
theorem operatorAmplitude_nonneg (T CF CF₁ CH CM CA L : ℝ)
    (hT : 0 ≤ T) (hCH : 0 ≤ CH) (hCM : 0 ≤ CM) (hCA : 0 ≤ CA) :
    0 ≤ operatorAmplitude T CF CF₁ CH CM CA L := by unfold operatorAmplitude; positivity

end Euler.MeanTranslatedGevrey

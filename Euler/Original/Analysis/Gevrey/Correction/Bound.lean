/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Gevrey.Norms.Stability.UniformConstants
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Cutoff-independent constants for the correction forcing

The seven forcing terms of the differentiated correction equation are bounded with three explicit
constants: `sourceConstant` for the order-zero source, `transportConstant` for the base transport
and lower pressure commutators, and `lossConstant` for the radius loss. They depend only on the
fixed coefficient bound and the fixed inverse majorant, not on the derivative cutoff `m` or the
viscosity `ν`, which is what the energy inequality (3.55) in the proof of Lemma 3.3 of §3.6
requires. The docstrings of the constants explain the numbers `3136`, `5461` and `5460`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6: Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.GevreyCorrectionBound

open MeasureTheory InnerProductSpace Euler.BaseTransportL2 Euler.H6Nonlinear

variable (period : ℝ) [Fact (0 < period)]

/-- The coefficient multiplying the order-zero forcing.
The `3136 = 448 + 2688 = 7*448` collects the two coefficient contributions:
`448 = 64*7` bounds the H⁶ coefficient block (64 times the seven levels `r ≤ 6`, see
`coefficientBlock_zero_le`), and `2688 = 6*448` comes from `baseCoefficientSum ≤ 6*B`. -/
@[expose] def sourceConstant (B M : ℝ) : ℝ := 1 + 2 * M * (3136 * B + 1)

/-- The coefficient for base transport and the lower-order nonlinear pressure commutator.
Here `5461 = ∑_{k ≤ 6} 4^k` is the number of base words of length at most six
(`card_baseWord_six`), `5460 = ∑_{1 ≤ k ≤ 6} 4^k` is the gradient H⁵ to H⁶ factor of
`gradientFive_le_six`, and `2688 = 6*448` is the base coefficient sum factor. -/
@[expose] def transportConstant (B M : ℝ) : ℝ :=
  5461 * baseTransportConstant period + 2688 * B * (4 * M * (5460 * lowerProductConstant period 3))

/-- The coefficient for the external radius loss. -/
@[expose] def lossConstant (M : ℝ) : ℝ := (2 + 8 * M) * productConstant period 3

omit [Fact (0 < period)] in
/-- The source constant is nonnegative. -/
theorem sourceConstant_nonneg {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) : 0 ≤ sourceConstant B M := by cas

/-- The transport constant is nonnegative. -/
theorem transportConstant_nonneg {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    0 ≤ transportConstant period B M := by
  unfold transportConstant
  exact add_nonneg (mul_nonneg (by norm_num) (baseTransportConstant_nonneg period))
    (mul_nonneg (mul_nonneg (by norm_num) hB)
      (mul_nonneg (mul_nonneg (by norm_num) hM)
          (mul_nonneg (by norm_num) (lowerProductConstant_nonneg period 3))))

/-- The loss constant is nonnegative. -/
theorem lossConstant_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ lossConstant period M :=
  mul_nonneg (by linarith) (productConstant_nonneg period 3)

end Euler.GevreyCorrectionBound

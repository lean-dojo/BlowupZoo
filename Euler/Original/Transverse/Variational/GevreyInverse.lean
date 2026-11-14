/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Variational.CoefficientGevrey
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Uniform factorial bounds for the transverse inverse

The inverse of the fixed-space coercivity constant is bounded by an explicit polynomial in the
interval length, the frame bounds and the reciprocal lower frame bound. These constants do not
depend on the derivative order, as the uniform radius of Lemma 3.2(b) requires.

## Main definitions

* `transportCeiling`: the constant `1 + ((2 c⁻² C₀² C₁ + c⁻¹ C₁) T + c⁻¹ C₀)`.
* `inverseCost`: the constant `2 transportCeiling²`.

## Main results

* `fixedCoercivity_inv_le`: `fixedCoercivity⁻¹ ≤ inverseCost`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4, 8.3 and 8.4.
-/

public section

noncomputable section

open scoped ContDiff

namespace Euler.TransverseGevreyInverse

open Set InnerProductSpace ContinuousLinearMap Euler.TimeH1FrameTransport
  Euler.TransverseFixedSpaceInverse


/-- The constant `1 + ((2 c⁻² C₀² C₁ + c⁻¹ C₁) T + c⁻¹ C₀)`, which bounds `transportCost`. -/
@[expose] def transportCeiling (T C₀ C₁ c : ℝ) : ℝ :=
  1 + ((2*(c⁻¹)^2*C₀^2*C₁ + c⁻¹*C₁)*T + c⁻¹*C₀)

/-- The constant `2 transportCeiling²`, which bounds the inverse coercivity constant. -/
@[expose] def inverseCost (T C₀ C₁ c : ℝ) : ℝ := 2 * (transportCeiling T C₀ C₁ c) ^ 2

variable {P U E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace U] [CompleteSpace E] in
/-- If `‖Q‖ ≤ C₀` and `‖Q₁‖ ≤ C₁`, then `fixedCoercivity⁻¹ ≤ inverseCost T C₀ C₁ c`. -/
theorem fixedCoercivity_inv_le (T : ℝ) (hT : 0 ≤ T)
    (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (c : ℝ) (hc : 0 < c) (C₀ C₁ : ℝ)
    (hQ : ‖Q‖ ≤ C₀) (hQ₁ : ‖Q₁‖ ≤ C₁) :
    (fixedCoercivity T Q Q₁ c)⁻¹ ≤ inverseCost T C₀ C₁ c := by
  have ht : transportCost T Q Q₁ c ≤ transportCeiling T C₀ C₁ c := by
    unfold transportCost transportCeiling
    gcongr
  have ht0 := (transportCost_pos T hT Q Q₁ c hc).le
  have he : (fixedCoercivity T Q Q₁ c)⁻¹ = 2*(transportCost T Q Q₁ c)^2 := by
    simp only [fixedCoercivity, div_eq_mul_inv, mul_inv_rev, inv_pow, inv_inv]
  rw [he]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht 2) (by norm_num)

end Euler.TransverseGevreyInverse

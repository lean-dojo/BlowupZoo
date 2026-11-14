/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Budgets.Weighted.Advection
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# One coefficient cost for all packet terms

A coefficient budget bounds the derivatives of the inverse frame, the strain and the normal by
`amplitude · majorant Rc 0 n`. From it come the multiplier cost of one coefficient product and
the slow and fast costs of the advection terms of (3.35). The single
`termCost = 2 (1 + multiplierCost + slowCost)` dominates twice each of them, so every elementary
term of the forcing has the same budget.

## Main definitions

* `CoefficientBudget`: derivative bounds for the inverse frame, the strain and the normal.
* `CoefficientBudget.termCost`: the common cost of all terms.

## Main results

* `CoefficientBudget.slow_bound`, `CoefficientBudget.fast_bound`: normalized word bounds for the
  slow and fast advection of two jets with unit budget.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketPointJets Euler.PacketProfileRecursion Euler.MeanCoefficients
  Euler.ParameterWordGevrey Euler.Gevrey Euler.CylinderPathProduct
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] {O : Operators}

/-- Derivative bounds, at one radius and amplitude, for the coefficients of the recursion. -/
structure CoefficientBudget (C : CoefficientData P T O) where
  /-- The coefficient radius. -/
  Rc : ℝ
  /-- The coefficient amplitude. -/
  amplitude : ℝ
  /-- The radius is nonnegative. -/
  Rc_nonneg : 0 ≤ Rc
  /-- The amplitude is nonnegative. -/
  amplitude_nonneg : 0 ≤ amplitude
  /-- Derivative bounds for the inverse frame. -/
  inverse_bound : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath C.inverse.path) a‖ ≤
    amplitude*majorant Rc 0 n
  /-- Derivative bounds for the strain. -/
  strain_bound : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath C.strain.path) a‖ ≤
    amplitude*majorant Rc 0 n
  /-- Derivative bounds for the normal. -/
  normal_bound : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath C.normal.path) a‖ ≤
    amplitude*majorant Rc 0 n

namespace CoefficientBudget

variable {C : CoefficientData P T O} (B : CoefficientBudget C)

/-- The cost `3 sobolevCoefficientAmplitude` of one coefficient multiplication. -/
@[expose] def multiplierCost : ℝ := 3*sobolevCoefficientAmplitude (Fin 4) 6 B.Rc B.amplitude
/-- The cost of a slow advection term. -/
@[expose] def slowCost : ℝ := 9*productBlockConstant P*B.multiplierCost
/-- The cost of a fast advection term. -/
@[expose] def fastCost : ℝ := 3*productBlockConstant P*B.multiplierCost
/-- The cost `1 + multiplierCost` of the linear term. -/
@[expose] def linearCost : ℝ := 1+B.multiplierCost
/-- The common cost `2 (1 + multiplierCost + slowCost)` of all terms. -/
@[expose] def termCost : ℝ := 2*(1+B.multiplierCost+B.slowCost)

omit [Fact (0 < P)] in
/-- The multiplier cost is nonnegative. -/
theorem multiplierCost_nonneg : 0 ≤ B.multiplierCost :=
  mul_nonneg (by norm_num) (sobolevCoefficientAmplitude_nonneg 6 B.Rc B.amplitude
    B.Rc_nonneg B.amplitude_nonneg)

/-- The slow cost is nonnegative. -/
theorem slowCost_nonneg : 0 ≤ B.slowCost :=
  mul_nonneg (mul_nonneg (by norm_num) (productBlockConstant_nonneg P)) B.multiplierCost_nonneg

/-- The fast cost is nonnegative. -/
theorem fastCost_nonneg : 0 ≤ B.fastCost :=
  mul_nonneg (mul_nonneg (by norm_num) (productBlockConstant_nonneg P)) B.multiplierCost_nonneg

/-- The fast cost is at most the slow cost. -/
theorem fastCost_le_slowCost : B.fastCost ≤ B.slowCost := by
  unfold fastCost slowCost
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 9) (productBlockConstant_nonneg P))
    B.multiplierCost_nonneg

omit [Fact (0 < P)] in
/-- The linear cost is nonnegative. -/
theorem linearCost_nonneg : 0 ≤ B.linearCost := add_nonneg zero_le_one B.multiplierCost_nonneg

/-- The term cost is nonnegative. -/
theorem termCost_nonneg : 0 ≤ B.termCost := by
  have hm := B.multiplierCost_nonneg
  have hs := B.slowCost_nonneg
  unfold termCost
  positivity

/-- The term cost is at least one. -/
theorem one_le_termCost : 1 ≤ B.termCost := by
  have hm := B.multiplierCost_nonneg
  have hs := B.slowCost_nonneg
  unfold termCost
  linarith

/-- Twice the slow cost is at most the term cost. -/
theorem twice_slowCost_le : 2*B.slowCost ≤ B.termCost := by
  have hm := B.multiplierCost_nonneg
  unfold termCost
  linarith

/-- Twice the fast cost is at most the term cost. -/
theorem twice_fastCost_le : 2*B.fastCost ≤ B.termCost :=
  (mul_le_mul_of_nonneg_left B.fastCost_le_slowCost (by norm_num)).trans B.twice_slowCost_le

/-- Twice the linear cost is at most the term cost. -/
theorem twice_linearCost_le : 2*B.linearCost ≤ B.termCost := by
  have hs := B.slowCost_nonneg
  unfold termCost linearCost
  linarith

/-- Twice the multiplier cost is at most the term cost. -/
theorem twice_multiplierCost_le : 2*B.multiplierCost ≤ B.termCost := by
  have hs := B.slowCost_nonneg
  unfold termCost
  linarith

variable {J K : Domain → VectorJet} (G : SpatialJetField P T J) (H : SpatialJetField P T K)
  (hT : 0 ≤ T) (g h b : C(Icc (0 : ℝ) T, ℝ))
  (hg : ∀ t, 0 < g t) (hh : ∀ t, 0 < h t) (hb : ∀ t, 0 < b t)

/-- Normalized word bound for the slow advection of two unit-budget jets. -/
theorem slow_bound {R : ℝ} {d e : ℕ}
    (hG : (G.field.normalized hT g hg).WordBound 6 R 1 d)
    (hH : (H.field.normalized hT h hh).WordBound 6 R 1 e)
    (hR : 0 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) B.Rc ≤ R)
    (hp : ∀ t, g t * h t ≤ b t) :
    ((SpatialJetField.slowAdvection C.inverse G H).normalized hT b hb).WordBound 6 R
      B.slowCost (d+e+1) := by
  have hbound := G.slowAdvection_normalized_bound H hT g h b hg hh hb C.inverse hG hH
    hR zero_le_one zero_le_one B.Rc B.amplitude B.Rc_nonneg B.amplitude_nonneg hRc
    B.inverse_bound 1 zero_le_one
    (productProfileRatio_abs_le g h b (fun t ↦ (hg t).le) (fun t ↦ (hh t).le) hb 1
      (by simpa only [one_mul] using hp))
  simpa only [one_mul, mul_one, slowCost, multiplierCost] using hbound

/-- Normalized word bound for the fast advection of two unit-budget jets. -/
theorem fast_bound {R : ℝ} {d e : ℕ}
    (hG : (G.field.normalized hT g hg).WordBound 6 R 1 d)
    (hH : (H.field.normalized hT h hh).WordBound 6 R 1 e)
    (hR : 0 ≤ R) (hRc : sobolevCoefficientRadius (Fin 4) B.Rc ≤ R)
    (hp : ∀ t, g t * h t ≤ b t) :
    ((SpatialJetField.fastAdvection C.normal G H).normalized hT b hb).WordBound 6 R
      B.fastCost (d+e+1) := by
  have hbound := G.fastAdvection_normalized_bound H hT g h b hg hh hb C.normal hG hH
    hR zero_le_one zero_le_one B.Rc B.amplitude B.Rc_nonneg B.amplitude_nonneg hRc
    B.normal_bound 1 zero_le_one
    (productProfileRatio_abs_le g h b (fun t ↦ (hg t).le) (fun t ↦ (hh t).le) hb 1
      (by simpa only [one_mul] using hp))
  simpa only [one_mul, mul_one, fastCost, multiplierCost] using hbound

end CoefficientBudget
end Euler.PacketCylinderField

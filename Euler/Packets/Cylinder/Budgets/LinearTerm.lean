/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Budgets.Term
public import Euler.Packets.Time.Profiles
public import Euler.Packets.Time.Arithmetic.ShiftArithmetic

/-!
# Budgets of the linear and pressure terms

The time derivative of the previous corrector, its strain term, and the previous pressure
gradient pulled back by the inverse frame obey the fixed term cost of the coefficient budget.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5: the linear terms `C_{p-1,t}`, `M C_{p-1}` and `dπ_{p-1}` of (3.35).
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.CoefficientBudget

open Set Euler.PacketProfileRecursion Euler.ParameterWordGevrey Euler.PacketTimeProfile
  Euler.PacketShiftArithmetic

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {C : CoefficientData P T O}
  (B : CoefficientBudget C)

/-- The slow cost is at most the term cost. -/
theorem slowCost_le : B.slowCost ≤ B.termCost := by
  have h := B.twice_slowCost_le
  have h0 := B.slowCost_nonneg
  linarith

/-- The fast cost is at most the term cost. -/
theorem fastCost_le : B.fastCost ≤ B.termCost := B.fastCost_le_slowCost.trans B.slowCost_le

variable (hT : 0 < T) (S : Scales (Icc (0 : ℝ) T)) (p : ℕ)
  (b : C(Icc (0 : ℝ) T, ℝ)) (hb : ∀ t, 0 < b t)

/-- Budget of the linear term from the previous corrector. -/
theorem previousLinear_bound {raw raw_t : VectorField}
    (G : Field P T raw) (H : Field P T raw_t) (htime : TimeDerivative hT.le G H)
    {R : ℝ}
    (hG : (G.normalized hT.le (S.high (p - 1)) (S.high_pos (p - 1))).WordBound 6 R 1
      (highShift (p - 1)))
    (hH : (H.normalized hT.le (S.high (p - 1)) (S.high_pos (p - 1))).WordBound 6 R 1
      (highShift (p - 1)))
    (hRc : sobolevCoefficientRadius (Fin 4) B.Rc ≤ R)
    (hprofile : ∀ t, S.high (p - 1) t ≤ b t) :
    ((Field.linearPart C.strain G H hT htime O.interval C.interval_eq).normalized hT.le b
      hb).WordBound
      6 R B.linearCost (highShift (p-1)) := by
  have hm := Field.WordBound.normalized_linearPart hT.le (S.high (p-1)) (S.high_pos (p-1))
    C.strain G H hT htime O.interval C.interval_eq hG hH
    B.Rc B.amplitude B.Rc_nonneg B.amplitude_nonneg zero_le_one hRc B.strain_bound
  have h := hm.enlargeProfile hT.le b hb hprofile
  simpa only [linearCost, multiplierCost, mul_one] using h

/-- Budget of the previous pressure term. -/
theorem previousPressure_bound (q : ScalarField) (G : Field P T (pressureGradient q))
    {R : ℝ}
    (hG : (G.normalized hT.le (S.high (p - 1)) (S.high_pos (p - 1))).WordBound 6 R 1
      (highShift (p - 1)))
    (hRc : sobolevCoefficientRadius (Fin 4) B.Rc ≤ R)
    (hprofile : ∀ t, S.high (p - 1) t ≤ b t) :
    ((Field.slowPressure C.inverse q G).normalized hT.le b hb).WordBound 6 R B.multiplierCost
      (highShift (p-1)) := by
  have hm := Field.WordBound.normalized_slowPressure hT.le (S.high (p-1)) (S.high_pos (p-1))
    C.inverse q G hG B.Rc B.amplitude B.Rc_nonneg B.amplitude_nonneg zero_le_one hRc B.inverse_bound
  have h := hm.enlargeProfile hT.le b hb hprofile
  simpa only [multiplierCost, mul_one] using h

end Euler.PacketCylinderField.CoefficientBudget

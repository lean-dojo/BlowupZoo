/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.PolynomialCostMajorant

public import Euler.Packets.Initialized.Radius.Polynomial
public import Euler.Packets.Source.Fields.Regularity.PrimitiveBounds
public import Euler.Packets.Scales.Five.CostGuards

/-!
# Polynomial bound on the five costs

A fixed polynomial bounds all five costs at the common radius of a packet branch. The bound is
`uniformConstant W^uniformPower` whenever `W` bounds the source data, see
`Euler.PacketTerminalDatum.UniformSourceBudget.five_costs_bound`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 9 to 13.
-/

public section

noncomputable section

namespace Euler.PacketInitializedCost

open Euler.PacketTerminalDatum Euler.PolynomialCost

/-- The envelope `1 + W` plus the radius and primitive envelopes. -/
@[expose] def envelope (W : ℝ) : ℝ := 1+W+Euler.PacketRadiusPolynomial.radiusEnvelope W+
  Euler.PacketCorrectionPrimitive.primitiveEnvelope period W

/-- The polynomial whose value at `W` is the five-cost bound. -/
@[expose] def polynomial : Polynomial ℝ :=
  Polynomial.C (Euler.PacketFiveCost.costConstant period)*
    (1+Polynomial.X+Euler.PacketRadiusPolynomial.radiusPolynomial+
      Euler.PacketCorrectionPrimitive.primitivePolynomial period)^(Euler.PacketFiveCost.costPower
          period)

/-- The coefficient of the monomial bound. -/
def uniformConstant : ℝ := coefficientCost polynomial
/-- The degree of the monomial bound. -/
@[expose] def uniformPower : ℕ := polynomial.natDegree

/-- The uniform constant is positive. -/
theorem uniformConstant_pos : 0 < uniformConstant := coefficientCost_pos _

/-- The polynomial evaluates to the five-cost bound. -/
theorem polynomial_eval (W : ℝ) : polynomial.eval W=
    Euler.PacketFiveCost.costConstant period*
      (envelope W)^Euler.PacketFiveCost.costPower period := by
  unfold polynomial envelope
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Euler.PacketRadiusPolynomial.radiusPolynomial_eval,
    Euler.PacketCorrectionPrimitive.primitivePolynomial_eval]

/-- The five-cost bound is at most `uniformConstant W^uniformPower` for `W ≥ 1`. -/
theorem envelope_bound (W : ℝ) (hW : 1 ≤ W) :
    Euler.PacketFiveCost.costConstant period*(envelope W)^Euler.PacketFiveCost.costPower period ≤
      uniformConstant*W^uniformPower := by
  rw [← polynomial_eval]
  exact (le_abs_self _).trans (eval_bound polynomial W hW)

end Euler.PacketInitializedCost

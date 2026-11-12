/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.PolynomialCostMajorant

public import Euler.Packets.Initialized.Initial
public import Euler.Construction.Scales.Source.Bounds.UniformEnvelope

/-!
# The initial costs as polynomials

At each fixed Sobolev order `s`, the costs of the two initial increments are fixed polynomials
in the packet parameter, as needed for the bounds (3.17) with prefactor `P^{cm}`. The frequency
`k` and the amplitude `α` stay outside these polynomials. `envelope` dominates both costs
(`costs_le_envelope`) and is the value of `polynomial`. `sourcePolynomial` composes it with the
profile, radius and correction envelopes, and `source_bound` gives the bound
`sourceConstant s · X^{sourcePower s}`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketInitialCost

open Finset Euler.PhysicalL2Scaling Euler.PacketTerminalDatum Euler.PacketInitial
  Euler.PacketPhysicalCost Euler.PacketFiveCost Euler.PolynomialCost

/-- The polynomial `∑_{n ≤ s} Rⁿ (n!)²` with a polynomial radius `R`. -/
def jetPolynomialMap (R : Polynomial ℝ) (s : ℕ) : Polynomial ℝ :=
  ∑ n ∈ range (s+1), R^n*Polynomial.C ((n.factorial : ℝ)^2)

/-- Evaluating `jetPolynomialMap` gives `jetPolynomial`. -/
private theorem jetPolynomialMap_eval (R : Polynomial ℝ) (s : ℕ) (X : ℝ) :
    (jetPolynomialMap R s).eval X=jetPolynomial (R.eval X) s := by
  simp only [jetPolynomialMap, jetPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C]

/-- The polynomial form of the physical derivative cost. -/
def physicalPolynomial (R : Polynomial ℝ) (C : ℝ) (s : ℕ) : Polynomial ℝ :=
  ∑ n ∈ range (s+1), Polynomial.C ((4*C)^n*Real.sqrt (2/period+2*period))*
    jetPolynomialMap R (n+1)

/-- Evaluating `physicalPolynomial` gives `physicalDerivativeCost`. -/
private theorem physicalPolynomial_eval (R : Polynomial ℝ) (C : ℝ) (s : ℕ) (X : ℝ) :
    (physicalPolynomial R C s).eval X=physicalDerivativeCost period (R.eval X) C s := by
  simp only [physicalPolynomial, physicalDerivativeCost, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, jetPolynomialMap_eval]

/-- `jetPolynomial` is monotone in the radius. -/
private theorem jetPolynomial_mono {R S : ℝ} (hR : 0 ≤ R) (hRS : R ≤ S) (s : ℕ) :
    jetPolynomial R s ≤ jetPolynomial S s := by
  unfold jetPolynomial
  apply sum_le_sum
  intro n _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hRS n) (sq_nonneg _)

/-- The physical derivative cost is monotone in the radius and in the coordinate constant. -/
private theorem physicalDerivativeCost_mono {R S C D : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hRS : R ≤ S) (hCD : C ≤ D) (s : ℕ) :
    physicalDerivativeCost period R C s ≤ physicalDerivativeCost period S D s := by
  unfold physicalDerivativeCost
  apply sum_le_sum
  intro n _
  have hj := jetPolynomial_mono hR hRS (n+1)
  have hj0 := jetPolynomial_nonneg R hR (n+1)
  have hD := hC.trans hCD
  gcongr

/-- A common upper bound for the oscillatory and mean initial costs at order `s`. -/
def envelope (s : ℕ) (X : ℝ) : ℝ :=
  1+(highCost X X+meanCost X X)*physicalDerivativeCost period (4*X) (coordinateCost*2) s

/-- The polynomial whose value is `envelope`. -/
def polynomial (s : ℕ) : Polynomial ℝ :=
  1+(gradePolynomial 1+2*gradePolynomial 2+3)*
    physicalPolynomial (4*Polynomial.X) (coordinateCost*2) s

/-- Evaluating `polynomial` gives `envelope`. -/
private theorem polynomial_eval (s : ℕ) (X : ℝ) : (polynomial s).eval X=envelope s X := by
  unfold polynomial envelope highCost meanCost
  simp only [Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_one, Polynomial.eval_ofNat, physicalPolynomial_eval,
    Polynomial.eval_X, gradePolynomial_eval]
  ring

/-- Both initial costs are at most `envelope s X` when `R, H ≤ X`. -/
theorem costs_le_envelope (s : ℕ) (R H X : ℝ) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hRX : R ≤ X) (hHX : H ≤ X) :
    highCost R H*physicalDerivativeCost period (4*R) (coordinateCost*2) s ≤ envelope s X ∧
    meanCost R H*physicalDerivativeCost period (4*R) coordinateCost s ≤ envelope s X := by
  have hX := hR.trans hRX
  have hc : 0 ≤ coordinateCost := norm_nonneg _
  have h1 := gradeCost_mono R H X hR hH hRX hHX 1
  have h2 := gradeCost_mono R H X hR hH hRX hHX 2
  have hhigh : highCost R H ≤ highCost X X := by unfold highCost; linarith
  have hmean : meanCost R H ≤ meanCost X X := by unfold meanCost; linarith
  have hd1 := physicalDerivativeCost_mono (by positivity : 0 ≤ 4*R)
    (by positivity : 0 ≤ coordinateCost*2) (by linarith : 4*R ≤ 4*X) le_rfl s
  have hd2 := physicalDerivativeCost_mono (by positivity : 0 ≤ 4*R)
    hc (by linarith : 4*R ≤ 4*X) (by linarith : coordinateCost ≤ coordinateCost*2) s
  have hv := highCost_nonneg X X hX
  have hm := meanCost_nonneg X X hX
  have hd :=
      physicalDerivativeCost_nonneg period (4*X) (coordinateCost*2) (by positivity)
          (by positivity) s
  have hh := mul_le_mul hhigh hd1
    (physicalDerivativeCost_nonneg period (4*R) (coordinateCost*2) (by positivity) (by positivity)
      s) hv
  have hm' := mul_le_mul hmean hd2
    (physicalDerivativeCost_nonneg period (4*R) coordinateCost (by positivity) hc s) hm
  unfold envelope
  constructor
  · nlinarith only [hh, mul_nonneg hm hd]
  · nlinarith only [hm', mul_nonneg hv hd]

/-- The envelope composed with the profile, radius and correction primitive envelopes. -/
def sourcePolynomial (s : ℕ) : Polynomial ℝ :=
  (polynomial s).comp ((1+Polynomial.X+Euler.PacketRadiusPolynomial.radiusPolynomial+
    Euler.PacketCorrectionPrimitive.primitivePolynomial period).comp
        Euler.PacketUniformSource.profilePolynomial)

/-- The coefficient constant of `sourcePolynomial`. -/
def sourceConstant (s : ℕ) : ℝ := coefficientCost (sourcePolynomial s)
/-- The degree of `sourcePolynomial`. -/
def sourcePower (s : ℕ) : ℕ := (sourcePolynomial s).natDegree

/-- The source constant is positive. -/
theorem sourceConstant_pos (s : ℕ) : 0 < sourceConstant s := coefficientCost_pos _

/-- Evaluating `sourcePolynomial` gives the composed envelope. -/
private theorem sourcePolynomial_eval (s : ℕ) (X : ℝ) :
    (sourcePolynomial s).eval X=
      envelope s
          (Euler.PacketInitializedCost.envelope (Euler.PacketUniformSource.profileEnvelope X)) := by
  simp only [sourcePolynomial, Polynomial.eval_comp, polynomial_eval, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, Euler.PacketRadiusPolynomial.radiusPolynomial_eval,
    Euler.PacketCorrectionPrimitive.primitivePolynomial_eval,
    Euler.PacketUniformSource.profilePolynomial_eval, Euler.PacketInitializedCost.envelope]

/-- For `X ≥ 1`, the composed envelope is at most `sourceConstant s · X^{sourcePower s}`. -/
theorem source_bound (s : ℕ) (X : ℝ) (hX : 1 ≤ X) :
    envelope s (Euler.PacketInitializedCost.envelope
        (Euler.PacketUniformSource.profileEnvelope X)) ≤
      sourceConstant s*X^sourcePower s := by
  rw [← sourcePolynomial_eval]
  exact (le_abs_self _).trans (eval_bound (sourcePolynomial s) X hX)

end Euler.PacketInitialCost

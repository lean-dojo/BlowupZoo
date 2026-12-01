/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.PolynomialCostMajorant

public import Euler.Construction.Scales.Source.Bounds.UniformEnvelope
import Euler.Construction.Scales.Costs.PressureHessian

/-!
# Polynomial prefactor of the primary amplitude

Claim 4 of Proposition 4.1 bounds the amplitude by `α ≤ P exp(-b x_prev)` with `P` polynomial in
the stage parameters. Here `P` is made explicit: when the horizon, the child shear and the source
envelope are bounded by a common parameter `X ≥ 1`, the prefactor `4 Θ δ hchild / s₀` is at most
`envelope X = 4 X² (1 + sourceEnvelope X)`, a fixed polynomial, and hence at most
`constant · X^degree`. The main result is `primaryAmplitude_polynomial` for interior stages
(`Guards`), with decay `exp(-x/8)` whenever `σ x ≤ 2`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

namespace Euler.PacketInitialAmplitude

open Euler.PolynomialCost Euler.ParentInitializedRadius

/-- The amplitude envelope `4 X² (1 + sourceEnvelope X)`. -/
def envelope (X : ℝ) : ℝ := 4*X^2*(1+sourceEnvelope X)
/-- The amplitude envelope as a polynomial in `X`. -/
@[expose] def polynomial : Polynomial ℝ := 4*Polynomial.X^2*(1+sourcePolynomial)
/-- The coefficient cost of the envelope polynomial, so that `envelope X ≤ constant · X^degree` for
`X ≥ 1`. -/
def constant : ℝ := coefficientCost polynomial
/-- The degree of the envelope polynomial. -/
@[expose] def degree : ℕ := polynomial.natDegree

/-- The envelope constant is positive. -/
theorem constant_pos : 0 < constant := coefficientCost_pos _

/-- Evaluating the envelope polynomial gives the envelope. -/
private theorem polynomial_eval (X : ℝ) : polynomial.eval X=envelope X := by
  simp only [polynomial, envelope, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one, sourcePolynomial_eval]

/-- For `X ≥ 1`, `envelope X ≤ constant · X^degree`. -/
private theorem envelope_bound (X : ℝ) (hX : 1 ≤ X) : envelope X ≤ constant*X^degree := by
  rw [← polynomial_eval]
  exact (le_abs_self _).trans (eval_bound polynomial X hX)

/-- `H ≤ 560 H¹⁰ / ε` whenever `H ≥ 1` and `0 < ε ≤ 1`. -/
private theorem horizon_le_cost (H ε : ℝ) (hH : 1 ≤ H) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    H ≤ 560*H^10/ε := by
  have hp : H ≤ H^10 := by simpa only [pow_one] using pow_le_pow_right₀ hH (by norm_num : 1 ≤ 10)
  apply (le_div_iff₀ hε).mpr
  have hm : H*ε ≤ H := (mul_le_mul_of_nonneg_left hε1 (zero_le_one.trans hH)).trans_eq (mul_one _)
  nlinarith only [hp, hm, pow_nonneg (zero_le_one.trans hH) 10]

end Euler.PacketInitialAmplitude

namespace Euler.PacketSourceGeometry.Guards

open Set Euler.TransversePacketProvider Euler.PacketInitialAmplitude Euler.PacketUniformSource
  Euler.ParentInitializedRadius Euler.PacketPressureScale Euler.Gevrey

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T} {P : ParentFrame D τ}
  {H : HistoryData (D.initial τ hτ hτT.le)} (J : Guards hτ hτT P H)
  (hball : (1 / 2 : ℝ) ≤ J.radius)
  (L : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6)

/-- Polynomial-exponential bound `α ≤ constant · X^degree · exp(-x/8)` for the amplitude of an
interior stage, when `Θ, hchild ≤ X`, `δ ≤ 1`, the parent frame bound `C₀` is at most
`sourceEnvelope X`, and `σ x ≤ 2`. -/
theorem primaryAmplitude_polynomial (X x : ℝ) (hX : 1 ≤ X)
    (hH : P.horizon ≤ X) (hh : J.hchild ≤ X) (hδ : J.δ ≤ 1)
    (hC : L.C₀ ≤ sourceEnvelope X) (hσ : P.sigma * x ≤ 2) :
    J.primaryAmplitude hball ≤ constant*X^degree*Real.exp (-x/8) := by
  have hF : ∀ t y, ‖D.F.field t y‖ ≤ L.C₀ := by
    intro t y
    simpa only [norm_iteratedFDeriv_zero, majorant, Nat.zero_add, Nat.factorial_zero,
      Nat.cast_one, pow_zero, mul_one, one_pow] using L.frame_bound 0 t y
  have hf := (P.rayScale_inv_le_frameBound hτ hτT).trans
    (D.frameBound_le_of_frame L.C₀ L.C₀_nonneg hF)
  have hf0 : 0 ≤ (P.rayScale hτ hτT)⁻¹ :=
    (inv_pos.mpr (rayScale_pos hτ hτT P)).le
  have hfS : (P.rayScale hτ hτT)⁻¹ ≤ 1+sourceEnvelope X := by linarith only [hf, hC]
  have hS := zero_le_one.trans (sourceEnvelope_one X hX)
  have hc0 := J.child_nonneg
  have hd0 := J.delta_nonneg
  have hpref : 4*P.horizon*J.δ*J.hchild/P.rayScale hτ hτT ≤ envelope X := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ 4*X*1*X*(1+sourceEnvelope X) := by gcongr
      _ = _ := by unfold envelope; ring
  have hs := sigma_exponential_bound P.sigma x J.sigma_pos hσ
  have hp := J.primaryAmplitude_exponential hball
  apply hp.trans
  apply (mul_le_mul hpref hs (Real.exp_pos _).le ?_).trans
  · exact mul_le_mul_of_nonneg_right (envelope_bound X hX) (Real.exp_pos _).le
  · unfold envelope
    positivity

omit [CompleteSpace U] in
include J in
/-- The stage horizon is below the propagator constant `560 Θ¹⁰/ε`. -/
theorem horizon_le_growthCost : P.horizon ≤ P.growthCost :=
  horizon_le_cost P.horizon P.epsilon J.horizon_lower J.epsilon_pos J.epsilon_small

end Euler.PacketSourceGeometry.Guards

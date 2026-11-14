/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Correction.OutputPolynomial
public import Euler.Packets.Initialized.Radius.Polynomial
public import Euler.Packets.Exact.Global.Shear
public import Euler.Packets.Lifted.FlowData

/-!
# Polynomial envelopes for the physical output costs

The physical estimates of a packet stage (the gradient and pressure Hessian increments (3.13) and
(3.14) of Proposition 3.1, and the lifted-flow inputs of §3.8) are governed by a handful of explicit
constants. Each is bounded here by a fixed envelope in a single parameter `X` that dominates every
radius, amplitude and frame constant, and all envelopes are collected in `extraEnvelope`, which is
the evaluation of the fixed polynomial `extraPolynomial` (`extraPolynomial_eval`). The comparison
lemmas `physicalFixedCost_one_le`, `shearCost_le` and `hessianCost_le` bound the source costs by
these envelopes, and `extra_components` places each envelope below `extraEnvelope`. Only fixed
derivative orders appear: the `H⁶` output norms and one physical derivative.

## Main definitions

* `physicalEnvelope`, `shearEnvelope`, `hessianEnvelope`: envelopes of the source costs.
* `extraEnvelope`: the sum of all output envelopes.
* `extraPolynomial`: the polynomial that evaluates to `extraEnvelope`.

## Main results

* `extraPolynomial_eval`: `extraPolynomial` evaluates to `extraEnvelope`.
* `extra_components`: each output envelope is at most `extraEnvelope`.
* `physicalFixedCost_one_le`, `shearCost_le`, `hessianCost_le`: the source costs are at most
  their envelopes.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.8 and Proposition 3.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.6, 11 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketPhysicalCost

open Euler.PacketTerminalDatum Euler.PacketCylinderField Euler.PacketCorrectionConstants
  Euler.PacketCorrectionOutput Euler.PacketFiveCost Euler.CylinderSobolevSpace
  Euler.CylinderCoordinates Euler.PacketPhysicalGevrey Euler.PacketInverseFlowGevrey
  Euler.AllOrderDriftCorrection Euler.PacketGraphHessian Euler.ParameterWordGevrey

/-- Operator norm `‖Φ⁻¹‖` of the inverse coordinate map from the lifted tangent space. -/
@[expose] def coordinateCost : ℝ := ‖coordinateEquiv.symm.toContinuousLinearMap‖

/-- Envelope for the one-derivative physical reconstruction cost at radius and frame bound `X` and
lifted radius `S`. -/
def physicalEnvelope (X S : ℝ) : ℝ :=
  3*X*((1+18*X^2*X)*(9*X^2*(X+coordinateCost*2*S)+2))

/-- Envelope for `initializedGlobalShearCost` when the radius, profile bound and normal amplitude
are all at most `X`. -/
def shearEnvelope (X : ℝ) : ℝ :=
  coordinateCost*(sobolevEmbeddingConstant period 3*fixedVelocityGradeCost X X 1*(4*X))*X+
    (8*coordinateCost*sobolevEmbeddingConstant period 3*X*(fixedVelocityGradeCost X X 2+2))*X

/-- Envelope for `initializedPressureHessianCost` when every radius and amplitude is at most `X`. -/
def hessianEnvelope (X : ℝ) : ℝ :=
  sobolevEmbeddingConstant period 3*fixedVelocityGradeCost X X 1*X^2*(X+coordinateCost*(4*X))+
    9*X*physicalEnvelope X (4*X)*sobolevEmbeddingConstant period 3*(fixedVelocityGradeCost X X 2+2)

/-- Envelope for the time-derivative cost `6·B·(G₁+G₂+1)` of the normalized velocity. -/
@[expose] def timeEnvelope (X : ℝ) : ℝ :=
  6*Euler.PacketRadiusPolynomial.normalEnvelope X*
    (fixedVelocityGradeCost X X 1+fixedVelocityGradeCost X X 2+1)

/-- Envelope `1+‖Φ⁻¹‖·(4X+4·inverseRadiusEnvelope X)` for the physical input radius of the lifted
flow. -/
@[expose] def radiusEnvelope (X : ℝ) : ℝ := 1+coordinateCost*(4*X+4*inverseRadiusEnvelope X)

/-- Envelope for the lifted-flow input cost of the velocity and its normal part. -/
@[expose]
def velocityInputEnvelope (X : ℝ) : ℝ := liftedInputConstant period*(velocity X X X+normal X X X)
/-- Envelope for the lifted-flow input cost of the correction error. -/
@[expose] def errorInputEnvelope (X : ℝ) : ℝ := 2*liftedInputConstant period*outputEnvelope period X
/-- Envelope for the lifted-flow input cost of the time derivative. -/
@[expose] def timeInputEnvelope (X : ℝ) : ℝ :=
    2*liftedInputConstant period*(timeEnvelope X+outputEnvelope period X)
/-- Envelope for the weighted physical gradient cost of the correction error. -/
@[expose] def weightedErrorEnvelope (X : ℝ) : ℝ :=
  (1+9*X)*physicalEnvelope X (4*inverseRadiusEnvelope X)*sobolevEmbeddingConstant period 3*
    outputEnvelope period X

/-- The sum of all output envelopes; one bound for every physical cost of a stage. -/
def extraEnvelope (X : ℝ) : ℝ :=
  1+outputEnvelope period X+radiusEnvelope X+velocityInputEnvelope X+errorInputEnvelope X+
    timeInputEnvelope X+weightedErrorEnvelope X+shearEnvelope X+hessianEnvelope X

/-- The polynomial whose evaluation at `X` is `extraEnvelope X`. -/
def extraPolynomial : Polynomial ℝ :=
  let X : Polynomial ℝ := Polynomial.X
  let c := Polynomial.C coordinateCost
  let e := Polynomial.C (sobolevEmbeddingConstant period 3)
  let l := Polynomial.C (liftedInputConstant period)
  let o := outputPolynomial period
  let i := 1+8*X+4*X^2+X
  let a1 := gradePolynomial 1
  let a2 := gradePolynomial 2
  let v := velocityPolynomial
  let n := X*(a2+2)
  let nb := coefficientPolynomial 6 (5*X+1) (1+X+6*X^2+729*X^6)
  let ti := 6*nb*(a1+a2+1)
  let pp := fun S : Polynomial ℝ ↦ 3*X*((1+18*X^2*X)*(9*X^2*(X+c*2*S)+2))
  let sh := c*(e*a1*(4*X))*X+(8*c*e*X*(a2+2))*X
  let he := e*a1*X^2*(X+c*(4*X))+9*X*pp (4*X)*e*(a2+2)
  1+o+(1+c*(4*X+4*i))+l*(v+n)+2*l*o+2*l*(ti+o)+(1+9*X)*pp (4*i)*e*o+sh+he

/-- `extraPolynomial` evaluates to `extraEnvelope`. -/
theorem extraPolynomial_eval (X : ℝ) : extraPolynomial.eval X=extraEnvelope X := by
  unfold extraPolynomial extraEnvelope radiusEnvelope velocityInputEnvelope errorInputEnvelope
    timeInputEnvelope weightedErrorEnvelope shearEnvelope hessianEnvelope physicalEnvelope
    timeEnvelope Euler.PacketRadiusPolynomial.normalEnvelope Euler.PacketRadiusPolynomial.coeff
    inverseRadiusEnvelope normal
  dsimp only
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    outputPolynomial_eval, gradePolynomial_eval, velocityPolynomial_eval,
        coefficientPolynomial_eval]

/-- `physicalEnvelope X S` is nonnegative for nonnegative arguments. -/
private theorem physicalEnvelope_nonneg (X S : ℝ) (hX : 0 ≤ X) (hS : 0 ≤ S) :
    0 ≤ physicalEnvelope X S := by cas

/-- Each of the eight output envelopes is at most `extraEnvelope X` for `X ≥ 0`. -/
theorem extra_components (X : ℝ) (hX : 0 ≤ X) :
    outputEnvelope period X ≤ extraEnvelope X ∧ radiusEnvelope X ≤ extraEnvelope X ∧
    velocityInputEnvelope X ≤ extraEnvelope X ∧ errorInputEnvelope X ≤ extraEnvelope X ∧
    timeInputEnvelope X ≤ extraEnvelope X ∧ weightedErrorEnvelope X ≤ extraEnvelope X ∧
    shearEnvelope X ≤ extraEnvelope X ∧ hessianEnvelope X ≤ extraEnvelope X := by
  have hc : 0 ≤ coordinateCost := norm_nonneg _
  have he := sobolevEmbeddingConstant_nonneg period 3
  have hl := zero_le_one.trans (liftedInputConstant_one_le period)
  have ho := zero_le_one.trans (output_components period X hX).1
  have hi : 0 ≤ inverseRadiusEnvelope X := by unfold inverseRadiusEnvelope; positivity
  have hr : 0 ≤ radiusEnvelope X := by unfold radiusEnvelope; positivity
  have hv := velocity_nonneg X X X hX hX
  have hn := normal_nonneg X X X hX hX
  have hvi : 0 ≤ velocityInputEnvelope X := by unfold velocityInputEnvelope; positivity
  have hei : 0 ≤ errorInputEnvelope X := by unfold errorInputEnvelope; positivity
  have ha1 := fixedVelocityGradeCost_nonneg X X hX 1
  have ha2 := fixedVelocityGradeCost_nonneg X X hX 2
  have hb := Euler.PacketRadiusPolynomial.normalEnvelope_nonneg X hX
  have ht : 0 ≤ timeEnvelope X := by unfold timeEnvelope; positivity
  have hti : 0 ≤ timeInputEnvelope X := by unfold timeInputEnvelope; positivity
  have hpp1 := physicalEnvelope_nonneg X (4*X) hX (by positivity)
  have hpp2 := physicalEnvelope_nonneg X (4*inverseRadiusEnvelope X) hX (by positivity)
  have hw : 0 ≤ weightedErrorEnvelope X := by unfold weightedErrorEnvelope; positivity
  have hsh : 0 ≤ shearEnvelope X := by unfold shearEnvelope; positivity
  have hhe : 0 ≤ hessianEnvelope X := by unfold hessianEnvelope; positivity
  unfold extraEnvelope
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The grade cost `G_n(R,H)` is monotone: `G_n(R,H) ≤ G_n(X,X)` when `R,H ≤ X`. -/
theorem gradeCost_mono (R H X : ℝ) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hRX : R ≤ X) (hHX : H ≤ X) (n : ℕ) :
    fixedVelocityGradeCost R H n ≤ fixedVelocityGradeCost X X n := by
  have hX := hR.trans hRX
  unfold fixedVelocityGradeCost
  gcongr

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U)

/-- The one-derivative physical reconstruction cost is at most `physicalEnvelope X Y` when the
radius and frame bound are at most `X` and the lifted radius is at most `Y`. -/
theorem physicalFixedCost_one_le (R C S X Y : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hRX : R ≤ X) (hCX : C ≤ X) (hSY : S ≤ Y) :
    physicalFixedCost D R C S 1 ≤ physicalEnvelope X Y := by
  have hX := hR.trans hRX
  simp only [physicalFixedCost, physicalRadiusCost, sourceInverseRadius, physicalEnvelope,
    coordinateCost, D.m₀_unit, Nat.factorial_one, Nat.cast_one, pow_one, one_pow, mul_one]
  norm_num only
  gcongr

/-- `initializedGlobalShearCost R H C ≤ shearEnvelope X` when `R, H, C ≤ X`. -/
theorem shearCost_le (R H C X : ℝ) (hR : 0 ≤ R) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hRX : R ≤ X) (hHX : H ≤ X) (hCX : C ≤ X) :
    initializedGlobalShearCost R H C ≤ shearEnvelope X := by
  have hX := hR.trans hRX
  have he := sobolevEmbeddingConstant_nonneg period 3
  have ha1 := gradeCost_mono R H X hR hH hRX hHX 1
  have ha2 := gradeCost_mono R H X hR hH hRX hHX 2
  have hg1 := fixedVelocityGradeCost_nonneg R H hR 1
  have hg2 := fixedVelocityGradeCost_nonneg R H hR 2
  have hg1X := hg1.trans ha1
  have hg2X := hg2.trans ha2
  have hrem : 0 ≤ initializedRemainderDerivativeCost R H := by
    unfold initializedRemainderDerivativeCost
    positivity
  unfold initializedGlobalShearCost shearEnvelope
  rw [abs_of_nonneg hrem]
  unfold initializedRemainderDerivativeCost coordinateCost
  gcongr

/-- `initializedPressureHessianCost` is at most `hessianEnvelope X` when the packet radius, profile
bound, frame constants and normal-budget constants are at most `X`. -/
theorem hessianCost_le {q : ℕ} {R₀ : ℝ}
    (N : Euler.TransversePacketJoin.NormalBudget D q R₀)
    (R H Rc C X : ℝ) (hR : 0 ≤ R) (hH : 0 ≤ H) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hRX : R ≤ X) (hHX : H ≤ X) (hRcX : Rc ≤ X) (hCX : C ≤ X)
    (hNR : N.Rc ≤ X) (hNC : N.C ≤ X) :
    initializedPressureHessianCost N R H Rc C ≤ hessianEnvelope X := by
  have hX := hR.trans hRX
  have he := sobolevEmbeddingConstant_nonneg period 3
  have ha1 := gradeCost_mono R H X hR hH hRX hHX 1
  have ha2 := gradeCost_mono R H X hR hH hRX hHX 2
  have hg1 := fixedVelocityGradeCost_nonneg R H hR 1
  have hg2 := fixedVelocityGradeCost_nonneg R H hR 2
  have hg1X := hg1.trans ha1
  have hpp := physicalFixedCost_one_le D Rc C (4*R) X (4*X) hRc hC (by positivity)
    hRcX hCX (by gcongr)
  have hp0 := physicalFixedCost_nonneg D Rc C (4*R) 1 hRc hC (by positivity)
  have hpX := hp0.trans hpp
  have hNC0 := N.C_nonneg
  have hNR0 := N.Rc_nonneg
  unfold initializedPressureHessianCost fastHessianCost hessianEnvelope coordinateCost
  gcongr

end Euler.PacketPhysicalCost

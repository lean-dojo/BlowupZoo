/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.PolynomialCostMajorant

public import Euler.Construction.Parent.Budgets.Initialized.RadiusPolynomial
public import Euler.Construction.Stage.Geometry.ProfileEnvelope
public import Euler.Packets.Initialized.Uniform.OutputCosts
public import Euler.Packets.Forward.Budgets.RadiusPolynomial

/-!
# Uniform polynomial envelope for the source primitives

The source packet uses the geometric profile of Section 3 scaled by the target shear `h`, and its
amplitude enters the source solver inputs. The profile contributes only one more fixed polynomial
`profileEnvelope` in the source primitive bound `X`. The output frequency cost of the initialized
packet takes the form `frequencyConstant * X^frequencyPower`. For the joined and the forward guard
data, the radius primitives lift from `sourceEnvelope X` to `profileEnvelope X`.

## Main definitions

* `Euler.PacketUniformSource.profileEnvelope`: the envelope of the source primitives and the
  profile amplitude.
* `Euler.PacketUniformSource.frequencyConstant`, `Euler.PacketUniformSource.frequencyPower`: the
  monomial bound on the output cost.

## Main results

* `Euler.PacketUniformSource.profile_amplitude_le`: the profile amplitude is at most
  `profileEnvelope X`.
* `Euler.PacketUniformSource.frequency_bound`: the monomial bound on the uniform output cost.
* `Euler.PacketSourceGeometry.Guards.source_uniform_primitives`,
  `Euler.PacketSourceGeometry.ForwardGuards.source_uniform_primitives`: the radius primitives at
  level `profileEnvelope X`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 9 to 13.
-/

public section

noncomputable section

namespace Euler.PacketUniformSource

open Euler.ParentInitializedRadius Euler.PolynomialCost

/-- The envelope `1 + S + 8e⁶X(1 + S)` with `S = sourceEnvelope X`, which bounds the source
primitives together with the profile amplitude `8e⁶δh(1 + C)`. -/
def profileEnvelope (X : ℝ) : ℝ :=
  1+sourceEnvelope X+8*Real.exp 6*X*(1+sourceEnvelope X)

/-- The polynomial whose evaluation is `profileEnvelope`. -/
def profilePolynomial : Polynomial ℝ :=
  1+sourcePolynomial+Polynomial.C (8*Real.exp 6)*Polynomial.X*(1+sourcePolynomial)

/-- Evaluation of `profilePolynomial` is `profileEnvelope`. -/
theorem profilePolynomial_eval (X : ℝ) : profilePolynomial.eval X=profileEnvelope X := by
  simp only [profilePolynomial, profileEnvelope, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, sourcePolynomial_eval]

/-- The source envelope is at least one on `X ≥ 1`. -/
theorem sourceEnvelope_one (X : ℝ) (hX : 1 ≤ X) : 1 ≤ sourceEnvelope X := by
  have hi := (inputEnvelope_bounds X X hX le_rfl).1
  exact hi.trans (Euler.PacketSourceRadius.le_sourceRadiusEnvelope _ (zero_le_one.trans hi))

/-- `profileEnvelope X` is at least one and dominates the source envelope and the profile amplitude
term. -/
theorem profileEnvelope_bounds (X : ℝ) (hX : 1 ≤ X) :
    1 ≤ profileEnvelope X ∧ sourceEnvelope X ≤ profileEnvelope X ∧
    8*Real.exp 6*X*(1+sourceEnvelope X) ≤ profileEnvelope X := by
  have hS := zero_le_one.trans (sourceEnvelope_one X hX)
  have hp : 0 ≤ 8*Real.exp 6*X*(1+sourceEnvelope X) := by positivity
  unfold profileEnvelope
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The profile amplitude `8 e^6 δ h (1 + C)` is at most `profileEnvelope X` when `δ ≤ 1`, `h ≤ X`
and `C ≤ sourceEnvelope X`. -/
private theorem profile_amplitude_le (X δ h C : ℝ) (hX : 1 ≤ X)
    (hδ1 : δ ≤ 1) (hh : 0 ≤ h) (hhX : h ≤ X)
    (hC : 0 ≤ C) (hCS : C ≤ sourceEnvelope X) :
    8*Real.exp 6*δ*h*(1+C) ≤ profileEnvelope X := by
  calc
    _ ≤ 8*Real.exp 6*1*X*(1+sourceEnvelope X) := by gcongr
    _ = 8*Real.exp 6*X*(1+sourceEnvelope X) := by ring
    _ ≤ _ := (profileEnvelope_bounds X hX).2.2

/-- The uniform output cost of the initialized packet as a polynomial in the source bound. -/
@[expose] def frequencyPolynomial : Polynomial ℝ :=
  Polynomial.C Euler.PacketInitializedOutputCost.uniformConstant*
    profilePolynomial^Euler.PacketInitializedOutputCost.uniformPower

/-- The constant in the monomial bound `frequencyConstant * X^frequencyPower` on the output cost. -/
def frequencyConstant : ℝ := coefficientCost frequencyPolynomial
/-- The power in the monomial bound `frequencyConstant * X^frequencyPower` on the output cost. -/
@[expose] def frequencyPower : ℕ := frequencyPolynomial.natDegree

/-- The output cost constant is positive. -/
theorem frequencyConstant_pos : 0 < frequencyConstant := coefficientCost_pos _

/-- Evaluation of `frequencyPolynomial` in terms of `profileEnvelope`. -/
private theorem frequencyPolynomial_eval (X : ℝ) :
    frequencyPolynomial.eval X=Euler.PacketInitializedOutputCost.uniformConstant*
      (profileEnvelope X)^Euler.PacketInitializedOutputCost.uniformPower := by
  unfold frequencyPolynomial
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    profilePolynomial_eval]

/-- Monomial bound on the uniform output cost for `X ≥ 1`. -/
theorem frequency_bound (X : ℝ) (hX : 1 ≤ X) :
    Euler.PacketInitializedOutputCost.uniformConstant*
      (profileEnvelope X)^Euler.PacketInitializedOutputCost.uniformPower ≤
      frequencyConstant*X^frequencyPower := by
  rw [← frequencyPolynomial_eval]
  exact (le_abs_self _).trans (eval_bound frequencyPolynomial X hX)

end Euler.PacketUniformSource

namespace Euler.PacketSourceGeometry.Guards

open Set Euler.TransversePacketProvider Euler.PacketUniformSource Euler.ParentInitializedRadius
  Euler.PacketProfileRecursion Euler.PacketCylinderField Euler.PacketTerminalDatum

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T} {P : ParentFrame D τ}
  {H : HistoryData (D.initial τ hτ hτT.le)} (J : Guards hτ hτT P H)
  (hball : (1 / 2 : ℝ) ≤ J.radius)
  (L : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6)
  (hg : L.g = J.sourceGrowthProfile hball)
  {M : Euler.MeanPacketProvider.Data} {Rm Tc : ℝ} {O : Operators}
  {C : CoefficientData period Tc O}
  (LM : Euler.MeanPacketProvider.Budget M 6 Rm)
  (NB : Euler.TransversePacketJoin.NormalBudget D 6 L.R) (BC : CoefficientBudget C)
  (ξ : U) (X : ℝ) (hX : 1 ≤ X) (hhX : J.hchild ≤ X) (hδ1 : J.δ ≤ 1)
  (hR : Euler.PacketRadiusPolynomial.RadiusPrimitives LM L NB BC J.δ ξ (sourceEnvelope X))

include hg hX hhX hδ1 hR in
/-- For the joined guard data, the radius primitives hold at level `profileEnvelope X` and the
primary amplitude times the full profile stays below `profileEnvelope X`. -/
theorem source_uniform_primitives :
    Euler.PacketRadiusPolynomial.RadiusPrimitives LM L NB BC J.δ ξ (profileEnvelope X) ∧
    ∀ t, J.primaryAmplitude hball*L.fullProfile t ≤ profileEnvelope X := by
  refine ⟨hR.mono (profileEnvelope_bounds X hX).2.1, ?_⟩
  intro t
  exact (J.budget_fullProfile_amplitude hball L hg t).trans
    (profile_amplitude_le X J.δ J.hchild L.C₀ hX hδ1
      J.child_nonneg hhX L.C₀_nonneg hR.joined_frame)

end Euler.PacketSourceGeometry.Guards

namespace Euler.PacketForwardRadius.RadiusPrimitives

open Euler.TransversePacketProvider Euler.PacketProfileRecursion Euler.PacketCylinderField
  Euler.PacketTerminalDatum

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {L : Euler.TransversePacketForward.Budget D (Fin 4) 6}
  {M : Euler.MeanPacketProvider.Data} {Rm Tc : ℝ} {O : Operators}
  {C : CoefficientData period Tc O}
  {LM : Euler.MeanPacketProvider.Budget M 6 Rm}
  {NB : Euler.TransversePacketJoin.NormalBudget D 6 L.R} {BC : CoefficientBudget C}
  {δ : ℝ} {ξ : U} {X Y : ℝ}

/-- The radius primitives are monotone in the level. -/
theorem mono (H : RadiusPrimitives L LM NB BC δ ξ X) (hXY : X ≤ Y) :
    RadiusPrimitives L LM NB BC δ ξ Y := {
  one := H.one.trans hXY
  total_time := H.total_time
  mean_time := H.mean_time
  mean_inverse_time := H.mean_inverse_time.trans hXY
  original_forward := H.original_forward.trans hXY
  original_mean := H.original_mean.trans hXY
  forward_radius := H.forward_radius.trans hXY
  forward_frame := H.forward_frame.trans hXY
  forward_first := H.forward_first.trans hXY
  forward_inverse := H.forward_inverse.trans hXY
  normal_radius := H.normal_radius.trans hXY
  normal_amplitude := H.normal_amplitude.trans hXY
  normal_inverse := H.normal_inverse.trans hXY
  mean_radius := H.mean_radius.trans hXY
  mean_frame := H.mean_frame.trans hXY
  mean_first := H.mean_first.trans hXY
  mean_forcing := H.mean_forcing.trans hXY
  coefficient_radius := H.coefficient_radius.trans hXY
  coefficient_cost := H.coefficient_cost.trans hXY
  delta_inverse := H.delta_inverse.trans hXY
  terminal := H.terminal.trans hXY }

end Euler.PacketForwardRadius.RadiusPrimitives

namespace Euler.PacketSourceGeometry.ForwardGuards

open Set Euler.TransversePacketProvider Euler.PacketUniformSource Euler.ParentInitializedRadius
  Euler.PacketProfileRecursion Euler.PacketCylinderField Euler.PacketTerminalDatum

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {P : ParentFrame D 0} (J : ForwardGuards P)
  (hball : (1 / 2 : ℝ) ≤ J.radius)
  (L : Euler.TransversePacketForward.Budget D (Fin 4) 6)
  (hg : L.g = J.sourceGrowthProfile hball)
  {M : Euler.MeanPacketProvider.Data} {Rm Tc : ℝ} {O : Operators}
  {C : CoefficientData period Tc O}
  (LM : Euler.MeanPacketProvider.Budget M 6 Rm)
  (NB : Euler.TransversePacketJoin.NormalBudget D 6 L.R) (BC : CoefficientBudget C)
  (ξ : U) (X : ℝ) (hX : 1 ≤ X) (hhX : J.hchild ≤ X) (hδ1 : J.δ ≤ 1)
  (hR : Euler.PacketForwardRadius.RadiusPrimitives L LM NB BC J.δ ξ (sourceEnvelope X))

include hg hX hhX hδ1 hR in
/-- For the forward guard data, the radius primitives hold at level `profileEnvelope X` and the
primary amplitude times the growth profile stays below `profileEnvelope X`. -/
theorem source_uniform_primitives :
    Euler.PacketForwardRadius.RadiusPrimitives L LM NB BC J.δ ξ (profileEnvelope X) ∧
    ∀ t, J.primaryAmplitude hball*L.g t ≤ profileEnvelope X := by
  refine ⟨hR.mono (profileEnvelope_bounds X hX).2.1, ?_⟩
  intro t
  apply (J.budget_profile_amplitude hball L hg t).trans
  simpa only [add_zero, mul_one] using
    profile_amplitude_le X J.δ J.hchild 0 hX hδ1 J.child_nonneg hhX
      le_rfl (zero_le_one.trans (sourceEnvelope_one X hX))

end Euler.PacketSourceGeometry.ForwardGuards

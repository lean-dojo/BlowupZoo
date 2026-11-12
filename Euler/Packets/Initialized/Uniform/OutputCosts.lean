/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.PolynomialCostMajorant

public import Euler.Packets.Initialized.Uniform.Bounds
public import Euler.Packets.Physical.Bounds.CostPolynomial
public import Euler.Packets.Grades.Forcing.WeightedPhysicalErrors

/-!
# Polynomial bound on the output costs

One fixed polynomial controls the admissibility of the correction and every source multiplier in
the shear, Hessian and graph flow estimates.

## Main definitions

* `envelope`, `polynomial`: the output envelope and the polynomial that evaluates to it.
* `uniformConstant`, `uniformPower`: the constant and degree of its monomial bound.

## Main results

* `envelope_bound`: `envelope W ≤ uniformConstant W^uniformPower` for `W ≥ 1`.
* `output_costs_of_bounds`: the eight output costs of a packet stage under bounds by the envelope.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 9 to 13.
-/

public section

noncomputable section

namespace Euler.PacketInitializedOutputCost

open Euler.PacketTerminalDatum Euler.PacketCylinderField Euler.PacketCorrectionConstants
  Euler.PacketCorrectionScalar Euler.PacketCorrectionCoefficients Euler.PacketPhysicalCost
  Euler.PacketFiveCost Euler.PolynomialCost Euler.AllOrderDriftCorrection
  Euler.PacketCorrectionOutput

/-- The envelope of the five-cost bound and the extra output envelope. -/
def envelope (W : ℝ) : ℝ := 1+
  Euler.PacketInitializedCost.uniformConstant*W^Euler.PacketInitializedCost.uniformPower+
  extraEnvelope (Euler.PacketInitializedCost.envelope W)

/-- The polynomial whose value at `W` is the envelope. -/
@[expose] def polynomial : Polynomial ℝ := 1+
  Polynomial.C Euler.PacketInitializedCost.uniformConstant*
    Polynomial.X^Euler.PacketInitializedCost.uniformPower+
  extraPolynomial.comp (1+Polynomial.X+Euler.PacketRadiusPolynomial.radiusPolynomial+
    Euler.PacketCorrectionPrimitive.primitivePolynomial period)

/-- The coefficient of the monomial bound. -/
def uniformConstant : ℝ := coefficientCost polynomial
/-- The degree of the monomial bound. -/
@[expose] def uniformPower : ℕ := polynomial.natDegree

/-- The polynomial evaluates to the envelope. -/
theorem polynomial_eval (W : ℝ) : polynomial.eval W=envelope W := by
  unfold polynomial envelope Euler.PacketInitializedCost.envelope
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp,
    Euler.PacketRadiusPolynomial.radiusPolynomial_eval,
    Euler.PacketCorrectionPrimitive.primitivePolynomial_eval, extraPolynomial_eval]

/-- The envelope is at most `uniformConstant W^uniformPower` for `W ≥ 1`. -/
theorem envelope_bound (W : ℝ) (hW : 1 ≤ W) : envelope W ≤ uniformConstant*W^uniformPower := by
  rw [← polynomial_eval]
  exact (le_abs_self _).trans (eval_bound polynomial W hW)

/-- The envelope dominates both of its parts. -/
theorem envelope_components (W : ℝ) (hW : 0 ≤ W) :
    Euler.PacketInitializedCost.uniformConstant*W^Euler.PacketInitializedCost.uniformPower ≤
        envelope W ∧
    extraEnvelope (Euler.PacketInitializedCost.envelope W) ≤ envelope W := by
  have hC := Euler.PacketInitializedCost.uniformConstant_pos.le
  have hE0 := zero_le_one.trans (Euler.PacketInitializedCost.envelope_bounds W hW).1
  have hO := zero_le_one.trans (output_components period _ hE0).1
  have he := (extra_components (Euler.PacketInitializedCost.envelope W) hE0).1
  have hp : 0 ≤
      Euler.PacketInitializedCost.uniformConstant*W^Euler.PacketInitializedCost.uniformPower :=
    mul_nonneg hC (pow_nonneg hW _)
  unfold envelope
  exact ⟨by linarith, by linarith⟩

/-- The output frequency comparison implies the five-cost frequency comparison. -/
theorem fiveCost_frequency (W k : ℝ) (hW : 1 ≤ W)
    (h : uniformConstant * W ^ uniformPower ≤ Euler.PacketSourceFrequency.smallPower k) :
    Euler.PacketInitializedCost.uniformConstant * W ^ Euler.PacketInitializedCost.uniformPower ≤
      Euler.PacketSourceFrequency.smallPower k :=
  (envelope_components W (zero_le_one.trans hW)).1.trans ((envelope_bound W hW).trans h)

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The eight output costs of a packet stage are bounded by `extraEnvelope (envelope W)` as soon
as the packet radius `R`, the profile bound `H0`, the multiplier cost `Cm` and the correction
coefficients `Kc` sit below `envelope W`, and the frame constants `Rc`, `C₀` of the flow and the
normal-budget constants sit below `W`. The forward and initialized stages both reduce to this. -/
theorem output_costs_of_bounds (D : Euler.TransversePacketProvider.Data U) {R₀ : ℝ}
    (NB : Euler.TransversePacketJoin.NormalBudget D 6 R₀)
    (Kc : CorrectionCoefficientBudget D period)
    (W R H0 Cm Rc C₀ : ℝ) (hW : 1 ≤ W) (hR0 : 0 ≤ R) (hH0 : 0 ≤ H0)
    (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀)
    (hP : 1 ≤ Euler.PacketInitializedCost.envelope W ∧ R ≤ Euler.PacketInitializedCost.envelope W ∧
      H0 ≤ Euler.PacketInitializedCost.envelope W ∧ Cm ≤ Euler.PacketInitializedCost.envelope W ∧
      Euler.PacketCorrectionPrimitive.CorrectionBounds D period Kc
          (Euler.PacketInitializedCost.envelope W))
    (hRcW : Rc ≤ W) (hC₀W : C₀ ≤ W) (hNRW : NB.Rc ≤ W) (hNCW : NB.C ≤ W) (hNIW : NB.Ri ≤ W) :
    let ρ := initialRadius R Kc.M Kc.Rc/4
    let Z := Euler.PacketInitializedCost.envelope W
    Euler.PacketInitializedCost.weightSize W ≤ extraEnvelope Z ∧
    physicalInputRadius (4*R) (4*R) ρ ≤ extraEnvelope Z ∧
    liftedInputConstant period*(velocity R H0 Cm+normal R H0 Cm) ≤ extraEnvelope Z ∧
    2*liftedInputConstant period*Euler.PacketInitializedCost.weightSize W ≤ extraEnvelope Z ∧
    2*liftedInputConstant period*(6*NB.blockAmplitude*
      (fixedVelocityGradeCost R H0 1+fixedVelocityGradeCost R H0 2+1)+
      Euler.PacketInitializedCost.weightSize W) ≤ extraEnvelope Z ∧
    weightedPhysicalGradientCost D period Rc C₀ ρ (Euler.PacketInitializedCost.weightSize W) ≤
      extraEnvelope Z ∧
    initializedGlobalShearCost R H0 NB.C ≤ extraEnvelope Z ∧
    initializedPressureHessianCost NB R H0 Rc C₀ ≤ extraEnvelope Z := by
  let ρ := initialRadius R Kc.M Kc.Rc/4
  let Z := Euler.PacketInitializedCost.envelope W
  obtain ⟨hZ1, hRZ, hHZ, hCZ, hK⟩ := hP
  change R ≤ Z at hRZ
  change H0 ≤ Z at hHZ
  change Cm ≤ Z at hCZ
  have hZ : 0 ≤ Z := zero_le_one.trans hZ1
  have hWZ := (Euler.PacketInitializedCost.envelope_bounds W (zero_le_one.trans hW)).2.1
  have hLR := hRcW.trans hWZ
  have hLC := hC₀W.trans hWZ
  have hNR := hNRW.trans hWZ
  have hNC := hNCW.trans hWZ
  have hNI := hNIW.trans hWZ
  have hρ0 : 0 < ρ := div_pos (initialRadius_bounds R Kc.M Kc.Rc hR0
    (zero_le_one.trans Kc.M_one_le) Kc.Rc_nonneg).1 (by norm_num)
  have hiR : (initialRadius R Kc.M Kc.Rc)⁻¹ ≤ inverseRadiusEnvelope Z := by
    simp only [initialRadius, one_div, inv_inv]
    unfold inverseRadiusEnvelope
    have hm : Kc.M ≤ Z := hK.pressure
    have hr : Kc.Rc ≤ Z := hK.radius
    have hp := mul_le_mul hm hr Kc.Rc_nonneg hZ
    nlinarith only [hp, hRZ, hr]
  have hρinv : ρ⁻¹ ≤ 4*inverseRadiusEnvelope Z := by
    change (initialRadius R Kc.M Kc.Rc/4)⁻¹ ≤ _
    rw [inv_div, div_eq_mul_inv]
    gcongr
  have hrf : physicalInputRadius (4*R) (4*R) ρ ≤ radiusEnvelope Z := by
    simp only [physicalInputRadius, max_self, liftedInputRadius]
    change 1+coordinateCost*(4*R+ρ⁻¹) ≤ 1+coordinateCost*(4*Z+4*inverseRadiusEnvelope Z)
    have hc : 0 ≤ coordinateCost := norm_nonneg _
    gcongr
  have hv := velocity_mono hR0 hH0 hRZ hHZ hCZ
  have ha1 := gradeCost_mono R H0 Z hR0 hH0 hRZ hHZ 1
  have ha2 := gradeCost_mono R H0 Z hR0 hH0 hRZ hHZ 2
  have hg1 := fixedVelocityGradeCost_nonneg R H0 hR0 1
  have hg2 := fixedVelocityGradeCost_nonneg R H0 hR0 2
  have hn : normal R H0 Cm ≤ normal Z Z Z := by unfold normal; gcongr
  have hl := zero_le_one.trans (liftedInputConstant_one_le period)
  have hav : liftedInputConstant period*(velocity R H0 Cm+normal R H0 Cm) ≤
      velocityInputEnvelope Z := by unfold velocityInputEnvelope; gcongr
  have hb := Euler.PacketRadiusPolynomial.normal_block_le NB Z hZ hNR hNC hNI
  have hb0 := NB.blockAmplitude_nonneg
  have hbZ := hb0.trans hb
  have ht : 6*NB.blockAmplitude*(fixedVelocityGradeCost R H0 1+fixedVelocityGradeCost R H0 2+1) ≤
      timeEnvelope Z := by unfold timeEnvelope; gcongr
  have hat : 2*liftedInputConstant period*(6*NB.blockAmplitude*
      (fixedVelocityGradeCost R H0 1+fixedVelocityGradeCost R H0 2+1)+
      Euler.PacketInitializedCost.weightSize W) ≤ timeInputEnvelope Z := by
    unfold timeInputEnvelope Euler.PacketInitializedCost.weightSize
    gcongr
  have hphys := physicalFixedCost_one_le D Rc C₀ ρ⁻¹ Z (4*inverseRadiusEnvelope Z)
    hRc hC₀ (inv_nonneg.mpr hρ0.le) hLR hLC hρinv
  have hphys0 := Euler.PacketPhysicalGevrey.physicalFixedCost_nonneg D Rc C₀ ρ⁻¹ 1
    hRc hC₀ (inv_nonneg.mpr hρ0.le)
  have he := Euler.CylinderSobolevSpace.sobolevEmbeddingConstant_nonneg period 3
  have ho := zero_le_one.trans (output_components period Z hZ).1
  have herr : weightedPhysicalGradientCost D period Rc C₀ ρ
      (Euler.PacketInitializedCost.weightSize W) ≤
      weightedErrorEnvelope Z := by
    calc
      _ = ((1+9*C₀)*Euler.PacketPhysicalGevrey.physicalFixedCost D Rc C₀ ρ⁻¹ 1*
          Euler.CylinderSobolevSpace.sobolevEmbeddingConstant period 3)*
          outputEnvelope period Z := by
        unfold weightedPhysicalGradientCost Euler.PacketInitializedCost.weightSize
        ring
      _ ≤ ((1+9*Z)*physicalEnvelope Z (4*inverseRadiusEnvelope Z)*
          Euler.CylinderSobolevSpace.sobolevEmbeddingConstant period 3)*outputEnvelope period Z :=
              by gcongr
      _ = _ := rfl
  have hshear := shearCost_le R H0 NB.C Z hR0 hH0 NB.C_nonneg hRZ hHZ hNC
  have hhess := hessianCost_le D NB R H0 Rc C₀ Z hR0 hH0 hRc hC₀
    hRZ hHZ hLR hLC hNR hNC
  obtain ⟨hwe, hr, ha, hb, ht', he', hs, hp⟩ := extra_components Z hZ
  exact ⟨hwe, hrf.trans hr, hav.trans ha, hb, hat.trans ht', herr.trans he', hshear.trans hs,
      hhess.trans hp⟩


end Euler.PacketInitializedOutputCost

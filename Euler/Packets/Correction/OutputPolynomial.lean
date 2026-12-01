/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Initialized.Correction.Bounds
public import Euler.Packets.Scales.Five.CostPolynomial

/-!
# Output bounds of the correction

Lemma 3.3 bounds the correction `e`, its time derivative `e_t` and the pressure correction `p_e`
at a fixed radius. Here the constants of these bounds, `correctionBase`, `correctionTimeCost` and
`correctionPressureCost`, are dominated by one polynomial `outputPolynomial` in a single bound
`X` for the radius, the grade cost, the source constant, the inverse bound and the constants of
the coefficient budget. The polynomial is independent of the frequency and of the truncation.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 10.
-/

public section

noncomputable section

namespace Euler.PacketCorrectionOutput

open Euler.PacketCorrectionConstants Euler.PacketCorrectionCoefficients Euler.PacketCorrectionScalar
  Euler.GevreyCorrectionSourceBounds Euler.GevreyMetricEstimate Euler.PacketFiveCost
  Euler.H6Nonlinear

variable (P : ℝ) [Fact (0 < P)]

/-- The base envelope `(1 + √5461 X)/2`. -/
def baseEnvelope (X : ℝ) : ℝ := (1+Real.sqrt 5461*X)/2

/-- The envelope of the correction source. -/
def sourceEnvelope (X : ℝ) : ℝ :=
  sourceBound P (2*velocity X X X) (48*velocity X X X*X) X X 1
    (baseEnvelope X) (8*inverseRadiusEnvelope X*baseEnvelope X)

/-- The envelope of the correction outputs. -/
def outputEnvelope (X : ℝ) : ℝ :=
  1+baseEnvelope X+2*X*sourceEnvelope P X+(1+2*X*(448*X+1))*sourceEnvelope P X

/-- The output envelope as a polynomial in `X`. -/
@[expose] def outputPolynomial : Polynomial ℝ :=
  let X : Polynomial ℝ := Polynomial.X
  let p := Polynomial.C (productConstant P 3)
  let b := (1+Polynomial.C (Real.sqrt 5461)*X)*Polynomial.C (1/2)
  let v := velocityPolynomial
  let d := 8*(1+8*X+4*X^2+X)*b
  let s := p*(2*v+b)*d+1+(p*(48*v*X)+X+2*X*p*(2*v))*b+X*p*b^2
  1+b+2*X*s+(1+2*X*(448*X+1))*s

/-- Evaluating the output polynomial gives the output envelope. -/
theorem outputPolynomial_eval (X : ℝ) : (outputPolynomial P).eval X=outputEnvelope P X := by
  unfold outputPolynomial outputEnvelope sourceEnvelope baseEnvelope inverseRadiusEnvelope
      sourceBound
  dsimp only
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, velocityPolynomial_eval,
        div_eq_mul_inv, one_mul]

/-- The output envelope dominates `1`, the base envelope and each output component. -/
theorem output_components (X : ℝ) (hX : 0 ≤ X) :
    1 ≤ outputEnvelope P X ∧ baseEnvelope X ≤ outputEnvelope P X ∧
    2*X*sourceEnvelope P X ≤ outputEnvelope P X ∧
    (1+2*X*(448*X+1))*sourceEnvelope P X ≤ outputEnvelope P X := by
  have hv := velocity_nonneg X X X hX hX
  have hb : 0 ≤ baseEnvelope X := by unfold baseEnvelope; positivity
  have hi : 0 ≤ inverseRadiusEnvelope X := by unfold inverseRadiusEnvelope; positivity
  have hs : 0 ≤ sourceEnvelope P X := sourceBound_nonneg P (by positivity) (by positivity)
    hX hX zero_le_one hb (by positivity)
  have h2 : 0 ≤ 2*X*sourceEnvelope P X := by positivity
  have h3 : 0 ≤ (1+2*X*(448*X+1))*sourceEnvelope P X := by positivity
  unfold outputEnvelope
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) (Kc : CorrectionCoefficientBudget D P)

/-- The correction base is nonnegative. -/
private theorem correctionBase_nonneg : 0 ≤ correctionBase D := by
  unfold correctionBase metricAmplification
  positivity [D.inverseBound_pos]

/-- The correction source cost is nonnegative. -/
private theorem correctionSourceCost_nonneg (R H C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) :
    0 ≤ correctionSourceCost D P Kc R H C := by
  have hv := velocity_nonneg R H C hR hC
  have hb := correctionBase_nonneg D
  have hρ := (initialRadius_bounds R Kc.M Kc.Rc hR
    (zero_le_one.trans Kc.M_one_le) Kc.Rc_nonneg).1
  exact sourceBound_nonneg P (by positivity) (by positivity) Kc.A0_nonneg Kc.A2_nonneg
    zero_le_one hb (by positivity)

/-- When the radius, grade cost, source constant, inverse bound and the budget constants `B`, `M`,
`A0`, `A2`, `Rc` are at most `X`, the base, pressure and time costs of the correction are
nonnegative and at most the output envelope. -/
theorem correction_output_bound (R H C X : ℝ) (hR : 0 ≤ R) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hRX : R ≤ X) (hHX : H ≤ X) (hCX : C ≤ X) (hi : D.inverseBound ≤ X)
    (hB : Kc.B ≤ X) (hM : Kc.M ≤ X) (hA0 : Kc.A0 ≤ X) (hA2 : Kc.A2 ≤ X)
    (hRc : Kc.Rc ≤ X) :
    0 ≤ correctionBase D ∧ 0 ≤ correctionPressureCost D P Kc R H C ∧
    0 ≤ correctionTimeCost D P Kc R H C ∧
    correctionBase D ≤ outputEnvelope P X ∧
    correctionPressureCost D P Kc R H C ≤ outputEnvelope P X ∧
    correctionTimeCost D P Kc R H C ≤ outputEnvelope P X := by
  have hX : 0 ≤ X := hR.trans hRX
  have hv0 := velocity_nonneg R H C hR hC
  have hv := velocity_mono hR hH hRX hHX hCX
  have hvX : 0 ≤ velocity X X X := hv0.trans hv
  have hb0 := correctionBase_nonneg D
  have hbX : 0 ≤ baseEnvelope X := by unfold baseEnvelope; positivity
  have hb : correctionBase D ≤ baseEnvelope X := by
    unfold correctionBase metricAmplification baseEnvelope
    simp only [div_eq_mul_inv, inv_inv]
    gcongr
  have hρ := (initialRadius_bounds R Kc.M Kc.Rc hR
    (zero_le_one.trans Kc.M_one_le) Kc.Rc_nonneg).1
  have hiR : (initialRadius R Kc.M Kc.Rc)⁻¹ ≤ inverseRadiusEnvelope X := by
    simp only [initialRadius, one_div, inv_inv]
    unfold inverseRadiusEnvelope
    have hp := mul_le_mul hM hRc Kc.Rc_nonneg hX
    nlinarith
  have hiX : 0 ≤ inverseRadiusEnvelope X := by unfold inverseRadiusEnvelope; positivity
  have hder : 12*velocity R H C*(4*R) ≤ 48*velocity X X X*X := by
    calc
      _ = 48*velocity R H C*R := by ring
      _ ≤ _ := by gcongr
  have hde : (8/initialRadius R Kc.M Kc.Rc)*correctionBase D ≤
      8*inverseRadiusEnvelope X*baseEnvelope X := by
    rw [div_eq_mul_inv]
    gcongr
  have hP := productConstant_nonneg P 3
  have hs : correctionSourceCost D P Kc R H C ≤ sourceEnvelope P X := by
    unfold correctionSourceCost sourceEnvelope sourceBound
    gcongr
  have hs0 := correctionSourceCost_nonneg P D Kc R H C hR hC
  have hm0 := zero_le_one.trans Kc.M_one_le
  have hB0 := Kc.B_nonneg
  have hp0 : 0 ≤ correctionPressureCost D P Kc R H C := by
    unfold correctionPressureCost
    positivity
  have ht0 : 0 ≤ correctionTimeCost D P Kc R H C := by
    unfold correctionTimeCost
    positivity [Kc.B_nonneg]
  obtain ⟨_, hbo, hpo, hto⟩ := output_components P X hX
  refine ⟨hb0, hp0, ht0, hb.trans hbo, ?_, ?_⟩
  · apply le_trans _ hpo
    unfold correctionPressureCost
    gcongr
  · apply le_trans _ hto
    unfold correctionTimeCost
    gcongr

end Euler.PacketCorrectionOutput

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Initialized.Radius.Polynomial
public import Euler.Packets.Parent.Mean.Budget
public import Euler.Packets.Parent.CoefficientPolynomial

/-!
# Polynomial bounds on the source solver radii

The source packet solves the mean problem (3.21) and the transverse problem (3.29), and Lemma 3.2
bounds the Gevrey radii of their solutions. Both radii are bounded by one explicit polynomial in a
common bound `W` on the primitive inputs, before the fixed primary and common enlargements are
applied. The boundary coefficient `L` of (3.25) enters as one more primitive input.

## Main definitions

* `primitiveLift`: a single number dominating every primitive envelope.
* `sourceRadiusEnvelope`: the polynomial envelope bounding both solver radii.
* `sourceRadiusPolynomial`: the polynomial whose evaluation is `sourceRadiusEnvelope`.

## Main results

* `joined_radius_le`: the transverse solver radius is at most `sourceRadiusEnvelope W`.
* `mean_radius_le`: the mean solver radius is at most `sourceRadiusEnvelope W`.
* `sourceRadiusPolynomial_eval`: the envelope is the evaluation of a polynomial.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.3 and 3.4; Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2, 7 and 8.
-/

public section

noncomputable section

namespace Euler.PacketSourceRadius

open Euler.ParameterWordGevrey Euler.PacketRadiusPolynomial Euler.PacketParentMeanCoercivity
  Euler.TransverseCoefficientGevrey Euler.TransverseFixedSobolev Euler.LinearDuhamel
  Euler.MeanTranslatedGevrey EulerMeanBoundary

attribute
    [local gcongr] sobolevCoefficientAmplitude_mono_all inverseBlockCost_mono_all
        sobolevInverseCost_mono

/-- Envelope for the forcing coefficient `3 coeff R (T(T C1 + C))` when all inputs are at most
`W`. -/
def forcingEnvelope (W : ℝ) : ℝ := 3*coeff W (2*W)
/-- Envelope for the acceleration block amplitude when all inputs are at most `W`. -/
def accelerationEnvelope (W : ℝ) : ℝ := 3*coeff W W*(1+6*coeff W W*(W+2))
/-- Envelope for the boundary operator amplitude when all inputs are at most `W`. -/
def operatorEnvelope (W : ℝ) : ℝ := 36*W^2*(1+2*W+W*scaledBoundaryOperatorAmplitude)
/-- Envelope for the projected forcing cost of the forward solver when all inputs are at most
`W`. -/
def projectedEnvelope (W : ℝ) : ℝ := 3*coeff (4*W) (3*W^2)

/-- A single number that dominates every primitive envelope at level `W`, used as the lifted input
bound. -/
def primitiveLift (W : ℝ) : ℝ :=
  1+(W+2)+formEnvelope W+forcingEnvelope W+3*W^2+accelerationEnvelope W+
    operatorEnvelope W+projectedEnvelope W

/-- The polynomial envelope bounding both source solver radii at input level `W`. -/
@[expose] def sourceRadiusEnvelope (W : ℝ) : ℝ :=
  let V := primitiveLift W
  1+V+6*weakEnvelope V*(16*V+1)+64*V+2*forwardEnvelope V*(64*V+1)

/-- `primitiveLift W` is at least one and dominates each primitive envelope. -/
theorem primitiveLift_bounds (W : ℝ) (hW : 0 ≤ W) :
    1 ≤ primitiveLift W ∧ W+2 ≤ primitiveLift W ∧
    formEnvelope W ≤ primitiveLift W ∧ forcingEnvelope W ≤ primitiveLift W ∧
    3*W^2 ≤ primitiveLift W ∧ accelerationEnvelope W ≤ primitiveLift W ∧
    operatorEnvelope W ≤ primitiveLift W ∧ projectedEnvelope W ≤ primitiveLift W := by
  have ha := coeff_nonneg W W hW hW
  have hb := coeff_nonneg W (2*W) hW (by positivity)
  have hc := coeff_nonneg (4*W) (3*W^2) (by positivity) (by positivity)
  have hbound := scaledBoundaryOperatorAmplitude_nonneg
  have hf : 0 ≤ formEnvelope W := by unfold formEnvelope; positivity
  have hfo : 0 ≤ forcingEnvelope W := by unfold forcingEnvelope; positivity
  have hac : 0 ≤ accelerationEnvelope W := by unfold accelerationEnvelope; positivity
  have hop : 0 ≤ operatorEnvelope W := by unfold operatorEnvelope; positivity
  have hp : 0 ≤ projectedEnvelope W := by unfold projectedEnvelope; positivity
  unfold primitiveLift
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
      by nlinarith, by nlinarith⟩

/-- The Gevrey coefficient amplitude `coeff W W` is at least `W`. -/
private theorem coeff_self_lower (W : ℝ) (hW : 0 ≤ W) : W ≤ coeff W W := by
  have hr : 0 ≤ sobolevCoefficientRadius (Fin 4) W := sobolevCoefficientRadius_nonneg W hW
  have hs : (1 : ℝ) ≤ ∑ k ∈ Finset.range 7,
      sobolevCoefficientRadius (Fin 4) W^k*(k.factorial : ℝ)^2 := by
    have hh :=
        Finset.single_le_sum
            (f := fun k : ℕ ↦ sobolevCoefficientRadius (Fin 4) W^k*(k.factorial : ℝ)^2)
      (fun k (_ : k ∈ Finset.range 7) ↦ mul_nonneg (pow_nonneg hr k) (sq_nonneg _))
      (show 0 ∈ Finset.range 7 by norm_num)
    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] using hh
  change W ≤
      (2 : ℝ)^6*W*(∑ k ∈ Finset.range (6+1),
        sobolevCoefficientRadius (Fin 4) W^k*(k.factorial : ℝ)^2)
  have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2 : ℝ)^6*W)
  norm_num only [mul_one, pow_succ, pow_zero] at hm ⊢
  nlinarith

/-- The inverse, form and endpoint envelopes at level `V ≥ 1` are all at least `V`. -/
theorem weakEnvelope_lower_inputs (V : ℝ) (hV : 1 ≤ V) :
    V ≤ Euler.PacketRadiusPolynomial.inverseEnvelope V ∧ V ≤ formEnvelope V ∧
    V ≤ 3*coeff V (2*V)*endpointEnvelope V := by
  have hv0 := zero_le_one.trans hV
  have hv2 : V ≤ V^2 := by nlinarith
  have hv5 : 0 ≤ V^5 := pow_nonneg hv0 5
  have hi2 : 1+2*V^5+2*V^2 ≤ (1+2*V^5+2*V^2)^2 := by nlinarith
  have ha := coeff_self_lower V hv0
  have hb : coeff V V ≤ coeff V (2*V) :=
      sobolevCoefficientAmplitude_mono_all 6 hv0 hv0 le_rfl (by linarith)
  have he : V ≤ endpointEnvelope V := by
    unfold endpointEnvelope
    nlinarith only [mul_le_mul_of_nonneg_right ha hv0, hv2]
  refine ⟨by unfold Euler.PacketRadiusPolynomial.inverseEnvelope; nlinarith, ?_, ?_⟩
  · unfold formEnvelope
    nlinarith only [mul_nonneg (sq_nonneg V) hv0, hv2]
  · have hprod := mul_le_mul_of_nonneg_right (ha.trans hb) (show 0 ≤ endpointEnvelope V by
      unfold endpointEnvelope
      exact mul_nonneg (by nlinarith : 0 ≤ 6*coeff V V) hv0)
    nlinarith only [hprod,
        mul_nonneg (sub_nonneg.mpr hV) (by nlinarith only [he, hv0] : 0 ≤ endpointEnvelope V), he]

/-- The inverse block cost is bounded by the weak envelope once its inputs are at most `V`. -/
private theorem block_le_weak (V : ℝ) (hV : 1 ≤ V) (I R C D : ℝ)
    (hI0 : 0 ≤ I) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C) (hD0 : 0 ≤ D)
    (hI : I ≤ V) (hR : R ≤ V) (hC : C ≤ V) (hD : D ≤ V) :
    inverseBlockCost (Fin 4) 6 I R C D ≤ weakEnvelope V := by
  have hb := weakEnvelope_lower_inputs V hV
  exact inverseBlockCost_mono_all 6 hI0 hR0 hC0 hD0
    (hI.trans hb.1) hR (hC.trans hb.2.1) (hD.trans hb.2.2)

/-- Bound of the bilinear form scalar by `formEnvelope`. -/
private theorem form_scalar_le (T C C1 W : ℝ) (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (hCW : C ≤ W) (hC1W : C1 ≤ W) :
    3*(T*C1+C)^2 ≤ formEnvelope W := by
  have hW : 0 ≤ W := hC.trans hCW
  calc
    _ ≤ 3*(1*W+W)^2 := by gcongr
    _ ≤ _ := by unfold formEnvelope; nlinarith only [hW, sq_nonneg W]

/-- Bound of the forcing scalar by `forcingEnvelope`. -/
private theorem forcing_scalar_le (T R C C1 W : ℝ) (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (hR : 0 ≤ R) (hRW : R ≤ W) (hCW : C ≤ W) (hC1W : C1 ≤ W) :
    3*coeff R (T*(T*C1+C)) ≤ forcingEnvelope W := by
  have hW : 0 ≤ W := hR.trans hRW
  have hTC1 : T*C1 ≤ W := by
    rcases le_or_gt 0 C1 with h | h
    · nlinarith
    · nlinarith
  have hd : T*(T*C1+C) ≤ 2*W := by
    rcases le_or_gt 0 (T*C1+C) with h | h
    · nlinarith
    · nlinarith
  rcases le_or_gt 0 (T*(T*C1+C)) with hx | hx
  · exact mul_le_mul_of_nonneg_left (sobolevCoefficientAmplitude_mono_all 6 hR hx hRW hd)
      (by norm_num)
  -- A negative argument makes the coefficient amplitude nonpositive.
  have hS : 0 ≤ ∑ k ∈ Finset.range (6 + 1),
      sobolevCoefficientRadius (Fin 4) R ^ k * (k.factorial : ℝ) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg (sobolevCoefficientRadius_nonneg R hR) _)
      (sq_nonneg _)
  have h1 : coeff R (T*(T*C1+C)) ≤ 0 := by
    change (2 : ℝ) ^ 6 * (T*(T*C1+C)) * _ ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hS
  have h2 := coeff_nonneg W (2*W) hW (by linarith)
  unfold forcingEnvelope
  linarith

/-- Bound of the acceleration block amplitude by `accelerationEnvelope`. -/
private theorem acceleration_scalar_le (R C C1 Cv W : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hC1 : 0 ≤ C1) (hCv : 0 ≤ Cv)
    (hRW : R ≤ W) (hCW : C ≤ W) (hC1W : C1 ≤ W) (hCvW : Cv ≤ W + 2) :
    accelerationBlockAmplitude (Fin 4) 6 R C C1 1 Cv ≤ accelerationEnvelope W := by
  have hW : 0 ≤ W := by linarith
  have hb := coeff_nonneg R C1 hR hC1
  have hc := coeff_nonneg W W hW hW
  have hca : coeff R C ≤ coeff W W := sobolevCoefficientAmplitude_mono_all 6 hR hC hRW hCW
  have hcb : coeff R C1 ≤ coeff W W := sobolevCoefficientAmplitude_mono_all 6 hR hC1 hRW hC1W
  unfold accelerationBlockAmplitude accelerationEnvelope
  gcongr

/-- Bound of the boundary operator amplitude by `operatorEnvelope`. -/
private theorem operator_scalar_le (T C C1 L W : ℝ) (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (hL : 0 ≤ L)
    (hCW : C ≤ W) (hC1W : C1 ≤ W) (hLW : L ≤ W) :
    operatorAmplitude T C C1 scaledBoundaryOperatorAmplitude L ≤ operatorEnvelope W := by
  have ha := scaledBoundaryOperatorAmplitude_nonneg
  have hW : 0 ≤ W := hC.trans hCW
  unfold operatorAmplitude
  rw [abs_of_nonneg hL]
  calc
    _ ≤ 3*(1*W+W)^2*(1+3*1*(W*scaledBoundaryOperatorAmplitude)) := by gcongr
    _ ≤ _ := by
      unfold operatorEnvelope
      nlinarith only [hW, ha, sq_nonneg W, mul_nonneg (mul_nonneg (sq_nonneg W) hW) ha]

/-- Bound of the projected forcing cost by `projectedEnvelope`. -/
theorem projected_scalar_le (Ri C W : ℝ) (hRi : 0 ≤ Ri) (hC : 0 ≤ C)
    (hi : Ri ≤ W) (hc : C ≤ W) :
    Euler.SourceCylinderForwardSobolev.forcingCost (Fin 4) 6 Ri C ≤ projectedEnvelope W := by
  have hW : 0 ≤ W := by linarith
  apply mul_le_mul_of_nonneg_left
  · apply sobolevCoefficientAmplitude_mono_all 6 (by positivity) (by positivity) (by gcongr)
    calc
      3*Ri*C ≤ 3*W*W := by gcongr
      _ = 3*W^2 := by ring
  · norm_num

/-- Bound of the forward Sobolev cost by `forwardEnvelope` for times `T ≤ 1` and inputs controlled
by `V`. -/
theorem forward_scalar_le (T C A D CB R V : ℝ)
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hCB : 0 ≤ CB) (hR : 0 ≤ R)
    (hCV : C ≤ V) (hAV : A ≤ V) (hDV : D ≤ V)
    (hCBV : CB ≤ 18 * V ^ 3) (hRV : R ≤ 4 * V) :
    forwardSobolevCost (Fin 4) 6 T C A D CB R ≤ forwardEnvelope V := by
  have hV : 0 ≤ V := by linarith
  have hraw : frozenAmplitude T C CB ≤ 1+36*V^4 := by
    unfold frozenAmplitude
    calc
      _ ≤ 1+2*V*1*(18*V^3) := by gcongr
      _ = _ := by ring
  have hr0 : 0 ≤ frozenAmplitude T C CB := by unfold frozenAmplitude; positivity
  have hb : forwardSobolevAmplitude (Fin 4) 6 T C CB R ≤ coeff (4*V) (1+36*V^4) :=
    sobolevCoefficientAmplitude_mono_all 6 hR hr0 hRV hraw
  have hb0 : 0 ≤ forwardSobolevAmplitude (Fin 4) 6 T C CB R :=
    coeff_nonneg R (frozenAmplitude T C CB) hR hr0
  have hbV := coeff_nonneg (4*V) (1+36*V^4) (by positivity) (by positivity)
  have hsi := sobolevInverseCost_mono zero_le_one hb0 le_rfl hb 6
  have hsiV := sobolevInverseCost_nonneg 1 (coeff (4*V) (1+36*V^4)) zero_le_one hbV 6
  have hc : C*A+C*T*D ≤ V*(2*V+2) := by
    calc
      _ ≤ V*V+V*1*V := by gcongr
      _ ≤ _ := by nlinarith
  unfold forwardSobolevCost forwardEnvelope
  apply add_le_add le_rfl
  apply mul_le_mul hsi _ (by positivity) hsiV
  linarith only [hb, hc]

/-- The transverse solver radius (3.29) is bounded by `sourceRadiusEnvelope W` when the primitive
inputs and the derived inverse and Gram envelopes are at most `W`. -/
theorem joined_radius_le (T S Ti R C C1 Cp W : ℝ) (hW : 1 ≤ W)
    (hT0 : 0 ≤ T) (hT : T ≤ 1) (hS0 : 0 ≤ S) (hS : S ≤ 1)
    (hTi0 : 0 ≤ Ti) (hTi : Ti ≤ W) (hR0 : 0 ≤ R) (hR : R ≤ W)
    (hC0 : 0 ≤ C) (hC : C ≤ W) (hC10 : 0 ≤ C1) (hC1 : C1 ≤ W)
    (hCp0 : 0 ≤ Cp) (hCp : Cp ≤ W)
    (hI : Euler.PacketParentMeanCoercivity.inverseEnvelope C C1 ≤ W)
    (hGram : gramInverseEnvelope C ≤ W)
    (hRi : Euler.PacketParentTransverseCosts.inverseRadius R C ≤ W) :
    Euler.PacketParentTransverseCosts.radius 6 T S Ti R C C1 Cp ≤ sourceRadiusEnvelope W := by
  let V := primitiveLift W
  have hW0 := zero_le_one.trans hW
  have hb := primitiveLift_bounds W hW0
  have hV : 1 ≤ V := hb.1
  have hV0 := zero_le_one.trans hV
  have hWV : W ≤ V := (by linarith : W ≤ W+2).trans hb.2.1
  have hCV : C ≤ V := hC.trans hWV
  have hC1V : C1 ≤ V := hC1.trans hWV
  have hRV : R ≤ V := hR.trans hWV
  have hform := (form_scalar_le T C C1 W hT0 hT hC0 hC10 hC hC1).trans hb.2.2.1
  have hforce := (forcing_scalar_le T R C C1 W hT0 hT hR0 hR hC hC1).trans hb.2.2.2.1
  have hf0 : 0 ≤ 3*coeff R (T*(T*C1+C)) := by
    have hh := coeff_nonneg R (T*(T*C1+C)) hR0 (by positivity)
    positivity
  have hh : Euler.PacketParentTransverseCosts.historyCost 6 T R C C1 ≤ weakEnvelope V := by
    apply block_le_weak V hV _ _ _ _ (inverseEnvelope_nonneg C C1) hR0
      (by positivity)
      (by simpa only [forcingBlockAmplitude, derivativeCost, mul_one] using hf0)
      (hI.trans hWV) (hR.trans hWV) hform
    simpa only [forcingBlockAmplitude, derivativeCost, mul_one] using hforce
  have hacc (v : ℝ) (hv0 : 0 ≤ v) (hv : v ≤ W+2) :
      accelerationCost 6 R C C1 v ≤ weakEnvelope V := by
    apply block_le_weak V hV _ _ _ _ (by unfold gramInverseEnvelope; positivity) hR0
      (by positivity) (accelerationBlockAmplitude_nonneg 6 R C C1 1 v hR0 hC0 hC10 zero_le_one hv0)
      (hGram.trans hWV) (hR.trans hWV)
    · exact (by nlinarith only [pow_le_pow_left₀ hC0 hC 2] : 3*C^2 ≤ 3*W^2).trans hb.2.2.2.2.1
    · exact (acceleration_scalar_le R C C1 v W hR0 hC0 hC10 hv0 hR hC hC1 hv).trans
        hb.2.2.2.2.2.1
  have ha1 := hacc 1 zero_le_one (by linarith)
  have ha2 := hacc (Ti+2) (by positivity) (by linarith)
  let Ri := Euler.PacketParentTransverseCosts.inverseRadius R C
  have hi0 : 0 ≤ Ri := Euler.PacketParentTransverseCosts.inverseRadius_nonneg R C hR0
  have hiv : Ri ≤ V := hRi.trans hWV
  have hpf := (projected_scalar_le Ri C W hi0 hC0 hRi hC).trans hb.2.2.2.2.2.2.2
  have hpf0 : 0 ≤ Euler.SourceCylinderForwardSobolev.forcingCost (Fin 4) 6 Ri C := by
    have hc := coeff_nonneg (4*Ri) (3*Ri*C) (by positivity) (by positivity)
    unfold Euler.SourceCylinderForwardSobolev.forcingCost
    positivity
  have hforward : Euler.PacketParentTransverseCosts.forwardCost 6 S Ti R C C1 Cp ≤
      forwardEnvelope V := by
    apply forward_scalar_le S Cp (Ti+2) _ (18*Ri*C*C1) (4*Ri) V
      hS0 hS hCp0 (by positivity) hpf0 (by positivity) (by positivity)
      (hCp.trans hWV) ((by linarith : Ti+2 ≤ W+2).trans hb.2.1) hpf
    · calc
        18*Ri*C*C1 ≤ 18*V*V*V := by gcongr
        _ = _ := by ring
    · gcongr
  have hww := weakEnvelope_nonneg V hV0
  have hfw := forwardEnvelope_nonneg V hV0
  unfold Euler.PacketParentTransverseCosts.radius
  simp only [coefficientRadius_eq]
  calc
    _ ≤ 1+2*(weakEnvelope V+weakEnvelope V+weakEnvelope V)*(16*V+1)+
        16*(4*V)+2*forwardEnvelope V*(16*(4*V)+1) := by gcongr
    _ ≤ sourceRadiusEnvelope W := by
      change _ ≤ 1+V+6*weakEnvelope V*(16*V+1)+64*V+2*forwardEnvelope V*(64*V+1)
      nlinarith only [hV0]

/-- The mean solver radius (3.21) is bounded by `sourceRadiusEnvelope W` when the primitive inputs,
including the boundary coefficient `L`, are at most `W`. -/
theorem mean_radius_le (T Ti R C C1 L W : ℝ) (hW : 1 ≤ W)
    (hT0 : 0 ≤ T) (hT : T ≤ 1)
    (hTi0 : 0 ≤ Ti) (hTi : Ti ≤ W) (hR0 : 0 ≤ R) (hR : R ≤ W)
    (hC0 : 0 ≤ C) (hC : C ≤ W) (hC10 : 0 ≤ C1) (hC1 : C1 ≤ W)
    (hL0 : 0 ≤ L) (hL : L ≤ W)
    (hI : Euler.PacketParentMeanCoercivity.inverseEnvelope C C1 ≤ W)
    (hGram : gramInverseEnvelope C ≤ W) :
    Euler.PacketParentMeanBudget.radius 6 T Ti R C C1 L ≤ sourceRadiusEnvelope W := by
  let V := primitiveLift W
  have hW0 := zero_le_one.trans hW
  have hb := primitiveLift_bounds W hW0
  have hV : 1 ≤ V := hb.1
  have hV0 := zero_le_one.trans hV
  have hWV : W ≤ V := (by linarith : W ≤ W+2).trans hb.2.1
  have hRV : R ≤ V := hR.trans hWV
  have hop := (operator_scalar_le T C C1 L W
    hT0 hT hC0 hC10 hL0 hC hC1 hL).trans hb.2.2.2.2.2.2.1
  have hforce := (forcing_scalar_le T R C C1 W hT0 hT hR0 hR hC hC1).trans hb.2.2.2.1
  have hf0 : 0 ≤ 3*coeff R (T*(T*C1+C)) := by
    have hh := coeff_nonneg R (T*(T*C1+C)) hR0 (by positivity)
    positivity
  have hw : Euler.PacketParentMeanBudget.weakCost 6 T R C C1 L ≤ weakEnvelope V := by
    have hh := block_le_weak V hV (Euler.PacketParentMeanCoercivity.inverseEnvelope C C1) R
      (operatorAmplitude T C C1 scaledBoundaryOperatorAmplitude L)
      (3*coeff R (T*(T*C1+C))) (inverseEnvelope_nonneg C C1) hR0
      (operatorAmplitude_nonneg T C C1 scaledBoundaryOperatorAmplitude L
        hT0 scaledBoundaryOperatorAmplitude_nonneg) hf0
      (hI.trans hWV) hRV hop hforce
    simpa only [Euler.PacketParentMeanBudget.weakCost, Euler.PacketParentMeanBudget.operatorCost,
      Euler.MeanFixedSobolevGevrey.operatorBlockAmplitude,
      Euler.PacketParentMeanBudget.forcingCost, Euler.MeanFixedSobolevGevrey.forcingBlockAmplitude,
      mul_one, inverseBlockCost] using hh
  have hacc (v : ℝ) (hv0 : 0 ≤ v) (hv : v ≤ W+2) :
      accelerationCost 6 R C C1 v ≤ weakEnvelope V := by
    apply block_le_weak V hV _ _ _ _ (by unfold gramInverseEnvelope; positivity) hR0
      (by positivity) (accelerationBlockAmplitude_nonneg 6 R C C1 1 v hR0 hC0 hC10 zero_le_one hv0)
      (hGram.trans hWV) hRV
    · exact (by nlinarith only [pow_le_pow_left₀ hC0 hC 2] : 3*C^2 ≤ 3*W^2).trans hb.2.2.2.2.1
    · exact (acceleration_scalar_le R C C1 v W hR0 hC0 hC10 hv0 hR hC hC1 hv).trans
        hb.2.2.2.2.2.1
  have ha1 := hacc 1 zero_le_one (by linarith)
  have ha2 := hacc (Ti+2) (by positivity) (by linarith)
  have hww := weakEnvelope_nonneg V hV0
  have hfw := forwardEnvelope_nonneg V hV0
  unfold Euler.PacketParentMeanBudget.radius
  simp only [coefficientRadius_eq]
  calc
    _ ≤ 1+2*(weakEnvelope V+weakEnvelope V+weakEnvelope V)*(16*V+1) := by gcongr
    _ ≤ sourceRadiusEnvelope W := by
      change _ ≤ 1+V+6*weakEnvelope V*(16*V+1)+64*V+2*forwardEnvelope V*(64*V+1)
      nlinarith only [hV0, mul_nonneg hfw (by positivity : 0 ≤ 64*V+1)]

/-- The radius envelope dominates its argument. -/
theorem le_sourceRadiusEnvelope (W : ℝ) (hW : 0 ≤ W) : W ≤ sourceRadiusEnvelope W := by
  have hv := (primitiveLift_bounds W hW).1
  have hv0 := zero_le_one.trans hv
  have hw := (primitiveLift_bounds W hW).2.1
  have hweak := weakEnvelope_nonneg (primitiveLift W) hv0
  have hforward := forwardEnvelope_nonneg (primitiveLift W) hv0
  unfold sourceRadiusEnvelope
  nlinarith only [hw, hv0,
    mul_nonneg hweak (by positivity : 0 ≤ 16*primitiveLift W+1),
    mul_nonneg hforward (by positivity : 0 ≤ 64*primitiveLift W+1)]

/-- The polynomial whose evaluation is `primitiveLift`. -/
def primitivePolynomial : Polynomial ℝ :=
  let X : Polynomial ℝ := Polynomial.X
  let a := coeffPoly X X
  1+(X+2)+36*X^2*(1+X)+3*coeffPoly X (2*X)+3*X^2+
    3*a*(1+6*a*(X+2))+36*X^2*(1+2*X+X*Polynomial.C scaledBoundaryOperatorAmplitude)+
    3*coeffPoly (4*X) (3*X^2)

/-- Evaluation of `primitivePolynomial` is `primitiveLift`. -/
theorem primitivePolynomial_eval (W : ℝ) : primitivePolynomial.eval W=primitiveLift W := by
  simp only [primitivePolynomial, primitiveLift, formEnvelope, forcingEnvelope,
      accelerationEnvelope,
    operatorEnvelope, projectedEnvelope, coeffPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X,
        Polynomial.eval_C,
    coefficientPolynomial_eval, coeff]

/-- The polynomial whose evaluation is `sourceRadiusEnvelope`. -/
def sourceRadiusPolynomial : Polynomial ℝ :=
  let V := primitivePolynomial
  let endpoint := 6*coeffPoly V V*V
  let weak := inverseBlockPolynomial 6 (2*(1+2*V^5+2*V^2)^2) V (36*V^2*(1+V))
    (3*coeffPoly V (2*V)*endpoint)
  let b := coeffPoly (4*V) (1+36*V^4)
  let forward := 1+inversePolynomial 1 b 6*(b+V*(2*V+2))
  1+V+6*weak*(16*V+1)+64*V+2*forward*(64*V+1)

/-- Evaluation of `sourceRadiusPolynomial` is `sourceRadiusEnvelope`. -/
theorem sourceRadiusPolynomial_eval
    (W : ℝ) : sourceRadiusPolynomial.eval W=sourceRadiusEnvelope W := by
  simp only [sourceRadiusPolynomial, sourceRadiusEnvelope, weakEnvelope, forwardEnvelope,
    Euler.PacketRadiusPolynomial.inverseEnvelope, formEnvelope, endpointEnvelope,
    coeffPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.eval_one, inversePolynomial_eval, inverseBlockPolynomial_eval,
    coefficientPolynomial_eval, primitivePolynomial_eval, coeff]

end Euler.PacketSourceRadius

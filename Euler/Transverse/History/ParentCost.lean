/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.History.PolynomialCost

/-!
# History costs from parent coefficient bounds

The zeroth-order history costs are bounded by fixed polynomials in the parent coefficient bounds
and the reciprocal horizon `t0⁻¹`. This is the form in which the factors involving `t0⁻¹` are
bounded by `Pc` in Lemma 3.2.

## Main definitions

* `scalarTransport`: the scalar transport cost.

## Main results

* `historyDifferenceCost_le_parentEnvelope`: the history difference cost is bounded by
  `parentDifferenceEnvelope`.
* `parentDifferenceEnvelope_mono`: the envelope is monotone.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 6.4.
-/

public section

noncomputable section

namespace Euler.TransverseHistoryBounds

open Euler.PacketParentMeanCoercivity

/-- The scalar transport cost `1 + (2c⁻²q²q₁ + c⁻¹q₁) T + c⁻¹q`. -/
@[expose] def scalarTransport (T c q q1 : ℝ) : ℝ :=
  1+((2*(c⁻¹)^2*q^2*q1+c⁻¹*q1)*T+c⁻¹*q)

/-- At the parent coefficient bounds, the history difference cost is at most
`parentDifferenceEnvelope`. -/
theorem historyDifferenceCost_le_parentEnvelope
    (T c q q1 h Ti C C1 CH R : ℝ)
    (hT : 0 < T) (hT1 : T ≤ 1) (hTi : T⁻¹ ≤ Ti) (hc : 0 < c)
    (hci : c⁻¹ ≤ gramInverseEnvelope C)
    (hq0 : 0 ≤ q) (hq10 : 0 ≤ q1) (hh0 : 0 ≤ h)
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (hCH : 0 ≤ CH) (hR : 0 ≤ R)
    (hq : q ≤ C) (hq1 : q1 ≤ C1) (hh : h ≤ CH) :
    historyDifferenceCost T c q q1 (T*q1+q) (1+T^2*h)
      (scalarTransport T c q q1) (C*R) (C1*R) (CH*R) ≤
        parentDifferenceEnvelope Ti C C1 CH R := by
  have hT0 := hT.le
  have hTi0 := (inv_pos.mpr hT).le.trans hTi
  have hGram : 0 ≤ gramInverseEnvelope C := by unfold gramInverseEnvelope; positivity
  have hTr : 0 ≤ scalarTransport T c q q1 := by unfold scalarTransport; positivity
  have hd : T*q1+q ≤ C1+C := by nlinarith
  have ha : 1+T^2*h ≤ 1+CH := by
    apply add_le_add (le_refl (1 : ℝ))
    calc
      _ ≤ 1*CH := mul_le_mul (pow_le_one₀ hT0 hT1) hh hh0 (by norm_num)
      _ = _ := one_mul CH
  have hr : scalarTransport T c q q1 ≤ transportEnvelope C C1 := by
    unfold scalarTransport transportEnvelope
    calc
      _ ≤ 1+((2*(gramInverseEnvelope C)^2*C^2*C1+gramInverseEnvelope C*C1)*1+
          gramInverseEnvelope C*C) := by gcongr
      _ = _ := by ring
  apply (historyDifferenceCost_le_envelope T c Ti (gramInverseEnvelope C) q q1
    (T*q1+q) (1+T^2*h) (scalarTransport T c q q1) (C*R) (C1*R) (CH*R)
    hT hT1 hTi hc hci hq0 hq10 (by positivity) (by positivity) hTr
    (mul_nonneg hC hR) (mul_nonneg hC1 hR) (mul_nonneg hCH hR)).trans
  exact differenceEnvelope_mono hTi0 hGram hq0 hq10 (by positivity) (by positivity) hTr
    (mul_nonneg hC hR) (mul_nonneg hC1 hR) (mul_nonneg hCH hR)
    le_rfl le_rfl hq hq1 hd ha hr le_rfl le_rfl le_rfl

/-- The parent envelope is monotone in its arguments. -/
theorem parentDifferenceEnvelope_mono
    {Ti C C1 CH R Ti' C' C1' CH' R' : ℝ}
    (hTi : 0 ≤ Ti) (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (hCH : 0 ≤ CH) (hR : 0 ≤ R)
    (hTi' : Ti ≤ Ti') (hC' : C ≤ C') (hC1' : C1 ≤ C1') (hCH' : CH ≤ CH') (hR' : R ≤ R') :
    parentDifferenceEnvelope Ti C C1 CH R ≤ parentDifferenceEnvelope Ti' C' C1' CH' R' := by
  have hC0 := hC.trans hC'
  have hC10 := hC1.trans hC1'
  have hCH0 := hCH.trans hCH'
  unfold parentDifferenceEnvelope
  apply differenceEnvelope_mono hTi (by unfold gramInverseEnvelope; positivity) hC hC1
    (by positivity) (by positivity) (transportEnvelope_nonneg C C1 hC hC1)
    (mul_nonneg hC hR) (mul_nonneg hC1 hR) (mul_nonneg hCH hR)
  · exact hTi'
  · unfold gramInverseEnvelope
    gcongr
  · exact hC'
  · exact hC1'
  · exact add_le_add hC1' hC'
  · exact add_le_add (le_refl (1 : ℝ)) hCH'
  · unfold transportEnvelope gramInverseEnvelope
    gcongr
  · exact mul_le_mul hC' hR' hR hC0
  · exact mul_le_mul hC1' hR' hR hC10
  · exact mul_le_mul hCH' hR' hR hCH0

end Euler.TransverseHistoryBounds

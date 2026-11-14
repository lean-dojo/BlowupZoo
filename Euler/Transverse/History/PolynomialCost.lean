/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.History.Lipschitz
public import Euler.Packets.Parent.Mean.Coercivity

/-!
# A polynomial bound for the history sensitivity

The history difference cost is bounded by a polynomial `differenceEnvelope` in which the time
reciprocal `Ti ≥ T⁻¹` and the inverse Gram bound `ci ≥ c⁻¹` are independent scalar inputs. No
operator or solution norm occurs in the envelope.

## Main definitions

* `slopeEnvelope`, `slopeDifferenceEnvelope`, `generatorDifferenceEnvelope`: envelopes for the
  slope, slope difference and generator difference costs.
* `differenceEnvelope`: the envelope for the history difference cost.
* `parentDifferenceEnvelope`: `differenceEnvelope` at the parent coefficient bounds.

## Main results

* `historyDifferenceCost_le_envelope`: the history difference cost is at most its envelope.
* `differenceEnvelope_mono`: the envelope is monotone.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4, 4.2 and 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 6.4.
-/

public section

noncomputable section

namespace Euler.TransverseHistoryBounds

open Euler.TimeH1GeneratorBounds Euler.TransverseEndpointBounds
  Euler.TransverseEndpointDifference Euler.TransverseGeneratorDifference
  Euler.PacketParentMeanCoercivity

/-- The polynomial envelope `r (1 + 2 d² r² a)(2 Ti d)` for the slope cost. -/
@[expose] def slopeEnvelope (Ti d a r : ℝ) : ℝ :=
  r*(1+d^2*(2*r^2)*a)*(2*Ti*d)

/-- The polynomial envelope for the slope difference cost. -/
@[expose] def slopeDifferenceEnvelope (Ti d a r x y : ℝ) : ℝ :=
  r*(2*Ti*endpointDifferenceCost d (2*r^2) a x y+x*slopeEnvelope Ti d a r)

/-- The polynomial envelope for the generator difference cost. -/
@[expose] def generatorDifferenceEnvelope (ci q q1 x y : ℝ) : ℝ :=
  (4*ci^2*q^2*q1+2*ci*q1)*x+2*ci*q*y

/-- The polynomial envelope for the history difference cost. -/
@[expose] def differenceEnvelope (Ti ci q q1 d a r x y z : ℝ) : ℝ :=
  x*(2*(Ti+4*ci*q*q1))*slopeEnvelope Ti d a r+
    q*(4*generatorDifferenceEnvelope ci q q1 x y*slopeEnvelope Ti d a r+
      (2*(Ti+4*ci*q*q1))*slopeDifferenceEnvelope Ti d a r (y+x) z)

/-- The history difference cost is bounded by its polynomial envelope. -/
theorem historyDifferenceCost_le_envelope (T c Ti ci q q1 d a r x y z : ℝ)
    (hT : 0 < T) (hT1 : T ≤ 1) (hTi : T⁻¹ ≤ Ti) (hc : 0 < c) (hci : c⁻¹ ≤ ci)
    (hq : 0 ≤ q) (hq1 : 0 ≤ q1) (hd : 0 ≤ d) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    historyDifferenceCost T c q q1 d a r x y z ≤
      differenceEnvelope Ti ci q q1 d a r x y z := by
  have hTi0 := (inv_pos.mpr hT).le.trans hTi
  have hci0 := (inv_pos.mpr hc).le.trans hci
  have hSlope0 : 0 ≤ slopeCost T d a r := by unfold slopeCost affineCost; positivity
  have hGen0 : 0 ≤ generatorDifferenceCost c q q1 x y := by
    unfold generatorDifferenceCost; positivity
  have hGenE0 : 0 ≤ generatorDifferenceEnvelope ci q q1 x y := by cas
  have hSd0 : 0 ≤ slopeDifferenceCost T d a r (T*y+x) (T^2*z) := by
    unfold slopeDifferenceCost slopeCost affineCost endpointDifferenceCost
    positivity
  have hAff : affineCost T ≤ 2*Ti := by
    unfold affineCost
    rw [abs_of_pos (inv_pos.mpr hT)]
    calc
      (1+T)*T⁻¹ ≤ (1+1)*Ti := by gcongr
      _ = 2*Ti := by ring
  have hTrace : traceCost T (2*c⁻¹*q*q1) ≤ 2*(Ti+4*ci*q*q1) := by
    unfold traceCost
    calc
      (1+T)*(T⁻¹+2*(2*c⁻¹*q*q1)) ≤ (1+1)*(Ti+2*(2*ci*q*q1)) := by gcongr
      _ = 2*(Ti+4*ci*q*q1) := by ring
  have hSlope : slopeCost T d a r ≤ slopeEnvelope Ti d a r := by
    unfold slopeCost slopeEnvelope
    gcongr
  have hGen : generatorDifferenceCost c q q1 x y ≤ generatorDifferenceEnvelope ci q q1 x y := by
    unfold generatorDifferenceCost generatorDifferenceEnvelope
    gcongr
  have hSd : slopeDifferenceCost T d a r (T*y+x) (T^2*z) ≤
      slopeDifferenceEnvelope Ti d a r (y+x) z := by
    unfold slopeDifferenceCost slopeDifferenceEnvelope
    have hxy : T*y+x ≤ y+x := by nlinarith
    have hzT : T^2*z ≤ z := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hT.le hT1 : T^2 ≤ 1) hz
    have hEndpoint0 : 0 ≤ endpointDifferenceCost d (2*r^2) a (T*y+x) (T^2*z) := by
      unfold endpointDifferenceCost
      positivity
    have hEndpoint : endpointDifferenceCost d (2*r^2) a (T*y+x) (T^2*z) ≤
        endpointDifferenceCost d (2*r^2) a (y+x) z := by
      unfold endpointDifferenceCost
      gcongr
    gcongr
  unfold historyDifferenceCost differenceEnvelope
  calc
    _ ≤ x*(2*(Ti+4*ci*q*q1))*slopeEnvelope Ti d a r+
        q*(2*(1+1)*generatorDifferenceEnvelope ci q q1 x y*slopeEnvelope Ti d a r+
          (2*(Ti+4*ci*q*q1))*slopeDifferenceEnvelope Ti d a r (y+x) z) := by
      gcongr
    _ = _ := by ring

/-- The difference envelope is monotone in its arguments. -/
theorem differenceEnvelope_mono
    {Ti ci q q1 d a r x y z Ti' ci' q' q1' d' a' r' x' y' z' : ℝ}
    (hTi : 0 ≤ Ti) (hci : 0 ≤ ci) (hq : 0 ≤ q) (hq1 : 0 ≤ q1)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hTi' : Ti ≤ Ti') (hci' : ci ≤ ci') (hq' : q ≤ q') (hq1' : q1 ≤ q1')
    (hd' : d ≤ d') (ha' : a ≤ a') (hr' : r ≤ r')
    (hx' : x ≤ x') (hy' : y ≤ y') (hz' : z ≤ z') :
    differenceEnvelope Ti ci q q1 d a r x y z ≤
      differenceEnvelope Ti' ci' q' q1' d' a' r' x' y' z' := by
  have hTi0 := hTi.trans hTi'
  have hci0 := hci.trans hci'
  have hq0 := hq.trans hq'
  have hq10 := hq1.trans hq1'
  have hd0 := hd.trans hd'
  have ha0 := ha.trans ha'
  have hr0 := hr.trans hr'
  have hx0 := hx.trans hx'
  have hy0 := hy.trans hy'
  unfold differenceEnvelope slopeDifferenceEnvelope
    generatorDifferenceEnvelope slopeEnvelope endpointDifferenceCost
  gcongr

/-- The difference envelope evaluated at the parent coefficient bounds. -/
@[expose] def parentDifferenceEnvelope (Ti C C1 CH R : ℝ) : ℝ :=
  differenceEnvelope Ti (gramInverseEnvelope C) C C1 (C1+C) (1+CH)
    (transportEnvelope C C1) (C*R) (C1*R) (CH*R)

end Euler.TransverseHistoryBounds

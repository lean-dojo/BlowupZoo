/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Correction.Drift.NonlinearEstimate
public import Euler.Original.Correction.Drift.Energy.Constants

/-!
# Metric energy of the correction forcing

The forcing in (3.51) has seven terms: the residual, the order-zero part `Z(e)`, transport and the
two pressure pieces `p₀`, `p₁`. Its pairing with the metric energy is bounded by a polynomial in the
weighted norms, with two separate budgets: the full background velocity enters only terms without
derivative loss, and the small drift `B₀` multiplies the loss term `Yₘ`, as in (3.55) of §3.6.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.DriftMetricForcing

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CylinderSobolev Euler.SpatialSobolevInverse Euler.H6Pressure Euler.SobolevGevreyOperators
  Euler.GevreyCorrectionForcing Euler.H6Nonlinear Euler.SobolevTransportCommutator
  Euler.GevreyPressureTransport Euler.SobolevCoefficientPressure Euler.WeightedCylinderEnergy
  Euler.GevreyOrderZero Euler.GevreyCorrectionBound Euler.GevreyMetricEstimate
  Euler.SobolevDriftNorm Euler.FunctionalVelocity

variable (period : ℝ) [Fact (0 < period)]

/-- The seven-term correction forcing obeys the metric polynomial retaining the small drift
envelope. -/
theorem correctionForcing_metric {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (KG : Euler.SpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (KG0 : Euler.SpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (N : ℕ) (hN : N + 6 ≤ s) (ρ Rc M B : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M) (hB : 0 ≤ B)
    (hbase5 : (Euler.H6Pressure.CoefficientJet.restrict KG 5 (by omega)).pressureConstant c ≤ M)
    (hbase6 : (Euler.H6Pressure.CoefficientJet.restrict KG 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4 * M * (ρ * Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period KG 6 l ≤ Rc ^ l * (l.factorial : ℝ) ^ 2)
    (hG : ∀ r ≤ 6, Euler.JetProductBounds.boundLevel period KG r ≤ B)
    (hG0 : ∀ r ≤ 6, Euler.JetProductBounds.boundLevel period KG0 r ≤ B)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : SmoothCoefficient period)
    (K0 : Euler.SpatialSobolevInverse.CoefficientJet period standardDirection s C0)
    (C : Fin 3 → SmoothCoefficient period)
    (K : ∀ i, Euler.SpatialSobolevInverse.CoefficientJet period standardDirection s (C i))
    (z e : SobolevSpace period (s + 1)) (r : SobolevSpace period s)
    (Z0 B0 B1 A0 A2 R : ℝ) (hA2 : 0 ≤ A2)
    (hz : weightedNorm period 6 N ρ z ≤ Z0)
    (hb : weightedDriftNorm period 6 N ρ (velocityMap L) z ≤ B0)
    (hdz : (∑ i : Fin 4, weightedNorm period 6 N ρ (derivativeOperator period s i z)) ≤ B1)
    (hC0 : weightedCoefficient period K0 6 N ρ ≤ A0)
    (hC : (∑ i : Fin 3, weightedCoefficient period (K i) 6 N ρ) ≤ A2)
    (hr : weightedNorm period 6 N ρ r ≤ R)
    (KM : LiftL2 period →L[ℝ] LiftL2 period) (cM : ℝ) (hcM : 0 < cM)
    (hKM : ∀ v, cM ^ 2 * ‖v‖ ^ 2 ≤ ⟪KM v, v⟫_ℝ) :
    let f := orderZeroSource period hs L hL (coefficientSobolevOperator period K0)
      (fun i ↦ coefficientSobolevOperator period (K i)) z r (truncateOperator period s e)
    weightedForcingSum ρ (fun I : SobolevWord N ↦ I.1.val)
      (correctionForcing period hs KG KG0 N hN L hL (z + e) e f
        (pressureSobolevOperator period KG κ m c hc hpos f)
            (transportPressure period hs KG κ m c hc hpos L hL (z + e) e)) ≤
      Euler.DriftEnergyConstants.forcingPolynomial period B M Z0 B0 B1 A0 A2 R cM Rc ρ
        (energyNorm period N (by omega : N + 6 ≤ s + 1) ρ KM e)
        (energyLoss period N (by omega : N + 6 ≤ s + 1) ρ KM e) := by
  have h :=
      Euler.DriftNonlinearEstimate.correctionForcing_polynomial period hs KG KG0 κ m c
          hc hpos N hN ρ
      Rc M B hρ hRc hM hB
    hbase5 hbase6 hsmall hcoeff hG hG0 L hL C0 K0 C K z e r Z0 B0 B1 A0 A2 R hA2 hz hb hdz hC0 hC hr
  have hM0 : 0 ≤ M := by linarith
  have hP := productConstant_nonneg period 3
  have hz0 : 0 ≤ Z0 := (weightedNorm_nonneg period 6 N ρ hρ z).trans hz
  have hb0 : 0 ≤ B0 := (weightedDriftNorm_nonneg period 6 N ρ hρ (velocityMap L) z).trans hb
  have hb1 : 0 ≤ B1 := (Finset.sum_nonneg (fun i _ ↦
    weightedNorm_nonneg period 6 N ρ hρ (derivativeOperator period s i z))).trans hdz
  have ha0 : 0 ≤ A0 := (weightedCoefficient_nonneg period K0 6 N ρ hρ).trans hC0
  have hsf := sourceConstant_nonneg hB hM0
  have htf := transportConstant_nonneg period hB hM0
  have hlf := lossConstant_nonneg period hM0
  have hlin : 0 ≤ sourceConstant B M *
      (productConstant period 3 * B1 + A0 + 2 * A2 * productConstant period 3 * Z0) +
      transportConstant period B M * Z0 := by positivity
  have hquad : 0 ≤ sourceConstant B M * A2 * productConstant period 3 +
      transportConstant period B M := by positivity
  have hconv := metric_polynomial_conversion (sourceConstant B M)
    (sourceConstant B M *
        (productConstant period 3 * B1 + A0 + 2 * A2 * productConstant period 3 * Z0) +
        transportConstant period B M * Z0)
    (sourceConstant B M * A2 * productConstant period 3 + transportConstant period B M)
    (lossConstant period M * (ρ⁻¹ + Rc)) R B0 (metricAmplification cM)
    (weightedNorm period 6 N ρ e) (weightedLoss period 6 N ρ e)
    (energyNorm period N (by omega : N + 6 ≤ s + 1) ρ KM e)
        (energyLoss period N (by omega : N + 6 ≤ s + 1) ρ KM e) _
    hlin hquad (mul_nonneg hlf (add_nonneg (inv_nonneg.mpr hρ.le) hRc)) hb0
        (metricAmplification_one_le hcM)
    (weightedNorm_nonneg period 6 N ρ hρ e) (weightedLoss_nonneg period 6 N ρ hρ e)
    (energyNorm_nonneg period N (by omega : N + 6 ≤ s + 1) ρ hρ KM e)
    (weightedNorm_le_energy period N (by omega : N + 6 ≤ s + 1) ρ hρ KM e cM hcM hKM)
    (weightedLoss_le_energy period N (by omega : N + 6 ≤ s + 1) ρ hρ KM e cM hcM hKM) h
  simpa only [Euler.DriftEnergyConstants.forcingPolynomial,
    Euler.NonlinearEnergyConstants.linearCoefficient,
        Euler.NonlinearEnergyConstants.quadraticCoefficient,
    Euler.NonlinearEnergyConstants.lossCoefficient, mul_assoc, mul_left_comm, mul_comm] using hconv

end Euler.DriftMetricForcing

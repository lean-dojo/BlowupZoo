/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Energy.Evolution.IntegralBootstrap
import Euler.Analysis.Time.Lp.Subinterval.Bound
import Euler.Correction.Energy.Restriction
import Euler.Correction.Mild.MajorantEnergy

public import Euler.Correction.Drift.Correction.Budget
public import Euler.Correction.Drift.MetricForcing
public import Euler.Correction.Energy.Evolution.Bootstrap
public import Euler.Correction.Equation.Data.LowerData

/-!
# The Gevrey bootstrap for the correction

The a priori estimate of §3.6 closes for mild solutions of the viscous correction equation that
have a continuous representative one Sobolev order higher. The forcing polynomial is evaluated along
the continuous energy paths, which gives a scalar majorant whose loss term uses only the drift
envelope. For such a mild solution the energy inequality (3.55) holds on every subinterval. With the
decreasing radius `ρ' = -C Pᶜ (B₀ + Δₖ)` the bracket in (3.55) is nonpositive, and Grönwall gives
the closed weighted bound. The paper takes the extra derivative from heat maximal regularity; here
it comes from the mild solution of the next order, whose truncation the solution is
(`Euler.DriftGlobalGevreyCorrection.exists_global_gevrey_correction`).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

section

noncomputable section

namespace Euler.DriftEnergyMajorants

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CorrectionOperators Euler.CorrectionEnergyData Euler.CorrectionEnergyMajorants
  Euler.EnergyMetricPaths Euler.GevreyMetricEstimate Euler.TimeLpSubintervalBound
  Euler.VolterraConvolution Euler.DriftCorrectionBudget
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The sharp polynomial is evaluated on the continuous metric energy paths. -/
def forcingMajorant {q : ℕ} {T : ℝ} {hq : 6 ≤ q + 1}
    {D : CorrectionData period (q + 1) (Icc (0 : ℝ) T)}
    {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : Budget period hq D N R) (hN : N + 6 ≤ q + 1)
    {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) : C(Icc (0 : ℝ) T, ℝ) := by
  let X := energyPath period N hN T R (K.operatorPath period) e
  let Y := lossPath period N hN T R (K.operatorPath period) e
  refine ⟨fun t ↦ Euler.DriftEnergyConstants.forcingPolynomial period
    S.full.B S.full.M S.full.B0 S.drift S.full.B1 S.full.A0 S.full.A2
    S.full.residual K.c S.full.Rc (R t) (X t) (Y t), ?_⟩
  have hi : Continuous (fun t ↦ (R t)⁻¹) :=
    R.continuous.inv₀ (fun t ↦ (S.full.radius_pos t).ne')
  unfold Euler.DriftEnergyConstants.forcingPolynomial
  fun_prop

/-- The scalar majorant retains full velocity only in terms with no derivative loss. -/
def correctionRhs {q : ℕ} {T : ℝ} {hq : 6 ≤ q + 1}
    {D : CorrectionData period (q + 1) (Icc (0 : ℝ) T)}
    {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : Budget period hq D N R) (hN : N + 6 ≤ q + 1)
    {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (Rdot : C(Icc (0 : ℝ) T, ℝ))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) : C(Icc (0 : ℝ) T, ℝ) :=
  scalarEnergyRhs T (growthPath period S.full hN K e)
    (radiusLossPath R Rdot S.full.radius_pos) (ContinuousMap.const _ (K.multiplier period))
    (energyPath period N hN T R (K.operatorPath period) e)
    (lossPath period N hN T R (K.operatorPath period) e)
    (forcingMajorant period S hN K e)

/-- The source's radius-loss factor uses the drift envelope, with the unchanged full-data growth
constant. -/
private theorem correctionRhs_bound {q : ℕ} {T : ℝ} {hq : 6 ≤ q + 1}
    {D : CorrectionData period (q + 1) (Icc (0 : ℝ) T)}
    {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : Budget period hq D N R) (hN : N + 6 ≤ q + 1)
    {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (Rdot : C(Icc (0 : ℝ) T, ℝ))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) (t : Icc (0 : ℝ) T) :
    let X := energyPath period N hN T R (K.operatorPath period) e t
    let Y := lossPath period N hN T R (K.operatorPath period) e t
    let C := combinedConstant period S.full K
    correctionRhs period S hN K Rdot e t ≤ C * (X + X ^ 2 + S.full.residual) +
      (Rdot t / R t + C * ((R t)⁻¹ + S.full.Rc) * (S.drift + X)) * Y := by
  obtain ⟨hg0, hg1, hk⟩ := K.constants_nonneg period S.full.B0 S.full.B0_nonneg
  exact Euler.DriftEnergyConstants.scalar_bound period
    (K.growth0 period S.full.B0) (K.growth1 period) (K.multiplier period)
    S.full.B S.full.M S.full.B0 S.drift S.full.B1 S.full.A0 S.full.A2 K.c
    S.full.Rc (R t) S.full.residual
    (energyPath period N hN T R (K.operatorPath period) e t)
    (lossPath period N hN T R (K.operatorPath period) e t) (Rdot t / R t)
    hg0 hg1 hk S.full.B_nonneg (zero_le_one.trans S.full.M_one_le)
    S.full.B0_nonneg S.drift_nonneg S.full.B1_nonneg S.full.A0_nonneg
    S.full.A2_nonneg K.c_pos S.full.Rc_nonneg (S.full.radius_pos t)
    S.full.residual_pos.le (energy_nonneg period S.full hN K e t)
    (loss_nonneg period S.full hN K e t)

end Euler.DriftEnergyMajorants

end

end

section

/-! The time-dependent correction forcing obeys the sharp drift majorant. -/

noncomputable section

namespace Euler.DriftCorrectionEnergyBound

open MeasureTheory Set InnerProductSpace Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CylinderSobolev Euler.SpatialSobolevInverse Euler.CorrectionOperators
  Euler.CorrectionEnergyTime Euler.EnergyMetricPaths Euler.GevreyMetricEstimate
  Euler.SobolevTransport Euler.TimeLp Euler.VolterraConvolution Euler.SobolevWordValueIdentity
  Euler.RegularizedTopBlocks Euler.TimeCorrectionSource Euler.WeightedCylinderEnergy
  Euler.CorrectionEnergyData Euler.DriftCorrectionBudget Euler.DriftEnergyMajorants
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The correction array is controlled by the continuous drift majorant,
independently of its auxiliary higher-Sobolev representative. -/
private theorem correctionArray_bound {q : ℕ} {T : ℝ} {hq : 6 ≤ q + 1}
    {D : CorrectionData period (q + 1) (Icc (0 : ℝ) T)}
    {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : Budget period hq D N R) (hN : N + 6 ≤ q + 1)
    {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (V : SobolevSpace period ((q + 1) + 1)) (τ : Icc (0 : ℝ) T)
    (hV : truncateOperator period (q + 1) V = e τ) :
    weightedForcingSum (R τ) (fun I : SobolevWord N ↦ I.1.val)
      (correctionArray period hq D (baseMetricJet period hq D) N hN e V τ) ≤
        forcingMajorant period S hN K e τ := by
  have h := Euler.DriftMetricForcing.correctionForcing_metric period hq
    (D.metric.jet τ) (baseMetricJet period hq D τ)
    D.κ D.direction D.coercivity D.coercivity_pos (D.metric_pos τ)
    N hN (R τ) S.full.Rc S.full.M S.full.B (S.full.radius_pos τ)
    S.full.Rc_nonneg S.full.M_one_le S.full.B_nonneg
    (S.full.inverse_five τ) (S.full.inverse_six τ) (S.full.radius_small τ)
    (S.full.metric_derivatives τ) (S.full.metric_base τ) (S.full.base_bound period τ)
    (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    (D.linear.coefficient τ) (D.linear.jet τ)
    (fun i ↦ (D.quadratic i).coefficient τ) (fun i ↦ (D.quadratic i).jet τ)
    (D.approximation τ) V (D.residual τ)
    S.full.B0 S.drift S.full.B1 S.full.A0 S.full.A2 S.full.residual S.full.A2_nonneg
    (S.full.background τ) (S.drift_bound τ) (S.full.background_derivative τ)
    (S.full.linear τ) (S.full.quadratic τ) (S.full.residual_bound τ)
    (K.operatorPath period τ) K.c K.c_pos (K.operator_coercive period τ)
  have hv : value period V = value period (e τ) := congrArg (value period) hV
  rw [energyNorm_of_value_eq period N (by omega) hN (R τ) (K.operatorPath period τ) V (e τ) hv,
    energyLoss_of_value_eq period N (by omega) hN (R τ) (K.operatorPath period τ) V (e τ) hv] at h
  simpa only [correctionArray, lowerOrderPath, orderZeroPath, ContinuousMap.coe_mk,
    CoefficientPath.operatorPath, Euler.GevreyPressureTransport.transportPressure, hV,
    forcingMajorant, energyPath_apply, lossPath_apply] using h

/-- The full Bochner forcing inherits the drift bound from the spatial fields. -/
private theorem weightedCorrectionForcing_bound {q : ℕ} {T : ℝ} {hq : 6 ≤ q + 1}
    {D : CorrectionData period (q + 1) (Icc (0 : ℝ) T)}
    {N : ℕ} {R : C(Icc (0 : ℝ) T, ℝ)}
    (S : Budget period hq D N R) (hN : N + 6 ≤ q + 1)
    {hT : 0 ≤ T} (K : MetricBudget period T hT D)
    (hG : Continuous (fun t ↦ (D.metric.coefficient t).operator))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (U : TimeLp T (SobolevSpace period (2 + q)))
    (hU : Filter.Tendsto (fun n ↦ pathLp T hT (heatApproximation period q T n e))
      Filter.atTop (𝓝 U)) :
    (weightedCorrectionForcing period hq T hT D hG N hN R e U : ℝ → ℝ) ≤ᵐ[timeMeasure T]
      extendPath T hT (forcingMajorant period S hN K e) := by
  filter_upwards [weightedCorrectionForcing_ae period hq T hT D hG
    (baseMetricJet period hq D) N hN R e U hU,
    reindexTime_restriction period T hT e U hU] with t hforce hv
  exact hforce.le.trans (correctionArray_bound period S hN K e
    (reindexTime period q T U t) (projIcc 0 T hT t) hv)

end Euler.DriftCorrectionEnergyBound

end

end

section

/-! Nonlinear correction mild solutions obey the drift-sensitive integral energy estimate. -/

noncomputable section

namespace Euler.DriftCorrectionMildEnergy

open MeasureTheory Set InnerProductSpace Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CylinderSobolev Euler.SpatialSobolevInverse Euler.CorrectionOperators
  Euler.SobolevCoefficientPressure Euler.CorrectionLowerData Euler.CorrectionEnergyRestriction
  Euler.CorrectionEnergyTime Euler.CorrectionEnergyData Euler.CorrectionEnergyMajorants
  Euler.EnergyMetricPaths Euler.GevreyMetricEstimate Euler.MildMajorantEnergy
  Euler.EnergyWordCoordinates Euler.TimeLpSubintervalBound Euler.TimeLp Euler.VolterraConvolution
  Euler.SobolevHeat Euler.SobolevRepresentative Euler.DriftCorrectionBudget
  Euler.DriftEnergyMajorants
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The nonlinear lower mild equation yields the full energy-order scalar integral bound on every
subinterval, for a mild solution `e` with a continuous representative `E` one order higher. The
higher nonlinear source, the pressure, and their constraints are constructed inside the argument. -/
theorem correction_mild_integral {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hGq : Continuous (fun t ↦ coefficientSobolevOperator period (KG t)))
    (hLq : Continuous (fun t ↦ coefficientSobolevOperator period (KL t)))
    (hQq : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ i t)))
    (hG : Continuous (fun t ↦ (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N + 6 ≤ q + 1) (R Rdot : C(Icc (0 : ℝ) T, ℝ))
    (S : Budget period (by omega : 6 ≤ q + 1) D N R) (K : MetricBudget period T hT D)
    (hRd : ∀ t ∈ Ioo 0 T, HasDerivAt (extendPath T hT R) (extendPath T hT Rdot t) t)
    (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1) (e₀ : SobolevSpace period (q + 1))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      e t = heatOperator period (q + 1) (2 * ν * t.val).toNNReal e₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (extendPath T hT (forcingPath period hq (lowerData period D KG KL KQ hGq hLq hQq) e)
              (t.val - r)))
    (E : C(Icc (0 : ℝ) T, SobolevSpace period ((q + 1) + 1)))
    (hE : ∀ t, truncateOperator period (q + 1) (E t) = e t)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (he : ∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction)
    (s t : ℝ) (h0s : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    energyPath period N hN T R (K.operatorPath period) e ⟨t, h0s.trans hst, htT⟩ -
      energyPath period N hN T R (K.operatorPath period) e ⟨s, h0s, hst.trans htT⟩ ≤
      ∫ r in s..t, extendPath T hT (correctionRhs period S hN K Rdot e) r := by
  let Dlow := lowerData period D KG KL KQ hGq hLq hQq
  let f := forcingPath period hq Dlow e
  let p := pressurePath period hq Dlow e
  obtain ⟨U, hU⟩ : ∃ U : TimeLp T (SobolevSpace period (2 + q)),
      Filter.Tendsto (fun n ↦ pathLp T hT
        (Euler.RegularizedTopBlocks.heatApproximation period q T n e)) Filter.atTop (𝓝 U) :=
    ⟨_, tendsto_lift period T hT e (Euler.MildWordEquation.mapPath period T
      (restrictOperator period (by omega : 2 + q ≤ (q + 1) + 1)) E) hE⟩
  let F := sourceTime period (by omega : 6 ≤ q + 1) T hT D e U
  let P := signedPressureTime period (by omega : 6 ≤ q + 1) T hT D e U
  let X := energyPath period N hN T R (K.operatorPath period) e
  let Y := lossPath period N hN T R (K.operatorPath period) e
  let k : C(Icc (0 : ℝ) T, ℝ) := ContinuousMap.const _ (K.multiplier period)
  have hF := sourceTime_restriction period hq T hT D KG KL KQ hGq hLq hQq e U hU
  have hP := signedPressureTime_restriction period hq T hT D KG KL KQ hGq hLq hQq e U hU
  have henergy :=
      mild_majorized_energy_subinterval period (by omega : 3 ≤ q + 1) T hT s t h0s hst htT
    energyLength energyWord (energyLength_le hN)
        (fun I : SobolevWord N ↦ I.1.val)
    ν hν D.κ D.direction K.c K.c_pos R Rdot S.full.radius_pos hRd K.metric D.metric.coefficient
    K.continuous hG K.derivative K.hasDeriv K.symmetric K.coercive K.inverse
    (fun τ ↦ metricVelocityBound period K.c S.full.B0 (X τ)) (velocityPath period D e) e e₀ f p
        hsol he
    (pressurePath_gradient period hq Dlow e)
    (velocity_divergenceFree period D e hz he) (velocity_bound period S.full hN K e)
    U F P hU hF hP (growthPath period S.full hN K e) (radiusLossPath R Rdot S.full.radius_pos) k
    (growthPath_bound period S.full hN K e ν hν1) (fun _ ↦ rfl)
    (fun τ ↦ div_le_div_of_nonneg_right (K.bound_le τ) K.c_pos.le)
  have hforce :=
      Euler.DriftCorrectionEnergyBound.weightedCorrectionForcing_bound period S hN K hG e U hU
  have hk : ∀ τ, 0 ≤ k τ := fun _ ↦ (K.constants_nonneg period S.full.B0 S.full.B0_nonneg).2.2
  exact scalar_rhs_subinterval T hT s t h0s hst htT
    (growthPath period S.full hN K e) (radiusLossPath R Rdot S.full.radius_pos) k X Y
    (forcingMajorant period S hN K e) hk
    (weightedCorrectionForcing period (by omega : 6 ≤ q + 1) T hT D hG N hN R e U) hforce henergy

end Euler.DriftCorrectionMildEnergy

end

end

section

/-! The nonlinear viscous correction closes its shrinking-radius Gevrey bootstrap from the
constructed mild equation. -/

noncomputable section

namespace Euler.DriftCorrectionBootstrap

open MeasureTheory Set InnerProductSpace Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CylinderSobolev Euler.SpatialSobolevInverse Euler.CorrectionOperators
  Euler.SobolevCoefficientPressure Euler.CorrectionLowerData Euler.CorrectionEnergyData
  Euler.CorrectionEnergyMajorants Euler.CorrectionEnergyScalar Euler.EnergyMetricPaths
  Euler.GevreyMetricEstimate Euler.TimeLp Euler.VolterraConvolution Euler.SobolevHeat
  Euler.IntegralEnergyBootstrap
open Euler.DriftCorrectionBudget Euler.DriftEnergyMajorants Euler.CorrectionEnergyBootstrap
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every zero-initial nonlinear correction mild solution `e` with a continuous representative `E`
one order higher satisfies the closed Gevrey estimate. The proof derives the full-order energy
inequality on every subinterval, the source bound and the pressure cancellation. -/
theorem correction_mild_bootstrap {q : ℕ} (hq : 6 ≤ q) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hGq : Continuous (fun t ↦ coefficientSobolevOperator period (KG t)))
    (hLq : Continuous (fun t ↦ coefficientSobolevOperator period (KL t)))
    (hQq : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ i t)))
    (hG : Continuous (fun t ↦ (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N + 6 ≤ q + 1) (R Rdot : C(Icc (0 : ℝ) T, ℝ))
    (S : Budget period (by omega : 6 ≤ q + 1) D N R) (K : MetricBudget period T hT D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period S.full K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hρ0 : 0 < ρ0)
    (hdecay : 2 * C * (S.drift + Δ) * T ≤ ρ0 / 2) (hscale : ρ0 * S.full.Rc ≤ 1)
    (hsmall : 2 * S.full.residual * Real.exp (3 * C * T) ≤ Δ / 2)
    (hR : ∀ t, R t = ρ0 - 2 * C * (S.drift + Δ) * t.val)
    (hRdot : ∀ t, Rdot t = -2 * C * (S.drift + Δ))
    (ν : ℝ) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      e t = heatOperator period (q + 1) (2 * ν * t.val).toNNReal 0 +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (extendPath T hT (forcingPath period hq (lowerData period D KG KL KQ hGq hLq hQq) e)
              (t.val - r)))
    (E : C(Icc (0 : ℝ) T, SobolevSpace period ((q + 1) + 1)))
    (hE : ∀ t, truncateOperator period (q + 1) (E t) = e t)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (he : ∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) :
    ∀ t : Icc (0 : ℝ) T,
      energyNorm period N hN (R t) (K.operatorPath period t)
          (e t) ≤ 2 * S.full.residual * Real.exp (3 * C * t.val) ∧
      energyNorm period N hN (R t) (K.operatorPath period t) (e t) ≤ Δ / 2 := by
  let X := energyPath period N hN T R (K.operatorPath period) e
  let Y := lossPath period N hN T R (K.operatorPath period) e
  let A := Euler.DriftEnergyMajorants.correctionRhs period S hN K Rdot e
  have hCp : 0 < C := (combinedConstant_pos period S.full K).trans_le hC
  have hRd : ∀ t ∈ Ioo 0 T, HasDerivAt (extendPath T hT R) (extendPath T hT Rdot t) t := by
    intro t ht
    exact affine_radius_derivative T hT R Rdot ρ0 (2 * C * (S.drift + Δ)) hR
      (fun τ ↦ (hRdot τ).trans (by ring)) t ht
  have hinit : extendPath T hT X 0 ≤ 2 * S.full.residual := by
    have he0 := zero_mild_trace period ν hν T hT
      (forcingPath period hq (lowerData period D KG KL KQ hGq hLq hQq) e) e hsol
    change X (projIcc 0 T hT 0) ≤ _
    rw [projIcc_of_mem hT ⟨le_rfl, hT⟩]
    change energyPath period N hN T R (K.operatorPath period) e ⟨0, le_rfl, hT⟩ ≤ _
    rw [energyPath_apply, he0, energyNorm_zero]
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) S.full.residual_pos.le
  have hint : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t →
      extendPath T hT X t - extendPath T hT X s ≤ ∫ r in s..t, extendPath T hT A r := by
    intro s hs t ht hst
    have h :=
        Euler.DriftCorrectionMildEnergy.correction_mild_integral period hq T hT D KG KL KQ hGq hLq
        hQq hG N hN R Rdot S K hRd
      ν hν hν1 0 e hsol E hE hz he s t hs.1 hst ht.2
    change X (projIcc 0 T hT t) - X (projIcc 0 T hT s) ≤ _
    rw [projIcc_of_mem hT ht, projIcc_of_mem hT hs]
    exact h
  have hineq : ∀ t ∈ Ico (0 : ℝ) T,
      extendPath T hT A t ≤
          C * (extendPath T hT X t + (extendPath T hT X t) ^ 2 + S.full.residual) +
        ((-2 * C * (S.drift + Δ)) / (ρ0 - 2 * C * (S.drift + Δ) * t) +
          C * ((ρ0 - 2 * C * (S.drift + Δ) * t)⁻¹ + S.full.Rc) * (S.drift + extendPath T hT X t)) *
              extendPath T hT Y t := by
    intro t ht
    let τ : Icc (0 : ℝ) T := ⟨t, ht.1, ht.2.le⟩
    have h := Euler.DriftEnergyMajorants.correctionRhs_bound period S hN K Rdot e τ
    have h' :=
        raise_energy_constant (combinedConstant period S.full K) C (X τ) (Y τ) S.full.residual
      (Rdot τ / R τ) ((R τ)⁻¹ + S.full.Rc) S.drift hC (energy_nonneg period S.full hN K e τ)
      (loss_nonneg period S.full hN K e τ) S.full.residual_pos.le
      (add_nonneg (inv_nonneg.mpr (S.full.radius_pos τ).le) S.full.Rc_nonneg) S.drift_nonneg
    have hh := h.trans h'
    change A (projIcc 0 T hT t) ≤
        C * (X (projIcc 0 T hT t) + (X (projIcc 0 T hT t)) ^ 2 + S.full.residual) +
      ((-2 * C * (S.drift + Δ)) / (ρ0 - 2 * C * (S.drift + Δ) * t) +
          C * ((ρ0 - 2 * C * (S.drift + Δ) * t)⁻¹ + S.full.Rc) *
        (S.drift + X (projIcc 0 T hT t))) * Y (projIcc 0 T hT t)
    rw [projIcc_of_mem hT ⟨ht.1, ht.2.le⟩]
    simpa only [hR τ, hRdot τ] using hh
  have hclosed :=
      close_integral_energy_estimate (extendPath T hT X) (extendPath T hT A) (extendPath T hT Y)
    C S.drift Δ S.full.residual ρ0 T S.full.Rc hCp S.drift_nonneg hΔ hΔ1 S.full.residual_pos hρ0 hT
        S.full.Rc_nonneg hdecay hscale hsmall
    (extendPath_continuous T hT X).continuousOn (extendPath_continuous T hT A).continuousOn
        hinit hint
    (fun t _ ↦ loss_nonneg period S.full hN K e (projIcc 0 T hT t)) hineq
  intro t
  have h := hclosed t.val t.property
  change X (projIcc 0 T hT t.val) ≤ _ ∧ X (projIcc 0 T hT t.val) ≤ _ at h
  rw [projIcc_of_mem hT t.property] at h
  simpa only [X, energyPath_apply] using h

end Euler.DriftCorrectionBootstrap

end

end

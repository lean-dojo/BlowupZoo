/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Energy.Projected.ForcingFields
import Euler.Original.Correction.Regularized.Forcing.Representative
public import Euler.Original.Analysis.Time.Correction.StrongIdentity
public import Euler.Original.Correction.Regularized.MetricPaths
public import Euler.Original.Analysis.Sobolev.Words.ValueIdentity
public import Euler.Original.Analysis.Transport.L2.Time

/-!
# Time fields of the nonlinear correction

Along an energy-level solution, maximal regularity gives the full-order raw source, the projected
forcing and the signed coercive pressure as Bochner L² time fields. From them the weighted word
forcing of the metric energy is built, and almost everywhere it equals the seven spatial correction
terms evaluated on a higher Sobolev representative.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.CorrectionEnergyTime

open MeasureTheory Set InnerProductSpace Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CylinderSobolev Euler.SpatialSobolevInverse Euler.CorrectionOperators
  Euler.TimeCorrectionSource Euler.TimeCorrectionStrongIdentity Euler.SobolevWordValueIdentity
  Euler.TimeLp Euler.RegularizedEnergyFamily Euler.RegularizedForcingRepresentative
  Euler.RegularizedMetricPaths Euler.RegularizedTopBlocks Euler.TransportL2Time
  Euler.WeightedForcingTime Euler.SobolevEnergyPaths Euler.EnergyWordCoordinates
  Euler.GevreyCorrectionForcing Euler.BaseWordMetric Euler.SobolevTransport
  Euler.SobolevCoefficientPressure Euler.MildTopWord Euler.FiniteMetricEnergy
  Euler.WeightedCylinderEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The continuous background-plus-error velocity at the energy level. -/
@[expose] def velocityPath {q : ℕ} {T : ℝ} (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) :
    C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)) :=
  (truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) D.approximation + e

/-- The continuous order-zero source along the original energy-level solution. -/
@[expose] def lowerOrderPath {q : ℕ} (hq : 6 ≤ q + 1)
    {T : ℝ} (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) :
    C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)) :=
  orderZeroPath period hq T (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    D.linear.operatorPath (fun i ↦ (D.quadratic i).operatorPath) D.approximation D.residual e

/-- The full energy-order nonlinear raw time field, constructed using maximal regularity. -/
@[expose] def rawTime {q : ℕ} (hq : 6 ≤ q + 1) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (U : TimeLp T (SobolevSpace period (2 + q))) :
    TimeLp T (SobolevSpace period (q+1)) :=
  rawSourceTime period hq T hT (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    D.linear.operatorPath (fun i ↦ (D.quadratic i).operatorPath) D.approximation D.residual e
    (reindexMaximalTime period q T U)

/-- The full energy-order projected nonlinear forcing belongs to Bochner L² time. -/
@[expose] def sourceTime {q : ℕ} (hq : 6 ≤ q + 1) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (U : TimeLp T (SobolevSpace period (2 + q))) :
    TimeLp T (SobolevSpace period (q+1)) :=
  projectedTime period T hT D.metric D.κ D.direction D.coercivity D.coercivity_pos D.metric_pos
    (rawTime period hq T hT D e U)

/-- The signed coercive pressure has full energy-order Bochner regularity. -/
@[expose] def signedPressureTime {q : ℕ} (hq : 6 ≤ q + 1) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (U : TimeLp T (SobolevSpace period (2 + q))) :
    TimeLp T (SobolevSpace period (q+1)) :=
  pressureTime period T hT D.metric D.κ D.direction D.coercivity D.coercivity_pos D.metric_pos
    (rawTime period hq T hT D e U)

/-- The limiting weighted word forcing constructed from the correction time fields.
-/
@[expose] def weightedCorrectionForcing {q : ℕ} (hq : 6 ≤ q + 1) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (hG : Continuous (fun t ↦ (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N + 6 ≤ q + 1) (R : C(Icc (0 : ℝ) T, ℝ))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (U : TimeLp T (SobolevSpace period (2 + q))) : TimeLp T ℝ :=
  weightedForcingTime T hT (fun I : SobolevWord N ↦ gevreyWeightPath T R I.1.val)
    (forcingFamilyTime period energyLength energyWord (energyLength_le hN) T hT
      (transportL2Path period (by omega : 3 ≤ q+1) D.κ D.direction T (velocityPath period D e))
      (metricOperatorPath period T D.metric.coefficient hG) U
      (sourceTime period hq T hT D e U) (signedPressureTime period hq T hT D e U))

/-- The seven spatial correction terms evaluated on a higher Sobolev representative.
-/
@[expose] def correctionArray {q : ℕ} (hq : 6 ≤ q + 1) {T : ℝ}
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (K6 : ∀ t, CoefficientJet period standardDirection 6 (D.metric.coefficient t))
    (N : ℕ) (hN : N + 6 ≤ q + 1) (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (V : SobolevSpace period ((q + 1) + 1)) (τ : Icc (0 : ℝ) T) : SobolevWord N →
    BaseWord 6 → LiftL2 period :=
  let f := lowerOrderPath period hq D e τ
  correctionForcing period hq (D.metric.jet τ) (K6 τ) N hN (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    (D.approximation τ+V) V f
    (pressureSobolevOperator period (D.metric.jet τ) D.κ D.direction D.coercivity
          D.coercivity_pos (D.metric_pos τ) f)
    (pressureSobolevOperator period (D.metric.jet τ) D.κ D.direction D.coercivity
          D.coercivity_pos (D.metric_pos τ)
      (transportBilinear period hq (velocityComponents D.κ D.direction)
        (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
            (D.approximation τ + V) V))

/-- The constructed weighted time forcing equals the seven correction terms almost everywhere. -/
theorem weightedCorrectionForcing_ae {q : ℕ} (hq : 6 ≤ q + 1) (T : ℝ) (hT : 0 ≤ T)
    (D : CorrectionData period (q + 1) (Icc (0 : ℝ) T))
    (hG : Continuous (fun t ↦ (D.metric.coefficient t).operator))
    (K6 : ∀ t, CoefficientJet period standardDirection 6 (D.metric.coefficient t))
    (N : ℕ) (hN : N + 6 ≤ q + 1) (R : C(Icc (0 : ℝ) T, ℝ))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) (U : TimeLp T (SobolevSpace period (2 + q)))
    (hU : Filter.Tendsto (fun n ↦ pathLp T hT (maximalApproximation period q T n e))
      Filter.atTop (𝓝 U)) :
    (weightedCorrectionForcing period hq T hT D hG N hN R e U : ℝ → ℝ) =ᵐ[timeMeasure T]
      fun t ↦ weightedForcingSum (R (projIcc 0 T hT t)) (fun I : SobolevWord N ↦ I.1.val)
        (correctionArray period hq D K6 N hN e (reindexMaximalTime period q T U t)
            (projIcc 0 T hT t)) := by
  let V := reindexMaximalTime period q T U
  let A := transportL2Path period (by omega : 3 ≤ q+1) D.κ D.direction T (velocityPath period D e)
  let G := metricOperatorPath period T D.metric.coefficient hG
  let F := sourceTime period hq T hT D e U
  let P := signedPressureTime period hq T hT D e U
  let raw := rawTime period hq T hT D e U
  have hV := reindexMaximalTime_restriction period T hT e U hU
  have hr := rawSourceTime_transport_ae period hq T hT (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    D.linear.operatorPath (fun i ↦ (D.quadratic i).operatorPath) D.approximation D.residual e V hV
  have hv := transport_velocity_value_ae period T hT D.approximation e V hV
  filter_upwards [weighted_forcing_ae period energyLength energyWord (energyLength_le hN) T hT
      (fun I : SobolevWord N ↦ gevreyWeightPath T R I.1.val) A G U F P,
    hr, hv, reindexMaximalTime_value period q T U,
    projectedTime_ae period T hT D.metric D.κ D.direction D.coercivity
        D.coercivity_pos D.metric_pos raw,
    pressureTime_ae period T hT D.metric D.κ D.direction D.coercivity
        D.coercivity_pos D.metric_pos raw]
    with t hweight hraw hvel hVU hF hP
  change weightedForcingTime T hT _
      (forcingFamilyTime period energyLength energyWord (energyLength_le hN) T hT A G U F P) t = _
  rw [hweight]
  apply Finset.sum_congr rfl
  intro I _
  apply congrArg
      (fun v : BaseWord 6 → LiftL2 period ↦
        Euler.PacketWeights.weight (R (projIcc 0 T hT t)) I.1.val * familyNorm v)
  funext a
  let τ := projIcc 0 T hT t
  change word period (F t) (energyLength_le hN I a) (energyWord I a) +
    transportL2Path period (by omega : 3 ≤ q+1) D.κ D.direction T (velocityPath period D e) τ
      (boundedWordBlock period 1 (energyLength I a) (by have := energyLength_le hN I a; omega)
            (energyWord I a) (U t)) +
    (D.metric.coefficient τ).operator
        (word period (P t) (energyLength_le hN I a) (energyWord I a)) = _
  rw [transportL2Path_apply]
  exact Euler.ProjectedForcingFields.forcing_word_of_fields period hq (D.metric.jet τ) (K6 τ) N hN
    D.κ D.direction D.coercivity D.coercivity_pos (D.metric_pos τ)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    (velocityPath period D e τ) (D.approximation τ+V t) (V t) (U t) hvel hVU.symm
    (lowerOrderPath period hq D e τ) (raw t) (F t) (P t) hraw hF hP I a
    (by have := energyLength_le hN I a; omega)

end Euler.CorrectionEnergyTime

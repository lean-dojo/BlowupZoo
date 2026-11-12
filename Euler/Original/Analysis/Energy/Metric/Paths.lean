/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Energy.Coordinates.WordCoordinates
public import Euler.Original.Analysis.Gevrey.Transport.Metric.Estimate
public import Euler.Original.Correction.Regularized.MetricPaths
import Euler.Original.Analysis.Sobolev.Words.ValueIdentity

/-!
# Metric energy and radius loss along a solution

The finite Gevrey metric energy and the radius-loss quantity of a continuous Sobolev solution,
as continuous paths in time. Both depend only on the field, so representatives at different
Sobolev orders give the same values.

## Main definitions

* `energyPath`, `lossPath`

## Main results

* `energyNorm_of_value_eq`, `energyLoss_of_value_eq`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.EnergyMetricPaths

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.EnergyWordCoordinates Euler.GevreyMetricEstimate Euler.MetricPathConvergence
  Euler.RegularizedEnergyFamily Euler.SobolevEnergyPaths Euler.WeightedCylinderEnergy
  Euler.SobolevWordValueIdentity
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The finite Gevrey metric energy along a continuous Sobolev solution. -/
@[expose] def energyPath {q : ℕ} (N : ℕ) (hN : N + 6 ≤ q + 1) (T : ℝ)
    (R : C(Icc (0 : ℝ) T, ℝ)) (K : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) : C(Icc (0 : ℝ) T, ℝ) :=
  weightedMetricPath T (fun I : SobolevWord N ↦ gevreyWeightPath T R I.1.val) K
    (energyValueFamily period energyLength energyWord (energyLength_le hN) T e)

/-- The radius-loss metric quantity along the same solution. -/
@[expose] def lossPath {q : ℕ} (N : ℕ) (hN : N + 6 ≤ q + 1) (T : ℝ)
    (R : C(Icc (0 : ℝ) T, ℝ)) (K : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) : C(Icc (0 : ℝ) T, ℝ) :=
  weightedMetricPath T (fun I : SobolevWord N ↦ gevreyLossWeightPath T R I.1.val) K
    (energyValueFamily period energyLength energyWord (energyLength_le hN) T e)

/-- The energy path is the spatial metric norm at each time. -/
theorem energyPath_apply {q : ℕ} (N : ℕ) (hN : N + 6 ≤ q + 1) (T : ℝ)
    (R : C(Icc (0 : ℝ) T, ℝ)) (K : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) (t : Icc (0 : ℝ) T) :
    energyPath period N hN T R K e t = energyNorm period N hN (R t) (K t) (e t) := by
  rw [energyPath, weightedMetricPath_apply]
  unfold energyNorm weightedMetricSum
  exact Finset.sum_congr rfl
      (fun I _ ↦ congrArg (fun v ↦ Euler.PacketWeights.weight (R t) I.1.val *
    Euler.FiniteMetricEnergy.familyMetricNorm (K t) v) (energyValueFamily_eq period 6 N hN T e I t))

/-- The loss path is the spatial metric radius loss at each time. -/
theorem lossPath_apply {q : ℕ} (N : ℕ) (hN : N + 6 ≤ q + 1) (T : ℝ)
    (R : C(Icc (0 : ℝ) T, ℝ)) (K : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) (t : Icc (0 : ℝ) T) :
    lossPath period N hN T R K e t = energyLoss period N hN (R t) (K t) (e t) := by
  rw [lossPath, weightedMetricPath_apply]
  unfold energyLoss weightedMetricLoss
  exact Finset.sum_congr rfl
      (fun I _ ↦ congrArg (fun v ↦ (I.1.val : ℝ) * Euler.PacketWeights.weight (R t) I.1.val *
    Euler.FiniteMetricEnergy.familyMetricNorm (K t) v) (energyValueFamily_eq period 6 N hN T e I t))

/-- Equal fields at adequate derivative orders have the same finite metric energy. -/
theorem energyNorm_of_value_eq {p q : ℕ} (N : ℕ) (hp : N + 6 ≤ p) (hq : N + 6 ≤ q) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period p) (v : SobolevSpace period q)
    (huv : value period u = value period v) : energyNorm period N hp ρ K u =
    energyNorm period N hq ρ K v := by
  apply congrArg (weightedMetricSum ρ (fun I : SobolevWord N ↦ I.1.val) K)
  funext I a
  rw [energyValues_eq_word, energyValues_eq_word]
  exact word_of_value_eq period u v huv (energyLength_le hp I a)
      (energyLength_le hq I a) (energyWord I a)

/-- Equal fields at adequate derivative orders have the same radius loss. -/
theorem energyLoss_of_value_eq {p q : ℕ} (N : ℕ) (hp : N + 6 ≤ p) (hq : N + 6 ≤ q) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period p) (v : SobolevSpace period q)
    (huv : value period u = value period v) : energyLoss period N hp ρ K u =
    energyLoss period N hq ρ K v := by
  apply congrArg (weightedMetricLoss ρ (fun I : SobolevWord N ↦ I.1.val) K)
  funext I a
  rw [energyValues_eq_word, energyValues_eq_word]
  exact word_of_value_eq period u v huv (energyLength_le hp I a)
      (energyLength_le hq I a) (energyWord I a)

end Euler.EnergyMetricPaths

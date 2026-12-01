/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Lifted.GradientSpace
public import Euler.Analysis.Pressure.Representatives.Lifted
public import Euler.Analysis.Transport.L2.Metric
import Euler.Analysis.Transport.Flow.Noncompact
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Metric-energy evolution through smooth representatives

The transport term of the Hilbert metric-energy evolution, computed with a smooth
representative of each L² class. Under H¹ regularity and a bounded velocity the directional
transport derivative is square integrable, and its metric pairing equals the spatial transport
integral.

## Main definitions

* `liftedTransport`: the L² class of the lifted directional transport derivative.

## Main results

* `metric_transport_inner_eq`, `metric_transport_inner_bound`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.RepresentativeMetricEvolution

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.LiftedPressure
  Euler.MetricTransport Euler.NoncompactTransport
open scoped ContDiff ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The directional transport derivative is square integrable under H¹ and bounded velocity. -/
theorem liftedTransport_memLp (κ : ℝ) (m : ℝ^3)
    (g : LiftDomain period → ℝ^3) (z : LiftL2 period)
    (hDe : MemLp (fun x ↦ fderiv ℝ (localFieldLift period g x) 0)
      2 (liftMeasure period)) (B : ℝ≥0)
    (hzB : ∀ᵐ x ∂liftMeasure period, ‖z x‖ ≤ B) :
    MemLp (fun x ↦ fderiv ℝ (localFieldLift period g x) 0
      (transportDirection κ m (z x))) 2 (liftMeasure period) := by
  apply hDe.of_le_mul (c := (|κ| + ‖m‖) * B)
  · exact aestronglyMeasurable_apply period hDe.aestronglyMeasurable
      (transportDirection_aestronglyMeasurable period κ m z)
  filter_upwards [hzB] with x hx
  have hv := (transportDirection_norm_le κ m (z x)).trans
    (mul_le_mul_of_nonneg_left hx (add_nonneg (abs_nonneg _) (norm_nonneg _)))
  calc
    _ ≤ ‖fderiv ℝ (localFieldLift period g x) 0‖ *
        ‖transportDirection κ m (z x)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (localFieldLift period g x) 0‖ * ((|κ| + ‖m‖) * B) :=
      mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = _ := by ring

/-- The L² element represented by the lifted directional transport derivative. -/
def liftedTransport (κ : ℝ) (m : ℝ^3) (g : LiftDomain period → ℝ^3) (z : LiftL2 period)
    (hDe : MemLp (fun x ↦ fderiv ℝ (localFieldLift period g x) 0)
      2 (liftMeasure period)) (B : ℝ≥0)
    (hzB : ∀ᵐ x ∂liftMeasure period, ‖z x‖ ≤ B) : LiftL2 period :=
  (liftedTransport_memLp period κ m g z hDe B hzB).toLp _

/-- The lifted transport is represented by the pointwise directional derivative. -/
theorem liftedTransport_ae (κ : ℝ) (m : ℝ^3) (g : LiftDomain period → ℝ^3)
    (z : LiftL2 period)
    (hDe : MemLp (fun x ↦ fderiv ℝ (localFieldLift period g x) 0)
      2 (liftMeasure period)) (B : ℝ≥0)
    (hzB : ∀ᵐ x ∂liftMeasure period, ‖z x‖ ≤ B) :
    liftedTransport period κ m g z hDe B hzB =ᵐ[liftMeasure period]
      fun x ↦ fderiv ℝ (localFieldLift period g x) 0
        (transportDirection κ m (z x)) :=
  (liftedTransport_memLp period κ m g z hDe B hzB).coeFn_toLp

/-- The Hilbert metric pairing equals the spatial transport integral. -/
private theorem metric_transport_inner_eq (κ : ℝ) (m : ℝ^3)
    (K : LiftDomain period → ℝ^3 →L[ℝ] ℝ^3)
    (hKm : AEStronglyMeasurable K (liftMeasure period)) (C : ℝ≥0) (hC : ∀ x, ‖K x‖ ≤ C)
    (e : LiftL2 period) (g : LiftDomain period → ℝ^3) (z : LiftL2 period)
    (hrep : (e : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g)
    (hDe : MemLp (fun x ↦ fderiv ℝ (localFieldLift period g x) 0)
      2 (liftMeasure period)) (B : ℝ≥0)
    (hzB : ∀ᵐ x ∂liftMeasure period, ‖z x‖ ≤ B) :
    ⟪coefficientOperator K hKm C hC e, liftedTransport period κ m g z hDe B hzB⟫_ℝ =
      ∫ x, ⟪K x (g x), fderiv ℝ (localFieldLift period g x) 0
        (transportDirection κ m (z x))⟫_ℝ ∂liftMeasure period := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coefficientOperator_ae K hKm C hC e,
        liftedTransport_ae period κ m g z hDe B hzB, hrep]
    with x hx hy hr
  rw [hx, hy, hr]

/-- The transport bound required by the Hilbert energy theorem, with spatial fields. -/
theorem metric_transport_inner_bound (κ : ℝ) (m : ℝ^3)
    (K : LiftDomain period → ℝ^3 →L[ℝ] ℝ^3)
    (hKm : AEStronglyMeasurable K (liftMeasure period))
    (e : LiftL2 period) (g : LiftDomain period → ℝ^3) (z : LiftL2 period)
    (hrep : (e : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g)
    (hK : ∀ x, ContDiff ℝ ∞ (localFieldLift period K x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hDe : MemLp (fun x ↦ fderiv ℝ (localFieldLift period g x) 0)
      2 (liftMeasure period))
    (hsym : ∀ x v w, ⟪K x v, w⟫_ℝ = ⟪v, K x w⟫_ℝ)
    (hz : z ∈ divergenceFreeSpace period κ m)
    (C D B : ℝ≥0) (hC : ∀ x, ‖K x‖ ≤ C)
    (hD : ∀ x, ‖fderiv ℝ (localFieldLift period K x) 0‖ ≤ D)
    (hzB : ∀ᵐ x ∂liftMeasure period, ‖z x‖ ≤ B) :
    |⟪coefficientOperator K hKm C hC e, liftedTransport period κ m g z hDe B hzB⟫_ℝ| ≤
      (1 / 2 : ℝ) * D * ((|κ| + ‖m‖) * B) * ‖e‖ ^ 2 := by
  rw [metric_transport_inner_eq period κ m K hKm C hC e g z hrep hDe B hzB]
  have hn : (∫ x, ‖g x‖ ^ 2 ∂liftMeasure period) = ‖e‖ ^ 2 := by
    calc
      _ = ∫ x, ‖e x‖ ^ 2 ∂liftMeasure period := by
        apply integral_congr_ae
        filter_upwards [hrep] with x hx
        rw [hx]
      _ = _ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp only [real_inner_self_eq_norm_sq]
  simpa only [hn] using metric_transport_H1_bound period κ m K g
    hK he ((memLp_congr_ae hrep).mp (Lp.memLp e)) hDe hsym hz C D B hC hD hzB

end Euler.RepresentativeMetricEvolution

end

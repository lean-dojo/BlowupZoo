/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.Notation

public import Euler.Analysis.Transport.Flow.EscapeBound
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# No vorticity arriving from spatial infinity

`Euler.ComparatorBridge.BackwardVorticityFlows T energy supportRadius K w₀ w` collects, for every
radius `R`, a volume-preserving flow on `[0, T]` that runs backward from the field `w` at `s = 0`
to the field `w₀` at `s = T`, driven by a velocity of energy at most `energy`. Two transport
properties tie the flows to the vorticity. A path that stays in the ball of radius `R` and starts
where `w ≠ 0` ends where `w₀ ≠ 0`. Points of the initial support `K` flow forward into the closed
ball of radius `supportRadius`. So a point outside that ball with `w ≠ 0` has backward paths that
leave every ball (`Euler.ComparatorBridge.BackwardVorticityFlows.escapes`). By
`Euler.ComparatorBridge.flow_escape_measure_le`, a set of such points inside the ball of radius
`K₀` has measure at most `energy·T²/(R − K₀)²`, which tends to zero as `R → ∞`. A continuous `w`
therefore vanishes outside the ball of radius `supportRadius`.
`Euler.Comparator.Recovery.CompactVorticity` builds these flows from the truncations of a solution
in the Clay-type class, with `w₀ = curl u₀` and `w = curl v(T)`. The argument belongs to the
Comparator transfer and has no counterpart in the paper.

## Main definitions

* `Euler.ComparatorBridge.BackwardVorticityFlows`: approximate backward characteristics for a
  vorticity field at one time

## Main results

* `Euler.ComparatorBridge.BackwardVorticityFlows.measure_nonzero_outside_le`: the escape bound
  `energy·T²/(R − K₀)²`
* `Euler.ComparatorBridge.BackwardVorticityFlows.zero_outside`: `w` vanishes outside the ball of
  radius `supportRadius`
* `Euler.ComparatorBridge.BackwardVorticityFlows.support_subset_closedBall`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

public section

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace Euler.ComparatorBridge


/-- A continuous field nonzero at a point outside the ball of radius `B` stays nonzero on a
bounded set of positive finite volume outside that ball. -/
private theorem positive_volume_set_of_nonzero_outside
    (w : ℝ^3 → ℝ^3) (hw : Continuous w) (B : ℝ) (x : ℝ^3)
    (hxB : B < ‖x‖) (hxw : w x ≠ 0) :
    ∃ S : Set (ℝ^3), MeasurableSet S ∧ volume S ≠ ⊤ ∧
      0 < volume.real S ∧ ∃ K₀ : ℝ,
      ∀ y ∈ S, ‖y‖ ≤ K₀ ∧ B < ‖y‖ ∧ w y ≠ 0 := by
  have hU : IsOpen ({y : ℝ^3 | B < ‖y‖} ∩ {y : ℝ^3 | w y ≠ 0}) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_ne.preimage hw)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x ⟨hxB, hxw⟩
  refine ⟨Metric.ball x r, measurableSet_ball, measure_ball_ne_top,
    ?_, ‖x‖ + r, ?_⟩
  · exact ENNReal.toReal_pos
      (Metric.measure_ball_pos volume x hr).ne' measure_ball_ne_top
  · intro y hy
    exact ⟨norm_le_norm_add_const_of_dist_le (Metric.mem_ball.mp hy).le, hsub hy⟩

/-- Approximate backward characteristics for a vorticity field at one time.
The parameter `R` is the spatial radius on which transport is valid. The
time parameter `s` runs backward from the endpoint (`s=0`) to the initial
time (`s=T`). -/
structure BackwardVorticityFlows
    (T energy supportRadius : ℝ) (K : Set (ℝ^3)) (w₀ w : ℝ^3 → ℝ^3) where
  /-- The backward flow map for radius `R` at backward time `s`. -/
  flow : ℝ → ℝ → ℝ^3 ≃ₜ ℝ^3
  /-- The velocity driving the flow for radius `R` at backward time `s`. -/
  velocity : ℝ → ℝ → ℝ^3 → ℝ^3
  /-- The time horizon is nonnegative. -/
  time_nonneg : 0 ≤ T
  /-- Every flow map preserves Lebesgue measure. -/
  preserves_volume : ∀ R s, MeasurePreserving (flow R s) volume volume
  /-- At backward time zero the flow is the identity. -/
  initial_map : ∀ R x, flow R 0 x = x
  /-- The squared speed along the flow is jointly measurable. -/
  joint_measurable : ∀ R, AEStronglyMeasurable
    (fun sx : ℝ × ℝ^3 ↦ ‖velocity R sx.1 (flow R sx.1 sx.2)‖ ^ 2)
    ((volume.restrict (Icc 0 T)).prod volume)
  /-- Each velocity is square integrable. -/
  velocity_memLp : ∀ R s, MemLp (velocity R s) 2 volume
  /-- Each velocity has kinetic energy at most `energy`. -/
  energy_bound : ∀ R s, (∫ x, ‖velocity R s x‖ ^ 2) ≤ energy
  /-- Each trajectory is continuous on the time interval. -/
  curve_continuous : ∀ R x, ContinuousOn (fun s ↦ flow R s x) (Icc 0 T)
  /-- The speed along each trajectory is continuous on the time interval. -/
  speed_continuous : ∀ R x,
    ContinuousOn (fun s ↦ velocity R s (flow R s x)) (Icc 0 T)
  /-- Each trajectory is driven by the velocity at interior times. -/
  curve_derivative : ∀ R x s, s ∈ Ioo 0 T →
    HasDerivAt (fun r ↦ flow R r x) (velocity R s (flow R s x)) s
  /-- The initial vorticity is supported in `K`. -/
  initial_support : Function.support w₀ ⊆ K
  /-- Nonzero vorticity traces back to nonzero initial vorticity along paths inside radius `R`. -/
  transport_nonzero : ∀ R x,
    (∀ s ∈ Icc 0 T, ‖flow R s x‖ < R) → w x ≠ 0 → w₀ (flow R T x) ≠ 0
  /-- Points of `K` flow forward into the ball of radius `supportRadius`. -/
  forward_trap : ∀ R a, a ∈ K → ‖(flow R T).symm a‖ ≤ supportRadius

namespace BackwardVorticityFlows

variable {T energy supportRadius : ℝ} {K : Set (ℝ^3)} {w₀ w : ℝ^3 → ℝ^3}
  (F : BackwardVorticityFlows T energy supportRadius K w₀ w)

include F

/-- A nonzero-vorticity endpoint outside the trapped support has to leave
every approximation ball when traced backward. -/
private theorem escapes (R : ℝ) (x : ℝ^3) (hx : supportRadius < ‖x‖) (hw : w x ≠ 0) :
    ∃ s ∈ Icc 0 T, R ≤ ‖F.flow R s x‖ := by
  by_contra hn
  have hstay : ∀ s ∈ Icc 0 T, ‖F.flow R s x‖ < R := by
    intro s hs
    exact lt_of_not_ge (fun hr ↦ hn ⟨s, hs, hr⟩)
  have hstart : F.flow R T x ∈ K :=
    F.initial_support (F.transport_nonzero R x hstay hw)
  have htrap := F.forward_trap R (F.flow R T x) hstart
  have htrap' : ‖x‖ ≤ supportRadius := by
    simpa only [Homeomorph.symm_apply_apply] using htrap
  exact not_le_of_gt hx htrap'

/-- Every bounded measurable set of nonzero vorticity outside the support
ball has the quantitative escape bound. -/
private theorem measure_nonzero_outside_le
    (S : Set (ℝ^3)) (hS : MeasurableSet S) (hfinite : volume S ≠ ⊤)
    (K₀ R : ℝ) (hKR : K₀ < R)
    (hSbound : ∀ x ∈ S, ‖x‖ ≤ K₀)
    (hSoutside : ∀ x ∈ S, supportRadius < ‖x‖)
    (hSnonzero : ∀ x ∈ S, w x ≠ 0) :
    volume.real S ≤ energy * T ^ 2 / (R - K₀) ^ 2 := by
  apply flow_escape_measure_le volume T K₀ R energy F.time_nonneg hKR
    (fun s x ↦ F.flow R s x) (F.velocity R)
    (F.preserves_volume R) (fun s ↦ (F.flow R s).measurableEmbedding)
    (F.joint_measurable R) (F.velocity_memLp R) (F.energy_bound R)
    (F.curve_continuous R) (F.speed_continuous R) (F.curve_derivative R)
    S hS hfinite
  · intro x hx
    simpa only [F.initial_map] using hSbound x hx
  · intro x hx
    exact F.escapes R x (hSoutside x hx) (hSnonzero x hx)

/-- Sending the approximation radius to infinity rules out a positive
measure set of bounded nonzero-vorticity endpoints outside the trapped ball. -/
private theorem measure_nonzero_outside_eq_zero
    (S : Set (ℝ^3)) (hS : MeasurableSet S) (hfinite : volume S ≠ ⊤)
    (K₀ : ℝ) (hSbound : ∀ x ∈ S, ‖x‖ ≤ K₀)
    (hSoutside : ∀ x ∈ S, supportRadius < ‖x‖)
    (hSnonzero : ∀ x ∈ S, w x ≠ 0) : volume.real S = 0 := by
  have hlim : Tendsto (fun r : ℝ ↦ energy * T ^ 2 / r ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have hz : volume.real S ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hh := F.measure_nonzero_outside_le S hS hfinite K₀ (K₀ + r)
      (by linarith) hSbound hSoutside hSnonzero
    simpa only [add_sub_cancel_left] using hh
  exact le_antisymm hz measureReal_nonneg

/-- Continuity removes the null exceptional set: vorticity vanishes
pointwise outside the common ball containing the transported initial support. -/
private theorem zero_outside (hw : Continuous w) (x : ℝ^3) (hx : supportRadius < ‖x‖) :
    w x = 0 := by
  by_contra hn
  obtain ⟨S, hS, hfinite, hpos, K₀, hprops⟩ :=
    positive_volume_set_of_nonzero_outside w hw supportRadius x hx hn
  have hz := F.measure_nonzero_outside_eq_zero S hS hfinite K₀
    (fun y hy ↦ (hprops y hy).1) (fun y hy ↦ (hprops y hy).2.1)
    (fun y hy ↦ (hprops y hy).2.2)
  linarith

/-- The transported field is supported in one fixed compact ball. -/
theorem support_subset_closedBall (hw : Continuous w) :
    Function.support w ⊆ Metric.closedBall (0 : ℝ^3) supportRadius := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt (fun hlt ↦ hx (F.zero_outside hw x hlt))

end BackwardVorticityFlows
end Euler.ComparatorBridge

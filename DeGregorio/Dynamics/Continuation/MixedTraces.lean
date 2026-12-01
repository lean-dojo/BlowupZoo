/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Continuation.CoupledRegularity
public import PDE.Analysis.Calculus.MixedDerivative
public import DeGregorio.Dynamics.LocalTrajectory.Traces
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Mixed derivatives on continued slabs

The integrated time equation differentiates in space using the proved
continuous second spatial traces. Equal rates cancel the first-derivative
terms. In particular the origin slope remains the initial slope on every
continued closed slab.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.Analysis
open scoped Topology

namespace DeGregorio.NormalizedH2Segment

open PDE

variable {w₀ : ℝ → ℝ} (a : NormalizedH2Segment w₀)
    (hw₀ : ContDiff ℝ (⊤ : ℕ∞) w₀) (hc₀ : HasCompactSupport w₀)

include hw₀ hc₀

/-- The first spatial derivative has the time derivative on each
continued closed slab, including both one-sided endpoint derivatives. -/
private theorem hasDerivWithinAt_time_spatial_deriv
    {s : ℝ} (hs : s ∈ Ioo 0 a.duration) (x : ℝ) {t : ℝ} (ht : t ∈ Icc 0 s) :
    HasDerivWithinAt (fun r ↦ deriv (fun y ↦ a.fields.vorticity y r) x)
      (a.fields.vorticity x t * deriv (deriv (fun y ↦ a.fields.velocity y t)) x -
        (a.rate t * x + a.fields.velocity x t) *
          deriv (deriv (fun y ↦ a.fields.vorticity y t)) x) (Icc 0 s) t := by
  obtain ⟨hu, hwx, hux, huxx⟩ := a.coupled_spatial_traces_on_Icc hs
  obtain ⟨hw, hwxx, _⟩ := a.spatial_regularity_on_Icc hw₀ hc₀ hs
  let h := a.trajectory.restriction s hs
  have hr : Continuous (fun q : ℝ × Icc (0 : ℝ) s ↦ a.rate q.2) :=
    (continuousOn_iff_continuous_domRestrict.mp h.continuous_rate).comp continuous_snd
  have hd := (h.continuous_vorticity.mul huxx).sub
    (((hr.mul continuous_fst).add h.continuous_velocity).mul hwxx)
  apply PDE.Analysis.hasDerivWithinAt_spatial_deriv_of_continuous_transport
    hs.1 h.continuous_vorticity
    (h.continuous_transport_rhs hwx hux) hd
    (fun r hr ↦ (hw r hr).differentiable two_ne_zero)
    (fun y r hr ↦ PDE.Analysis.hasDerivAt_transport_rhs (hw r hr) (hu r hr) (a.rate r) y) _ x ht
  intro y r hr
  have he := eq_sub_iff_add_eq.mpr (h.solution.transport (x := y) hr)
  simpa only [one_mul, he] using
    (h.solution.regularity.vorticity_time_differentiableAt (x := y) hr).hasDerivAt

/-- On the half-open trajectory the mixed derivative is an ordinary time
derivative at every positive time, including previous restart times. -/
private theorem hasDerivAt_time_spatial_deriv
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 a.duration) :
    HasDerivAt (fun r ↦ deriv (fun y ↦ a.fields.vorticity y r) x)
      (a.fields.vorticity x t * deriv (deriv (fun y ↦ a.fields.velocity y t)) x -
        (a.rate t * x + a.fields.velocity x t) *
          deriv (deriv (fun y ↦ a.fields.vorticity y t)) x) t := by
  obtain ⟨s, hts, hsT⟩ := exists_between ht.2
  exact (a.hasDerivWithinAt_time_spatial_deriv hw₀ hc₀ ⟨ht.1.trans hts, hsT⟩ x
    ⟨ht.1.le, hts.le⟩).hasDerivAt (Icc_mem_nhds ht.1 hts)

/-- Equal-rate normalization preserves the original slope at the origin
through every finite slab and restart. -/
theorem origin_slope {t : ℝ} (ht : t ∈ Ico 0 a.duration) :
    deriv (fun x ↦ a.fields.vorticity x t) 0 = deriv w₀ 0 := by
  obtain ⟨s, hs, hts, h⟩ := a.trajectory.exists_restriction ht
  have hc : ContinuousOn (fun r ↦ deriv (fun x ↦ a.fields.vorticity x r) 0) (Icc 0 s) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((a.coupled_spatial_traces_on_Icc hs).2.1.comp
        (continuous_const.prodMk continuous_id))
  have hd (r : ℝ) (hr : r ∈ Ioo 0 s) :
      HasDerivAt (fun q ↦ deriv (fun x ↦ a.fields.vorticity x q) 0) 0 r := by
    have hrt : r ∈ Ico 0 a.duration := ⟨hr.1.le, hr.2.trans hs.2⟩
    simpa only [(a.trajectory.odd hrt).1.map_zero, a.trajectory.origin hrt,
      zero_mul, mul_zero, add_zero, sub_zero] using
      a.hasDerivAt_time_spatial_deriv hw₀ hc₀ 0 ⟨hr.1, hr.2.trans hs.2⟩
  have he := constantOn_Icc_of_hasDerivAt_zero hs.1 hc hd t hts
  rwa [show (fun x ↦ a.fields.vorticity x 0) = w₀ from funext h.initial] at he

/-- A finite bound on the second derivative controls the first
derivative's remainder from the conserved origin slope on the whole line. -/
theorem exists_origin_deriv_bound {s : ℝ} (hs : s ∈ Ioo 0 a.duration) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 s, ∀ x,
      ‖deriv (fun y ↦ a.fields.vorticity y t) x - deriv w₀ 0‖ ≤ C * |x| := by
  obtain ⟨hw, _, C, hC, hb⟩ := a.spatial_regularity_on_Icc hw₀ hc₀ hs
  refine ⟨C, hC, fun t ht x ↦ ?_⟩
  have hd := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ (hw t ht).differentiable_deriv_two y)
    (fun y _ ↦ hb ⟨t, ht⟩ y) (mem_univ (0 : ℝ)) (mem_univ x)
  simpa only [a.origin_slope hw₀ hc₀ ⟨ht.1, ht.2.trans_lt hs.2⟩, sub_zero,
    Real.norm_eq_abs] using hd

end DeGregorio.NormalizedH2Segment

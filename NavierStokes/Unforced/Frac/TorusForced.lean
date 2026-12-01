/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusForce
public import NavierStokes.Unforced.Torus.Forced
public import NavierStokes.Unforced.Frac.TorusForcedModes
import Core.Integration.ParameterIntegral
public import PDE.Analysis.Complex.Definitions

/-!
# A smooth periodic solution of the fractional equation with a force is a forced mild solution

## Motivation

The approximate solution on the torus is a smooth periodic solution of the fractional
equation with its residual as a force. The residual estimate needs it as a solution of the
mild equation in `V` with a force term. This module proves that passage, the proposition
`FracForcedPeriodicIsMild`. It serves the analogue with fractional dissipation of the
residual estimate of the torus chain (question `unforced`).

## The idea

Take the Fourier coefficient at `k` of `∂ₜu + (u·∇)u + (-Δ)^α u + ∇p = F`. The coefficient
of `(-Δ)^α u` is `(2π|k|)^(2α) û(k)`, and the projection `P_k` removes the pressure. This
gives a linear ordinary differential equation for `û(k)`, and its variation of constants
formula is the `k`-th coefficient of the forced Duhamel formula (these two steps are in
`NavierStokes.Unforced.Frac.TorusForcedModes`). Here it is shown that both integrals exist
in `V`: the kernel is bounded by `C τ^(-3/(4α)) + C` for all `τ > 0`, the force term by
`C τ^(-1/(2α)) + C`, and both integrands are continuous in the time. Two elements of `V`
with equal coefficients are equal.

## Main results

* **all** `Breakdown.Periodic.fracForcedPeriodicIsMild_of`: for `1 < α < 5/4`, for `a < b`
  and every forced periodic solution `(u, p, F)` on `[a, b]`, the curve `t ↦ toV (u t)` is a
  forced mild solution on `[a, b]` (`FracForcedPeriodicIsMild α`). Hypotheses:
  `FracTorusHeatAlgebra α`, `FracTorusKernelAlgebra α`, `FracTorusKernelSharpBound α`,
  `CoefFractional α`, `FracTorusForceAlgebra α`, `FracForceSmoothing α`.
* **general lemma** `Breakdown.Periodic.kernel_norm_le` (in
  `NavierStokes.Unforced.Frac.StTorusBasic`),
  `Breakdown.Periodic.FracTorusForced.Internal.norm_force_le`: the two bounds for all `τ > 0` named
  above.
* **all** `Breakdown.Periodic.FracTorusForced.Internal.integrable_kernel`,
  `Breakdown.Periodic.FracTorusForced.Internal.integrable_force`: for a continuous curve in
  `V`, respectively a continuous periodic force, the integrands of the Duhamel formula are
  integrable on `[a, t]`.
* **general lemma** `Breakdown.Periodic.kernel_tendsto` (in
  `NavierStokes.Unforced.Frac.StTorusBasic`),
  `Breakdown.Periodic.FracTorusForced.Internal.continuousOn_force`: joint continuity of the kernel
  in `(τ, x, y)` for `τ > 0`, and continuity of `s ↦ fracTorusForce α (t - s) (F s)` on `(a, t)`.
* and 7 further lemmas on the heat flow, the kernel and differences of forces.

## Relations

The statement is in `NavierStokes.Unforced.Frac.StTorusForce`. The coefficient identity is
`Breakdown.Periodic.FracTorusForcedModes.Internal.mode_identity`; the module also imports
`NavierStokes.Unforced.Torus.Forced`. `NavierStokes.Unforced.Frac.TorusBlowupExports` closes
the theorem, and `Breakdown.Periodic.fracApproxResidualSmall` takes its conclusion as a
hypothesis.

## What stays open

Nothing inside the module. The six hypotheses are propositions that other modules prove.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace FracTorusForced.Internal

open TimeCoef.Internal

theorem heat_norm_apply_le {α : ℝ} (hH : FracTorusHeatAlgebra α) (t : ℝ) (w : V) :
    ‖fracTorusHeat α t w‖ ≤ ‖w‖ :=
  calc ‖fracTorusHeat α t w‖ ≤ ‖fracTorusHeat α t‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖w‖ := by gcongr; exact hH.2.2.2.1 _
    _ = ‖w‖ := one_mul _

theorem integrable_kernel {α : ℝ} (hα : 1 < α) (hH : FracTorusHeatAlgebra α)
    (hK : FracTorusKernelAlgebra α) (hS : FracTorusKernelSharpBound α) {U : ℝ → V} {a t : ℝ}
    (ht : a ≤ t) (hU : ContinuousOn U (Icc a t)) :
    IntervalIntegrable (fun s => fracTorusKernel α (t - s) (U s) (U s)) volume a t := by
  obtain ⟨C, hC, hb⟩ := kernel_norm_le hH hK hS
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hU
  have hr : -1 < -(3 / (4 * α)) := by
    have : 3 / (4 * α) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
  have hg : IntegrableOn (fun s => (C * (t - s) ^ (-(3 / (4 * α))) + C) * M * M) (Ioo a t) := by
    have h1 : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(3 / (4 * α)))) volume a t := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := t - a) (b := 0)
        (r := -(3 / (4 * α))) hr).comp_sub_left t
      simpa using this
    have h0 : IntervalIntegrable (fun _ : ℝ => C) volume a t := intervalIntegrable_const
    have h2 := (((h1.const_mul C).add h0).mul_const M).mul_const M
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).1 h2
  refine Integrable.mono' hg ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable_of_isSeparable (fun s hs => ?_) measurableSet_Ioo
      (TopologicalSpace.IsSeparable.of_separableSpace _)
    have hUs : ContinuousWithinAt U (Ioo a t) s :=
      (hU s (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self
    exact kernel_tendsto hH hK (sub_pos.2 hs.2)
      (((continuous_const.sub continuous_id).tendsto s).mono_left nhdsWithin_le_nhds) hUs hUs
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
    have hu := hM s (Ioo_subset_Icc_self hs)
    have hA : 0 ≤ C * (t - s) ^ (-(3 / (4 * α))) + C :=
      add_nonneg (mul_nonneg hC.le (rpow_nonneg (sub_pos.2 hs.2).le _)) hC.le
    calc ‖fracTorusKernel α (t - s) (U s) (U s)‖
        ≤ (C * (t - s) ^ (-(3 / (4 * α))) + C) * ‖U s‖ * ‖U s‖ := hb _ (sub_pos.2 hs.2) _ _
      _ ≤ (C * (t - s) ^ (-(3 / (4 * α))) + C) * M * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu hA) hu (norm_nonneg _)
            (mul_nonneg hA ((norm_nonneg _).trans hu))

theorem periodic_sub {G H : Space → Space} (hG : IsPeriodic G) (hH : IsPeriodic H) :
    IsPeriodic (fun x => G x - H x) := by
  intro i x
  show G (x + unitVector i) - H (x + unitVector i) = G x - H x
  rw [hG i x, hH i x]

theorem force_sub {α : ℝ} (hF : FracTorusForceAlgebra α) (τ : ℝ) {G H : Space → Space}
    (hG : Continuous G) (hH : Continuous H) :
    fracTorusForce α τ G - fracTorusForce α τ H = fracTorusForce α τ (fun x => G x - H x) := by
  apply coeff_injective
  intro k
  rw [← Internal.Mild.coeffL_apply, map_sub, Internal.Mild.coeffL_apply, Internal.Mild.coeffL_apply,
    hF.1, hF.1, hF.1]
  unfold fracTorusForceCoef
  split_ifs
  · have e := (Internal.Mild.divFreeL k).map_sub (freqTrCoef G k) (freqTrCoef H k)
    simp only [Internal.Mild.divFreeL_apply] at e
    rw [freqTrCoef_sub hG hH k, e, smul_sub]
  · exact sub_zero 0

theorem norm_force_le {α : ℝ} (hH : FracTorusHeatAlgebra α) (hF : FracTorusForceAlgebra α)
    (hFS : FracForceSmoothing α) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → ∀ G : Space → Space, Continuous G → IsPeriodic G →
      ‖fracTorusForce α τ G‖ ≤ (C * τ ^ (-(1 / (2 * α))) + C) * Real.sqrt (∫ x in cell, ‖G x‖ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := hFS
  refine ⟨C, hC0, fun τ hτ G hG hp => ?_⟩
  have hS := Real.sqrt_nonneg (∫ x in cell, ‖G x‖ ^ 2)
  have hT : 0 ≤ C * τ ^ (-(1 / (2 * α))) := mul_nonneg hC0.le (rpow_nonneg hτ.le _)
  rcases le_or_gt τ 1 with h1 | h1
  · have := hC τ hτ h1 G hG hp
    nlinarith
  · rw [hF.2.1 1 τ one_pos h1.le]
    have h2 := hC 1 one_pos le_rfl G hG hp
    rw [one_rpow, mul_one] at h2
    have h3 := heat_norm_apply_le hH (τ - 1) (fracTorusForce α 1 G)
    nlinarith

theorem tendsto_sqDist {F : ℝ → Space → Space} {a b : ℝ}
    (hFc : ContinuousOn (fun z : ℝ × Space => F z.1 z.2) (Icc a b ×ˢ univ)) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc a b) :
    Tendsto (fun s => Real.sqrt (∫ x in cell, ‖F s x - F s₀ x‖ ^ 2)) (𝓝[Icc a b] s₀) (𝓝 0) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_cell).exists_bound_of_continuousOn
    (hFc.mono (prod_mono (subset_refl (Icc a b)) (subset_univ _)))
  have hg : ContinuousOn (fun s => ∫ x in cell, ‖F s x - F s₀ x‖ ^ 2) (Icc a b) := by
    refine continuousOn_of_dominated (bound := fun _ => (M + M) ^ 2) (fun s hs => ?_)
      (fun s hs => ?_) (integrable_const _) (Eventually.of_forall fun x => ?_)
    · exact (((Core.ParameterIntegral.continuous_slice (g := fun z : ℝ × Space => F z.1 z.2) hFc hs).sub
        (Core.ParameterIntegral.continuous_slice (g := fun z : ℝ × Space => F z.1 z.2) hFc hs₀)).norm.pow
          2).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_cell fun x hx => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      exact add_le_add (hM (s, x) ⟨hs, hx⟩) (hM (s₀, x) ⟨hs₀, hx⟩)
    · have hc : ContinuousOn (fun s => F s x) (Icc a b) :=
        hFc.comp (Continuous.continuousOn (by fun_prop))
          (show MapsTo (fun s : ℝ => (s, x)) (Icc a b) (Icc a b ×ˢ univ) from
            fun s hs => ⟨hs, mem_univ x⟩)
      exact (hc.sub continuousOn_const).norm.pow 2
  have h0 := hg s₀ hs₀
  have e : (∫ x in cell, ‖F s₀ x - F s₀ x‖ ^ 2) = 0 := by simp
  rw [ContinuousWithinAt, e] at h0
  have := (Real.continuous_sqrt.tendsto 0).comp h0
  rw [Real.sqrt_zero] at this
  exact this

theorem continuousOn_force {α : ℝ} (hH : FracTorusHeatAlgebra α) (hF : FracTorusForceAlgebra α)
    (hFS : FracForceSmoothing α) {F : ℝ → Space → Space} {a b t : ℝ} (htb : t ≤ b)
    (hFc : ContinuousOn (fun z : ℝ × Space => F z.1 z.2) (Icc a b ×ˢ univ))
    (hFp : ∀ s ∈ Icc a b, IsPeriodic (F s)) :
    ContinuousOn (fun s => fracTorusForce α (t - s) (F s)) (Ioo a t) := by
  obtain ⟨C, hC0, hC⟩ := norm_force_le hH hF hFS
  intro s₀ hs₀
  have hsub : Ioo a t ⊆ Icc a b := fun s hs => ⟨hs.1.le, hs.2.le.trans htb⟩
  have hs₀' := hsub hs₀
  have hpos : 0 < t - s₀ := sub_pos.2 hs₀.2
  have hcF : ∀ s ∈ Icc a b, Continuous (F s) := fun s hs =>
    Core.ParameterIntegral.continuous_slice (g := fun z : ℝ × Space => F z.1 z.2) hFc hs
  have h2 : Tendsto (fun s => fracTorusForce α (t - s) (F s₀)) (𝓝[Ioo a t] s₀)
      (𝓝 (fracTorusForce α (t - s₀) (F s₀))) := by
    have hc : ContinuousAt (fun τ => fracTorusForce α τ (F s₀)) (t - s₀) :=
      ((hF.2.2 (F s₀)) (t - s₀) hpos).continuousAt (Ioi_mem_nhds hpos)
    have hc2 : ContinuousAt (fun s => fracTorusForce α (t - s) (F s₀)) s₀ :=
      hc.comp (f := fun s => t - s) (continuous_const.sub continuous_id).continuousAt
    exact hc2.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun s => fracTorusForce α (t - s) (F s) - fracTorusForce α (t - s) (F s₀))
      (𝓝[Ioo a t] s₀) (𝓝 0) := by
    have hq : ContinuousAt (fun s => C * (t - s) ^ (-(1 / (2 * α))) + C) s₀ :=
      (((continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inl hpos.ne')).const_mul
        C).add continuousAt_const
    have hb := (hq.tendsto.mono_left nhdsWithin_le_nhds).mul
      ((tendsto_sqDist hFc hs₀').mono_left (nhdsWithin_mono _ hsub))
    rw [mul_zero] at hb
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ hb
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [force_sub hF _ (hcF s (hsub hs)) (hcF s₀ hs₀')]
    exact hC _ (sub_pos.2 hs.2) _ ((hcF s (hsub hs)).sub (hcF s₀ hs₀'))
      (periodic_sub (hFp s (hsub hs)) (hFp s₀ hs₀'))
  have h3 := h1.add h2
  simp only [sub_add_cancel, zero_add] at h3
  exact h3

theorem integrable_force {α : ℝ} (hα : 1 < α) (hH : FracTorusHeatAlgebra α)
    (hF : FracTorusForceAlgebra α) (hFS : FracForceSmoothing α) {F : ℝ → Space → Space} {a b t : ℝ}
    (ht : t ∈ Icc a b) (hFc : ContinuousOn (fun z : ℝ × Space => F z.1 z.2) (Icc a b ×ˢ univ))
    (hFp : ∀ s ∈ Icc a b, IsPeriodic (F s)) :
    IntervalIntegrable (fun s => fracTorusForce α (t - s) (F s)) volume a t := by
  obtain ⟨C, hC0, hC⟩ := norm_force_le hH hF hFS
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_cell).exists_bound_of_continuousOn
    (hFc.mono (prod_mono (subset_refl (Icc a b)) (subset_univ _)))
  set R := Real.sqrt (M ^ 2 * volume.real cell)
  have hsub : Ioo a t ⊆ Icc a b := fun s hs => ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hR : ∀ s ∈ Icc a b, Real.sqrt (∫ x in cell, ‖F s x‖ ^ 2) ≤ R := by
    intro s hs
    refine Real.sqrt_le_sqrt ?_
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cell)
      (f := fun x => ‖F s x‖ ^ 2) (C := M ^ 2) isCompact_cell.measure_lt_top (fun x hx => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hM (s, x) ⟨hs, hx⟩) 2)
    exact (Real.le_norm_self _).trans h
  have hr : -1 < -(1 / (2 * α)) := by
    have : 1 / (2 * α) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
  have hg : IntegrableOn (fun s => (C * (t - s) ^ (-(1 / (2 * α))) + C) * R) (Ioo a t) := by
    have h1 : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 / (2 * α)))) volume a t := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := t - a) (b := 0)
        (r := -(1 / (2 * α))) hr).comp_sub_left t
      simpa using this
    have h0 : IntervalIntegrable (fun _ : ℝ => C) volume a t := intervalIntegrable_const
    have h2 := ((h1.const_mul C).add h0).mul_const R
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).1 h2
  refine Integrable.mono' hg ?_ ?_
  · exact (continuousOn_force hH hF hFS ht.2 hFc hFp).aestronglyMeasurable_of_isSeparable
      measurableSet_Ioo (TopologicalSpace.IsSeparable.of_separableSpace _)
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
    have hst : 0 < t - s := sub_pos.2 hs.2
    have hA : 0 ≤ C * (t - s) ^ (-(1 / (2 * α))) + C :=
      add_nonneg (mul_nonneg hC0.le (rpow_nonneg hst.le _)) hC0.le
    calc ‖fracTorusForce α (t - s) (F s)‖
        ≤ (C * (t - s) ^ (-(1 / (2 * α))) + C) * Real.sqrt (∫ x in cell, ‖F s x‖ ^ 2) :=
          hC _ hst _ (Core.ParameterIntegral.continuous_slice (g := fun z : ℝ × Space => F z.1 z.2) hFc
            (hsub hs)) (hFp s (hsub hs))
      _ ≤ (C * (t - s) ^ (-(1 / (2 * α))) + C) * R := mul_le_mul_of_nonneg_left (hR s (hsub hs)) hA

end FracTorusForced.Internal

open FracTorusForced.Internal in
theorem fracForcedPeriodicIsMild_of (α : ℝ) (h1 : 1 < α) (_h2 : α < 5 / 4)
    (hH : FracTorusHeatAlgebra α) (hK : FracTorusKernelAlgebra α) (hS : FracTorusKernelSharpBound α)
    (hC : CoefFractional α) (hF : FracTorusForceAlgebra α) (hFS : FracForceSmoothing α) :
    FracForcedPeriodicIsMild α := by
  intro u p F a b hab h
  have hUc : ContinuousOn (fun t => toV (u t)) (Icc a b) :=
    Forced.Internal.continuousOn_toV hab h.1 (fun t ht => (h.2.2.2.1 t ht).1) h.2.2.2.2.1
  refine ⟨hUc, fun t ht => ?_⟩
  have hI : IntervalIntegrable (fun s => fracTorusKernel α (t - s) (toV (u s)) (toV (u s)))
      volume a t :=
    integrable_kernel (U := fun s => toV (u s)) h1 hH hK hS ht.1
      (hUc.mono (Icc_subset_Icc_right ht.2))
  have hJ : IntervalIntegrable (fun s => fracTorusForce α (t - s) (F s)) volume a t :=
    integrable_force h1 hH hF hFS ht h.2.2.1 (fun s hs => (h.2.2.2.1 s hs).2.2)
  refine ⟨hI, hJ, ?_⟩
  apply coeff_injective
  intro k
  have e : coeff (fracTorusHeat α (t - a) (toV (u a)) +
      (∫ s in a..t, fracTorusKernel α (t - s) (toV (u s)) (toV (u s))) +
      ∫ s in a..t, fracTorusForce α (t - s) (F s)) k =
      coeff (fracTorusHeat α (t - a) (toV (u a))) k +
        (∫ s in a..t, coeff (fracTorusKernel α (t - s) (toV (u s)) (toV (u s))) k) +
        ∫ s in a..t, coeff (fracTorusForce α (t - s) (F s)) k := by
    rw [← Internal.Mild.coeffL_apply, map_add, map_add,
      ← (Internal.Mild.coeffL k).intervalIntegral_comp_comm hI,
      ← (Internal.Mild.coeffL k).intervalIntegral_comp_comm hJ]
    rfl
  rw [e, hH.1]
  exact FracTorusForcedModes.Internal.mode_identity hK hC hF hab h hUc ht hI hJ k

end Breakdown.Periodic

/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Frac.StSpaceBlowup
public import NavierStokes.Unforced.FreqTr.Realization
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic

/-!
# Convergence to a nonzero orbit is incompatible with a continuous velocity up to time one

## Motivation

The chain on `ℝ³` ends with a contradiction: a mild solution that converges to the orbit of
the profile in self-similar variables cannot have a velocity that is continuous on
`[0, 1] × ℝ³`. This module proves that step. It is the last analytic step of the analogue
with fractional dissipation on `ℝ³` (question `unforced`).

## The idea

Let `‖D (1 - t) (u t) - w (-log (1 - t))‖ ≤ C (1 - t)^κ` and let the velocity of `u t` be
`v(t)` almost everywhere, with `v` continuous on `[0, 1] × ℝ³`. The velocity map from
`Freq.X` to `L⁶` is injective and the orbit is not zero, so the velocity of some `w s₀` has a
nonzero `L⁶` norm `N` on some ball of radius `ρ`. On `[0, 1]` times the closed ball, `|v|` is
at most `M`. The velocity of `D μ (u t)` with `μ = 1 - t` is `scaleField α μ (v t)`, which on
the ball is at most `μ^{1-1/(2α)} M`. So the `L⁶` norm on the ball of the velocity of `w s`,
`s = -log (1 - t)`, is at most `K C e^{-sκ}` plus a multiple of `e^{-s(1-1/(2α))} M`. Along
`s = s₀ + nP` the orbit is rotated, and the norm on a ball centred at the origin is the same
number `N`. Both terms tend to zero, so `N = 0`, a contradiction.

## Main results

* **all** `Breakdown.fracOrbitRateFalse`: for `1 < α < 5/4`, `Freq.FracVelocityDilate α`
  implies `FracOrbitRateFalseStatement α`: there are no framework `F` on `Freq.X` with
  `F.D = fracDilX α`, orbit `w` for an isometry `rotX R`, curve `u` with the rate above for
  some `κ > 0`, and function `v` continuous on `[0, 1] × ℝ³` with
  `velocity (u t) = v t` almost everywhere for `0 ≤ t < 1`.

The 9 private declarations are the invariance of balls and of the `L⁶` norm on a ball under
rotations, the existence of a ball with nonzero norm, the bound of a scaled field on a ball,
one step of the estimate, the periodicity of the norm along the orbit, and the limit.

## Relations

`Breakdown.FracOrbitRateFalseStatement` is defined in
`NavierStokes.Unforced.Frac.StSpaceBlowup`; the velocity and its injectivity come from
`NavierStokes.Unforced.FreqTr.Realization`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`, as a hypothesis of
`Breakdown.fracSpaceUnitBreakdown_of`, with `Breakdown.Freq.fracVelocityDilate_holds`.

## What stays open

Nothing beyond `Breakdown.Freq.FracVelocityDilate`. The orbit and the rate are hypotheses of
the statement; the argument does not use that a norm of `u` is unbounded.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown

private lemma ballNormVelRot (R : Space ≃ₗᵢ[ℝ] Space) (x : Freq.X) (ρ : ℝ) :
    eLpNorm (Freq.velocity (Freq.rotX R x) : Space → Space) 6
        (volume.restrict (Metric.ball (0 : Space) ρ)) =
      eLpNorm (Freq.velocity x : Space → Space) 6
        (volume.restrict (Metric.ball (0 : Space) ρ)) := by
  rw [eLpNorm_congr_ae (ae_restrict_of_ae (Freq.velocityCov_holds.1 R x))]
  exact ballNormRot R (Lp.aestronglyMeasurable _) ρ

private lemma scaleFieldAeCongr (α : ℝ) {f g : Space → Space} (hfg : f =ᵐ[volume] g) {μ : ℝ}
    (hμ : 0 < μ) : scaleField α μ f =ᵐ[volume] scaleField α μ g := by
  have hq : QuasiMeasurePreserving (fun y : Space => μ ^ (1 / (2 * α)) • y) volume volume :=
    Measure.quasiMeasurePreserving_smul (μ := volume) (Real.rpow_pos_of_pos hμ _).ne'
  have := hq.ae_eq_comp hfg
  filter_upwards [this] with y hy
  simp only [Function.comp_apply] at hy
  simp only [scaleField, hy]

private lemma scaleFieldNormLe {α : ℝ} (hα : 0 < α) {v : Space → Space} {μ ρ M : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hM : ∀ z ∈ Metric.closedBall (0 : Space) ρ, ‖v z‖ ≤ M) :
    ∀ y ∈ Metric.ball (0 : Space) ρ, ‖scaleField α μ v y‖ ≤ μ ^ (1 - 1 / (2 * α)) * M := by
  intro y hy
  have hg : 0 ≤ 1 / (2 * α) := by positivity
  have hs0 : 0 ≤ μ ^ (1 / (2 * α)) := Real.rpow_nonneg hμ0.le _
  have hs1 : μ ^ (1 / (2 * α)) ≤ 1 := Real.rpow_le_one hμ0.le hμ1 hg
  have hmem : μ ^ (1 / (2 * α)) • y ∈ Metric.closedBall (0 : Space) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs0]
    rw [Metric.mem_ball, dist_zero_right] at hy
    nlinarith [norm_nonneg y]
  have ht0 : 0 ≤ μ ^ (1 - 1 / (2 * α)) := Real.rpow_nonneg hμ0.le _
  rw [scaleField, norm_smul, Real.norm_of_nonneg ht0]
  exact mul_le_mul_of_nonneg_left (hM _ hmem) ht0

private lemma ballNormStep {α K : ℝ} (hα0 : 0 < α) (h1 : Freq.FracVelocityDilate α)
    (hK0 : 0 ≤ K) (hK : ∀ y : Freq.X, ‖Freq.velocity y‖ ≤ K * ‖y‖)
    {a x : Freq.X} {f : Space → Space} (hf : (Freq.velocity x : Space → Space) =ᵐ[volume] f)
    {μ ρ M E : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hM : ∀ z ∈ Metric.closedBall (0 : Space) ρ, ‖f z‖ ≤ M)
    (hr : ‖Freq.fracDilX α μ x - a‖ ≤ E) :
    eLpNorm (Freq.velocity a : Space → Space) 6 (volume.restrict (Metric.ball (0 : Space) ρ)) ≤
      ENNReal.ofReal (K * E) +
        (volume.restrict (Metric.ball (0 : Space) ρ)) univ ^ ((6 : ℝ≥0∞).toReal)⁻¹ *
          ENNReal.ofReal (μ ^ (1 - 1 / (2 * α)) * M) := by
  have hsplit : eLpNorm (Freq.velocity a : Space → Space) 6
        (volume.restrict (Metric.ball (0 : Space) ρ)) ≤
      eLpNorm ((Freq.velocity a : Space → Space) - (Freq.velocity (Freq.fracDilX α μ x) : Space → Space)) 6
          (volume.restrict (Metric.ball (0 : Space) ρ)) +
        eLpNorm (Freq.velocity (Freq.fracDilX α μ x) : Space → Space) 6
          (volume.restrict (Metric.ball (0 : Space) ρ)) := by
    calc eLpNorm (Freq.velocity a : Space → Space) 6 (volume.restrict (Metric.ball (0 : Space) ρ))
        = eLpNorm (((Freq.velocity a : Space → Space) -
            (Freq.velocity (Freq.fracDilX α μ x) : Space → Space)) +
            (Freq.velocity (Freq.fracDilX α μ x) : Space → Space)) 6
            (volume.restrict (Metric.ball (0 : Space) ρ)) := by
          rw [sub_add_cancel]
      _ ≤ _ := eLpNorm_add_le
          (by norm_num)
  have hdiff : eLpNorm ((Freq.velocity a : Space → Space) -
        (Freq.velocity (Freq.fracDilX α μ x) : Space → Space)) 6
        (volume.restrict (Metric.ball (0 : Space) ρ)) ≤
      ENNReal.ofReal (K * E) := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    rw [← Lp.edist_def, edist_dist, dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← map_sub]
    refine (hK _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hK0
    rw [norm_sub_rev]
    exact hr
  have hbd : eLpNorm (Freq.velocity (Freq.fracDilX α μ x) : Space → Space) 6
        (volume.restrict (Metric.ball (0 : Space) ρ)) ≤
      (volume.restrict (Metric.ball (0 : Space) ρ)) univ ^ ((6 : ℝ≥0∞).toReal)⁻¹ *
        ENNReal.ofReal (μ ^ (1 - 1 / (2 * α)) * M) := by
    have hae : (Freq.velocity (Freq.fracDilX α μ x) : Space → Space) =ᵐ[volume]
        scaleField α μ f := (h1 μ hμ0 x).trans (scaleFieldAeCongr α hf hμ0)
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hae)]
    refine eLpNorm_le_of_ae_bound ((Lp.aestronglyMeasurable _).congr hae).restrict ?_
    refine ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet ?_
    exact scaleFieldNormLe hα0 hμ0 hμ1 hM
  exact hsplit.trans (add_le_add hdiff hbd)

private lemma periodicBallNorm {R : Space ≃ₗᵢ[ℝ] Space} {w : ℝ → Freq.X} {P : ℝ}
    (hper : ∀ s, w (s + P) = Freq.rotX R (w s)) (s₀ ρ : ℝ) (n : ℕ) :
    eLpNorm (Freq.velocity (w (s₀ + n * P)) : Space → Space) 6
        (volume.restrict (Metric.ball (0 : Space) ρ)) =
      eLpNorm (Freq.velocity (w s₀) : Space → Space) 6
        (volume.restrict (Metric.ball (0 : Space) ρ)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : s₀ + ((k + 1 : ℕ) : ℝ) * P = (s₀ + k * P) + P := by push_cast; ring
    rw [hk, hper, ballNormVelRot, ih]

theorem fracOrbitRateFalse (α : ℝ) (hα : 1 < α) (hα2 : α < 5 / 4) (h1 : Freq.FracVelocityDilate α) :
    FracOrbitRateFalseStatement α := by
  intro F hD R w P hw u C κ hκ hrate v hv hagree
  have hα0 : 0 < α := by linarith
  have hexp : 0 < 1 - 1 / (2 * α) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : Freq.X, ‖Freq.velocity y‖ ≤ K * ‖y‖ :=
    ⟨_, norm_nonneg _, Freq.velocity.le_opNorm⟩
  obtain ⟨s₀, hs₀⟩ := hw.nonzero
  have hne : ¬ (Freq.velocity (w s₀) : Space → Space) =ᵐ[volume] 0 := fun h =>
    hs₀ (Freq.velocityInjective_holds _ h)
  obtain ⟨n₀, hn₀⟩ := someBallNormNeZero _ (Lp.aestronglyMeasurable _) hne
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Space) (n₀ : ℝ))).exists_bound_of_continuousOn
    (hv.mono (prod_mono subset_rfl (subset_univ _)))
  have hcne : (volume.restrict (Metric.ball (0 : Space) (n₀ : ℝ))) univ ^ ((6 : ℝ≥0∞).toReal)⁻¹ ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top.ne
  have key : ∀ s : ℝ, 0 ≤ s → eLpNorm (Freq.velocity (w s) : Space → Space) 6
      (volume.restrict (Metric.ball (0 : Space) (n₀ : ℝ))) ≤
      ENNReal.ofReal (K * (C * Real.exp (-s) ^ κ)) +
        (volume.restrict (Metric.ball (0 : Space) (n₀ : ℝ))) univ ^ ((6 : ℝ≥0∞).toReal)⁻¹ *
          ENNReal.ofReal (Real.exp (-s) ^ (1 - 1 / (2 * α)) * M) := by
    intro s hs
    have hμ0 : 0 < Real.exp (-s) := Real.exp_pos _
    have hμ1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have ht : 1 - Real.exp (-s) ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h1t : 1 - (1 - Real.exp (-s)) = Real.exp (-s) := by ring
    have hr := hrate _ ht
    rw [h1t, Real.log_exp, neg_neg, hD] at hr
    exact ballNormStep hα0 h1 hK0 hK (hagree _ ht) hμ0 hμ1
      (fun z hz => hM (1 - Real.exp (-s), z) ⟨⟨ht.1, ht.2.le⟩, hz⟩) hr
  exact hn₀ (eq_zero_of_le_ofReal_exp_rpow hκ hexp hw.pos hcne
    (fun n hn => by rw [← periodicBallNorm hw.periodic s₀ _ n]; exact key _ hn))

end Breakdown

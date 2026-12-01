/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Frac.StSpace
public import NavierStokes.Unforced.Uniqueness.CutoffBounds
public import PDE.Analysis.Scalar.Powers

/-!
# The sixth norm of a cut field is bounded by its energy and its fractional dissipation

## Motivation

The cubic terms of the energy estimate are bounded with the `L⁶` norm of the cut difference
of two solutions. For the Laplacian the Sobolev inequality bounds it by the dissipation. This
module gives the bound in terms of the fractional dissipation. It serves the uniqueness of
smooth solutions in the analogue with fractional dissipation on `ℝ³` (question `unforced`).

## The idea

Let `W = radialCutoff r ² • w`, smooth with compact support. The Sobolev inequality in `ℝ³`
bounds the `L⁶` norm of `W` by a constant times the `L²` norm of its gradient. By the
gradient bound, `∫ |∇W|² ≤ ∫ |W|² + ∫ W · (-Δ)^α W`, and `∫ |W|² ≤ A²` because the cutoff is at
most one. The second term is `cutoffFracDissipation α r w`. Taking square roots,
`√(A² + D) ≤ A + √D`.

## Main results

* **all** `Breakdown.fracSixthNorm_of`: `FracGradientBoundStatement` implies
  `FracSixthNormStatement`: for `1 < α < 3/2` there is `S ≥ 0` such that for every field `w`
  of finite energy (`IsFiniteEnergyField A w`) and every `r ≥ 1`,
  `cutoffSixthNorm r w ≤ S (A + √(cutoffFracDissipation α r w))`.

The 6 private declarations are the dimension of the space, the Sobolev embedding with its
constant, an identity for the `L⁶` norm, the vanishing of the cutoff outside a ball, and an
inequality for square roots.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StSpace`;
`Breakdown.cutoffSixthNorm` in `NavierStokes.Unforced.Uniqueness.EnergyDefs`. The module uses
`NavierStokes.Unforced.Uniqueness.CutoffBounds`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`, as a hypothesis of `Breakdown.fracDifference_of`.

## What stays open

Nothing beyond `Breakdown.FracGradientBoundStatement`, which
`Breakdown.fracGradientBound_of` proves.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal NNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

theorem fracSixthNorm_of (h1 : FracGradientBoundStatement) : FracSixthNormStatement := by
  intro α hα1 hα2
  obtain ⟨S, hS⟩ := hs_space
  refine ⟨S, S.coe_nonneg, fun A w hw r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hA : 0 ≤ A := hw.nonneg
  have hηc : ContDiff ℝ ∞ (radialCutoff r) := contDiff_radialCutoff hr0
  have hWs : ContDiff ℝ ∞ (fun y => radialCutoff r y ^ 2 • w y) := (hηc.pow 2).smul hw.smooth
  have hWc : HasCompactSupport (fun y => radialCutoff r y ^ 2 • w y) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Space) (2 * r)) fun x hx => by
      simp [radialCutoff_eq_zero hr0 (outside_ball hx)]
  obtain ⟨hD0, hgrad⟩ := h1 α hα1 hα2 _ hWs hWc
  have hDdef : cutoffFracDissipation α r w = ∫ x, inner ℝ (radialCutoff r x ^ 2 • w x)
      (fractionalPowerAt α (fun y => radialCutoff r y ^ 2 • w y) x) := rfl
  rw [hDdef]
  have hdW : Continuous (fderiv ℝ (fun y => radialCutoff r y ^ 2 • w y)) :=
    hWs.continuous_fderiv (by simp)
  have hGc : Continuous (fun x => Real.sqrt
      (∑ i, ‖fderiv ℝ (fun y => radialCutoff r y ^ 2 • w y) x (unitVector i)‖ ^ 2)) :=
    (continuous_finsetSum _ fun i _ => (hdW.clm_apply continuous_const).norm.pow 2).sqrt
  have hGs : HasCompactSupport (fun x => Real.sqrt
      (∑ i, ‖fderiv ℝ (fun y => radialCutoff r y ^ 2 • w y) x (unitVector i)‖ ^ 2)) :=
    (hWc.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : Space →L[ℝ] Space => Real.sqrt (∑ i, ‖L (unitVector i)‖ ^ 2)) (by simp)
  have hG2 : ∫ x, Real.sqrt
      (∑ i, ‖fderiv ℝ (fun y => radialCutoff r y ^ 2 • w y) x (unitVector i)‖ ^ 2) ^ 2 =
      ∫ x, ∑ i, ‖fderiv ℝ (fun y => radialCutoff r y ^ 2 • w y) x (unitVector i)‖ ^ 2 := by
    congr 1
    funext x
    exact Real.sq_sqrt (by positivity)
  have hG : eLpNorm (fun x => Real.sqrt
      (∑ i, ‖fderiv ℝ (fun y => radialCutoff r y ^ 2 • w y) x (unitVector i)‖ ^ 2))
      (2 : ℝ≥0) volume = ENNReal.ofReal (Real.sqrt
        (∫ x, ∑ i, ‖fderiv ℝ (fun y => radialCutoff r y ^ 2 • w y) x (unitVector i)‖ ^ 2)) := by
    have := eLpNorm_nat_eq hGc hGs (fun x => Real.sqrt_nonneg _) (n := 2) (by norm_num)
    simp only [Nat.cast_ofNat] at this
    rw [this, hG2, Real.sqrt_eq_rpow]
  have hdl : eLpNorm (fderiv ℝ (fun y => radialCutoff r y ^ 2 • w y)) (2 : ℝ≥0) volume ≤
      eLpNorm (fun x => Real.sqrt
        (∑ i, ‖fderiv ℝ (fun y => radialCutoff r y ^ 2 • w y) x (unitVector i)‖ ^ 2))
        (2 : ℝ≥0) volume :=
    eLpNorm_mono_real hdW.aestronglyMeasurable fun x => opNorm_le_cols _
  have hpt : ∀ x, ‖radialCutoff r x ^ 2 • w x‖ ≤ ‖w x‖ := by
    intro x
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (radialCutoff_nonneg r x) 2)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (radialCutoff_nonneg r x) (radialCutoff_le_one r x))
  have hW2 : ∫ x, ‖radialCutoff r x ^ 2 • w x‖ ^ 2 ≤ A ^ 2 := by
    have hint : Integrable (fun x => ‖radialCutoff r x ^ 2 • w x‖ ^ 2) volume :=
      (hWs.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (0 : Space) (2 * r)) fun x hx => by
          simp [radialCutoff_eq_zero hr0 (outside_ball hx)])
    rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg A),
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => by positivity)]
    refine le_trans (lintegral_mono fun x => ?_) hw.energy
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hpt x) 2)
  have hsq := sqrt_le_add_sqrt_of_le hA hD0 (hgrad.trans (by linarith))
  have hnu : (fun x => ‖radialCutoff r x ^ 2 • w x‖) = fun x => radialCutoff r x ^ 2 * ‖w x‖ := by
    funext x
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (radialCutoff_nonneg r x) 2)]
  have hf6c : Continuous (fun x => radialCutoff r x ^ 2 * ‖w x‖) :=
    (hηc.continuous.pow 2).mul hw.smooth.continuous.norm
  have hf6s : HasCompactSupport (fun x => radialCutoff r x ^ 2 * ‖w x‖) := by
    rw [← hnu]; exact hWc.norm
  have h6 : eLpNorm (fun x => radialCutoff r x ^ 2 • w x) (6 : ℝ≥0) volume =
      ENNReal.ofReal (cutoffSixthNorm r w) := by
    rw [← eLpNorm_norm _ hWs.continuous.aestronglyMeasurable, hnu]
    have := eLpNorm_nat_eq hf6c hf6s (fun x => by positivity) (n := 6) (by norm_num)
    simp only [Nat.cast_ofNat] at this
    rw [this, cutoffSixthNorm]
  have hu1 : ContDiff ℝ 1 (fun x => radialCutoff r x ^ 2 • w x) := hWs.of_le (by simp)
  have key : ENNReal.ofReal (cutoffSixthNorm r w) ≤
      ENNReal.ofReal (S * (A + Real.sqrt (∫ x, inner ℝ (radialCutoff r x ^ 2 • w x)
        (fractionalPowerAt α (fun y => radialCutoff r y ^ 2 • w y) x)))) := by
    rw [← h6]
    calc _ ≤ S * eLpNorm (fderiv ℝ (fun y => radialCutoff r y ^ 2 • w y)) (2 : ℝ≥0) volume :=
          hS _ hu1 hWc
      _ ≤ S * ENNReal.ofReal (Real.sqrt
          (∫ x, ∑ i, ‖fderiv ℝ (fun y => radialCutoff r y ^ 2 • w y) x (unitVector i)‖ ^ 2)) := by
          rw [← hG]; gcongr
      _ ≤ S * ENNReal.ofReal (A + Real.sqrt (∫ x, inner ℝ (radialCutoff r x ^ 2 • w x)
          (fractionalPowerAt α (fun y => radialCutoff r y ^ 2 • w y) x))) := by
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul S.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

end Breakdown

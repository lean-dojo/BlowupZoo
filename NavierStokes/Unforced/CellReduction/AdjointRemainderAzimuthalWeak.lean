/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.AdjointRemainderAzimuthalParts
public import NavierStokes.Unforced.Cert.StatementLemmas

/-!
# The summed Hardy inequality of the angular modes for fields with gradient in L²

For a field `V` in `L⁶` whose weak gradient `D` is in `L²`, the Hardy integrals of the angular modes
of `V₀ + i V₁`, weighted by `(|k| + 1/2)²`, add up to at most `∫ |D|²`.
`Breakdown.AdjointDefect.AzimuthalParts.modeInverseSquareWeak_of` derives this,
`ModeInverseSquareWeakHolds`, from three propositions: the inequality for smooth fields, an
approximation and the sum of the gradient sides.
`Breakdown.AdjointDefect.remainderAzimuthalHolds_proof` applies it to the three proofs of the
folder.

## Motivation

The slice bound of an azimuthal remainder needs
`Σ_k (|k| + 1/2)² modeInverseSquare (V₀ + i V₁) k ≤ ∫ |D|²` for a field `V` in `L⁶` whose weak
gradient `D` is in `L²`. The inequality for one mode is known for smooth compactly supported
fields. This module passes to the limit and sums over the modes. It serves the cell chain, in
the step from a cell system to an extended certificate (question `unforced`).

## The idea

Let `u_n` be smooth compactly supported fields with `∇u_n → D` in `L²` and `u_n → V` in `L²`
on balls. The projection `planarMap` onto the first two coordinates keeps the horizontal part
of a field and removes the vertical one, so for a projected field the weighted side of the
mode `k` is `(|k| + 1/2)²` times the Hardy integral of the horizontal mode. This side is lower
semicontinuous under convergence in `L²` on balls, and the gradient side of the mode `k`
converges when the gradients converge in `L²`. So the inequality of the mode `k` passes to the
limit. The sum over `k` of the gradient sides is at most
`∫ matSq (planarMap ∘ D) ≤ ∫ matSq D`.

## Main results

* **general lemma** `Breakdown.AdjointDefect.AzimuthalParts.modeInverseSquareWeak_of`: the
  propositions `SmoothModeInverseSquareHolds`, `WeakClassApproxHolds` and `GradientModeTotalHolds`
  imply `ModeInverseSquareWeakHolds`: for measurable `V` in `L⁶` with weak gradient `D` in `L²`,
  `Σ_k (|k| + 1/2)² modeInverseSquare (V₀ + i V₁) k ≤ ∫ matSq (D y) dy`.
* **definition** `Breakdown.AdjointDefect.AzimuthalParts.Internal.planarMap`: the linear map
  `x ↦ (x₀, x₁, 0)` of `ℝ³`.
* **general lemma** `Breakdown.AdjointDefect.AzimuthalParts.Internal.weightedSide_planar`: for the
  projected field, `modeWeightedSide (planarMap ∘ W) k` is `(|k| + 1/2)²` times
  `modeInverseSquare (W₀ + i W₁) k`.
* **general lemma** `Breakdown.AdjointDefect.AzimuthalParts.Internal.horizontal_planar`,
  `Breakdown.AdjointDefect.AzimuthalParts.Internal.vertical_planar`: the projected field has
  the horizontal part of `W` and the vertical part zero.
* **general lemma** `Breakdown.AdjointDefect.AzimuthalParts.Internal.squareSum_planar_le`:
  `matSq (planarMap ∘ M) ≤ matSq M`.

and 7 further lemmas.

## Relations

The four propositions are defined in
`NavierStokes.Unforced.CellReduction.AdjointRemainderAzimuthalParts`.
`Breakdown.AdjointDefect.AzimuthalParts.smoothModeInverseSquare`,
`Breakdown.AdjointDefect.AzimuthalParts.weakClassApprox` and
`Breakdown.AdjointDefect.AzimuthalParts.gradientModeTotal` prove the three hypotheses. The two
limit lemmas `modeGradientLimit` and `modeWeightedLower` come from
`NavierStokes.Unforced.FracCell.ReductionAdjointFrameInverseSquareLimit` and
`NavierStokes.Unforced.FracCell.ReductionAdjointFrameInverseSquareLower`.
`Breakdown.AdjointDefect.remainderAzimuthalHolds_proof` composes the four.

## What stays open

Nothing: the implication is proved as stated, and its three hypotheses are proved in the
folder.
-/

@[expose] public section

open scoped ENNReal ContDiff
open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown

namespace AdjointDefect

namespace AzimuthalParts

open CellCert.Reduction FracInternal.FrameInverseSquareParts

namespace Internal

/-- The linear map `x ↦ (x₀, x₁, 0)` of `ℝ³`. -/
def planarMap : Space →L[ℝ] Space :=
  (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).smulRight (unitVector 0)
    + (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).smulRight (unitVector 1)

theorem planarMap_apply (x : Space) : planarMap x = x 0 • unitVector 0 + x 1 • unitVector 1 := by
  simp [planarMap]

theorem planarMap_zero_coord (x : Space) : planarMap x 0 = x 0 := by
  simp [planarMap_apply, unitVector]

theorem planarMap_one_coord (x : Space) : planarMap x 1 = x 1 := by
  simp [planarMap_apply, unitVector]

theorem planarMap_two_coord (x : Space) : planarMap x 2 = 0 := by
  simp [planarMap_apply, unitVector]

theorem planarMap_norm_sq_le (x : Space) : ‖planarMap x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three,
    planarMap_zero_coord, planarMap_one_coord, planarMap_two_coord]
  simp only [norm_zero]
  nlinarith [sq_nonneg ‖x 2‖]

/-- `matSq (planarMap ∘ M) ≤ matSq M`. -/
theorem squareSum_planar_le (M : Space →L[ℝ] Space) : matSq (planarMap.comp M) ≤ matSq M := by
  unfold matSq
  exact Finset.sum_le_sum fun i _ => by
    rw [ContinuousLinearMap.comp_apply]
    exact planarMap_norm_sq_le _

theorem horizontal_planar (W : Space → Space) :
    horizontalPart (fun y => planarMap (W y)) = horizontalPart W := by
  funext y
  simp only [horizontalPart, planarMap_zero_coord, planarMap_one_coord]

theorem vertical_planar (W : Space → Space) :
    verticalPart (fun y => planarMap (W y)) = fun _ => 0 := by
  funext y
  simp only [verticalPart, planarMap_two_coord, Complex.ofReal_zero]

theorem angularMode_zero (k : ℤ) (ρ z : ℝ) : angularMode (fun _ => (0 : ℂ)) k ρ z = 0 := by
  simp [angularMode]

/-- `modeWeightedSide (planarMap ∘ W) k` is `(|k| + 1/2)²` times
`modeInverseSquare (horizontalPart W) k`, for every field `W` and integer `k`. Here
`horizontalPart W` is `W₀ + i W₁`. -/
theorem weightedSide_planar (W : Space → Space) (k : ℤ) :
    modeWeightedSide (fun y => planarMap (W y)) k =
      ENNReal.ofReal (modeWeight k ^ 2) * modeInverseSquare (horizontalPart W) k := by
  unfold modeWeightedSide modeInverseSquare
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun q => ?_
  rw [horizontal_planar, vertical_planar, angularMode_zero, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  simp only [modeWeight, Int.cast_abs, norm_zero]
  ring

end Internal

open Internal

/-- Three propositions imply the summed mode inequality `ModeInverseSquareWeakHolds` for fields with
gradient in `L²`. They are `SmoothModeInverseSquareHolds`, `WeakClassApproxHolds` and
`GradientModeTotalHolds`, and the conclusion is `Σ_k (|k| + 1/2)² modeInverseSquare (V₀ + i V₁) k ≤
∫ matSq (D y) dy` for measurable `V` in `L⁶` with weak gradient `D` in `L²`. The proof approximates
`V` by smooth compactly supported fields, projects them with `planarMap`, passes to the limit in the
inequality of each mode `k` with `modeWeightedLower` and `modeGradientLimit`, and sums over `k` with
the third hypothesis. -/
theorem modeInverseSquareWeak_of (h1 : SmoothModeInverseSquareHolds) (h2 : WeakClassApproxHolds)
    (h3 : GradientModeTotalHolds) : ModeInverseSquareWeakHolds := by
  intro V D hV hD hw h6 hfin
  obtain ⟨u, hu, hGrad, hLoc⟩ := h2 V D hV hD hw h6 hfin
  set V' : Space → Space := fun y => planarMap (V y) with hV'def
  set u' : ℕ → Space → Space := fun n y => planarMap (u n y) with hu'def
  set D' : Space → (Space →L[ℝ] Space) := fun y => planarMap.comp (D y) with hD'def
  have hV'm : AEStronglyMeasurable V' volume := planarMap.continuous.comp_aestronglyMeasurable hV
  have hD'm : AEStronglyMeasurable D' volume :=
    (ContinuousLinearMap.compL ℝ Space Space Space planarMap).continuous.comp_aestronglyMeasurable hD
  have hu'smooth : ∀ n, ContDiff ℝ ∞ (u' n) := fun n => planarMap.contDiff.comp (hu n).1
  have hu'supp : ∀ n, HasCompactSupport (u' n) := fun n => (hu n).2.comp_left planarMap.map_zero
  have hfd : ∀ n y, fderiv ℝ (u' n) y = planarMap.comp (fderiv ℝ (u n) y) := by
    intro n y
    have hd : DifferentiableAt ℝ (u n) y :=
      ((hu n).1.differentiable (by simp)).differentiableAt
    exact (planarMap.hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  have hLoc' : ∀ R : ℝ, Tendsto (fun n => ∫⁻ y in Metric.ball (0 : Space) R,
      ENNReal.ofReal (‖u' n y - V' y‖ ^ 2)) atTop (𝓝 0) := by
    intro R
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLoc R) (fun _ => zero_le)
      (fun n => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_)
    simp only [hu'def, hV'def, ← map_sub]
    exact planarMap_norm_sq_le _
  have hGrad' : Tendsto (fun n => ∫⁻ y, ENNReal.ofReal
      (SteadyCert.entrySq (fderiv ℝ (u' n) y - D' y))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGrad (fun _ => zero_le)
      (fun n => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_)
    rw [hfd, hD'def]
    simp only
    rw [← ContinuousLinearMap.comp_sub]
    exact squareSum_planar_le _
  have hD'fin : ∫⁻ y, ENNReal.ofReal (matSq (D' y)) ≤ ∫⁻ y, ENNReal.ofReal (matSq (D y)) :=
    lintegral_mono fun y => ENNReal.ofReal_le_ofReal (squareSum_planar_le _)
  have hD'int : Integrable (fun y => SteadyCert.entrySq (D' y)) := by
    have hm : AEStronglyMeasurable (fun y => matSq (D' y)) volume := by
      have hc : Continuous (fun M : Space →L[ℝ] Space => matSq M) := by
        unfold matSq
        fun_prop
      exact hc.comp_aestronglyMeasurable hD'm
    refine ⟨hm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => matSq_nonneg _)).2 ?_⟩
    exact lt_of_le_of_lt hD'fin hfin
  have hGm : ∀ n, AEStronglyMeasurable (fun y => fderiv ℝ (u' n) y) volume := fun n =>
    ((hu'smooth n).continuous_fderiv (by simp)).aestronglyMeasurable
  have hlim := FracInternal.FrameInverseSquareParts.modeGradientLimit D' (fun n y => fderiv ℝ (u' n) y)
    hD'm hGm hD'int hGrad'
  have hk : ∀ k : ℤ, ENNReal.ofReal (modeWeight k ^ 2) * modeInverseSquare (horizontalPart V) k ≤
      modeGradientSide D' k := by
    intro k
    have e1 := weightedSide_planar V k
    have hl := FracInternal.FrameInverseSquareParts.modeWeightedLower V' u' hV'm
      (fun n => (hu'smooth n).continuous) hLoc' k
    have hs : ∀ n, modeWeightedSide (u' n) k ≤ modeGradientSide (fun y => fderiv ℝ (u' n) y) k := by
      intro n
      have e2 := weightedSide_planar (u n) k
      have h := h1 (u' n) (hu'smooth n) (hu'supp n) k
      have e3 : horizontalPart (u' n) = horizontalPart (u n) := horizontal_planar (u n)
      rw [e3] at h
      exact e2.le.trans h
    have h3' : liminf (fun n => modeWeightedSide (u' n) k) atTop ≤
        liminf (fun n => modeGradientSide (fun y => fderiv ℝ (u' n) y) k) atTop :=
      liminf_le_liminf (Eventually.of_forall hs)
    rw [(hlim k).liminf_eq] at h3'
    rw [← e1]
    exact hl.trans h3'
  calc ∑' k : ℤ, ENNReal.ofReal (modeWeight k ^ 2) * modeInverseSquare (horizontalPart V) k
      ≤ ∑' k : ℤ, modeGradientSide D' k := tsum_le_tsum hk
    _ ≤ ∫⁻ y, ENNReal.ofReal (matSq (D' y)) := h3 D' hD'm
    _ ≤ ∫⁻ y, ENNReal.ofReal (matSq (D y)) := hD'fin

end AzimuthalParts

end AdjointDefect

end Breakdown

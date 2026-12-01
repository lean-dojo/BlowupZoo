/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Profile.StatementsSlice

/-!
# A profile is continuous in time in the norm of the gradient

An orbit must be a continuous curve in the space of a realization, whose norm on embedded fields is
`‖∇f‖_{L²}`, so the time slices of a profile must depend continuously on `s` in this norm. The main
result is `Breakdown.sliceGradientContinuous_holds`, the proposition `SliceGradientContinuous`:
`∫ ∑ᵢ ‖∂ᵢ(W(s) - W(s₀))‖² → 0` as `s → s₀`, for every similarity profile and every `s₀`.
`NavierStokes.Unforced.Profile.Orbit` passes it to `Breakdown.embeddedOrbitOfParts_holds`, and
`NavierStokes.Unforced.Torus.Main` uses it for the statement on the torus.

## Motivation

An orbit must be a continuous curve in the space of the realization, whose norm on embedded
fields is `‖∇f‖_{L²}`. So the time slices of a profile must depend continuously on `s` in
this norm. The module proves it. It serves step 1 of the chain, from a profile to an orbit
(question `unforced`). The chains space, torus, weak and cell reach the module.

## The idea

For fixed `y` the gradient `∇W(s, y)` is continuous in `s`, because the profile is smooth in
`(s, y)`. The decay of the profile gives `|∂ᵢW(s, y) - ∂ᵢW(s₀, y)|² ≤ 4C² (1 + |y|)^(-4)`,
with the same constant for all `s`, and `(1 + |y|)^(-4)` is integrable on `ℝ³`. Dominated
convergence gives `∫ |∇(W(s) - W(s₀))|² → 0` as `s → s₀`.

## Main results

* **all** `Breakdown.sliceGradientContinuous_holds`: for every similarity profile and every
  `s₀`, `∫ ∑ᵢ ‖∂ᵢ(W(s) - W(s₀))‖² → 0` as `s → s₀` (`SliceGradientContinuous`).

The other six declarations are private.

## Relations

The statement is defined in `NavierStokes.Unforced.Profile.StatementsSlice`.
`NavierStokes.Unforced.Profile.Orbit` passes the theorem to
`Breakdown.embeddedOrbitOfParts_holds`, and `NavierStokes.Unforced.Torus.Main` uses it for the
statement on the torus.

## What stays open

Nothing: the statement is proved for every similarity profile.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

private lemma slice_differentiable {W : ℝ → Space → Space}
    (hW : ContDiff ℝ ∞ (fun z : ℝ × Space => W z.1 z.2)) (s : ℝ) :
    Differentiable ℝ (W s) :=
  (contDiff_slice hW s).differentiable (by simp)

private lemma slice_fderiv_apply {W : ℝ → Space → Space}
    (hW : ContDiff ℝ ∞ (fun z : ℝ × Space => W z.1 z.2)) (s : ℝ) (y v : Space) :
    fderiv ℝ (W s) y v = fderiv ℝ (fun z : ℝ × Space => W z.1 z.2) (s, y) (0, v) := by
  have hd : DifferentiableAt ℝ (fun z : ℝ × Space => W z.1 z.2) (s, y) :=
    (hW.differentiable (by simp)) _
  have h := hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) s y)
  rw [slice_eq_comp W s, h.fderiv]
  rfl

private lemma slice_fderiv_continuous {W : ℝ → Space → Space}
    (hW : ContDiff ℝ ∞ (fun z : ℝ × Space => W z.1 z.2)) (y v : Space) :
    Continuous (fun s : ℝ => fderiv ℝ (W s) y v) := by
  have e : (fun s : ℝ => fderiv ℝ (W s) y v) =
      fun s : ℝ => fderiv ℝ (fun z : ℝ × Space => W z.1 z.2) (s, y) (0, v) :=
    funext fun s => slice_fderiv_apply hW s y v
  rw [e]
  have hc : Continuous (fun s : ℝ => fderiv ℝ (fun z : ℝ × Space => W z.1 z.2) (s, y)) :=
    (hW.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)
  exact (ContinuousLinearMap.apply ℝ Space ((0 : ℝ), v)).continuous.comp hc

private lemma slice_fderiv_diff_sq_le {W : ℝ → Space → Space} {q : ℝ → Space → ℝ} {C : ℝ}
    (h : IsSimilarityProfile W q C) (s s₀ : ℝ) (y : Space) (i : Fin 3) :
    ‖fderiv ℝ (W s - W s₀) y (unitVector i)‖ ^ 2 ≤ 4 * C ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ)) := by
  rw [fderiv_sub (slice_differentiable h.smooth s y) (slice_differentiable h.smooth s₀ y),
    sub_apply]
  have hb : ∀ t, ‖fderiv ℝ (W t) y (unitVector i)‖ ≤ C / (1 + ‖y‖) ^ 2 := by
    intro t
    have h1 := h.decay t y 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at h1
    norm_num at h1
    calc ‖fderiv ℝ (W t) y (unitVector i)‖ ≤ ‖fderiv ℝ (W t) y‖ * ‖unitVector i‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (W t) y‖ := by simp [unitVector]
      _ ≤ C / (1 + ‖y‖) ^ 2 := h1
  have hpos : 0 < 1 + ‖y‖ := by positivity
  have h2 : ‖fderiv ℝ (W s) y (unitVector i) - fderiv ℝ (W s₀) y (unitVector i)‖ ≤
      2 * (C / (1 + ‖y‖) ^ 2) := by
    calc _ ≤ ‖fderiv ℝ (W s) y (unitVector i)‖ + ‖fderiv ℝ (W s₀) y (unitVector i)‖ :=
          norm_sub_le _ _
      _ ≤ _ := by linarith [hb s, hb s₀]
  have h3 : (1 + ‖y‖) ^ (-(4 : ℝ)) = 1 / (1 + ‖y‖) ^ 4 := by
    rw [Real.rpow_neg hpos.le, one_div]
    norm_cast
  calc _ ≤ (2 * (C / (1 + ‖y‖) ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = 4 * C ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ)) := by
      rw [h3]
      field_simp
      ring

/-- For a similarity profile, `∫ ∑ᵢ ‖∂ᵢ(W(s) - W(s₀))‖² → 0` as `s → s₀`. The proof is dominated
convergence: for fixed `y` the gradient `∇W(s, y)` is continuous in `s` (`slice_fderiv_continuous`),
and the integrand is at most `12 C² (1 + ‖y‖)^(-4)`, an integrable function on `ℝ³`, by
`slice_fderiv_diff_sq_le`, where `C` is the constant of the profile. -/
theorem sliceGradientContinuous_holds : SliceGradientContinuous := by
  intro W q C h s₀
  have hW := h.smooth
  have key : ContinuousAt
      (fun s => ∫ y, ∑ i : Fin 3, ‖fderiv ℝ (W s - W s₀) y (unitVector i)‖ ^ 2) s₀ := by
    apply continuousAt_of_dominated (bound := fun y => 12 * C ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ)))
    · refine Filter.Eventually.of_forall (fun s => ?_)
      apply Continuous.aestronglyMeasurable
      have hc : Continuous (fderiv ℝ (W s - W s₀)) :=
        ((contDiff_slice hW s).sub (contDiff_slice hW s₀)).continuous_fderiv (by simp)
      exact continuous_finsetSum _ (fun i _ =>
        (((ContinuousLinearMap.apply ℝ Space (unitVector i)).continuous.comp hc).norm).pow 2)
    · refine Filter.Eventually.of_forall (fun s => Filter.Eventually.of_forall (fun y => ?_))
      rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => by positivity))]
      calc _ ≤ ∑ _i : Fin 3, 4 * C ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ)) :=
            Finset.sum_le_sum (fun i _ => slice_fderiv_diff_sq_le h s s₀ y i)
        _ = _ := by simp; ring
    · exact (integrable_one_add_norm (by simp; norm_num)).const_mul _
    · refine Filter.Eventually.of_forall (fun y => ?_)
      have e : (fun s => ∑ i : Fin 3, ‖fderiv ℝ (W s - W s₀) y (unitVector i)‖ ^ 2) =
          fun s => ∑ i : Fin 3,
            ‖fderiv ℝ (W s) y (unitVector i) - fderiv ℝ (W s₀) y (unitVector i)‖ ^ 2 := by
        funext s
        rw [fderiv_sub (slice_differentiable hW s y) (slice_differentiable hW s₀ y)]
        rfl
      rw [e]
      exact (continuous_finsetSum _ (fun i _ =>
        (((slice_fderiv_continuous hW y (unitVector i)).sub continuous_const).norm).pow 2)).continuousAt
  have h0 : (∫ y, ∑ i : Fin 3, ‖fderiv ℝ (W s₀ - W s₀) y (unitVector i)‖ ^ 2) = 0 := by
    simp
  have ht := key.tendsto
  rw [h0] at ht
  exact ht

end Breakdown

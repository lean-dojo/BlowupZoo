/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Profile.StatementsPhysical

/-!
# A profile in physical variables is continuous in time in the `L²` sense

The field `mild_of_weak` of `Breakdown.Realization` asks that the difference of the fields of a
curve at two times is square integrable and tends to zero in `L²` as the times approach each other.
`Breakdown.physicalL2_holds` proves both for the profile in physical variables `physicalField W s₀`
on `[0, T]`, `T < 1`, if `PhysicalDifference` holds. The bound
`|u(t, x) - u(t', x)| ≤ K |t - t'| / (1 + |x|)³` is squared, and `(1 + |x|)^(-6)` is integrable on
`ℝ³`. `NavierStokes.Unforced.Profile.Orbit` passes the result to `Breakdown.physicalMild_holds`.

## Motivation

The bridge from weak to mild solutions (field `mild_of_weak` of `Breakdown.Realization`) asks
for two facts on the curve of fields: the difference of the fields at two times is square
integrable, and it tends to zero in `L²` when the times approach each other. The module
proves both for the profile in physical variables. It serves step 1 of the chain, from a
profile to an orbit (question `unforced`). The chains space, torus, weak and cell reach the
module.

## The idea

The pointwise bound `|u(t, x) - u(t', x)| ≤ K |t - t'| / (1 + |x|)³` on `[0, T]` gives
`|u(t, x) - u(t', x)|² ≤ K² |t - t'|² (1 + |x|)^(-6)`, and `(1 + |x|)^(-6)` is integrable on
`ℝ³`. So the difference is square integrable and its `L²` norm is at most a constant times
`|t - t'|`. The field `u(t)` itself need not be square integrable; only differences are used.

## Main results

* **all** `Breakdown.physicalL2_holds`: if `PhysicalDifference` holds, then for every
  similarity profile, every `s₀` and every `T < 1`, with `u = physicalField W s₀`: for `t`,
  `t'` in `[0, T]` the function `‖u(t) - u(t')‖²` is integrable, and
  `∫ ‖u(t) - u(t₀)‖² → 0` as `t → t₀` in `[0, T]` (`PhysicalL2`).

The other three declarations are private.

## Relations

The statements are defined in `NavierStokes.Unforced.Profile.StatementsPhysical`, and the
hypothesis is proved in `NavierStokes.Unforced.Profile.Difference`.
`NavierStokes.Unforced.Profile.Orbit` passes the theorem to `Breakdown.physicalMild_holds`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.Profile.Orbit` supplies the hypothesis.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

private lemma integrable_one_add_norm_rpow_neg_six :
    Integrable (fun x : Space => (1 + ‖x‖) ^ (-(6:ℝ))) := by
  apply integrable_one_add_norm
  rw [finrank_euclideanSpace, Fintype.card_fin]
  norm_num

private lemma sq_norm_le_of_le {a b : ℝ} (x : Space) (K : ℝ) {u : Space}
    (h : ‖u‖ ≤ K * |a - b| / (1 + ‖x‖) ^ 3) :
    ‖u‖ ^ 2 ≤ (K * |a - b|) ^ 2 * (1 + ‖x‖) ^ (-(6:ℝ)) := by
  have hx : 0 < 1 + ‖x‖ := by positivity
  have e : (1 + ‖x‖) ^ (-(6:ℝ)) = 1 / ((1 + ‖x‖) ^ 3) ^ 2 := by
    rw [Real.rpow_neg hx.le, show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    ring
  calc ‖u‖ ^ 2 ≤ (K * |a - b| / (1 + ‖x‖) ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by rw [e, div_pow]; ring

/-- If `PhysicalDifference` holds, the physical field `u = physicalField W s₀` of a similarity
profile is continuous in `L²` differences on `[0, T]`, `T < 1`. That is, for `t`, `t'` in `[0, T]`
the function `‖u(t) - u(t')‖²` is integrable, and `∫ ‖u(t) - u(t₀)‖² → 0` as `t → t₀` in `[0, T]`
(`PhysicalL2`). `PhysicalDifference` gives `K` with `‖u(t, x) - u(t', x)‖ ≤ K |t - t'| / (1 + ‖x‖)³`
for `t`, `t'` in `[0, T]` and all `x`. -/
theorem physicalL2_holds (hdiff : PhysicalDifference) : PhysicalL2 := by
  intro W q C h s₀ T hT
  obtain ⟨K, hK⟩ := hdiff W q C h s₀ T hT
  have hint : ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T,
      Integrable (fun x => ‖physicalField W s₀ t x - physicalField W s₀ t' x‖ ^ 2) := by
    intro t ht t' ht'
    refine (integrable_one_add_norm_rpow_neg_six.const_mul ((K * |t - t'|) ^ 2)).mono' ?_ ?_
    · exact (((physicalField_continuous h.smooth s₀ t).sub
        (physicalField_continuous h.smooth s₀ t')).norm.pow 2).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact sq_norm_le_of_le x K (hK t ht t' ht' x)
  refine ⟨hint, fun t₀ ht₀ => ?_⟩
  have hg : Filter.Tendsto (fun t => (K * |t - t₀|) ^ 2 * ∫ x : Space, (1 + ‖x‖) ^ (-(6:ℝ)))
      (nhdsWithin t₀ (Icc 0 T)) (nhds 0) := by
    have hc : Continuous (fun t : ℝ => (K * |t - t₀|) ^ 2 * ∫ x : Space, (1 + ‖x‖) ^ (-(6:ℝ))) := by
      fun_prop
    have h0 := hc.tendsto t₀
    simp only [sub_self, abs_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · exact Filter.Eventually.of_forall (fun t => integral_nonneg (fun x => by positivity))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← integral_const_mul]
    exact integral_mono (hint t ht t₀ ht₀) (integrable_one_add_norm_rpow_neg_six.const_mul _)
      (fun x => sq_norm_le_of_le x K (hK t ht t₀ ht₀ x))

end Breakdown

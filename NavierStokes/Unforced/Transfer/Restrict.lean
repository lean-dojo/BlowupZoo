/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Transfer.StatementsLocal

/-!
# The Duhamel formula under restriction, concatenation and shift of the time interval

Mild solutions of a frame are restarted, glued and translated in time, so the Duhamel formula from
`a` to `t` has to pass through these three operations. For a continuous `u` and `a ≤ m ≤ t`,
`Breakdown.restrict` gives the formula from `m` to `t` if it holds from `a` to `m` and from `a` to
`t`, and `Breakdown.concat` gives it from `a` to `t` if it holds from `a` to `m` and from `m` to
`t`. `Breakdown.shift` translates the time variable. `NavierStokes.Unforced.Transfer.Exports` passes
them to `Breakdown.unique_of` and `Breakdown.glue_of`.

## Motivation

Mild solutions are glued, restarted and translated in time throughout the transfer argument
(question `unforced`). This module proves that the Duhamel formula behaves well under these
three operations. It serves the transfer theorem and the gluing on the torus.

## The idea

`VarConst u a t` says that `u t` is the free evolution of `u a` plus the Duhamel integral
from `a` to `t`. Let `a ≤ m ≤ t`. The semigroup property of the heat flow and the rule
`G s (K τ (u, v)) = K (s + τ) (u, v)` show that the free evolution of `u m` for the time
`t - m` is the free evolution of `u a` plus the integral from `a` to `m` with the kernel at
`t - s`. So the formula from `a` to `t` splits into the formula from `a` to `m` and the one
from `m` to `t`, in both directions. A shift of the time variable is a change of variables
in the integral.

## Main results

* **all** `Breakdown.restrict`: the proposition `RestrictStatement`: for every frame, if
  `a ≤ m ≤ t` and the Duhamel formula holds from `a` to `m` and from `a` to `t`, it holds
  from `m` to `t`.
* **all** `Breakdown.concat`: the proposition `ConcatStatement`: if it holds from `a` to `m`
  and from `m` to `t`, it holds from `a` to `t`.
* **all** `Breakdown.shift`: the proposition `ShiftStatement`: the formula for `u` from `a` to
  `t` is equivalent to the formula for `s ↦ u (s + c)` from `a - c` to `t - c`.

The module has one private lemma, the identity for the free evolution described above.

## Relations

The statements are defined in `NavierStokes.Unforced.Transfer.StatementsLocal`.
`Breakdown.unique_of` uses `restrict`, `Breakdown.glue_of` uses `concat` and `shift`, and
`NavierStokes.Unforced.Torus.Main` passes all three to the gluing on the torus.
`NavierStokes.Unforced.FracCert.SmoothMomentStep` uses `restrict`.

## What stays open

Nothing: the three statements are proved for every frame, without hypotheses.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma varConst_free_step (H : HeatBilinear X) (u : ℝ → X) {a m t : ℝ} (ham : a ≤ m) (hmt : m ≤ t)
    (hm : H.VarConst u a m) :
    IntervalIntegrable (fun s => H.K (t - s) (u s) (u s)) volume a m ∧
      H.G (t - m) (u m) = H.G (t - a) (u a) + ∫ s in a..m, H.K (t - s) (u s) (u s) := by
  obtain ⟨hi, he⟩ := hm
  have heq : EqOn (fun s => H.G (t - m) (H.K (m - s) (u s) (u s)))
      (fun s => H.K (t - s) (u s) (u s)) (Ioo a m) := by
    intro s hs
    simp only
    rw [H.K_shift _ _ (sub_nonneg.2 hmt) (sub_pos.2 hs.2), sub_add_sub_cancel]
  have hG : IntervalIntegrable (fun s => H.G (t - m) (H.K (m - s) (u s) (u s))) volume a m :=
    ⟨(H.G (t - m)).integrable_comp hi.1, (H.G (t - m)).integrable_comp hi.2⟩
  refine ⟨hG.congr_uIoo (by rw [uIoo_of_le ham]; exact heq), ?_⟩
  rw [he, map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hi,
    intervalIntegral.integral_congr_Ioo_of_le ham heq, ← ContinuousLinearMap.comp_apply,
    ← H.G_add _ _ (sub_nonneg.2 hmt) (sub_nonneg.2 ham), sub_add_sub_cancel]

/-- For a frame `H`, `a ≤ m ≤ t` and `u` continuous on `[a, t]`, the Duhamel formula from `a` to `m`
and from `a` to `t` gives the formula from `m` to `t`. That is, `H.VarConst u a m` and
`H.VarConst u a t` imply `H.VarConst u m t`, where `H.VarConst u a t` says that `u t = H.G (t - a)
(u a) + ∫ s in a..t, H.K (t - s) (u s) (u s)` with an integrable integrand. This is the proposition
`RestrictStatement`. -/
theorem restrict : RestrictStatement := by
  intro X _ _ _ H u a m t ham hmt _ hm hat
  have hB : IntervalIntegrable (fun s => H.K (t - s) (u s) (u s)) volume m t :=
    hat.1.mono_set (by
      rw [uIcc_of_le hmt, uIcc_of_le (ham.trans hmt)]
      exact Icc_subset_Icc_left ham)
  obtain ⟨hA, hfs⟩ := varConst_free_step H u ham hmt hm
  refine ⟨hB, ?_⟩
  rw [hat.2, hfs, add_assoc, intervalIntegral.integral_add_adjacent_intervals hA hB]

/-- For a frame `H`, `a ≤ m ≤ t` and `u` continuous on `[a, t]`, the Duhamel formula from `a` to `m`
and from `m` to `t` gives the formula from `a` to `t`. That is, `H.VarConst u a m` and
`H.VarConst u m t` imply `H.VarConst u a t`, where `H.VarConst u a t` says that `u t = H.G (t - a)
(u a) + ∫ s in a..t, H.K (t - s) (u s) (u s)` with an integrable integrand. This is the proposition
`ConcatStatement`. -/
theorem concat : ConcatStatement := by
  intro X _ _ _ H u a m t ham hmt _ hm hmt'
  obtain ⟨hA, hfs⟩ := varConst_free_step H u ham hmt hm
  refine ⟨hA.trans hmt'.1, ?_⟩
  rw [hmt'.2, hfs, add_assoc, intervalIntegral.integral_add_adjacent_intervals hA hmt'.1]

/-- For a frame `H`, the Duhamel formula for `u` from `a` to `t` is equivalent to the formula for
`s ↦ u (s + c)` from `a - c` to `t - c`. That is, `H.VarConst u a t ↔ H.VarConst (fun s => u (s +
c)) (a - c) (t - c)` for all `u`, `a`, `t`, `c`. This is the proposition `ShiftStatement`. -/
theorem shift : ShiftStatement := by
  intro X _ _ _ H u a t c
  have hf : (fun s => H.K (t - c - s) (u (s + c)) (u (s + c))) =
      fun s => (fun r => H.K (t - r) (u r) (u r)) (s + c) := by
    funext s
    rw [sub_sub, add_comm c s]
  unfold HeatBilinear.VarConst
  rw [hf, intervalIntegral.integral_comp_add_right (fun r => H.K (t - r) (u r) (u r)) c]
  simp only [sub_add_cancel, sub_sub_sub_cancel_right]
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ Iff.rfl
  · simpa using h.comp_add_right c
  · simpa using h.comp_add_right (-c)

end Breakdown

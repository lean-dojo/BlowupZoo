/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Periodic.Periodize.Parabolic
import NavierStokes.Robustness.Rescaling
import NavierStokes.Robustness.Theorem
import Questions.NavierStokes

/-!
# The parabolic zoom at the singular point: the residual is below every power of the scale

## Motivation

How large is the force that the zooms of the forced blowup at its singular point need? This is
a part of the questions `force` and `unforced` (both from Hou's second question; thought
experiment `no-force`). The thought experiment "remove the force" says that near the singular
point the force of the forced Navier–Stokes blowup is a flat remainder. The module makes the
statement quantitative in the variables of the parabolic rescaling: the zoomed flows solve the
equations with a force that is below every power of the zoom factor on the unit cylinder before
the singular time.

## The idea

For `l > 0` the fields

`u_l (t, x) = l u (1 + l² (t - 1), l x)`, `p_l (t, x) = l² p (1 + l² (t - 1), l x)`

solve the Navier–Stokes equations at the same viscosity with the force
`l³ f (1 + l² (t - 1), l x)`. For a small `l` they are a zoom: the times `0 ≤ t < 1` are the
last `l²` before the singular time, and the unit ball is the ball of radius `l` around the
singular point. The statements are for the flows of Theorem 1.1 with two further properties of
the constructed flow. The force is flat at the singular point; so on that ball it is below
every power of `l`, and the factor `l³` is at most one. And the velocity at the origin is
`j (1 - t)^(-(1/2 + h)) e_z` near the singular time; the zoom keeps the exponent and multiplies
the amplitude by `l^(-2h)`, which tends to infinity as `l → 0`.

In Lean the zoomed fields are `NavierStokesR3.ParabolicScaling.velocity l u` and
`NavierStokesR3.ParabolicScaling.pressure l p` (extended by zero where the time
`1 + l² (t - 1)` is negative). The library uses them with `l > 1`
(`NavierStokesR3.breakdown_not_rigid`). The two further properties are the fields
`force_flat` and `origin` of `NavierStokesR3.RefinedProperties`.

## Main results

All in the namespace `NavierStokes.Experiments.Zoom`.

* **general lemma** `NavierStokes.Experiments.Zoom.residual_zoom`: for every viscosity, all fields,
  every real `l` and every time `t` with `1 + l² (t - 1) > 0`, the residual of the pair `(u_l, p_l)`
  at `(t, x)` is `l³` times the residual of `(u, p)` at `(1 + l² (t - 1), l x)`.
* **family** `NavierStokes.Experiments.Zoom.exists_residual_zoom_le`: for every flow with the
  properties of Theorem 1.1, at any real viscosity, and `NavierStokesR3.RefinedProperties`, and
  every `m`, there is `l₀ > 0`, depending on `m`, such that for every `0 < l ≤ l₀` the residual
  of `(u_l, p_l)` has norm at most `l ^ m` at every point `(t, x)` with `0 ≤ t < 1` and
  `‖x‖ ≤ 1`. So on the unit cylinder before the singular time the residual of the zoomed flows
  is smaller than every power of the scale.
* **family** `NavierStokes.Experiments.Zoom.exists_zoom_origin`: for every velocity with
  `RefinedProperties` there are `0 < h ≤ 1/1000`, `j > 0` and `l₀ > 0` with
  `u_l (t, 0) = l^(-2h) j (1 - t)^(-(1/2 + h)) e_z` for `0 < l ≤ l₀` and `0 ≤ t < 1`. So at
  every fixed time the speed of the zoomed flows at the origin tends to infinity as `l → 0`:
  the parabolic zoom does not keep the flow bounded (the blowup is faster than the self-similar
  rate).
* **construction** `NavierStokes.Experiments.Zoom.exists_flow_zoom`: for every `ν > 0` there is
  a flow of Theorem 1.1 with both properties. The witness is the flow of
  `NavierStokesR3.breakdown_refined`.

## Relations

* Used from the earlier folders: the zoomed fields
  (`NavierStokes/R3/Scaling/Parabolic/Definitions.lean`) and
  `NavierStokesR3.ParabolicScaling.velocity_origin_half`
  (`NavierStokes/Robustness/Rescaling.lean`); `NavierStokes.FlatAt.exists_norm_le` (a smooth
  function that is flat at a point is below every power of the distance to it), for the field
  `force_flat` of `NavierStokesR3.RefinedProperties`;
  `NavierStokes.PeriodicLocalization.residual_viscosity_congr` (the residual is local);
  `NavierStokesR3.breakdown_refined`.
* `exists_residual_zoom_le` is `residual_zoom` with the flatness of the force.
  `NavierStokesR3.RefinedProperties.force_origin_le` is the same use of
  `NavierStokes.FlatAt.exists_norm_le` at the origin, without the zoom.
* `exists_zoom_origin` is `NavierStokesR3.ParabolicScaling.velocity_origin_half` for small `l`,
  where its condition on the time holds on the whole interval `0 ≤ t < 1`.
* `exists_flow_zoom` is `exists_residual_zoom_le` and `exists_zoom_origin` for the flow of
  `NavierStokesR3.breakdown_refined`.
* Used later: no module imports this one. The module docstrings of
  `NavierStokes/SelfSimilar/Zoom.lean`, `NavierStokes/SelfSimilar/NotSelfSimilar.lean` and
  `NavierStokes/SelfSimilar/Residual.lean` compare their statements with `exists_zoom_origin`
  and `residual_zoom`.

## What stays open

The bound of `exists_residual_zoom_le` is a consequence of the flatness of the force at the
singular point (`force_flat`) and of the scaling of the equations; it is elementary. It bounds
the residual of the zoomed flows, not their distance to a solution of the unforced equations,
and it does not say that the force vanishes near the singular point (for the stage fields with a
gapped cutoff schedule it does not: `NavierStokesR3.breakdown_quantitative`). Only the supremum
of the residual on the cylinder is bounded here, not its derivatives. No limit of the zoomed
flows is taken, and by `exists_zoom_origin` the parabolic zoom has no bounded limit at the axis.
Nothing is proved about an unforced flow.

## Implementation notes

`residual_zoom` is the lemma `pull_residual` of `NavierStokes.Periodic.Periodize.Parabolic`
together with the locality of the residual, which removes the extension by zero.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; Section 10: the force as the residual of the constructed fields.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.Experiments.Zoom

open NavierStokesR3 NavierStokesR3.ProblemStatement
open NavierStokesR3.ParabolicScaling (clock)

open NavierStokesR3.ParabolicScaling (pull_residual)

/-- **The equations under the parabolic zoom.** For every viscosity `ν`, all fields `u`, `p`,
every real `l` and every time `t` with `clock l t = 1 + l² (t - 1) > 0`: the residual of the
pair `(ParabolicScaling.velocity l u, ParabolicScaling.pressure l p)` at `(t, x)` is `l³` times
the residual of `(u, p)` at `(clock l t, l x)`.

Why it matters: the zoomed pair solves the equations with the force `l³ f (clock l t, l x)`, so
a bound for the force near the singular point is a bound for the residual of the zoom.
Proof idea: the scaling of the equations (the lemma `pull_residual`), and the locality of the
residual, which removes the extension of the fields by zero at negative times. -/
theorem residual_zoom (ν l : ℝ) (u : VelocityField) (p : PressureField) {t : ℝ}
    (ht : 0 < clock l t) (x : ℝ^3) :
    navierStokesResidual ν (ParabolicScaling.velocity l u) (ParabolicScaling.pressure l p) t x =
      l ^ 3 • navierStokesResidual ν u p (clock l t) (l • x) := by
  rw [ParabolicScaling.velocity, ParabolicScaling.pressure, pull_residual]
  congr 1
  exact PeriodicLocalization.residual_viscosity_congr ν (z := (clock l t, l • x))
    (ParabolicScaling.zeroBefore_eventuallyEq_of_pos u ht)
    (ParabolicScaling.zeroBefore_eventuallyEq_of_pos p ht)

/-- **The residual of the zoomed flows is below every power of the scale.** For every flow with
the properties of Theorem 1.1 at viscosity `ν` and `RefinedProperties`, and every `m`: there is
`l₀ > 0`, depending on `m`, such that for every `0 < l ≤ l₀` and every point `(t, x)` with
`0 ≤ t < 1` and `‖x‖ ≤ 1`, the residual of the pair
`(ParabolicScaling.velocity l u, ParabolicScaling.pressure l p)` at `(t, x)` has norm at most
`l ^ m`. Only the residual is bounded, not its derivatives, and no solution of the unforced
equations near the zoomed flows is given.

Why it matters: in the variables of the zoom the force of the blowup is smaller than every
power of the scale, so near the singular point the flow is forced only by a flat remainder.
Proof idea: the residual of the zoomed pair at `(t, x)` is `l³` times the force at a point
within `l` of the singular point (`residual_zoom`), and the force is flat there
(`FlatAt.exists_norm_le`). -/
@[answers force unforced : family]
theorem exists_residual_zoom_le {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}
    (hc : CandidateProperties ν u p f K) (r : RefinedProperties u p f) (m : ℕ) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ → ∀ (t : ℝ) (x : ℝ^3), 0 ≤ t → t < 1 → ‖x‖ ≤ 1 →
      ‖navierStokesResidual ν (ParabolicScaling.velocity l u) (ParabolicScaling.pressure l p)
        t x‖ ≤ l ^ m := by
  -- the force is flat at the singular point: on a ball of radius `ρ` around it,
  -- `‖f z‖ ≤ ‖z - (1, 0)‖ ^ m / m!`
  obtain ⟨ρ, hρ, -, hball⟩ := r.force_flat.exists_norm_le one_pos hc.force_smooth.contDiffOn m
  refine ⟨min (ρ / 2) (1 / 2), lt_min (half_pos hρ) (by norm_num),
    fun l hl hle t x ht0 ht1 hx ↦ ?_⟩
  have hlρ : l ≤ ρ / 2 := hle.trans (min_le_left _ _)
  have hl1 : l ≤ 1 / 2 := hle.trans (min_le_right _ _)
  have hl2 : l ^ 2 ≤ l := by nlinarith
  -- the point `(clock l t, l x)` is within `l` of the singular point, at a time of `(0, 1)`
  have hclock : clock l t = 1 + l ^ 2 * (t - 1) := by
    unfold clock
    ring
  have hc1 : clock l t < 1 := by
    rw [hclock]
    nlinarith [mul_pos hl hl]
  have hc0 : 0 < clock l t := by
    rw [hclock]
    nlinarith [sq_nonneg l]
  have hdist : ‖((clock l t, l • x) : SpaceTime) - ((1 : ℝ), (0 : ℝ^3))‖ ≤ l := by
    rw [Prod.mk_sub_mk, sub_zero, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [hclock, add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg l),
        abs_of_nonpos (by linarith)]
      nlinarith [sq_nonneg l]
    · rw [norm_smul, Real.norm_of_nonneg hl.le]
      nlinarith
  have hmem : ((clock l t, l • x) : SpaceTime) ∈ Metric.ball ((1 : ℝ), (0 : ℝ^3)) ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  -- so the force at that point has norm at most `l ^ m`
  have hf : ‖f (clock l t, l • x)‖ ≤ l ^ m := by
    have h1 := hball _ hmem
    have hfac : (1 : ℝ) ≤ m.factorial := by exact_mod_cast m.factorial_pos
    calc
      ‖f (clock l t, l • x)‖
          ≤ ‖((clock l t, l • x) : SpaceTime) - ((1 : ℝ), (0 : ℝ^3))‖ ^ m / m.factorial := h1
      _ ≤ ‖((clock l t, l • x) : SpaceTime) - ((1 : ℝ), (0 : ℝ^3))‖ ^ m :=
        div_le_self (by positivity) hfac
      _ ≤ l ^ m := pow_le_pow_left₀ (norm_nonneg _) hdist m
  -- the residual of the zoomed pair is `l³` times the force at that point, and `l³ ≤ 1`
  rw [residual_zoom ν l u p hc0 x, hc.navier_stokes _ ⟨hc0, hc1⟩, norm_smul, Real.norm_eq_abs,
    abs_of_pos (pow_pos hl 3)]
  have hl3 : l ^ 3 ≤ 1 := pow_le_one₀ hl.le (by linarith)
  calc
    l ^ 3 * ‖f (clock l t, l • x)‖ ≤ 1 * l ^ m :=
      mul_le_mul hl3 hf (norm_nonneg _) zero_le_one
    _ = l ^ m := one_mul _

/-- **The zoomed velocity at the axis.** For every flow with `RefinedProperties` there are
`0 < h ≤ 1/1000`, `j > 0` and `l₀ > 0` such that for every `0 < l ≤ l₀` and every `0 ≤ t < 1` the
velocity `ParabolicScaling.velocity l u` at the origin is `l^(-2h) j (1 - t)^(-(1/2 + h)) e_z`.
The factor `l^(-2h)` tends to infinity as `l → 0`. This is
`ParabolicScaling.velocity_origin_half` for small `l`, where its condition on the time holds on
the whole interval `0 ≤ t < 1`.

Why it matters: the parabolic zoom does not keep the flow bounded, so it has no bounded limit:
the blowup is faster than the rate of the scaling of the equations.
Proof idea: the field `origin` of `RefinedProperties` gives the velocity at the origin at the
times `T < t < 1`. For `l² ≤ (1 - max T 0) / 2` the zoom reads the velocity only at such
times. -/
theorem exists_zoom_origin {u f : VelocityField} {p : PressureField}
    (r : RefinedProperties u p f) :
    ∃ h j : ℝ, 0 < h ∧ h ≤ 1 / 1000 ∧ 0 < j ∧ ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ →
      ∀ t : ℝ, 0 ≤ t → t < 1 →
        ParabolicScaling.velocity l u (t, 0) = (l ^ (-(2 * h)) * j * (1 - t) ^ (-(1 / 2 + h))) •
          NavierStokes.ProblemStatement.coordinateVector 2 := by
  obtain ⟨h, j, hh, hh', hj, T, hT, ho⟩ := r.origin
  have hT' : max T 0 < 1 := max_lt hT one_pos
  refine ⟨h, j, hh, hh', hj, Real.sqrt ((1 - max T 0) / 2), Real.sqrt_pos.2 (by linarith),
    fun l hl hle t ht0 ht1 ↦ ?_⟩
  have hsq : l ^ 2 ≤ (1 - max T 0) / 2 := by
    have h1 := pow_le_pow_left₀ hl.le hle 2
    rwa [Real.sq_sqrt (by linarith)] at h1
  refine ParabolicScaling.velocity_origin_half hl ho ?_ ht1
  have h2 : 2 ≤ (1 - max T 0) / l ^ 2 := by
    rw [le_div_iff₀ (pow_pos hl 2)]
    linarith
  linarith

/-- **Existence.** For every viscosity `ν > 0` there is a flow with the properties of Theorem 1.1
whose zoomed flows have, for every `m`, residuals of norm at most `l ^ m` on the cylinder
`0 ≤ t < 1`, `‖x‖ ≤ 1` for all small `l > 0`, and whose zoomed velocity at the origin is
`l^(-2h) j (1 - t)^(-(1/2 + h)) e_z` for all small `l > 0`, with `0 < h ≤ 1/1000` and `j > 0`. The
proof takes a witness of `NavierStokesR3.breakdown_refined`; the statement is existential. Its
bounds are about the residual of the chosen velocity and pressure at times before one, so they
do not depend on the values of the force after time one.

Why it matters: the hypotheses of `exists_residual_zoom_le` and `exists_zoom_origin` hold for a
flow at every viscosity `ν > 0`, so the two statements are not empty.
Proof idea: the flow of `breakdown_refined` has `RefinedProperties`. -/
theorem exists_flow_zoom (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      CandidateProperties ν u p f K ∧
      (∀ m : ℕ, ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ → ∀ (t : ℝ) (x : ℝ^3), 0 ≤ t →
        t < 1 → ‖x‖ ≤ 1 →
        ‖navierStokesResidual ν (ParabolicScaling.velocity l u) (ParabolicScaling.pressure l p)
          t x‖ ≤ l ^ m) ∧
      ∃ h j : ℝ, 0 < h ∧ h ≤ 1 / 1000 ∧ 0 < j ∧ ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ →
        ∀ t : ℝ, 0 ≤ t → t < 1 →
          ParabolicScaling.velocity l u (t, 0) =
            (l ^ (-(2 * h)) * j * (1 - t) ^ (-(1 / 2 + h))) •
              NavierStokes.ProblemStatement.coordinateVector 2 := by
  obtain ⟨u, p, f, K, hc, -, r⟩ := breakdown_refined ν hν
  exact ⟨u, p, f, K, hc, fun m ↦ exists_residual_zoom_le hc r m, exists_zoom_origin r⟩

end NavierStokes.Experiments.Zoom

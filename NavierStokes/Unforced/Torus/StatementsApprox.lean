/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsCutoff
public import NavierStokes.Unforced.Profile.StatementsSlice

/-!
# The approximate solution on the torus: the self-similar solution cut off near the centre

A profile gives a self-similar solution on `ℝ³`, which is not periodic, so on the torus we cut it
off around the centre of the cell: a bump equals one within distance `1/16` and vanishes beyond
`1/8`. The cut-off field is `Breakdown.Periodic.approxField`, with a correction that keeps it
divergence free, and `Breakdown.Periodic.approxResidual` is `∂ₜu + (u·∇)u - Δu + ∇p` for the cut-off
pair. Three propositions state that the self-similar pair solves the equations and what the cut-off
pair satisfies. `NavierStokes.Unforced.Torus.SelfSimilar`, `NavierStokes.Unforced.Torus.ApproxField`
and `NavierStokes.Unforced.Torus.Residual` prove them.

## Motivation

A profile gives a self-similar solution on `ℝ³`, which is not periodic. Which periodic field
replaces it on the torus, and by how much does it fail to solve the equations? This module
defines the field and states its properties (question `unforced`), for the chain `torus`.

## The idea

For a profile `W` with pressure `q` and a final time `T > 0`, the self-similar solution is
`(T - t)^(-1/2) W(s, (x - center)/√(T - t))` with `s = -log ((T - t)/T)`; it concentrates at
the centre `(1/2, 1/2, 1/2)` of the cell. It is multiplied by a bump that equals one on the ball
of radius `1/16` and vanishes outside the ball of radius `1/8` around the centre. To keep the
field divergence free, the term `∇χ × A` is added, where `A` is a vector potential of the
solution (`cutoffField`). The pressure is cut off after a constant, its value at an anchor
point, is subtracted. The residual is the left side of the Navier–Stokes equations applied to
the cut-off pair. The last statement says that it is supported in the shell between the two
radii and is bounded there by a multiple of `(T - t)^(-1/2)`.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions.

* **definition** `Breakdown.Periodic.center`, `Breakdown.Periodic.centralRadius`,
  `Breakdown.Periodic.centralCut`: the centre of the cell, the radius `1/4`, and the bump with
  inner radius `1/16` and outer radius `1/8`.
* **definition** `Breakdown.Periodic.selfSimilar`, `Breakdown.Periodic.selfSimilarPressure`:
  the self-similar solution and its pressure in the variables `(t, x)`.
* **definition** `Breakdown.Periodic.approxField`, `Breakdown.Periodic.approxPressure`,
  `Breakdown.Periodic.approxResidual`: the cut-off field, the cut-off pressure and the residual
  `∂ₜu + (u·∇)u - Δu + ∇p` of the pair.
* **definition** `Breakdown.Periodic.SelfSimilarSolves`: for every profile and every `T > 0`
  the self-similar pair is smooth for `t < T`, divergence free, and solves the equations.
* **definition** `Breakdown.Periodic.ApproxFieldProperties`: the cut-off pair is smooth for
  `t < T`, the field is divergence free, both vanish at distance at least `1/8` from the centre,
  and the field equals the self-similar solution at distance at most `1/16`.
* **definition** `Breakdown.Periodic.ApproxResidualBound`: for every profile there is `K` such
  that for `0 < T ≤ 1` and `0 ≤ t < T` the residual is at most `K (T - t)^(-1/2)` and vanishes
  outside the shell `1/16 ≤ |x - center| ≤ 1/8`.

And three further definitions: the bump itself, the self-similar time and the anchor point of
the pressure.

* **general lemma** `Breakdown.Periodic.center_coord`, `Breakdown.Periodic.centralCut_contDiff`,
  `Breakdown.Periodic.centralCut_norm_le`, `Breakdown.Periodic.centralCut_support`,
  `Breakdown.Periodic.dist_dil` and 1 more, in the last section of the file: basic facts that
  several modules use. Each has its own docstring.

## Relations

The module uses `Breakdown.Periodic.cutoffField` of
`NavierStokes.Unforced.Torus.StatementsCutoff` and `Breakdown.IsSimilarityProfile` of
`NavierStokes.Unforced.Profile.StatementsSlice`. The three propositions are proved in
`NavierStokes.Unforced.Torus.SelfSimilar`, `NavierStokes.Unforced.Torus.ApproxField` and
`NavierStokes.Unforced.Torus.Residual`. `NavierStokes.Unforced.Torus.StatementsApproxSteps`
cuts the field into pieces.

## What stays open

Apart from the basic lemmas of its last section, the module proves nothing. The statements are about
every profile in the sense of `Breakdown.IsSimilarityProfile`; that a profile exists is the
hypothesis of the chain. -/

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

def center : Space := ∑ i, (1 / 2 : ℝ) • unitVector i

def centralRadius : ℝ := 1 / 4

def centralBump : ContDiffBump center where
  rIn := centralRadius / 4
  rOut := centralRadius / 2
  rIn_pos := by norm_num [centralRadius]
  rIn_lt_rOut := by norm_num [centralRadius]

def centralCut (x : Space) : ℝ := centralBump x

def similarityTime (T t : ℝ) : ℝ := -Real.log ((T - t) / T)

def selfSimilar (W : ℝ → Space → Space) (T t : ℝ) (x : Space) : Space :=
  (T - t) ^ (-(1 / 2 : ℝ)) • W (similarityTime T t) ((T - t) ^ (-(1 / 2 : ℝ)) • (x - center))

def selfSimilarPressure (q : ℝ → Space → ℝ) (T t : ℝ) (x : Space) : ℝ :=
  (T - t)⁻¹ * q (similarityTime T t) ((T - t) ^ (-(1 / 2 : ℝ)) • (x - center))

def pressureAnchor : Space := center + ((3 / 8 : ℝ) * centralRadius) • unitVector 0

def approxField (W : ℝ → Space → Space) (T t : ℝ) (x : Space) : Space :=
  cutoffField centralCut center (selfSimilar W T t) x

def approxPressure (q : ℝ → Space → ℝ) (T t : ℝ) (x : Space) : ℝ :=
  centralCut x * (selfSimilarPressure q T t x - selfSimilarPressure q T t pressureAnchor)

def approxResidual (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (T t : ℝ) (x : Space) : Space :=
  deriv (fun τ => approxField W T τ x) t + advectionAt (approxField W T t) x
    - sumSecondPartialsAt (approxField W T t) x + gradientAt (approxPressure q T t) x

/-- The proposition that for every profile `W`, `q` and every `T > 0` the self-similar pair solves
the Navier–Stokes equations for `t < T`. That is, `selfSimilar W T` and `selfSimilarPressure q T`
are smooth on `(-∞, T) × ℝ³`, the field is divergence free, and `∂ₜu + (u·∇)u - Δu + ∇p = 0` for
this pair at every point with `t < T`. A profile is a pair with `IsSimilarityProfile W q C` for some
`C`. -/
def SelfSimilarSolves : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C T : ℝ), IsSimilarityProfile W q C → 0 < T →
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => selfSimilar W T z.1 z.2) (Iio T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => selfSimilarPressure q T z.1 z.2) (Iio T ×ˢ univ) ∧
    ∀ t < T, ∀ x, divergenceAt (selfSimilar W T t) x = 0 ∧
      deriv (fun τ => selfSimilar W T τ x) t + advectionAt (selfSimilar W T t) x
        - sumSecondPartialsAt (selfSimilar W T t) x + gradientAt (selfSimilarPressure q T t) x = 0

/-- The proposition that the cut-off pair `approxField W T`, `approxPressure q T` of every profile
`W`, `q` is smooth for `t < T`, for every `T > 0`. For `t < T` the field is divergence free, both
vanish where `dist x center ≥ 1/8`, and `approxField W T t x = selfSimilar W T t x` where
`dist x center ≤ 1/16`. A profile is a pair with `IsSimilarityProfile W q C` for some `C`. -/
def ApproxFieldProperties : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C T : ℝ), IsSimilarityProfile W q C → 0 < T →
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => approxField W T z.1 z.2) (Iio T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => approxPressure q T z.1 z.2) (Iio T ×ˢ univ) ∧
    ∀ t < T, ∀ x, divergenceAt (approxField W T t) x = 0 ∧
      (centralRadius / 2 ≤ dist x center → approxField W T t x = 0 ∧ approxPressure q T t x = 0) ∧
      (dist x center ≤ centralRadius / 4 → approxField W T t x = selfSimilar W T t x)

/-- The proposition that for every profile `W`, `q` there is `K` with
`‖approxResidual W q T t x‖ ≤ K (T - t)^(-1/2)` for `0 < T ≤ 1`, `0 ≤ t < T` and all `x`. For these
`T` and `t` the residual vanishes outside the shell `1/16 ≤ dist x center ≤ 1/8`. A profile is a
pair with `IsSimilarityProfile W q C` for some `C`. -/
def ApproxResidualBound : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C : ℝ), IsSimilarityProfile W q C →
    ∃ K : ℝ, ∀ T t : ℝ, 0 < T → T ≤ 1 → 0 ≤ t → t < T → ∀ x,
      ‖approxResidual W q T t x‖ ≤ K * (T - t) ^ (-(1 / 2 : ℝ)) ∧
      (approxResidual W q T t x ≠ 0 → centralRadius / 4 ≤ dist x center ∧ dist x center ≤ centralRadius / 2)

end Breakdown.Periodic

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Periodic

section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff

/-- The cutoff function `centralCut` on `ℝ³` is smooth. -/
theorem centralCut_contDiff : ContDiff ℝ ∞ centralCut := centralBump.contDiff

/-- For every `x` in `ℝ³`, `‖centralCut x‖ ≤ 1`. The values of the bump function lie between
zero and one. -/
theorem centralCut_norm_le (x : Space) : ‖Periodic.centralCut x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  have h0 : 0 ≤ Periodic.centralCut x := centralBump.nonneg' x
  have h1 : Periodic.centralCut x ≤ 1 := centralBump.le_one
  exact ⟨by linarith, h1⟩

/-- The cutoff function `centralCut` on `ℝ³` has compact support. -/
theorem centralCut_support : HasCompactSupport centralCut := centralBump.hasCompactSupport

/-- Let `a` and `b` in `ℝ³` satisfy `1 / 16 ≤ ‖a‖`, `1 / 16 ≤ ‖b‖` and `0 ≤ inner ℝ a b`. Then
every point `z` of the segment from `center + a` to `center + b` satisfies
`1 / 32 ≤ dist z center`. With `z - center = (1 - θ) • a + θ • b`, the square of the norm is
at least `((1 - θ) ^ 2 + θ ^ 2) / 256`. -/
theorem segment_far {a b : Space} (ha : 1 / 16 ≤ ‖a‖) (hb : 1 / 16 ≤ ‖b‖)
    (hab : 0 ≤ inner ℝ a b) {z : Space} (hz : z ∈ segment ℝ (Periodic.center + a) (Periodic.center + b)) :
    1 / 32 ≤ dist z Periodic.center := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hz
  rw [dist_eq_norm]
  have e : Periodic.center + a + θ • (Periodic.center + b - (Periodic.center + a)) - Periodic.center = (1 - θ) • a + θ • b := by
    rw [add_sub_add_left_eq_sub, smul_sub, sub_smul, one_smul]
    abel
  rw [e]
  have hA : (1 / 256 : ℝ) ≤ ‖a‖ ^ 2 := by nlinarith
  have hB : (1 / 256 : ℝ) ≤ ‖b‖ ^ 2 := by nlinarith
  have hsq : (1 / 32 : ℝ) ^ 2 ≤ ‖(1 - θ) • a + θ • b‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ),
      abs_of_nonneg h0]
    have hc : 0 ≤ (1 - θ) * (θ * inner ℝ a b) := mul_nonneg (by linarith) (mul_nonneg h0 hab)
    nlinarith [mul_le_mul_of_nonneg_left hA (sq_nonneg (1 - θ)),
      mul_le_mul_of_nonneg_left hB (sq_nonneg θ), sq_nonneg (2 * θ - 1)]
  nlinarith [norm_nonneg ((1 - θ) • a + θ • b)]

/-- For `r ≥ 0` and every `y` in `ℝ³`, the distance from `center + r • y` to `center` is
`r * ‖y‖`. -/
theorem dist_dil (r : ℝ) (hr : 0 ≤ r) (y : Space) : dist (center + r • y) center = r * ‖y‖ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr]

end

open MeasureTheory Set Real Filter Topology Metric in
open scoped ContDiff in
/-- Each coordinate of the point `center` of `ℝ³` is `1 / 2`. -/
theorem center_coord (i : Fin 3) : center i = 1 / 2 := by
  simp [center, unitVector, Pi.single_apply]

end Breakdown.Periodic

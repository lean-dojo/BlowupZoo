/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsSteps
public import PDE.Analysis.Complex.Definitions

/-!
# The glued solution on the torus is unbounded

At the start `tₙ = T(1 - λⁿ)` of step `n` the glued curve equals `μₙ^(-1/4) uₙ(0)` with `μₙ = T λⁿ`,
and this factor tends to infinity while `‖uₙ(0)‖` stays away from zero. The main result is
`Breakdown.Periodic.glueUnbounded`: if `uₙ = aₙ + θⁿ zₙ` with `‖aₙ(s)‖ ≥ c₀ > 0`, `‖zₙ‖ ≤ Z` and
`0 < θ < 1`, then the norm of `gluePieces T λ u` is not bounded on `[0, T)`.
`NavierStokes.Unforced.Torus.Main` supplies it to `Breakdown.Periodic.torusBlowup_of_parts`, and
`NavierStokes.Unforced.Frac.TorusGlueUnbounded` reuses the internal lemmas.

## Motivation

The torus chain (question `unforced`) ends its construction with a mild solution glued from
rescaled pieces. Why is its norm in `V` unbounded as the time approaches `T`? This module
proves it from a lower bound on the approximate pieces and an upper bound on the corrections,
the proposition `Breakdown.Periodic.GlueUnbounded`.

## The idea

At the start `tₙ = T(1 - λⁿ)` of step `n` the glued curve is `μₙ^(-1/4) uₙ(0)` with
`μₙ = T λⁿ`. If `uₙ = aₙ + θⁿ zₙ` with `‖aₙ(s)‖ ≥ c₀ > 0` and `‖zₙ‖ ≤ Z`, then
`‖uₙ(0)‖ ≥ c₀ - θⁿ Z ≥ c₀/2` for large `n`, because `θ < 1`. The factor `μₙ^(-1/4)` tends to
infinity. So the norm of the glued curve exceeds every bound at some time `tₙ < T`.

## Main results

* **all** `Breakdown.Periodic.glueUnbounded`: for `T > 0`, `0 < λ < 1`, `0 < θ < 1`,
  `c₀ > 0` and pieces `uₙ = aₙ + θⁿ zₙ` with `‖aₙ(s)‖ ≥ c₀` for all `n` and `s` and
  `‖zₙ‖ ≤ Z` for all `n`, the norm of `gluePieces T λ u` is not bounded on `[0, T)`.
* **all** `Breakdown.Periodic.Internal.Unbounded.gluePieces_stepStart`: the glued curve at
  `tₙ` is `μₙ^(-1/4) uₙ(0)`.
* **general lemma** `Breakdown.Periodic.Internal.Unbounded.stepNumber_stepStart`,
  `Breakdown.Periodic.Internal.Unbounded.stepStart_mem`,
  `Breakdown.Periodic.Internal.Unbounded.tendsto_stepScale`: the step number of `tₙ` is `n`,
  `tₙ` lies in `[0, T)`, and `μₙ` tends to zero from above.

## Relations

The proposition is defined in `NavierStokes.Unforced.Torus.StatementsSteps`. The lower bound
on the pieces comes from `Breakdown.Periodic.approxSizes`, the bound on the corrections from
`Breakdown.Periodic.seqPerturbation`. The result is the hypothesis `hUnb` of
`Breakdown.Periodic.torusBlowup_of_parts`, supplied in `NavierStokes.Unforced.Torus.Main`.
The fractional analogue `NavierStokes.Unforced.Frac.TorusGlueUnbounded` reuses the internal
lemmas.

## What stays open

Nothing: the statement is proved for all pieces with the two bounds. It concerns the norm of
the mild solution in `V`; it gives no rate.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace Breakdown.Periodic

namespace Internal.Unbounded

theorem stepNumber_stepStart {T lam : ℝ} (hT : 0 < T) (hl : 0 < lam) (hl1 : lam < 1) (n : ℕ) :
    stepNumber T lam (stepStart T lam n) = n := by
  have hq : (T - stepStart T lam n) / T = lam ^ n := by
    unfold stepStart stepScale
    field_simp
    ring
  have hlog : Real.log lam ≠ 0 := ne_of_lt (Real.log_neg hl hl1)
  unfold stepNumber
  rw [hq, Real.log_pow, mul_div_assoc, div_self hlog, mul_one, Nat.floor_natCast]

/-- At the start `stepStart T lam n` of step `n` the glued curve `gluePieces T lam u` equals
`(stepScale T lam n) ^ (-1/4) • u n 0`, for `0 < T` and `0 < lam < 1`. Here
`stepScale T lam n = T * lam ^ n` and `stepStart T lam n = T - stepScale T lam n`. -/
theorem gluePieces_stepStart {T lam : ℝ} (hT : 0 < T) (hl : 0 < lam) (hl1 : lam < 1)
    (u : ℕ → Piece V (1 - lam)) (n : ℕ) (h : (0 : ℝ) ≤ 1 - lam) :
    gluePieces T lam u (stepStart T lam n) =
      (stepScale T lam n) ^ (-(1 / 4 : ℝ)) • u n ⟨0, left_mem_Icc.2 h⟩ := by
  unfold gluePieces
  rw [stepNumber_stepStart hT hl hl1 n, sub_self, zero_div]
  unfold extendPiece
  rw [dite_eq_left h, IccExtend_left]

theorem stepStart_mem {T lam : ℝ} (hT : 0 < T) (hl : 0 < lam) (hl1 : lam < 1) (n : ℕ) :
    stepStart T lam n ∈ Ico 0 T := by
  have hp := stepScale_pos hT hl n
  have hle : stepScale T lam n ≤ T := by
    unfold stepScale
    exact mul_le_of_le_one_right hT.le (pow_le_one₀ hl.le hl1.le)
  unfold stepStart
  constructor <;> linarith

theorem tendsto_stepScale {T lam : ℝ} (hT : 0 < T) (hl : 0 < lam) (hl1 : lam < 1) :
    Tendsto (fun n : ℕ => stepScale T lam n) atTop (𝓝[>] 0) := by
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun n => stepScale_pos hT hl n)⟩
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one hl.le hl1).const_mul T
  simpa [stepScale] using this

end Internal.Unbounded

open Internal.Unbounded in
/-- The norm of the glued curve is unbounded on `[0, T)` when the pieces stay away from zero. For
`T > 0`, `0 < λ < 1`, `0 < θ < 1`, `c₀ > 0` and pieces `uₙ = aₙ + θⁿ zₙ` with `‖aₙ(s)‖ ≥ c₀` and
`‖zₙ‖ ≤ Z`, the numbers `‖gluePieces T λ u t‖` with `t` in `[0, T)` have no upper bound. The proof
takes a bound `B`, chooses `n` with `θⁿ Z < c₀/2` and `(T λⁿ)^(-1/4) ≥ (2/c₀)(B + 1)`, and evaluates
at the start `T(1 - λⁿ)` of step `n` with
`Breakdown.Periodic.Internal.Unbounded.gluePieces_stepStart`, where the norm is at least `B + 1`. -/
theorem glueUnbounded : GlueUnbounded := by
  intro T lam θ c₀ Z u ub z hT hl hl1 hθ hθ1 hc hub hz hu hbdd
  obtain ⟨B, hB⟩ := hbdd
  have h1 : Tendsto (fun n : ℕ => θ ^ n * Z) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1).mul_const Z
  have h2 : Tendsto (fun n : ℕ => stepScale T lam n ^ (-(1 / 4 : ℝ))) atTop atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).comp (tendsto_stepScale hT hl hl1)
  obtain ⟨n, hn1, hn2⟩ :=
    ((h1.eventually (Iio_mem_nhds (half_pos hc))).and
      (h2.eventually_ge_atTop (2 / c₀ * (B + 1)))).exists
  have h0 : (0 : ℝ) ≤ 1 - lam := by linarith
  set x : Icc (0 : ℝ) (1 - lam) := ⟨0, left_mem_Icc.2 h0⟩ with hx
  have hmem := hB (mem_image_of_mem _ (stepStart_mem hT hl hl1 n))
  rw [gluePieces_stepStart hT hl hl1 u n h0, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (stepScale_pos hT hl n) _)] at hmem
  have key : ‖ub n x‖ ≤ ‖u n x‖ + θ ^ n * Z := by
    have e : ub n x = u n x - θ ^ n • z n x := by
      rw [hu n]
      simp
    calc ‖ub n x‖ = ‖u n x - θ ^ n • z n x‖ := by rw [e]
      _ ≤ ‖u n x‖ + ‖θ ^ n • z n x‖ := norm_sub_le _ _
      _ ≤ ‖u n x‖ + θ ^ n * Z := by
        gcongr
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hθ n)]
        gcongr
        exact ((z n).norm_coe_le_norm x).trans (hz n)
  have hlow : c₀ / 2 ≤ ‖u n x‖ := by
    have := hub n x
    have hn1' : θ ^ n * Z < c₀ / 2 := hn1
    linarith
  have hpos : 0 ≤ stepScale T lam n ^ (-(1 / 4 : ℝ)) :=
    (Real.rpow_pos_of_pos (stepScale_pos hT hl n) _).le
  have : B + 1 ≤ stepScale T lam n ^ (-(1 / 4 : ℝ)) * ‖u n x‖ := by
    calc B + 1 = 2 / c₀ * (B + 1) * (c₀ / 2) := by field_simp
      _ ≤ stepScale T lam n ^ (-(1 / 4 : ℝ)) * ‖u n x‖ :=
        mul_le_mul hn2 hlow (by linarith) hpos
  linarith

end Breakdown.Periodic

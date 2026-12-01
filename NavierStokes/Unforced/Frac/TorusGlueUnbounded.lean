/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusStep
public import NavierStokes.Unforced.Torus.GlueUnbounded
public import PDE.Analysis.Complex.Definitions

/-!
# The glued solution on the torus is unbounded

## Motivation

The solution on the torus is glued from pieces that are multiplied by a growing factor when
they are scaled back. Is its norm in `V` unbounded before the final time? This module proves
it, the proposition `FracGlueUnbounded`. It serves the analogue with fractional dissipation
of the gluing step of the torus chain (question `unforced`).

## The idea

At the start `tₙ = T - Tλⁿ` of step `n` the glued curve is `μₙ^(-κ) uₙ(0)` with `μₙ = Tλⁿ`
and `κ = 1 - 3/(4α) > 0`. If `uₙ = aₙ + θⁿ zₙ` with `‖aₙ(s)‖ ≥ c₀ > 0` and `‖zₙ‖ ≤ Z`, then
`‖uₙ(0)‖ ≥ c₀ - θⁿ Z ≥ c₀/2` for large `n`, because `θ < 1`. The factor `μₙ^(-κ)` tends to
infinity. So the norm of the glued curve exceeds every bound at some time `tₙ < T`.

## Main results

* **all** `Breakdown.Periodic.fracGlueUnbounded`: for `α > 1`, `T > 0`, `0 < λ < 1`,
  `0 < θ < 1`, `c₀ > 0` and pieces `uₙ = ubₙ + θⁿ zₙ` with `‖ubₙ(s)‖ ≥ c₀` for all `s` and
  `‖zₙ‖ ≤ Z`, the norm of the glued curve is not bounded on `[0, T)` (`FracGlueUnbounded α`).
* **general lemma** `Breakdown.Periodic.FracInternal.GlueUnbounded.fracGluePieces_stepStart`: at the
  start of step `n` the glued curve is `(Tλⁿ)^(-κ) uₙ(0)`.

## Relations

The glued curve and the statement are in `NavierStokes.Unforced.Frac.StTorusStep`. The
module imports `NavierStokes.Unforced.Torus.GlueUnbounded`.
`Breakdown.Periodic.fracTorusBlowup_of_parts` uses the proposition with the lower bound `c/2`
of the approximate pieces.

The module uses the shared lemma `Breakdown.dilExponent_pos` of
`NavierStokes.Unforced.Frac.StRealize`.

## What stays open

Nothing: the theorem holds for every `α > 1` without further hypotheses. The lower bound of
the pieces is a hypothesis of the statement.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace Breakdown.Periodic

namespace FracInternal.GlueUnbounded

open Internal.Unbounded

theorem fracGluePieces_stepStart (α : ℝ) {T lam : ℝ} (hT : 0 < T) (hl : 0 < lam) (hl1 : lam < 1)
    (u : ℕ → Piece V (1 - lam)) (n : ℕ) (h : (0 : ℝ) ≤ 1 - lam) :
    fracGluePieces α T lam u (stepStart T lam n) =
      (stepScale T lam n) ^ (-dilExponent α) • u n ⟨0, left_mem_Icc.2 h⟩ := by
  unfold fracGluePieces
  rw [stepNumber_stepStart hT hl hl1 n, sub_self, zero_div]
  unfold extendPiece
  rw [dite_eq_left h, IccExtend_left]

end FracInternal.GlueUnbounded

open Internal.Unbounded FracInternal.GlueUnbounded in
theorem fracGlueUnbounded (α : ℝ) (hα : 1 < α) : FracGlueUnbounded α := by
  intro T lam θ c₀ Z u ub z hT hl hl1 hθ hθ1 hc hub hz hu hbdd
  obtain ⟨B, hB⟩ := hbdd
  have h1 : Tendsto (fun n : ℕ => θ ^ n * Z) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1).mul_const Z
  have h2 : Tendsto (fun n : ℕ => stepScale T lam n ^ (-dilExponent α)) atTop atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 (dilExponent_pos hα))).comp (tendsto_stepScale hT hl hl1)
  obtain ⟨n, hn1, hn2⟩ :=
    ((h1.eventually (Iio_mem_nhds (half_pos hc))).and
      (h2.eventually_ge_atTop (2 / c₀ * (B + 1)))).exists
  have h0 : (0 : ℝ) ≤ 1 - lam := by linarith
  set x : Icc (0 : ℝ) (1 - lam) := ⟨0, left_mem_Icc.2 h0⟩ with hx
  have hmem := hB (mem_image_of_mem _ (stepStart_mem hT hl hl1 n))
  rw [fracGluePieces_stepStart α hT hl hl1 u n h0, norm_smul, Real.norm_eq_abs,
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
  have hpos : 0 ≤ stepScale T lam n ^ (-dilExponent α) :=
    (Real.rpow_pos_of_pos (stepScale_pos hT hl n) _).le
  have : B + 1 ≤ stepScale T lam n ^ (-dilExponent α) * ‖u n x‖ := by
    calc B + 1 = 2 / c₀ * (B + 1) * (c₀ / 2) := by field_simp
      _ ≤ stepScale T lam n ^ (-dilExponent α) * ‖u n x‖ :=
        mul_le_mul hn2 hlow (by linarith) hpos
  linarith

end Breakdown.Periodic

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
public import NavierStokes.Unforced.Uniqueness.SimpleTerms
public import NavierStokes.Unforced.Uniqueness.CubicTerm
public import NavierStokes.Unforced.Uniqueness.MixedStress
public import NavierStokes.Unforced.Uniqueness.SelfStress
public import PDE.Analysis.Scalar.Inequalities.Composite

/-!
# The energy estimate for the difference of two solutions, with a cutoff

## Motivation

Uniqueness of smooth solutions of bounded energy is proved by an energy estimate for the
difference `w` of two solutions, localized by a cutoff of radius `r`. This module bounds the
right side of the energy identity. It is the main estimate of the uniqueness of smooth
solutions in the analogue with fractional dissipation on `ℝ³` (question `unforced`).

## The idea

`fracDifferenceRHS α r u w` is minus the dissipation term `∫ w · (-Δ)^α (χ w)`, with
`χ = cutoffPow r`, plus the transport term through the gradient of the cutoff, minus the
stretching term `∫ χ w · (w·∇)u`, minus three stress pairings that come from the pressure.
The dissipation term is at least `¾ D - C A²/r²`, where `D` is the dissipation of the cut
field (`FracCutoffLowerBoundStatement`) and `A` bounds the energy. The stretching term is at
most `2 U₁` times the cutoff energy. The transport, cubic and stress terms are bounded by the
lemmas of the folder `Uniqueness` in terms of `A`, the bound `U₀` of `u`, the sixth norm `s`
of the cut field and powers of `1/r`. The sixth norm satisfies `s ≤ S (A + √D)`. Young's
inequality absorbs the powers of `D` into `¾ D`, at the price of `A³`, `A⁴` and `A⁶`, which
are at most `A² + A⁶`.

## Main results

* **all** `Breakdown.fracDifference_of`: `FracCutoffLowerBoundStatement`,
  `FracSixthNormStatement` and `FracGradientBoundStatement` imply `FracDifferenceStatement`:
  for `1 < α < 5/4` there are `K` and `r₀ ≥ 1` such that for all difference data
  (`IsDifferenceData A U₀ U₁ u w`: `w` smooth, divergence free, of energy at most `A²`; `u`
  smooth, divergence free, bounded by `U₀` with gradient bounded by `U₁`) and all `r ≥ r₀`,
  `fracDifferenceRHS α r u w ≤ 2 U₁ cutoffEnergy r w + K (1 + U₀) (A² + A⁶)/r`.
* **general lemma** `PDE.Analysis.rpow_mul_rpow_le_div_eight_add` (in
  `PDE.Analysis.Scalar.Inequalities.Composite`), `PDE.Analysis.sq_mul_mul_le_div_eight_add` (in
  `PDE.Analysis.Scalar.Inequalities`): the two absorption inequalities, for a term `C s^{3/2}
  A^{3/2}/r` and for a term `c A² s ρ` with `ρ ≤ 1/r`, under `s ≤ S (A + √D)` and `r ≥ 1`.

The other 4 public declarations are elementary inequalities between powers.

## Relations

`Breakdown.FracDifferenceStatement` and `Breakdown.fracDifferenceRHS` are defined in
`NavierStokes.Unforced.Frac.StSpace`. The module uses the term estimates of
`NavierStokes.Unforced.Uniqueness.SimpleTerms`, `NavierStokes.Unforced.Uniqueness.CubicTerm`,
`NavierStokes.Unforced.Uniqueness.MixedStress` and
`NavierStokes.Unforced.Uniqueness.SelfStress`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports` (`Breakdown.FracInternal.SpaceAssembly.difference`),
as a hypothesis of the uniqueness theorem.

The module uses the shared lemma `Breakdown.integrable_transport` of
`NavierStokes.Unforced.Uniqueness.CutoffBounds`.

The module uses the shared lemmas `PDE.Analysis.neg_add_sub_sub_le_of_bounds` of
`PDE.Analysis.Scalar.Inequalities.Composite`.

## What stays open

The three statements are hypotheses here; `Breakdown.fracCutoffLowerBound_of`,
`Breakdown.fracSixthNorm_of` and `Breakdown.fracGradientBound_of` prove them. The estimate is
for `1 < α < 5/4`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

namespace FracDifferenceInternal

end FracDifferenceInternal

open FracDifferenceInternal in
theorem fracDifference_of (h1 : FracCutoffLowerBoundStatement) (h2 : FracSixthNormStatement)
    (h3 : FracGradientBoundStatement) : FracDifferenceStatement := by
  intro α hα1 hα2
  obtain ⟨r₀, C0, hr₀, hlow⟩ := h1 α hα1 hα2
  obtain ⟨S, hS, hsix⟩ := h2 α hα1 (by linarith)
  obtain ⟨c2, htr⟩ := transport_term_le
  obtain ⟨c3, hcub⟩ := cubic_term_le
  obtain ⟨c5, hmix⟩ := mixed_stress_le
  obtain ⟨c4, hself⟩ := self_stress_le
  refine ⟨|C0| + |c2| + |c5| + |c4| + 4 * (|c3| + |c4|) * √S ^ 3 +
      8 ^ 3 * (4 * (|c3| + |c4|) * √S ^ 3) ^ 4 + |c4| * S + 2 * |c4| ^ 2 * S ^ 2, r₀, hr₀, ?_⟩
  intro A U₀ U₁ u w hd r hr
  have hr1 : 1 ≤ r := hr₀.trans hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  have hWs : ContDiff ℝ ∞ (fun y => radialCutoff r y ^ 2 • w y) :=
    ((contDiff_radialCutoff hr0).pow 2).smul hd.field.smooth
  have hWc : HasCompactSupport (fun y => radialCutoff r y ^ 2 • w y) :=
    (hasCompactSupport_radialCutoff hr0).mono fun x hx h0 => hx (by simp [h0])
  have hD : 0 ≤ cutoffFracDissipation α r w := (h3 α hα1 (by linarith) _ hWs hWc).1
  have hs : 0 ≤ cutoffSixthNorm r w := Real.rpow_nonneg (integral_nonneg fun x => by positivity) _
  have hρ : r ^ (-(3 / 2) : ℝ) ≤ 1 / r := by
    rw [one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have hσ : r ^ (-(5 / 2) : ℝ) ≤ 1 / r := by
    rw [one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have hsplit : (1 / 2) * (∫ x, ‖w x‖ ^ 2 * inner ℝ (u x + w x) (gradientAt (cutoffPow r) x)) =
      (1 / 2) * (∫ x, ‖w x‖ ^ 2 * inner ℝ (u x) (gradientAt (cutoffPow r) x)) +
        (1 / 2) * ∫ x, ‖w x‖ ^ 2 * inner ℝ (w x) (gradientAt (cutoffPow r) x) := by
    rw [← mul_add, ← integral_add
      (integrable_transport hr0 hd.smooth_u.continuous hd.field.smooth.continuous)
      (integrable_transport hr0 hd.field.smooth.continuous hd.field.smooth.continuous)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [inner_add_left, mul_add]
  unfold fracDifferenceRHS
  exact neg_add_sub_sub_le_of_bounds hr1 hd.field.nonneg ((norm_nonneg _).trans (hd.bound_u 0)) hD hs hS
    (Real.rpow_nonneg hr0.le _) hρ (Real.rpow_nonneg hr0.le _) hσ (hsix A w hd.field r hr1)
    (hlow w hd.field.smooth A hd.field.nonneg hd.field.energy r hr)
    (htr A U₀ U₁ u w hd r hr1) (hcub A w hd.field r hr1)
    (stretching_term_le A U₀ U₁ u w hd r hr0) (hself A w hd.field r hr1)
    (hmix A U₀ U₁ u w hd r hr1) hsplit

end Breakdown

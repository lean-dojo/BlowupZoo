/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.HeatComparisonStatements
public import PDE.Analysis.Complex.Definitions

/-!
# An absolutely convergent Fourier series on the cell, as an element of L^p and pointwise

For absolutely summable coefficients, the Fourier series on the cell taken in `L^p` is almost
everywhere the pointwise sum. The main result is `Breakdown.Periodic.torusSeriesPointwise`: if
`∑ₖ ‖c k‖` converges, then `torusSeries 2 c` and `torusSeries 6 c` agree almost everywhere on `cell`
with `x ↦ ∑ₖ character (-k) x • c k`. `NavierStokes.Unforced.Torus.HeatComparison` passes it to
`Breakdown.Periodic.torusSourceSeries_of` and `Breakdown.Periodic.torusFreeSeries_of`, which
evaluate shell data at points.

## Motivation

Shell data on the torus are defined through Fourier series taken in `L²` and in `L⁶` of the
cell. To evaluate them at points, the heat comparison of the torus chain
(question `unforced`) needs: for absolutely summable coefficients the `L^p` sum is the
pointwise sum almost everywhere. This module proves it, the proposition
`Breakdown.Periodic.TorusSeriesPointwise`.

## The idea

`torusSeries p c` is the sum in `L^p` of the cell of the functions `x ↦ e^(2πi k·x) c(k)`. If
`∑ₖ |c(k)|` converges, the series converges uniformly to a continuous function, the pointwise
sum, and the distance of a partial sum to it is at most the tail of `∑ₖ |c(k)|`. The cell has
finite measure, so uniform convergence implies convergence in `L^p`, and the `L^p` sum is the
class of the pointwise sum.

## Main results

* **general lemma** `Breakdown.Periodic.torusSeriesPointwise`: for coefficients with `∑ₖ |c(k)|`
  finite, `torusSeries 2 c` and `torusSeries 6 c` agree almost everywhere on the cell with
  `x ↦ ∑ₖ e^(2πi k·x) c(k)`.
* **general lemma** `Breakdown.Periodic.TorusSeriesEval.Internal.coeFn_torusSeries`: the same for
  every exponent `p ≥ 1`.
* **general lemma** `Breakdown.Periodic.TorusSeriesEval.Internal.hasSum_toLp`: the series converges
  in `L^p` of the cell to the class of the pointwise sum.
* **definition** `Breakdown.Periodic.TorusSeriesEval.Internal.limitFn`: the pointwise sum.
* **general lemma** `Breakdown.Periodic.TorusSeriesEval.Internal.continuous_limitFn`,
  `Breakdown.Periodic.TorusSeriesEval.Internal.norm_limitFn_sub_le`: the pointwise sum is
  continuous, and its distance to a partial sum is at most the tail of `∑ₖ |c(k)|`.
* **general lemma** `Breakdown.Periodic.TorusSeriesEval.Internal.norm_term`: each term has the norm
  `|c(k)|` at every point.

## Relations

`Breakdown.Periodic.torusSeries` is defined in `NavierStokes.Unforced.Torus.TorusSeries`, the
proposition in `NavierStokes.Unforced.Torus.HeatComparisonStatements`.
`NavierStokes.Unforced.Torus.HeatComparison` passes the result to
`Breakdown.Periodic.torusSourceSeries_of` and `Breakdown.Periodic.torusFreeSeries_of`. The
fractional analogue `NavierStokes.Unforced.Frac.TorusBlowupExports` uses it too.

## What stays open

Nothing: the lemma is proved for all absolutely summable coefficients.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

noncomputable section

namespace Breakdown.Periodic

namespace TorusSeriesEval.Internal

open TorusSeries.Internal

/-- The term `term c k x = character (-k) x • c k` of the Fourier series has the norm `‖c k‖` at
every point `x`. -/
theorem norm_term (c : Lattice → Coef) (k : Lattice) (x : Space) : ‖term c k x‖ = ‖c k‖ := by
  rw [term, norm_smul, norm_character, one_mul]

/-- The pointwise sum `limitFn c x = ∑ₖ character (-k) x • c k` of the Fourier series with the
coefficients `c`. -/
def limitFn (c : Lattice → Coef) (x : Space) : Coef := ∑' k, term c k x

theorem continuous_limitFn (c : Lattice → Coef) (hc : Summable fun k => ‖c k‖) :
    Continuous (limitFn c) :=
  continuous_tsum (continuous_term c) hc fun k x => (norm_term c k x).le

theorem norm_limitFn_sub_le (c : Lattice → Coef) (hc : Summable fun k => ‖c k‖)
    (s : Finset Lattice) (x : Space) :
    ‖limitFn c x - partialSum c s x‖ ≤ ∑' k, ‖c k‖ - ∑ k ∈ s, ‖c k‖ := by
  have hn : Summable fun k => ‖term c k x‖ := by
    simp only [norm_term]
    exact hc
  have hs : Summable fun k => term c k x := hn.of_norm
  have e1 := hs.sum_add_tsum_compl (s := s)
  have e2 := hc.sum_add_tsum_compl (s := s)
  have hsub : limitFn c x - partialSum c s x = ∑' k : ↑((s : Set Lattice)ᶜ), term c k x := by
    rw [limitFn, ← e1]
    exact add_sub_cancel_left _ _
  rw [hsub]
  calc ‖∑' k : ↑((s : Set Lattice)ᶜ), term c k x‖
      ≤ ∑' k : ↑((s : Set Lattice)ᶜ), ‖term c k x‖ := norm_tsum_le_tsum_norm (hn.subtype _)
    _ = ∑' k : ↑((s : Set Lattice)ᶜ), ‖c k‖ := by simp only [norm_term]
    _ = ∑' k, ‖c k‖ - ∑ k ∈ s, ‖c k‖ := by linarith

/-- For `p ≥ 1` and coefficients with `∑ₖ ‖c k‖` finite, the Fourier series converges in `L^p` of
the cell to the class of the pointwise sum `limitFn c`. The terms of the series are the functions
`x ↦ character (-k) x • c k`. -/
theorem hasSum_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : Lattice → Coef) (hc : Summable fun k => ‖c k‖) :
    HasSum (fun k => lpOrZero p (volume.restrict cell) (fun x => character (-k) x • c k))
      ((memLp_of_continuous p (continuous_limitFn c hc)).toLp (limitFn c)) := by
  have := finite_cell
  rw [HasSum, SummationFilter.unconditional_filter]
  simp_rw [sum_lpOrZero]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hT : Tendsto (fun s : Finset Lattice => ∑' k, ‖c k‖ - ∑ k ∈ s, ‖c k‖) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' k, ‖c k‖)).sub hc.hasSum
    simpa only [sub_self, SummationFilter.unconditional_filter] using h
  have hM := hT.const_mul ((measureUnivNNReal (volume.restrict cell) : ℝ) ^ p.toReal⁻¹)
  rw [mul_zero] at hM
  refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_) hM
  have hT0 : 0 ≤ ∑' k, ‖c k‖ - ∑ k ∈ s, ‖c k‖ :=
    (norm_nonneg _).trans (norm_limitFn_sub_le c hc s 0)
  rw [← MemLp.toLp_sub]
  refine Lp.norm_le_of_ae_bound hT0 ?_
  filter_upwards [MemLp.coeFn_toLp ((memLp_of_continuous p (continuous_partialSum c s)).sub
    (memLp_of_continuous p (continuous_limitFn c hc)))] with x hx
  rw [hx, Pi.sub_apply, norm_sub_rev]
  exact norm_limitFn_sub_le c hc s x

/-- For `p ≥ 1` and coefficients with `∑ₖ ‖c k‖` finite, `torusSeries p c` agrees almost everywhere
on the cell with `x ↦ ∑ₖ character (-k) x • c k`. -/
theorem coeFn_torusSeries (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : Lattice → Coef)
    (hc : Summable fun k => ‖c k‖) :
    (torusSeries p c : Space → Coef) =ᵐ[volume.restrict cell]
      (fun x => ∑' k, character (-k) x • c k) := by
  rw [torusSeries, (hasSum_toLp p c hc).tsum_eq]
  exact MemLp.coeFn_toLp _

end TorusSeriesEval.Internal

/-- For coefficients with `∑ₖ |c(k)|` finite, `torusSeries 2 c` and `torusSeries 6 c` agree almost
everywhere on the cell with `x ↦ ∑ₖ e^(2πi k·x) c(k)`. -/
theorem torusSeriesPointwise : TorusSeriesPointwise := fun c hc =>
  ⟨TorusSeriesEval.Internal.coeFn_torusSeries 2 c hc,
    TorusSeriesEval.Internal.coeFn_torusSeries 6 c hc⟩

end Breakdown.Periodic

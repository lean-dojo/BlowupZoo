/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Uniqueness.CutoffBounds
public import PDE.Analysis.Scalar.Inequalities.Basic
public import PDE.Analysis.Scalar.Inequalities.Composite

/-!
# Combining the seven bounds of the local energy identity

Here the seven bounds of the local energy identity of a difference of two solutions are combined
into one inequality that Gronwall's lemma can use. `Breakdown.differenceRHS_le_of_bounds` says: if
the seven bounds hold, then there is `K` with `differenceRHS r u w ≤ 2 U₁ cutoffEnergy r w + K (1 +
U₀) (A² + A⁶) / r` for all data `IsDifferenceData A U₀ U₁ u w` and all `r ≥ 1`.
`NavierStokes.Unforced.Uniqueness.DifferenceEstimate` supplies the seven bounds and obtains
`Breakdown.differenceRHS_le`.

## Motivation

Each term of the time derivative of the local energy of a difference of solutions has its
own bound, some of them in terms of an `L⁶` norm that is not controlled by the energy. How do
the bounds combine into one inequality that Gronwall's lemma can use? (question `unforced`)
The module does the arithmetic, for the chain `space`.

## The idea

The right side contains the negative dissipation `-D`. The `L⁶` norm `N` of the cut-off
difference satisfies `N ≤ S (√D + c A / r)`. The cubic term and the self-interaction of the
pressure are bounded by `N^(3/2) A^(3/2) / r` and by lower powers of `N`. An inequality of
Young type bounds a multiple of `N^(3/2) A^(3/2) / r` by `D/2` plus a multiple of
`(A² + A⁶) / r`, and a multiple of `A² N` times a factor at most `1/r` by `D/4` plus a
multiple of `(A³ + A⁴) / r`. The parts `D/2` and `D/4` are absorbed by `-D`, and `A³` and `A⁴`
are at most `A² + A⁶`. What remains is the stretching term and errors of size at most a
multiple of `(1 + U₀) (A² + A⁶) / r` for `r ≥ 1`.

## Main results

* **all** `Breakdown.differenceRHS_le_of_bounds`: if the seven bounds hold in the form of
  the hypotheses (the Sobolev bound of the cut-off field, and the bounds of the Laplacian
  term, the transport term, the stretching term, the cubic term, the mixed pressure terms
  and the self-interaction of the pressure), then there is `K` with
  `differenceRHS r u w ≤ 2 U₁ cutoffEnergy r w + K (1 + U₀) (A² + A⁶) / r` for all data of
  the class `IsDifferenceData A U₀ U₁ u w` and all `r ≥ 1`.

The module has no other public declaration; eight private lemmas give the inequalities of
Young type and the combination.

## Relations

The quantity `Breakdown.differenceRHS` and the class `Breakdown.IsDifferenceData` are defined
in `NavierStokes.Unforced.Uniqueness.EnergyDefs`.
`NavierStokes.Unforced.Uniqueness.DifferenceEstimate` supplies the seven bounds and obtains
`Breakdown.differenceRHS_le`.

## What stays open

The seven bounds are hypotheses of the lemma; each is proved in the folder without further
hypotheses.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown


/-- If seven bounds of the local energy identity hold, there is `K` with `differenceRHS r u w ≤ 2 U₁
cutoffEnergy r w + K (1 + U₀) (A² + A⁶) / r`. This holds for all data of the class
`IsDifferenceData A U₀ U₁ u w` and all `r ≥ 1`. The seven hypotheses are the Sobolev bound of the
cut-off field and the bounds of the Laplacian term, the transport term, the stretching term, the
cubic term, the mixed pressure terms and the self-interaction of the pressure. -/
theorem differenceRHS_le_of_bounds
    (hHs : ∃ S c : ℝ, 0 ≤ S ∧ 0 ≤ c ∧ ∀ (A : ℝ) (w : Space → Space),
      IsFiniteEnergyField A w → ∀ r : ℝ, 1 ≤ r →
        cutoffSixthNorm r w ≤ S * (Real.sqrt (cutoffDissipation r w) + c * A / r))
    (hssp : ∃ c : ℝ, ∀ (A : ℝ) (w : Space → Space),
      IsFiniteEnergyField A w → ∀ r : ℝ, 1 ≤ r →
        |(1 / 2) * ∫ x, ‖w x‖ ^ 2 * FundSol.scalarSumSecondPartials (cutoffPow r) x| ≤ c * A ^ 2 / r)
    (htr : ∃ c : ℝ, ∀ (A U₀ U₁ : ℝ) (u w : Space → Space),
      IsDifferenceData A U₀ U₁ u w → ∀ r : ℝ, 1 ≤ r →
        |(1 / 2) * ∫ x, ‖w x‖ ^ 2 * inner ℝ (u x) (gradientAt (cutoffPow r) x)| ≤
          c * U₀ * A ^ 2 / r)
    (hst : ∀ (A U₀ U₁ : ℝ) (u w : Space → Space),
      IsDifferenceData A U₀ U₁ u w → ∀ r : ℝ, 0 < r →
        |∫ x, cutoffPow r x * inner ℝ (w x) (fderiv ℝ u x (w x))| ≤ 2 * U₁ * cutoffEnergy r w)
    (hcub : ∃ c : ℝ, ∀ (A : ℝ) (w : Space → Space),
      IsFiniteEnergyField A w → ∀ r : ℝ, 1 ≤ r →
        |(1 / 2) * ∫ x, ‖w x‖ ^ 2 * inner ℝ (w x) (gradientAt (cutoffPow r) x)| ≤
          c * cutoffSixthNorm r w ^ (3 / 2 : ℝ) * A ^ (3 / 2 : ℝ) / r)
    (hmix : ∃ c : ℝ, ∀ (A U₀ U₁ : ℝ) (u w : Space → Space),
      IsDifferenceData A U₀ U₁ u w → ∀ r : ℝ, 1 ≤ r →
        |stressPairing u w (FundSol.potential (cutoffSource r w)) +
          stressPairing w u (FundSol.potential (cutoffSource r w))| ≤ c * U₀ * A ^ 2 / r)
    (hself : ∃ c : ℝ, ∀ (A : ℝ) (w : Space → Space),
      IsFiniteEnergyField A w → ∀ r : ℝ, 1 ≤ r →
        |stressPairing w w (FundSol.potential (cutoffSource r w))| ≤
          c * (cutoffSixthNorm r w ^ (3 / 2 : ℝ) * A ^ (3 / 2 : ℝ) / r +
            A ^ 2 * cutoffSixthNorm r w * r ^ (-(3 / 2) : ℝ) + A ^ 3 * r ^ (-(5 / 2) : ℝ))) :
    ∃ K : ℝ, ∀ (A U₀ U₁ : ℝ) (u w : Space → Space),
      IsDifferenceData A U₀ U₁ u w → ∀ r : ℝ, 1 ≤ r →
        differenceRHS r u w ≤ 2 * U₁ * cutoffEnergy r w + K * (1 + U₀) * (A ^ 2 + A ^ 6) / r := by
  obtain ⟨S, c, hS, hc, hHs⟩ := hHs
  obtain ⟨c1, h1⟩ := hssp
  obtain ⟨c2, h2⟩ := htr
  obtain ⟨c3, h3⟩ := hcub
  obtain ⟨c5, h5⟩ := hmix
  obtain ⟨c4, h4⟩ := hself
  refine ⟨(|c1| + |c2| + |c5| + |c4| + c ^ 2 / 2 + (|c3| + |c4|) ^ 4 * (4 * S ^ 2 + 1) ^ 3 +
      |c4| ^ 2 * S ^ 2 + |c4| * S * c), ?_⟩
  intro A U₀ U₁ u w hd r hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hX : 0 ≤ cutoffDissipation r w := integral_nonneg fun x =>
    mul_nonneg (pow_nonneg (radialCutoff_nonneg r x) 4)
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hs : 0 ≤ cutoffSixthNorm r w := Real.rpow_nonneg (integral_nonneg fun x => by positivity) _
  have hρ : r ^ (-(3 / 2) : ℝ) ≤ 1 / r := by
    rw [one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have hσ : r ^ (-(5 / 2) : ℝ) ≤ 1 / r := by
    rw [one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have hsplit : (1 / 2) * (∫ x, ‖w x‖ ^ 2 * inner ℝ (u x + w x) (gradientAt (cutoffPow r) x)) =
      (1 / 2) * (∫ x, ‖w x‖ ^ 2 * inner ℝ (u x) (gradientAt (cutoffPow r) x)) +
        (1 / 2) * ∫ x, ‖w x‖ ^ 2 * inner ℝ (w x) (gradientAt (cutoffPow r) x) := by
    rw [← mul_add, ← integral_add
      (integrable_transport hr0 hd.smooth_u.continuous hd.field.smooth.continuous)
      (integrable_transport hr0 hd.field.smooth.continuous hd.field.smooth.continuous)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [inner_add_left, mul_add]
  unfold differenceRHS
  exact neg_add_sub_le_of_abs_le hr hd.field.nonneg ((norm_nonneg _).trans (hd.bound_u 0)) hX hs hS hc
    (Real.rpow_nonneg hr0.le _) hρ (Real.rpow_nonneg hr0.le _) hσ (hHs A w hd.field r hr)
    (h1 A w hd.field r hr) (h2 A U₀ U₁ u w hd r hr) (h3 A w hd.field r hr)
    (hst A U₀ U₁ u w hd r hr0) (h4 A w hd.field r hr) (h5 A U₀ U₁ u w hd r hr) hsplit

end Breakdown

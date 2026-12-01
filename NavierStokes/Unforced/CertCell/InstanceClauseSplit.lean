/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.InstanceStatements
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# The clauses on the weights, split into a part from the shape and a part from the enclosures

In a cell system the clauses on the weights that do not come from the chart data have two sources,
the shape of the given field and the enclosure numbers. The main result is
`Breakdown.CertCell.InstanceSplit.otherAdmissibleClauses_of_split`: `ShapeAdmissibleClauses` and
`EnclosureAdmissibleClauses` together give `OtherAdmissibleClauses`.
`Breakdown.CertCell.InstanceSplit.otherFlipClauses_of_split` does the same for the clauses on the
reflection. The two theorems only copy fields, and `NavierStokes.Unforced.CertCell.TopStatements`
uses both.

## Motivation

The coercive theorem for a model with a weak second derivative asks that the weights are
admissible (`CoerciveWeak.IsAdmissibleWeak`) and compatible with the reflection. In a cell
system these clauses have three sources: the chart data of the weights, the shape of the
given field, and the enclosure numbers. The module splits the clauses that do not come from
the chart data into a part that the shape supplies and a part that the enclosure numbers
supply, and puts the two parts together again. It serves the instance part of the cell layer
(question `unforced`).

## The idea

`OtherAdmissibleClauses` collects 23 clauses. Eight of them concern only the period, the
weight function of the certificate and the set of harmonics of the given field: the period
is positive, the weight is measurable, axisymmetric and bounded below by a positive number,
the set of harmonics is closed under negation, contains zero, and the field is the sum of
the real parts of its modes over this set. These eight form `ShapeAdmissibleClauses`. The
other 15 (bounds of the amplitudes and of the speeds, frequencies of one sign, sums of
weights) are taken from `EnclosureAdmissibleClauses`. In the same way the eight clauses of
`OtherFlipClauses` are split into the two of `ShapeFlipClauses` and six that are taken from
`ValuesFlipClauses`. The two theorems only copy fields.

## Main results

* **definition** `Breakdown.CertCell.InstanceSplit.ShapeAdmissibleClauses`: the eight clauses
  on the period `P`, the weight `w` with lower bound `w₀`, and the harmonics of `W`.
* **all** `Breakdown.CertCell.InstanceSplit.otherAdmissibleClauses_of_split`:
  `ShapeAdmissibleClauses P h w W w₀` and
  `EnclosureAdmissibleClauses m P h W HW epsSup epsGradSup ratio` give
  `OtherAdmissibleClauses m P h w W HW w₀ epsSup epsGradSup ratio`.
* **definition** `Breakdown.CertCell.InstanceSplit.ShapeFlipClauses`: the weight is invariant
  under `flipPoint`, and the set of harmonics is closed under `flipLabel`.
* **all** `Breakdown.CertCell.InstanceSplit.otherFlipClauses_of_split`: `ShapeFlipClauses h w`
  and `ValuesFlipClauses m h` give `OtherFlipClauses m h w`.

There is one further lemma, on a constant weight.

## Relations

`Breakdown.CertCell.Instance.OtherAdmissibleClauses` and
`Breakdown.CertCell.Instance.OtherFlipClauses` are defined in
`NavierStokes.Unforced.CertCell.InstanceStatements`;
`Breakdown.CertCell.InstanceSplit.EnclosureAdmissibleClauses` and
`Breakdown.CertCell.InstanceSplit.ValuesFlipClauses` in
`NavierStokes.Unforced.CertCell.StatementDefs`. The first theorem is used in
`NavierStokes.Unforced.CertCell.TopStatements` and in
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownCompose`, where
`Breakdown.CertCell.Instance.isAdmissibleWeak_of_parts` turns the result into
`Breakdown.CoerciveWeak.IsAdmissibleWeak`. The structures are used in
`NavierStokes.Unforced.CertCell.ShapeJunction`.

## What stays open

The module proves no estimate. The shape clauses are derived from the given shape in other
modules, and the enclosure clauses are a condition of the cell system (`enclosure_numbers`).
-/

@[expose] public section

open scoped ENNReal ComplexOrder
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace InstanceSplit

open Instance

/-- The eight clauses on the period `P`, the weight `w` with lower bound `w₀`, and the harmonics of
`W`. `P` and `w₀` are positive, `w` is measurable, axisymmetric and at least `w₀`, and the set
`h.harmonics` is closed under negation and contains `(0, 0)`. Each component of `W` is the sum over
`β ∈ h.harmonics` of the real parts of `modeVel β W`. -/
structure ShapeAdmissibleClauses (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ) (W : ℝ → Space → Space)
    (w₀ : ℝ) : Prop where
  period_pos : 0 < P
  weight_pos : 0 < w₀
  weight_lower : ∀ y, w₀ ≤ w y
  weight_measurable : Measurable w
  weight_axi : IsAxisymmetric w
  harmonics_neg : ∀ β ∈ h.harmonics, -β ∈ h.harmonics
  harmonics_zero : (0, 0) ∈ h.harmonics
  harmonics_span : ∀ σ y i, W σ y i = ∑ β ∈ h.harmonics, (modeVel β W σ y i).re

/-- The shape clauses and the enclosure clauses together give the 23 clauses of
`OtherAdmissibleClauses`. That is, `ShapeAdmissibleClauses P h w W w₀` and
`EnclosureAdmissibleClauses m P h W HW epsSup epsGradSup ratio` imply `OtherAdmissibleClauses m P h
w W HW w₀ epsSup epsGradSup ratio`. The first has the eight clauses on the period, the weight and
the set of harmonics, the second the other 15: bounds of the amplitudes and of the speeds,
frequencies of one sign, sums of weights. -/
theorem otherAdmissibleClauses_of_split {C : Type} {nE nM : ℕ} {m : PieceWeights C nE nM} {P : ℝ}
    {h : HarmonicBounds} {w : Space → ℝ} {W : ℝ → Space → Space}
    {HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {w₀ epsSup epsGradSup ratio : ℝ}
    (hf : ShapeAdmissibleClauses P h w W w₀) (he : EnclosureAdmissibleClauses m P h W HW epsSup epsGradSup ratio) :
    OtherAdmissibleClauses m P h w W HW w₀ epsSup epsGradSup ratio where
  period_pos := hf.period_pos
  weight_pos := hf.weight_pos
  weight_lower := hf.weight_lower
  weight_measurable := hf.weight_measurable
  weight_axi := hf.weight_axi
  harmonics_neg := hf.harmonics_neg
  harmonics_zero := hf.harmonics_zero
  harmonics_span := hf.harmonics_span
  ampW_ge := he.ampW_ge
  ampGradW_ge := he.ampGradW_ge
  ampVort_ge := he.ampVort_ge
  ampGradVort_ge := he.ampGradVort_ge
  supVort_ge := he.supVort_ge
  supGradVort_ge := he.supGradVort_ge
  epsSpeed_ge := he.epsSpeed_ge
  muSpeed_ge := he.muSpeed_ge
  eps_oneSided := he.eps_oneSided
  mu_oneSided := he.mu_oneSided
  mu_ratio := he.mu_ratio
  ratio_nonneg := he.ratio_nonneg
  eps_sum_le := he.eps_sum_le
  eps_grad_sum_le := he.eps_grad_sum_le
  conv_le := he.conv_le

/-- Two clauses on the flip: the weight `w` is invariant under `flipPoint`, and the set of harmonics
`h.harmonics` is closed under `flipLabel`. -/
structure ShapeFlipClauses (h : HarmonicBounds) (w : Space → ℝ) : Prop where
  weight_flip : ∀ y, w (flipPoint y) = w y
  harmonics_flip : ∀ β ∈ h.harmonics, flipLabel β ∈ h.harmonics

/-- `ShapeFlipClauses h w` and `ValuesFlipClauses m h` give the eight clauses of
`OtherFlipClauses m h w`. The first has the two on the weight `w` and on the set of harmonics. The
second has the other six: the amplitudes and suprema of `h` are invariant under `flipPoint` (the
amplitudes with `flipLabel` on the label) and under the rotations `axialRot`, and the speeds of the
pieces of `m` are axisymmetric. -/
theorem otherFlipClauses_of_split {C : Type} {nE nM : ℕ} {m : PieceWeights C nE nM} {h : HarmonicBounds}
    {w : Space → ℝ} (hf : ShapeFlipClauses h w) (ht : ValuesFlipClauses m h) : OtherFlipClauses m h w where
  weight_flip := hf.weight_flip
  harmonics_flip := hf.harmonics_flip
  amplitudes_flip := ht.amplitudes_flip
  sups_flip := ht.sups_flip
  amplitudes_axi := ht.amplitudes_axi
  sups_axi := ht.sups_axi
  eps_speed_axi := ht.eps_speed_axi
  mu_speed_axi := ht.mu_speed_axi

end InstanceSplit

end CertCell

end Breakdown

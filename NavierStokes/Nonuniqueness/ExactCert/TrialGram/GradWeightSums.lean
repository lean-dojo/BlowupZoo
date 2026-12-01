/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.GradPrograms
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.Trial.GradPrograms

/-!
# The sums of the integer weights of the gradient rule

## Motivation

The bound of the gradient form of decaying fields from node approximations
(`sum_integral_norm_sq_sum_smul_fderiv_le_of_nodes`, `Exact/Trial/NodeGram.lean`) has an error
term with the product `(∑ₐ ωₐ) (∑_b ω'_b)` of the sums of the upper weights of the rule. What
are these sums for the integer weights that the gradient rows of (4.80) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) use?

## The idea

The two sums are computed by compiled code when this module is elaborated. Nothing is trusted
in that step: the kernel evaluates the same sums and compares. The first has the `302` row
weights `m (2⁶⁴ + m)`, `m = massTanWeight`, from the words of the rule `606`; the second the
`613` upper sine weights from the words of the rule `612`.

## Main results

All for one example, the rules `606` and `612` with level 8's words.

* `trialGradRowWeightSum`, `sum_gradRowWeight`: the sum of `gradRowWeight` over the rows `1` to
  `302`, and `trialGradRowWeightSum_le`: it is at most `1498449373 · 2¹²⁸`.
* `trialGradSinWeightSum`, `sum_sinWeightUpper`: the sum of `sinWeightUpper 612 100` over the
  nodes `0` to `612`, and `trialGradSinWeightSum_le`: it is at most `612 · 2¹⁰⁰ + 2⁴⁹`.

## Relations

`gradRowWeight` is that of `Exact/Trial/GradRowPrograms.lean`: `2¹²⁸` times an upper bound of
`sin² β / cos⁴ β` (`Exact/Trial/GradWeights.lean`, where the weight `gradOmega` of a row is
`π / 606` times it over `2¹²⁸`). `sinWeightUpper` is SymLean's
(`CAS/Numerics/SinWeightBounds.lean`), on the scale `612 · 2¹⁰⁰`; `gradAngularWeight` uses it
for ten of the eleven stored matrices. Level 8's twin for the mass rows is
`EvenMass.massRowWeight_sum`. `GradTotal.lean` uses the first sum for the weights `gradOmega`
(`sum_gradOmega_le`), and `GradBound.lean` for the bound of the gradient form (the hypothesis
`hW` of `even_grad_amplification_le_of_families`). `GradSinWeightsCheck.lean` uses the second sum:
every weight is below `2¹²⁸`, so the stored row of the weights is read slot by slot.

## What stays open

Nothing for the two sums.
The eleventh matrix has the weights `sinWeightUpper` times the square of `cosUpperWord`; their
sum is not here.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.SpectralProfile (trigTableLiteral606 trigTableLiteral612)

/-- The sum of the integer weights `gradRowWeight` of the `β` rows `1` to `302` of the gradient
rule. Computed during elaboration. -/
def trialGradRowWeightSum : ℕ :=
  computed_nat% (natSum 302 fun a ↦ gradRowWeight trigTableLiteral606 (a + 1))

/-- The kernel evaluates the sum of the `302` row weights and finds the stored number. -/
theorem natSum_gradRowWeight :
    natSum 302 (fun a ↦ gradRowWeight trigTableLiteral606 (a + 1)) = trialGradRowWeightSum := by
  cega

/-- **The row weights of the gradient rule sum to `trialGradRowWeightSum`**: the sum over the
rows `1` to `302`; the rows `0` and `303` have weight zero in the rule. -/
theorem sum_gradRowWeight :
    ∑ a ∈ range 302, gradRowWeight trigTableLiteral606 (a + 1) = trialGradRowWeightSum := by
  rw [← natSum_eq_sum]
  exact natSum_gradRowWeight

/-- The sum of the row weights is at most `1498449373 · 2¹²⁸`. -/
theorem trialGradRowWeightSum_le : trialGradRowWeightSum ≤ 1498449373 * 2 ^ 128 := by
  cega

/-- The sum of the integer upper sine weights `sinWeightUpper 612 100` of the `613` nodes of the
rule in `θ`. Computed during elaboration. -/
def trialGradSinWeightSum : ℕ :=
  computed_nat% (natSum 613 fun b ↦ sinWeightUpper 612 100 (cosWord 612 trigTableLiteral612) b)

/-- The kernel evaluates the sum of the `613` upper sine weights and finds the stored number. -/
theorem natSum_sinWeightUpper :
    natSum 613 (fun b ↦ sinWeightUpper 612 100 (cosWord 612 trigTableLiteral612) b) =
      trialGradSinWeightSum := by
  cega

/-- **The upper sine weights of the rule in `θ` sum to `trialGradSinWeightSum`.** -/
theorem sum_sinWeightUpper :
    ∑ b ∈ range 613, sinWeightUpper 612 100 (cosWord 612 trigTableLiteral612) b =
      trialGradSinWeightSum := by
  rw [← natSum_eq_sum]
  exact natSum_sinWeightUpper

/-- The sum of the upper sine weights is at most `612 · 2¹⁰⁰ + 2⁴⁹`: on the scale
`612 · 2¹⁰⁰` of the weights it is at most `1 + 2⁻⁶⁰`. -/
theorem trialGradSinWeightSum_le : trialGradSinWeightSum ≤ 612 * 2 ^ 100 + 2 ^ 49 := by
  cega

end NavierStokes.Nonuniqueness.Exact.November

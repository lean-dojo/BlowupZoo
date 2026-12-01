/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Odd.ResidualRule
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.TableField

/-!
# Stored odd fields and their residuals are known through tables

## Motivation

The bounds (4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) need integrals
over `ℝ³` of products of two fields of two kinds: a stored odd field, and the residual
`(L_A - λ) v - ∇q` of a stored odd field at a profile. Each kind has a rule on the nodes of the
period for its own square. Is there one rule for every pair, of the same kind or not, and for
their combinations?

## The idea

Both kinds are known through tables in the sense of `IsTableField`
(`Upstream/PDEAtlas/CoordinateSystems/Spherical/TableField.lean`): the stored field through its
weighted velocity tables, the residual through `rawResidualTrig`, with the scale of the field
and the parities of a velocity in `θ`. The rule `IsTableField.integral_inner_eq_periodRule`
then gives the pairing of any two of them with one scale as a sum over the nodes, and sums,
differences and multiples of such fields are covered by `IsTableField.add`, `sub`, `const_smul`
and `resize`. The condition on the nodes is read from the degrees of the two tables: for two
residuals at a profile of degree `N` in `β` it is `Nn > Nβ + Nβ'`, for a residual and a stored
field `Nn > Nβ + 2M' + 3`.

## Main results

Both for all stored odd fields of positive scale, of any sizes (scope: all).

* `Eigenpair.CandidateCoefficients.isTableField_cartesianVelocity`: the velocity of a stored odd
  field with its weighted velocity tables.
* `Eigenpair.CandidateCoefficients.isTableField_rawResidual`: the residual at a profile of the
  same scale and any number `λ`, with the residual tables of any admissible degrees.
* Two `example`s: the rules of `Exact/Odd/ResidualRule.lean` for the mass of one field and for
  the energy of one residual are cases of `IsTableField.integral_inner_eq_periodRule`.

## Relations

Uses `memLp_two_cartesianVelocity`, `inner_frame_cartesianVelocity_weighted`,
`weightedVelocityTrig_parityAtθ_zero`, `weightedVelocityTrig_parityAtθ_pi_div_two`,
`memLp_rawResidual` (`Exact/Odd/ResidualRule.lean`), `inner_frame_rawResidual`,
`rawResidualTrig_parityAtθ_zero` and `rawResidualTrig_parityAtθ_pi_div_two`
(`Exact/Odd/ResidualTable.lean`). The rule for a pair of stored fields,
`integral_inner_cartesianVelocity_pair_eq_periodRule` (`Candidates/OddGramRule.lean`), is the
general rule at two instances of the first statement.

## What stays open

No program computes the values of a residual table at the nodes. The two rules of
`Exact/Odd/ResidualRule.lean` keep their own proofs; that module is below this one.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems
  PDE.CoordinateSystems.Spherical CAS.Analysis
open NavierStokes.Nonuniqueness.FiniteRank (velocityParityθ₀ velocityParityθπ)
open scoped RealInnerProductSpace

variable {M L N K Nβ Nθ : ℕ} (B : CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-- **A stored odd field is known through its weighted velocity tables**: for a positive scale
it is square integrable, its weighted frame components off the axis are the values of
`weightedVelocityTrig`, and the tables have the parities of a velocity in `θ`. -/
theorem isTableField_cartesianVelocity (hs : 0 < B.scale) :
    IsTableField B.scale velocityParityθ₀ velocityParityθπ B.cartesianVelocity
      B.weightedVelocityTrig where
  memLp := B.memLp_two_cartesianVelocity hs
  frame_eq _ hβ _ hθ φ k := B.inner_frame_cartesianVelocity_weighted hs hβ hθ φ k
  parityθ₀ := B.weightedVelocityTrig_parityAtθ_zero
  parityθπ := B.weightedVelocityTrig_parityAtθ_pi_div_two

/-- **The residual of a stored odd field at a profile is known through its residual tables.**
For a profile `A` and a stored odd field `B` of the same positive scale, every number `λ` and
all degrees `(Nβ, Nθ)` that the residual table admits, the field `(L_A - λ) v - ∇q` is square
integrable, its weighted frame components off the axis are the values of `rawResidualTrig`, and
the tables have the parities of a velocity in `θ`. -/
theorem isTableField_rawResidual (hs : 0 < B.scale) (hA : A.scale = B.scale) (lam : ℝ)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) :
    IsTableField B.scale velocityParityθ₀ velocityParityθπ (B.rawResidual A lam)
      (fun k ↦ (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ)) where
  memLp := B.memLp_rawResidual A hs (hA ▸ hs) lam
  frame_eq _ hβ _ hθ φ k := B.inner_frame_rawResidual A hs hA hβ hθ φ lam h₁ h₂ k
  parityθ₀ := B.rawResidualTrig_parityAtθ_zero A h₁ h₂ lam
  parityθπ := B.rawResidualTrig_parityAtθ_pi_div_two A h₁ h₂ lam

/-- The rule for the mass of one stored odd field is the general rule at the field twice. -/
example : type_of% @integral_inner_cartesianVelocity_eq_periodRule := by
  intro M L B hs Nn P hN hP hLP
  exact (B.isTableField_cartesianVelocity hs).integral_inner_eq_periodRule
    (B.isTableField_cartesianVelocity hs) hs hN hP hLP

/-- The rule for the energy of one residual is the general rule at the residual twice. -/
example : type_of% @integral_inner_rawResidual_eq_periodRule := by
  intro M L N K Nβ Nθ B A hs hA lam h₁ h₂ Nn P hN hP hNP
  exact (B.isTableField_rawResidual A hs hA lam h₁ h₂).integral_inner_eq_periodRule
    (B.isTableField_rawResidual A hs hA lam h₁ h₂) hs hN hP hNP

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

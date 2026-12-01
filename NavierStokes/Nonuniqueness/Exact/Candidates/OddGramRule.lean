/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGram
public import NavierStokes.Nonuniqueness.Exact.Candidates.OddTableField

/-!
# The Gram matrix `H` and the masses `b` of the odd inverse fields as node sums

## Motivation

The bounds of the odd family ask for enclosures of `H i j = ∫ ⟨Φ_i, Φ_j⟩` and of
`b_j = ∫ ⟨Φ_j, v̄⟩`, integrals over `ℝ³` of stored fields (`Candidates/OddGram.lean`). On which
finite sums do these 350 numbers rest, with no remainder?

## The idea

In the compactified variables `x = s tan β · ω` the product of two stored odd fields of one
scale, times `sin² β / cos⁴ β`, is a sum of three products of weighted velocity tables. The
products are trigonometric polynomials of degree below `N` in `β` when `N > 4M + 6`, so the
rule on the `2N` points `j π / N` of the full period integrates them over `[0, π/2]` exactly,
and the sine rule on `P + 1` nodes is exact in `θ` when `P ≥ 2L`. This is the rule for two
fields known through tables (`IsTableField.integral_inner_eq_periodRule`) at two stored fields.
The fields `Φ_i` and the raw eigenfunction have the scale `22` and the degrees `M = 300`,
`L = 150`, and `v̄` is the raw eigenfunction over its norm.

## Main results

* `Eigenpair.CandidateCoefficients.integral_inner_cartesianVelocity_pair_eq_periodRule`
  (scope: all pairs of stored odd fields with the same positive scale, all `N > 4M + 6`,
  `P ≥ 2L`): `∫ ⟨v, v'⟩ = 4π s³ ∑_{j < 2N} ∑_{m ≤ P} W_j ω_m ∑_k (w v)_k (w v')_k` at the nodes.
* `November.gramPhiRawOdd_eq_periodRule` (one example): the entry `H i j` as this sum, for
  `N > 1206` and `P ≥ 300`.
* `November.massPhiVbar_eq_periodRule` (one example): `b_j` as this sum over the norm of the
  raw eigenfunction, by `massPhiVbar_eq_inv_mul_integral`.

## Relations

The rule is `PDE.CoordinateSystems.Spherical.IsTableField.integral_inner_eq_periodRule`
(`Upstream/PDEAtlas/CoordinateSystems/Spherical/TableField.lean`, staged) at
`isTableField_cartesianVelocity` (`Candidates/OddTableField.lean`), and the tables are
`weightedVelocityTrig` of `Exact/Odd/ResidualRule.lean`, whose
`integral_inner_cartesianVelocity_eq_periodRule` is the case of one field: it follows from the
pair statement at `B' = B`, and its own proof has the quadrant step inline. Level 8 has the
pair statement for its own odd layout with the quarter rule
(`FiniteRank.OddCoefficients.integral_inner_cartesianVelocity_eq_nodes`). The numbers are
bounded by theorems, on the rule of `Candidates/OddGramSplit.lean`: every entry of `H` is
within `0.0099` of its stored centre (`OddMatrix.gramPhiRawOdd_enclosure`,
`ExactCert/OddMatrix/MassEnclosure.lean`), and `|b_j| ≤ 1.9·10⁻⁵`
(`OddFields.abs_massPhiVbar_le`, `ExactCert/OddFields/CrossFinal.lean`).

## What stays open

Nothing is enclosed here. A certificate needs the values of the weighted tables of the 25
fields and of the raw eigenfunction at the nodes, with their rounding, and the weights `W_j`;
no program computes them on the full period. The Gram matrix `D_φ` of the gradients and the
numbers `d`,
`d₀` have the same statement in `Candidates/OddGradientRule.lean`. For the masses the rule on
the full period is not the only one: the first column is orthogonal to the later columns, so
`H` and `b` are also sums over the nodes of `[0, π/2]` with positive weights
(`Candidates/OddGramSplit.lean`). The one-field statement of `ResidualRule.lean` keeps its own
proof; an `example` of `Candidates/OddTableField.lean` derives it from the general rule.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems
  PDE.CoordinateSystems.Spherical CAS.Analysis
open NavierStokes.Nonuniqueness.FiniteRank (velocityParityθ₀ velocityParityθπ)
open scoped RealInnerProductSpace

variable {M L : ℕ}

/-- **The pairing of two stored odd fields as a node sum.** For stored odd fields `B`, `B'` with
the same positive scale `s` and every `N > 4M + 6`, `P ≥ 2L`,
`∫ ⟨v, v'⟩ = 4π s³ ∑_{j < 2N} ∑_{m ≤ P} W_j ω_m ∑_k (w v)_k (w v')_k` at the nodes
`(j π/N, m π/(2P))`, with the weighted velocity tables of the two fields. At `B' = B` this is the
mass `integral_inner_cartesianVelocity_eq_periodRule`. -/
theorem integral_inner_cartesianVelocity_pair_eq_periodRule (B B' : CandidateCoefficients M L)
    (hs : 0 < B.scale) (hss : B'.scale = B.scale) {Nn P : ℕ}
    (hN : 2 * M + 3 + (2 * M + 3) < Nn) (hP : 0 < P) (hLP : (2 * L + 2 * L) / 2 ≤ P) :
    ∫ x, ⟪B.cartesianVelocity x, B'.cartesianVelocity x⟫ =
      4 * Real.pi * B.scale ^ 3 * ∑ j : Fin (2 * Nn), ∑ m : Fin (P + 1),
        quarterPeriodWeight Nn j * quarterSinWeight P m *
          ∑ k, (B.weightedVelocityTrig k).eval (j * Real.pi / Nn) (m * Real.pi / (2 * P)) *
            (B'.weightedVelocityTrig k).eval (j * Real.pi / Nn) (m * Real.pi / (2 * P)) := by
  have hB' : IsTableField B.scale velocityParityθ₀ velocityParityθπ B'.cartesianVelocity
      B'.weightedVelocityTrig := by
    rw [← hss]
    exact B'.isTableField_cartesianVelocity (hss ▸ hs)
  exact (B.isTableField_cartesianVelocity hs).integral_inner_eq_periodRule hB' hs hN hP hLP

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory PDE.Analysis CAS.Analysis NavierStokes.SpectralProfile
open scoped RealInnerProductSpace

/-- **The entry `H i j` as a node sum**: for `N > 1206` and `P ≥ 300`,
`∫ ⟨Φ_i, Φ_j⟩ = 4π · 22³ ∑_{a < 2N} ∑_{m ≤ P} W_a ω_m ∑_k (w Φ_i)_k (w Φ_j)_k` at the nodes
`(a π/N, m π/(2P))`, with the weighted velocity tables of the two raw odd inverse fields. -/
theorem gramPhiRawOdd_eq_periodRule (i j : Fin 25) {Nn P : ℕ} (hN : 1206 < Nn)
    (hP : 300 ≤ P) :
    gramPhiRawOdd i j =
      4 * Real.pi * 22 ^ 3 * ∑ a : Fin (2 * Nn), ∑ m : Fin (P + 1),
        quarterPeriodWeight Nn a * quarterSinWeight P m *
          ∑ k, ((rawInverseOdd i).weightedVelocityTrig k).eval (a * Real.pi / Nn)
              (m * Real.pi / (2 * P)) *
            ((rawInverseOdd j).weightedVelocityTrig k).eval (a * Real.pi / Nn)
              (m * Real.pi / (2 * P)) := by
  have h := (rawInverseOdd i).integral_inner_cartesianVelocity_pair_eq_periodRule
    (rawInverseOdd j) (by rw [rawInverseOdd_scale]; norm_num)
    (by rw [rawInverseOdd_scale, rawInverseOdd_scale]) (Nn := Nn) (P := P) (by omega)
    (by omega) (by omega)
  rw [rawInverseOdd_scale] at h
  exact h

/-- The mass `b_j` is the pairing of the raw odd inverse field with the raw eigenfunction over
the norm of the raw eigenfunction. -/
theorem massPhiVbar_eq_inv_mul_integral (j : Fin 25) :
    massPhiVbar j = rawNorm⁻¹ *
      ∫ x, ⟪(rawInverseOdd j).cartesianVelocity x, rawEigenfunction.cartesianVelocity x⟫ := by
  rw [massPhiVbar, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [vbar, real_inner_smul_right]

/-- **The mass `b_j` as a node sum**: for `N > 1206` and `P ≥ 300`, `∫ ⟨Φ_j, v̄⟩` is
`‖v_raw‖⁻¹ · 4π · 22³ ∑_{a < 2N} ∑_{m ≤ P} W_a ω_m ∑_k (w Φ_j)_k (w v_raw)_k` at the nodes, with
the weighted velocity tables of the raw odd inverse field and of the raw eigenfunction. -/
theorem massPhiVbar_eq_periodRule (j : Fin 25) {Nn P : ℕ} (hN : 1206 < Nn) (hP : 300 ≤ P) :
    massPhiVbar j =
      rawNorm⁻¹ * (4 * Real.pi * 22 ^ 3 * ∑ a : Fin (2 * Nn), ∑ m : Fin (P + 1),
        quarterPeriodWeight Nn a * quarterSinWeight P m *
          ∑ k, ((rawInverseOdd j).weightedVelocityTrig k).eval (a * Real.pi / Nn)
              (m * Real.pi / (2 * P)) *
            (rawEigenfunction.weightedVelocityTrig k).eval (a * Real.pi / Nn)
              (m * Real.pi / (2 * P))) := by
  have h := (rawInverseOdd j).integral_inner_cartesianVelocity_pair_eq_periodRule
    rawEigenfunction (by rw [rawInverseOdd_scale]; norm_num)
    (by rw [rawEigenfunction_scale, rawInverseOdd_scale]) (Nn := Nn) (P := P) (by omega)
    (by omega) (by omega)
  rw [rawInverseOdd_scale] at h
  rw [massPhiVbar_eq_inv_mul_integral, h]

end NavierStokes.Nonuniqueness.Exact.November

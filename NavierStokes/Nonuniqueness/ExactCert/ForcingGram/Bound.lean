/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Totals
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.RowBound
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.Bound
public import Upstream.SymLean.Numerics.LDLProposal
public import Upstream.SymLean.Numerics.SandwichProposal
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Totals
public meta import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.RowBound
public meta import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.Total
public meta import Upstream.SymLean.Numerics.LDLProposal
public meta import Upstream.SymLean.Numerics.SandwichProposal

/-!
# The dense check of (4.83) for the November data

## Motivation

(4.83) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is `Θ_F^U ≤ 0.0638`:
`‖∑ⱼ (f, q_j^U) F_j^U‖ ≤ 0.0638 ‖f‖` for every square integrable `f`. The 1,211 rows of the
Gram matrix of the fields `F_j^U` are stored and checked by the kernel, and their weighted
totals are known. Is the integer matrix read from the totals small enough for (4.83)?

## The idea

Yes, for the constants chosen here. Remark 8 of the paper bounds the norm by matrices `U`, `V`
above the Gram matrices of the fields `q_j^U` and `F_j^U` with `U V U ⪯ 0.0638² U`. The matrix
`U` is that of the node family of (4.84) (`evenQUpper evenQTotalLit`, `ExactCert/EvenQGram/`).
The matrix `V = forcingUpperVz / 2⁴⁰` is
`forcingVz` for the mass bound `0.999`, the Young parameter `η = 1/100` and the pointwise error
`δ = 10⁻⁵` of a forcing value in the constants `forcingKappa`, `forcingEps`, `forcingEpsT` of a
row. The kernel checks an `LDLᵀ` factor of the integer matrix `10⁸ (0.0638² U - U V U)` that
compiled code proposes during elaboration. The check has no rounding and no shift.

## Main results

All for one example, the November data.

* `forcingUpperVz`: the integer upper matrix on the grid `2⁻⁴⁰`.
* `forcingSandwich_ldlt`: the dense check of `10⁸ (0.0638² U - U V U)`.
* `even_forcing_le_of_rowBounds`: (4.83) from two hypotheses: the mass of the raw eigenfunction is
  at least `0.999`, and for every row `j < 1211` the form of the row and the trace of its part of
  the first column are bounded by the stored value of the row with the constants above.

## Relations

`even_forcing_le_of_rows`, `forcingVz` (`Exact/Transport/ForcingUpper.lean`); `forcingTotals`,
`forcingWeightSumA`, `forcingWeightSumB`, `forcingTraceTotal` (`Totals.lean`);
`forcingWeights_le` (`WeightSums.lean`); `forcingRowValue` (`RowSums.lean`); `forcingKappa`,
`forcingEps`, `forcingEpsT` (`RowBound.lean`); `abs_integral_inner_qEven_sub_evenQGramQ_le`,
`evenQUpper_ldlt` (`ExactCert/EvenQGram/Bound.lean`); `CAS.Numerics.sandwichProposal` (staged
for SymLean in `Upstream/SymLean/Numerics/SandwichProposal.lean`).
The twins for (4.79) and (4.80) are `ExactCert/TrialGram/Bound.lean` and `GradBound.lean`.

## What stays open

(4.83) is not proved here. The bounds of the rows, the second hypothesis of
`even_forcing_le_of_rowBounds`, follow from the passed checks and the statement `EigenRowsNear`
about the stored eigenfunction (`Final.lean`: `even_forcing_le_of_mass_of_near`); that statement is
the theorem `eigenRowsNear` (`EigenNear.lean`). The lower bound of the mass is
`forcingMass_le_integral` (`EvenForcingBound.lean`), from the row checks of the certificate of the
eigenpair, and (4.83) with no hypothesis is `even_forcing_le` there.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics MeasureTheory NavierStokes.SpectralProfile PDE.Analysis
open scoped RealInnerProductSpace

/-- The lower bound `0.999` of the mass of the raw eigenfunction that the dense check uses. -/
def forcingMassQ : ℚ := 999 / 1000

/-- The Young parameter `η = 1/100` of the bounds of the rows. -/
def forcingEtaQ : ℚ := 1 / 100

/-- The pointwise error `δ = 10⁻⁵` of a forcing value that the dense check allows. -/
def forcingDeltaQ : ℚ := 1 / 10 ^ 5

/-- The integer upper matrix of the form of the fields `F_j^U` on the grid `2⁻⁴⁰`, from the
weighted totals of the stored rows and the constants `forcingMassQ`, `forcingEtaQ`,
`forcingDeltaQ`. -/
def forcingUpperVz : Fin 18 → Fin 18 → ℤ :=
  forcingVz forcingMassQ (forcingKappa forcingEtaQ) (forcingEps forcingEtaQ forcingDeltaQ)
    (forcingEpsT forcingEtaQ forcingDeltaQ) (2 ^ 80) (fun k ↦ slot 256 k forcingTotals)
    forcingWeightSumA forcingWeightSumB forcingTraceTotal

/-- A proposal of an `LDLᵀ` factor of `10⁸ (0.0638² U - U V U)` on the scale `2 ^ 120`, shifted
by `10⁻⁵`, computed during elaboration. -/
def forcingSandwichFactor : ℕ :=
  computed_nat% (sandwichProposal 256 120 (evenQUpper evenQTotalLit)
    (forcingVz (999 / 1000) (forcingKappa (1 / 100)) (forcingEps (1 / 100) (1 / 10 ^ 5))
      (forcingEpsT (1 / 100) (1 / 10 ^ 5)) (2 ^ 80) (fun k ↦ slot 256 k forcingTotals)
      forcingWeightSumA forcingWeightSumB forcingTraceTotal)
    40 40 (638 ^ 2) ((10 ^ 4) ^ 2) (2 ^ 120 * 10 ^ 3))

/-- **`U V U ⪯ 0.0638² U`** for the upper matrix `U` of the Gram matrix of the fields `q_j^U`
and the matrix `V = forcingUpperVz / 2⁴⁰`: the dense check of the integer matrix
`10⁸ (0.0638² U - U V U)` passes with the proposed factor and the shift `0`. -/
theorem forcingSandwich_ldlt : ldltCheck
    (sandwichResidual (evenQUpper evenQTotalLit) forcingUpperVz 40 40 (638 ^ 2) ((10 ^ 4) ^ 2))
    (ldltFactor 256 forcingSandwichFactor) (ldltDiagonal 256 forcingSandwichFactor)
    (2 * 40 + 40) 0 = true := by
  cega

/-- **(4.83) from the mass and the bounds of the rows.** If the mass of the raw eigenfunction is
at least `0.999`, and for every row `j < 1211` of the period rule the form of the row is at most
`κ cᵀ σ_j c + ε |c|²` and the trace of its part of the first column at most `κ τ_j + ε_t`, with
`σ_j`, `τ_j` the signed slots of the stored value of the row, `κ = forcingKappa (1/100)`,
`ε = forcingEps (1/100) 10⁻⁵` and `ε_t = forcingEpsT (1/100) 10⁻⁵`, then `Θ_F^U ≤ 0.0638`. The
weights of the rows, the weighted totals and the matrix inequality `U V U ⪯ 0.0638² U` are
kernel checks of this family. -/
theorem even_forcing_le_of_rowBounds
    (hmass : (forcingMassQ : ℝ) ≤ ∫ x, ⟪rawEigenfunction.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫)
    (hq : ∀ j < 1211, ∀ c : Fin 18 → ℝ,
      rawEigenfunction.forcingRowForm rawInverseEven 1 612 (orbitNode 1211 j) c ≤
        (forcingKappa forcingEtaQ : ℝ) * ∑ i : Fin 18, ∑ i' : Fin 18, c i * c i' *
          (signedSlot 128 (18 * (i : ℕ) + (i' : ℕ)) (forcingRowValue j) : ℝ) +
          (forcingEps forcingEtaQ forcingDeltaQ : ℝ) * ∑ i, c i ^ 2)
    (ht : ∀ j < 1211,
      rawEigenfunction.forcingRowTrace₀ rawInverseEven 612 (orbitNode 1211 j) ≤
        (forcingKappa forcingEtaQ : ℝ) * (signedSlot 128 324 (forcingRowValue j) : ℝ) +
          (forcingEpsT forcingEtaQ forcingDeltaQ : ℝ)) : EvenForcingLe :=
  even_forcing_le_of_rows
      (fun _ _ hab ↦ abs_integral_inner_qEven_sub_evenQGramQ_le hab) (by norm_num)
    (by norm_num [forcingMassQ]) hmass (fun j hj ↦ (forcingWeights_le hj).1)
    (fun j hj ↦ (forcingWeights_le hj).2) (fun k hk ↦ weightedSlotSum_forcing hk)
    natSum_forcingWeightA natSum_forcingWeightB weightedSlotSum_forcingTrace hq ht
    forcingSandwich_ldlt evenQUpper_ldlt (by norm_num)

end NavierStokes.Nonuniqueness.Exact.November

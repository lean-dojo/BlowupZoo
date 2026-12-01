/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.MassSums
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.MassFinal
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.Bounds
public import Upstream.SymLean.Numerics.SandwichProposal
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.OddFields.MassSums
public meta import NavierStokes.Nonuniqueness.ExactCert.OddFields.MassFinal
public meta import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.Data
public meta import Upstream.SymLean.Numerics.SandwichProposal

/-!
# The bound (4.81) of the November data

## Motivation

(4.81) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is `Θ_φ^v ≤ 52.1`: the
finite-rank map `G^v f = ∑ⱼ ⟨f, q_j⟩ φ_j` of the odd family is bounded by `52.1` in `L²(ℝ³)`. By
Remark 8 (p. 33) it follows from a matrix inequality between upper matrices of the Gram
matrices of the fields `q_j` and `φ_j`. Do the matrices that the kernel computed for the two
families pass it?

## The idea

The upper matrix `U = upperQ / 2³⁰` of the Gram matrix `GQ` of the fields `q_j` comes from the
node family of the odd sector. The upper matrix `V = massVz massSums / 2³⁰` of the mass form
of the raw odd inverse fields `Φ_j` comes from the 76 batches of the mass rows; it is above
the Gram matrix `H⊥` of the projected fields `φ_j` too, since `H⊥ = H - b bᵀ`. The test is
`U V U ⪯ 52.1² U`, as the authors' code tests it, here as an exact check on integers: a
proposal of an `LDLᵀ` factor of the integer matrix `10² (52.1² U - U V U)` on the scale `2⁹⁰`
is computed when this module is elaborated, and the kernel checks it by Gershgorin's bound.

## Main results

All for one example, the November data.

* `massSandwichFactor`: the proposed factor, computed during elaboration.
* `massSandwich_ldlt`: the dense check of `10² (52.1² U - U V U)` passes.
* `dotProduct_gramPhiOdd_mulVec_le_massVz`: `cᵀ H⊥ c ≤ cᵀ V c` for every `c`.
* `amplification_le : OddAmplificationLe`: the bound (4.81), with no hypothesis.

## Relations

`massVz`, `sum_integral_inner_rawInverseOdd_le_massVz` (`ExactCert/OddFields/MassFinal.lean`);
`massSums`, `massRows_check` (`ExactCert/OddFields/MassSums.lean`); `upperQ`, `upperQ_symm`,
`upperQ_check` (`Data.lean`, `Tests.lean`), `dotProduct_gramQOdd_mulVec_le_upperQ`,
`dotProduct_gramPhiOdd_mulVec_le` (`Bounds.lean`), `odd_amplification_le_of_upper`
(`Exact/Candidates/OddGram.lean`); the staged `CAS.Numerics.sandwichProposal`,
`dotProduct_mulVec_mulVec_le_of_ldltCheck`, `mulVec_surjective_of_ldltCheck`. The even twin is
`November.even_amplification_le` (`ExactCert/TrialGram/Bound.lean`). The `example` of
`Enclosures.lean` is the same bound in the authors' form of the test, from the enclosure of the
entries of `H` at the stored centres (`gramPhiRawOdd_enclosure`, `MassEnclosure.lean`); this module
does not use the centres of `H`.

## What stays open

(4.82) has the same test for the gradients of the fields `φ_j`, with no hypothesis either:
`grad_amplification_le` (`GradientTest.lean`). The entries of `H` are not enclosed from both sides
by this module: `gramPhiRawOdd_enclosure` (`MassEnclosure.lean`) encloses them, from the same 76
batches.
-/

@[expose] public section

-- the factor is computed and the dense check is evaluated in this thread, one after the other
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddMatrix

open MeasureTheory Finset Matrix CAS.Numerics NavierStokes.Nonuniqueness.Exact.November
open NavierStokes.Nonuniqueness.Exact.OddFields
open scoped RealInnerProductSpace

/-- A proposal of an `LDLᵀ` factor of `10² (52.1² U - U V U)` on the scale `2⁹⁰`, shifted by
`1/10` (that is `1/1000` for `52.1² U - U V U`), for `U = upperQ / 2³⁰` and
`V = massVz massSums / 2³⁰`, computed during elaboration. -/
def massSandwichFactor : ℕ :=
  computed_nat% (sandwichProposal 256 90 upperQ (massVz massSums) 30 30 (521 ^ 2) (10 ^ 2)
    (2 ^ 90 / 1000 * 10 ^ 2))

/-- **`U V U ⪯ 52.1² U`** for the upper matrices `U` of the Gram matrix of the fields `q_j` of
the odd family and `V` of the mass form of the odd inverse fields: the dense check of the
integer matrix `10² (52.1² U - U V U)` passes with the proposed factor and the shift `0`. -/
theorem massSandwich_ldlt : ldltCheck
    (sandwichResidual upperQ (massVz massSums) 30 30 (521 ^ 2) (10 ^ 2))
    (ldltFactor 256 massSandwichFactor) (ldltDiagonal 256 massSandwichFactor) (2 * 30 + 30) 0 =
      true := by
  cega

/-- **The integer matrix `massVz massSums` is above `H⊥`**, the Gram matrix of the projected odd
inverse fields: `cᵀ H⊥ c ≤ cᵀ (massVz massSums / 2³⁰) c` for every `c`. The form of `H⊥` is at
most the form of `H`, and the 76 batches of the mass rows bound the form of `H`. -/
theorem dotProduct_gramPhiOdd_mulVec_le_massVz (c : Fin 25 → ℝ) :
    c ⬝ᵥ gramPhiOdd *ᵥ c ≤
      c ⬝ᵥ (Matrix.of fun i j ↦ (massVz massSums i j : ℝ) / 2 ^ 30) *ᵥ c := by
  refine (dotProduct_gramPhiOdd_mulVec_le c).trans ?_
  rw [← CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec]
  refine le_trans (le_of_eq ?_)
    (sum_integral_inner_rawInverseOdd_le_massVz massSums massRows_check c)
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  simp only [gramPhiRawOdd, Matrix.of_apply]
  ring

/-- **(4.81)**, p. 43 of arXiv:2509.25116v3: `Θ_φ^v ≤ 52.1`. For every square integrable `f`,
`‖G^v f‖_{L²} ≤ 52.1 ‖f‖_{L²}`. It is the spectral bound of Remark 8, tested as the authors'
code tests it: upper matrices `U`, `V` of the Gram matrices of the fields `q_j` and `φ_j`, and
the matrix inequality `U V U ⪯ 52.1² U`, here as an exact check on integers. There is no
hypothesis: `U` is above `GQ` by the node family of the odd sector, and `V` is above `H⊥` by the
76 batches of the mass rows of the 25 odd inverse fields. -/
theorem amplification_le : OddAmplificationLe := by
  have hcert := fun x ↦ dotProduct_mulVec_mulVec_le_of_ldltCheck (by norm_num) upperQ_symm
    massSandwich_ldlt x
  have ht : (((521 ^ 2 : ℤ) : ℝ) / ((10 ^ 2 : ℤ) : ℝ)) = (521 / 10) ^ 2 := by norm_num
  rw [ht] at hcert
  exact odd_amplification_le_of_upper dotProduct_gramQOdd_mulVec_le_upperQ
    dotProduct_gramPhiOdd_mulVec_le_massVz hcert
    (mulVec_surjective_of_ldltCheck upperQ_check (by norm_num))

end NavierStokes.Nonuniqueness.Exact.OddMatrix

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.CrossFinal
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.GradSums
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.GradientFinal
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenGradientFinal
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.Bounds
public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGradientProjection
public import Upstream.SymLean.Numerics.SandwichProposal
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.OddFields.GradSums
public meta import NavierStokes.Nonuniqueness.ExactCert.OddFields.GradientFinal
public meta import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.Data
public meta import Upstream.SymLean.Numerics.SandwichProposal

/-!
# The bound (4.82) of the November data from the gradient rows

## Motivation

(4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is `Θ_∇φ^v ≤ 45.6`: the
gradient of the finite-rank map `G^v f = ∑ⱼ ⟨f, q_j⟩ φ_j` of the odd family is bounded by `45.6`
in `L²(ℝ³)`. The fields `φ_j = -(Φ_j - b_j v̄)` are the odd inverse fields after the late
projection, `b_j = ⟨Φ_j, v̄⟩`. The kernel has computed a matrix above the Gram matrix of the
gradients of the raw fields `Φ_j`. What else does (4.82) need, and does the matrix pass the
test of Remark 8? It does: (4.82) is a theorem with no hypothesis.

## The idea

By Young's inequality the form of the Gram matrix `D⊥` of the gradients of the projected
fields is at most `(1 + η)` times the form of the raw matrix `D` plus
`(1 + 1/η) ‖∇v̄‖² |b|² |c|²` (`November.dotProduct_gramGradOdd_mulVec_le_of_raw`). So an upper
matrix of `D`, a bound of the numbers `b_j` and a bound of `d₀ = ‖∇v̄‖²` give an upper matrix of
`D⊥`; the cross pairings `d_j = ⟨∇Φ_j, ∇v̄⟩` of the authors' test are not needed. With
`η = 2⁻¹⁰`, `|b_j| ≤ 1/100` and `d₀ ≤ 2` the matrix is
`V = (1 + 2⁻¹⁰) (κ₁ S + κ₂ I) + (1 + 2¹⁰) · 2 · 25 · 10⁻⁴ I`, with `S` the stored matrix of the 77
batches of the gradient rows. The test is `U V U ⪯ 45.6² U` with the upper matrix `U` of the
Gram matrix of the fields `q_j`, as an exact check on integers: a proposal of an `LDLᵀ` factor
of the integer matrix `10² (45.6² U - U V U)` on the scale `2⁹⁰` is computed when this module is
elaborated, and the kernel checks it by Gershgorin's bound.

The two facts about `v̄` are theorems. The 76 batches of the mass pairings with the stored
eigenfunction give `|b_j| ≤ 1.9·10⁻⁵` and `‖v_raw‖² ≥ 0.999998` (`abs_massPhiVbar_le`,
`le_integral_inner_rawEigenfunction`), which is more than the test asks, and the 77 batches of
the gradient rows of the eigenfunction give `‖∇v_raw‖² ≤ 1.322`, so `d₀ ≤ 2`.

## Main results

All for one example, the November data.

* `gradPerpUpperQ`, `gradPerpVz`: the rational matrix `V` and its integer upper matrix on the
  grid `2⁻³⁰`.
* `dotProduct_gramGradOdd_mulVec_le_gradPerpVz` (hypotheses `|b_j| ≤ 1/100` for the 25 fields
  and `d₀ ≤ 2`): `cᵀ D⊥ c ≤ cᵀ (gradPerpVz / 2³⁰) c` for every `c`.
* `gradSandwichFactor`, `gradSandwich_ldlt`: the proposed factor and the dense check of
  `10² (45.6² U - U V U)`.
* `grad_amplification_le_of_vbar` (the same two hypotheses): the bound (4.82).
* `gradVbarSq_le_two` (no hypothesis): `d₀ = ‖∇v̄‖² ≤ 2`.
* `grad_amplification_le` (no hypothesis): the bound (4.82), `Θ_∇φ^v ≤ 45.6`.

## Relations

`gradUpperQ`, `sum_integral_fderiv_rawInverseOdd_le_gradUpperQ`
(`ExactCert/OddFields/GradientFinal.lean`);
`gradientSums`, `gradientRows_check` (`ExactCert/OddFields/GradSums.lean`); `upperQ`,
`upperQ_symm`, `upperQ_check` (`Data.lean`, `Tests.lean`),
`dotProduct_gramQOdd_mulVec_le_upperQ` (`Bounds.lean`), `odd_grad_amplification_le_of_upper`
(`Exact/Candidates/OddGram.lean`), `dotProduct_gramGradOdd_mulVec_le_of_raw`
(`Exact/Candidates/OddGradientProjection.lean`); the staged `CAS.Numerics.sandwichProposal`,
`floorUpper`, `dotProduct_mulVec_le_floorUpper`, `dotProduct_mulVec_mulVec_le_of_ldltCheck`,
`mulVec_surjective_of_ldltCheck`; for the two facts about `v̄`, `abs_massPhiVbar_le`,
`le_integral_inner_rawEigenfunction` (`ExactCert/OddFields/CrossFinal.lean`) and
`gradVbarSq_le_two_of_mass` (`ExactCert/OddFields/EigenGradientFinal.lean`). The module imports
four kernel families of batches: the gradient rows of the 25 fields (`GradSums.lean`), the
gradient rows of the eigenfunction (`EigenGradSums.lean`), the mass pairings with the
eigenfunction (`CrossSums.lean`) and the mass rows of the 25 fields (`MassSums.lean`, for the
diagonal bounds of `CrossFinal.lean`), and the node family of the odd sector for the matrix
`U`. The twin for (4.81) is `amplification_le` (`MassTest.lean`), which needs no fact about `v̄`:
the mass form of the projected fields is below that of the raw fields. The authors' form of the
test, from enclosures of the 625 entries of `D` and bounds of the numbers `d_j`, is not stated
in this library: no theorem encloses the entries of `D` or bounds the numbers `d_j`, and this
module needs neither.

## What stays open

Nothing for (4.82). The test uses the two facts in a weak form (`|b_j| ≤ 1/100`, `d₀ ≤ 2`)
and has room for it: the largest eigenvalue of `U D` is `2068.3` in floating point, against
`45.6² = 2079.4`. In floating point `|b_j| ≤ 2·10⁻¹⁴`, `d₀ = 1.3198` and `‖v_raw‖² = 1`; the
stored values of the rounded rows read `|⟨Φ_j, v_raw⟩| ≤ 6.7·10⁻¹²` (interpreter, not a proof).
The entries of the matrix `D_φ` are not enclosed. The bound `Θ_s^v ≤ 33.6` of the same
section is `thetaSBound` (`Enclosures.lean`).
-/

@[expose] public section

-- the factor is computed and the dense check is evaluated in this thread, one after the other
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddMatrix

open MeasureTheory Finset Matrix CAS.Numerics NavierStokes.Nonuniqueness.Exact.November
open NavierStokes.Nonuniqueness.Exact.OddFields
open NavierStokes.Nonuniqueness.FiniteRank (dotProduct_smul_add_diagonal_mulVec)
open scoped RealInnerProductSpace

/-- The rational entries of the upper matrix of the Gram matrix `D⊥` of the gradients of the
projected odd inverse fields, for stored values `sums` of the gradient rows:
`(1 + 2⁻¹⁰) gradUpperQ sums + (1 + 2¹⁰) · 2 · 25 · 10⁻⁴ I`. The first part is Young's factor
times the upper matrix of the raw gradients; the second is `(1 + 1/η) d₀ · 25 β²` with
`η = 2⁻¹⁰`, the bound `d₀ ≤ 2` and the bound `β = 1/100` of the numbers `b_j`. -/
def gradPerpUpperQ (sums : ℕ → ℕ) (i j : Fin 25) : ℚ :=
  (1 + 1 / 2 ^ 10) * gradUpperQ sums i j +
    if i = j then (1 + 2 ^ 10) * (2 * (25 * (1 / 100) ^ 2)) else 0

/-- The integer upper matrix of `D⊥` on the grid `2⁻³⁰`: the rational entries rounded down, with
`25` units added on the diagonal. -/
def gradPerpVz (sums : ℕ → ℕ) : Fin 25 → Fin 25 → ℤ :=
  floorUpper (gradPerpUpperQ sums) 30

/-- **The integer matrix `gradPerpVz gradientSums` is above `D⊥`**, the Gram matrix of the
gradients of the projected odd inverse fields, if `|b_j| ≤ 1/100` for the 25 fields and
`d₀ = ‖∇v̄‖² ≤ 2`: `cᵀ D⊥ c ≤ cᵀ (gradPerpVz gradientSums / 2³⁰) c` for every `c`. The 77 batches
of the gradient rows bound the form of the raw matrix `D`
(`sum_integral_fderiv_rawInverseOdd_le_gradUpperQ`), Young's inequality passes to `D⊥`
(`dotProduct_gramGradOdd_mulVec_le_of_raw`), and the rounding is `floorUpper`. -/
theorem dotProduct_gramGradOdd_mulVec_le_gradPerpVz (hb : ∀ i, |massPhiVbar i| ≤ 1 / 100)
    (hd : gradVbarSq ≤ 2) (c : Fin 25 → ℝ) :
    c ⬝ᵥ gramGradOdd *ᵥ c ≤
      c ⬝ᵥ (Matrix.of fun i j ↦ (gradPerpVz gradientSums i j : ℝ) / 2 ^ 30) *ᵥ c := by
  -- the raw matrix is below the rational matrix of the stored values
  have hraw : ∀ x : Fin 25 → ℝ, x ⬝ᵥ gramGradRawOdd *ᵥ x ≤
      x ⬝ᵥ (Matrix.of fun i j ↦ ((gradUpperQ gradientSums i j : ℚ) : ℝ)) *ᵥ x := fun x ↦ by
    rw [← CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec]
    refine le_trans (le_of_eq ?_) (sum_integral_fderiv_rawInverseOdd_le_gradUpperQ gradientSums
      gradientRows_check x)
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [gramGradRawOdd, Matrix.of_apply]
    ring
  have h := dotProduct_gramGradOdd_mulVec_le_of_raw hraw (η := 1 / 2 ^ 10) (by norm_num) hb hd c
  refine h.trans (le_trans (le_of_eq ?_)
    (dotProduct_mulVec_le_floorUpper (gradPerpUpperQ gradientSums) 30 c))
  congr 2
  ext i j
  simp only [gradPerpUpperQ, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij]
    push_cast
    ring
  · rw [ite_eq_right hij, ite_eq_right hij]
    push_cast
    ring

/-- A proposal of an `LDLᵀ` factor of `10² (45.6² U - U V U)` on the scale `2⁹⁰`, shifted by
`1/10` (that is `1/1000` for `45.6² U - U V U`), for `U = upperQ / 2³⁰` and
`V = gradPerpVz gradientSums / 2³⁰`, computed during elaboration. -/
def gradSandwichFactor : ℕ :=
  computed_nat% (sandwichProposal 256 90 upperQ (gradPerpVz gradientSums) 30 30 (456 ^ 2)
    (10 ^ 2) (2 ^ 90 / 1000 * 10 ^ 2))

/-- **`U V U ⪯ 45.6² U`** for the upper matrices `U` of the Gram matrix of the fields `q_j` of
the odd family and `V = gradPerpVz gradientSums / 2³⁰`: the dense check of the integer matrix
`10² (45.6² U - U V U)` passes with the proposed factor and the shift `0`. -/
theorem gradSandwich_ldlt : ldltCheck
    (sandwichResidual upperQ (gradPerpVz gradientSums) 30 30 (456 ^ 2) (10 ^ 2))
    (ldltFactor 256 gradSandwichFactor) (ldltDiagonal 256 gradSandwichFactor) (2 * 30 + 30) 0 =
      true := by
  cega

/-- **(4.82) from the 25 bounds of `b` and the bound of `d₀`**, p. 43 of arXiv:2509.25116v3:
`Θ_∇φ^v ≤ 45.6`, if `|b_j| = |⟨Φ_j, v̄⟩| ≤ 1/100` for the 25 odd inverse fields and
`d₀ = ‖∇v̄‖²_{L²} ≤ 2`. For every square integrable `f`, `‖∇(G^v f)‖_{L²} ≤ 45.6 ‖f‖_{L²}`. It is
the spectral bound of Remark 8: upper matrices `U`, `V` of the Gram matrices of the fields `q_j`
and of the gradients of the fields `φ_j`, and the matrix inequality `U V U ⪯ 45.6² U`, here as
an exact check on integers. `U` is above `GQ` by the node family of the odd sector, and `V` is
above `D⊥` by the 77 batches of the gradient rows of the 25 odd inverse fields and Young's
inequality for the late projection. -/
theorem grad_amplification_le_of_vbar (hb : ∀ i, |massPhiVbar i| ≤ 1 / 100)
    (hd : gradVbarSq ≤ 2) : OddGradAmplificationLe := by
  have hcert := fun x ↦ dotProduct_mulVec_mulVec_le_of_ldltCheck (by norm_num) upperQ_symm
    gradSandwich_ldlt x
  have ht : (((456 ^ 2 : ℤ) : ℝ) / ((10 ^ 2 : ℤ) : ℝ)) = (456 / 10) ^ 2 := by norm_num
  rw [ht] at hcert
  exact odd_grad_amplification_le_of_upper dotProduct_gramQOdd_mulVec_le_upperQ
    (dotProduct_gramGradOdd_mulVec_le_gradPerpVz hb hd) hcert
    (mulVec_surjective_of_ldltCheck upperQ_check (by norm_num))

/-- **`d₀ = ‖∇v̄‖²_{L²} ≤ 2`** for the normalized eigenfunction `v̄ = v_raw / ‖v_raw‖` of the
November data, with no hypothesis. The 77 batches of the gradient rows of the stored
eigenfunction give `‖∇v_raw‖² ≤ 1.322` (`integral_sum_inner_fderiv_rawEigenfunction_le`), the 76
batches of the mass pairings give `‖v_raw‖² ≥ 0.999998` (`le_integral_inner_rawEigenfunction`),
and `gradVbarSq_le_two_of_mass` puts the two together; it asks `9/10` of the mass only. In
floating point `d₀ = 1.3198`. -/
theorem gradVbarSq_le_two : gradVbarSq ≤ 2 :=
  gradVbarSq_le_two_of_mass
    ((by norm_num : (9 : ℝ) / 10 ≤ 999998 / 10 ^ 6).trans le_integral_inner_rawEigenfunction)

/-- **(4.82)** of Hou, Wang and Yang, p. 43 of arXiv:2509.25116v3, for the November data, with
no hypothesis: `Θ_∇φ^v ≤ 45.6`. For every square integrable `f`, the gradient of
`G^v f = ∑ⱼ ⟨f, q_j⟩ φ_j` satisfies `‖∇(G^v f)‖_{L²} ≤ 45.6 ‖f‖_{L²}`, where
`φ_j = -(Φ_j - b_j v̄)` are the 25 odd inverse fields after the late projection. It is one of
the nine bounds of Section 4.5.1 on the finite-rank corrections, which
`November.propositions_of_printed` (`Exact/Candidates/EigenpairPerturbation.lean`) takes as
hypotheses. The proof is the test of Remark 8 as an exact check on integers
(`grad_amplification_le_of_vbar`) with the two facts about `v̄` from the kernel:
`|b_j| ≤ 1/100` from the mass pairings of the 25 fields with the stored eigenfunction
(`abs_massPhiVbar_le`, which proves `1.9·10⁻⁵`) and `d₀ ≤ 2` (`gradVbarSq_le_two`). Four kernel
families of batches enter: the gradient rows of the 25 fields, the gradient rows of the
eigenfunction, the mass pairings with the eigenfunction and the mass rows of the 25 fields;
with the node family of the odd sector for the matrix `U`. -/
theorem grad_amplification_le : OddGradAmplificationLe :=
  grad_amplification_le_of_vbar (fun i ↦ (abs_massPhiVbar_le i).trans (by norm_num))
    gradVbarSq_le_two

end NavierStokes.Nonuniqueness.Exact.OddMatrix

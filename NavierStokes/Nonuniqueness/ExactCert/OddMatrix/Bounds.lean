/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.Tests
public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.Bound
public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGram
public import Upstream.SymLean.Numerics.UpperLDL

/-!
# (4.81) for the November data from enclosures of two Gram matrices, and the matrix `U` of the tests

## Motivation

(4.81) of arXiv:2509.25116v3 (p. 43) is `Θ_φ^v ≤ 52.1`: the map `G^v` is bounded on `L²`. The
authors test it on stored centres of two Gram matrices with radii. How accurately do the
integrals of the stored fields have to be known for that test, and is the matrix `U` of the
tests of (4.81) and (4.82) above the Gram matrix `GQ`?

## The idea

The bound follows from the Gram matrices `GQ` of the fields `q_j^v` and `H` of the raw inverse
fields `Φ_j`, through Remark 8. Let every entry of `GQ` be within `2^-10 / 25` of its centre,
and every entry of `H` within `2 / 25` of its centre. Then `GQ` lies below the centre plus
`2^-10` on the diagonal, and `H` below its centre plus `2`, in the order of quadratic forms.
The projected matrix `H⊥ = H - b bᵀ` lies below `H`. For these two upper matrices `U` and `V`
the kernel has checked that `U` is positive definite and that `52.1² U - U V U` is positive
semidefinite, which is the test of Remark 8 in the form of the authors' computation. So
`‖G^v f‖ ≤ 52.1 ‖f‖`. The enclosure of `GQ` is a theorem, so `U` is above `GQ` with no
hypothesis; the proofs of (4.81) and (4.82) from upper forms use that.

In floating point the constant of the upper matrices is `51.9968`, against `51.9049` for the
centres themselves.

## Main results

All for one example, the November data.

* `dotProduct_gramPhiOdd_mulVec_le`: `H⊥ ≤ H` in the order of forms.
* `upperQ_certificate` (for every integer matrix `M_V` and every threshold `t ≠ 0` whose
  sandwich check against `upperQ` passes): `(U x)ᵀ V (U x) ≤ t xᵀ U x` and `U` is onto.
* `amplification_le_of_sandwich` (for every such `M_V`): (4.81) from two upper forms,
  `U = upperQ / 2³⁰` above `GQ` and `M_V / 2³⁰` above `H⊥`, and one kernel check.
* `dotProduct_gramQOdd_mulVec_le_upperQ_of_enclosure`, `dotProduct_gramPhiOdd_mulVec_le_upperH`:
  the two upper forms at the stored matrices, from entrywise enclosures.
* `dotProduct_gramQOdd_mulVec_le_upperQ`: the first of them with no hypothesis, `U = upperQ / 2³⁰`
  is above `GQ`, by the proved enclosure of `GQ`.
* `amplification_le_of_enclosures`: (4.81) from enclosures of the 2 × 325 entries of `GQ` and `H`.

## Relations

The tests are `upperQ_check` and `test481_check` of `Tests.lean`: SymLean's `ldltCheck` and
`sandwichCheck`. They are turned into the hypotheses of `November.odd_amplification_le_of_upper`
(`Candidates/OddGram.lean`) by `CAS.Numerics.upperCertificate_of_sandwichCheck`; the upper
matrices come from the enclosures by `CAS.Numerics.dotProduct_mulVec_le_dyadicMatrix_add` (both
staged, `Upstream/SymLean/Numerics/UpperLDL.lean`). The enclosure of `GQ` is
`November.gramQOdd_enclosure` (`../OddQGram/Bound.lean`), so this module imports the node
family of the odd sector. `dotProduct_gramQOdd_mulVec_le_upperQ` is the upper form of `GQ` in
the proofs of (4.81) and (4.82) (`OddMatrix.amplification_le`, `MassTest.lean`;
`OddMatrix.grad_amplification_le`, `GradientTest.lean`). `amplification_le_of_enclosures` is used by
the `example` of `Enclosures.lean`, at the proved enclosures of `GQ` and `H`. The even twin (4.79)
is `November.even_amplification_le_of_upper` (`Candidates/FiniteRankBounds.lean`), with its own
data.

## What stays open

Nothing for (4.81): both enclosures are theorems, `GQ` by `November.gramQOdd_enclosure`
(`../OddQGram/Bound.lean`) and `H` by `gramPhiRawOdd_enclosure` (`MassEnclosure.lean`), so
`amplification_le_of_enclosures` holds with no hypothesis (the `example` of `Enclosures.lean`). The
authors' form of the test of (4.82), on a centre of `D_φ` with a radius and bounds of the
numbers `d_j`, is not stated: no theorem encloses the entries of `D_φ`, and (4.82) is proved
from an upper matrix of the form of `gramGradRawOdd` (`OddMatrix.grad_amplification_le`,
`GradientTest.lean`). The tests of `Θ_s^v` and of (4.78), on matrices of size `50` with the block
`K = ½ [[0, 1], [1, 0]]`, are in `BlockBounds.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddMatrix

open Finset Matrix CAS.Numerics CAS.Analysis.Matrix NavierStokes.Nonuniqueness.Exact.November

/-- **`H⊥ ≤ H`**: the form of the projected matrix `H - b bᵀ` is the form of `H` minus
`(b·c)²`. So an upper matrix of `H` is an upper matrix of `H⊥`, whatever `b` is. -/
theorem dotProduct_gramPhiOdd_mulVec_le (c : Fin 25 → ℝ) :
    c ⬝ᵥ gramPhiOdd *ᵥ c ≤ c ⬝ᵥ gramPhiRawOdd *ᵥ c := by
  rw [← sum_sum_mul_mul_eq_dotProduct_mulVec, ← sum_sum_mul_mul_eq_dotProduct_mulVec]
  have h : ∑ i, ∑ j, gramPhiOdd i j * c i * c j =
      (∑ i, ∑ j, gramPhiRawOdd i j * c i * c j) - (∑ i, massPhiVbar i * c i) ^ 2 := by
    rw [sq, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [gramPhiOdd, Matrix.of_apply]
    ring
  rw [h]
  linarith [sq_nonneg (∑ i, massPhiVbar i * c i)]

/-! ### The bound from upper forms -/

/-- **The certificate of Remark 8 at the stored upper matrix of `GQ`.** Let `U = upperQ / 2³⁰`
and `V = M_V / 2³⁰` for an integer matrix `M_V`. If SymLean's sandwich check passes for
`t_d M_V` against `upperQ` at a threshold `t_n` with `t_n / t_d = t ≠ 0`, then
`(U x)ᵀ V (U x) ≤ t xᵀ U x` for every `x`, and `U` is onto: the check is the test
`t U - U V U ⪰ 0`, and `U` is positive definite by `upperQ_check`. -/
theorem upperQ_certificate {MV P LN : Fin 25 → Fin 25 → ℤ} {dN : Fin 25 → ℕ} {tn td : ℕ}
    {τN : ℚ} {t : ℝ}
    (hN : sandwichCheck (fun i j ↦ (td : ℤ) * MV i j) upperQ P LN dN tn 30 30 0 τN = true)
    (ht : (tn : ℝ) / td = t) (ht0 : t ≠ 0) :
    (∀ x : Fin 25 → ℝ,
      (dyadicMatrix upperQ 30 *ᵥ x) ⬝ᵥ dyadicMatrix MV 30 *ᵥ (dyadicMatrix upperQ 30 *ᵥ x) ≤
        t * (x ⬝ᵥ dyadicMatrix upperQ 30 *ᵥ x)) ∧
      Function.Surjective (dyadicMatrix upperQ 30).mulVec := by
  have htd : 0 < td := by
    rcases Nat.eq_zero_or_pos td with h | h
    · rw [h, Nat.cast_zero, div_zero] at ht
      exact absurd ht.symm ht0
    · exact h
  rw [← ht]
  exact upperCertificate_of_sandwichCheck (MV := MV) upperQ_symm upperQ_check (by norm_num) hN
    htd

/-- **(4.81) from two upper forms and one kernel check**, p. 43: `Θ_φ^v ≤ 52.1` for the November
data. Let the matrix `U = upperQ / 2³⁰` of the tests be above `GQ` and let an integer matrix
`M_V` be above the projected matrix `H⊥`, `cᵀ H⊥ c ≤ cᵀ (M_V / 2³⁰) c` for all `c`, in the order
of quadratic forms. If SymLean's sandwich check passes for `t_d M_V` against `upperQ` at a
threshold with `t_n / t_d = 52.1²`, the bound holds, by Remark 8. -/
theorem amplification_le_of_sandwich {MV P LN : Fin 25 → Fin 25 → ℤ} {dN : Fin 25 → ℕ} {tn td : ℕ}
    {τN : ℚ} (hU : ∀ x : Fin 25 → ℝ, x ⬝ᵥ gramQOdd *ᵥ x ≤ x ⬝ᵥ dyadicMatrix upperQ 30 *ᵥ x)
    (hV : ∀ c : Fin 25 → ℝ, c ⬝ᵥ gramPhiOdd *ᵥ c ≤ c ⬝ᵥ dyadicMatrix MV 30 *ᵥ c)
    (hN : sandwichCheck (fun i j ↦ (td : ℤ) * MV i j) upperQ P LN dN tn 30 30 0 τN = true)
    (ht : (tn : ℝ) / td = (521 / 10) ^ 2) : OddAmplificationLe :=
  odd_amplification_le_of_upper hU hV (upperQ_certificate hN ht (by norm_num)).1
    (upperQ_certificate hN ht (by norm_num)).2

/-! ### The upper forms at the stored matrices, from enclosures -/

/-- **The matrix `U` of the tests is above `GQ`** when every entry of `GQ` is within
`radiusQ = 2⁻¹⁰ / 25` of `centerQ / 2³⁰`: `U = upperQ / 2³⁰` is the centre plus `2⁻¹⁰` on the
diagonal. -/
theorem dotProduct_gramQOdd_mulVec_le_upperQ_of_enclosure
    (hQ : ∀ i j, |gramQOdd i j - (centerQ i j : ℝ) / 2 ^ 30| ≤ (radiusQ : ℝ))
    (x : Fin 25 → ℝ) : x ⬝ᵥ gramQOdd *ᵥ x ≤ x ⬝ᵥ dyadicMatrix upperQ 30 *ᵥ x := by
  have h := dotProduct_mulVec_le_dyadicMatrix_add (w := shiftQ) (e := 0) hQ
    (by norm_num [radiusQ, shiftQ]) x
  rw [zero_mul, add_zero] at h
  exact h

/-- **The matrix `U` of the tests is above `GQ`**: `xᵀ GQ x ≤ xᵀ U x` for all `x`, with
`U = upperQ / 2 ^ 30`, the stored centre of `GQ` plus `2⁻¹⁰` on the diagonal. There is no
hypothesis: the enclosure of `GQ` is `November.gramQOdd_enclosure`. -/
theorem dotProduct_gramQOdd_mulVec_le_upperQ (x : Fin 25 → ℝ) :
    x ⬝ᵥ gramQOdd *ᵥ x ≤ x ⬝ᵥ dyadicMatrix upperQ 30 *ᵥ x :=
  dotProduct_gramQOdd_mulVec_le_upperQ_of_enclosure
    (fun i j ↦ (gramQOdd_enclosure i j).trans (by norm_num [radiusQ])) x

/-- **The stored matrix `upperH / 2³⁰` is above `H⊥`** when every entry of `H` is within
`radiusV = 2 / 25` of `centerH / 2³⁰`: it is the centre plus `2` on the diagonal, and
`H⊥ ≤ H`. -/
theorem dotProduct_gramPhiOdd_mulVec_le_upperH
    (hH : ∀ i j, |gramPhiRawOdd i j - (centerH i j : ℝ) / 2 ^ 30| ≤ (radiusV : ℝ))
    (c : Fin 25 → ℝ) : c ⬝ᵥ gramPhiOdd *ᵥ c ≤ c ⬝ᵥ dyadicMatrix upperH 30 *ᵥ c := by
  have h := dotProduct_mulVec_le_dyadicMatrix_add (w := shiftV) (e := 0) hH
    (by norm_num [radiusV, shiftV]) c
  rw [zero_mul, add_zero] at h
  exact (dotProduct_gramPhiOdd_mulVec_le c).trans h

/-- **(4.81) from enclosures of two Gram matrices**, p. 43: `Θ_φ^v = ‖G^v‖ ≤ 52.1` for the
November data, if every entry of `GQ` is within `radiusQ = 2^-10 / 25` of `centerQ / 2^30` and
every entry of `H` is within `radiusV = 2 / 25` of `centerH / 2^30`. The enclosures give the
upper matrices of the kernel test `52.1² U - U V U ⪰ 0` (`test481_check`), and `H⊥ ≤ H`. -/
theorem amplification_le_of_enclosures
    (hQ : ∀ i j, |gramQOdd i j - (centerQ i j : ℝ) / 2 ^ 30| ≤ (radiusQ : ℝ))
    (hH : ∀ i j, |gramPhiRawOdd i j - (centerH i j : ℝ) / 2 ^ 30| ≤ (radiusV : ℝ)) :
    OddAmplificationLe :=
  amplification_le_of_sandwich (dotProduct_gramQOdd_mulVec_le_upperQ_of_enclosure hQ)
    (dotProduct_gramPhiOdd_mulVec_le_upperH hH) test481_check (by norm_num)

end NavierStokes.Nonuniqueness.Exact.OddMatrix

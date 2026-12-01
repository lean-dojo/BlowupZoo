/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.LowRankLDL
public import CAS.Numerics.FrontTree

/-!
# The programs of the two sums of (4.76)

## Motivation

The display (4.76) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) bounds `ε₃` and `ε₄` by
`2.8·10⁻⁷`. By `gram_errors_le_of_frobenius` these are two finite sums for each sector: the Gram
test `∑ᵢⱼ (Cᵀ A C - Λ̄)ᵢⱼ² / (λ̄ᵢ λ̄ⱼ)` and the residual test `∑ⱼₖ (A C - B C Λ̄)ₖⱼ² / Bₖₖ / λ̄ⱼ²`.
Which integer programs does the kernel run to bound them?

## The idea

The matrix `A` is known through an integer centre and an entry envelope of three rank-one
terms. Everything is kept as an integer over a fixed power of two, so the kernel adds and
multiplies natural numbers only. The product of the centre with a column of numerators of
about `100` bits does not fit the slots of the centre rows, so the column is cut in two limbs
and each limb is one packed row combination. A reciprocal is replaced by an integer above it.

## Main results

Definitions only (scope: all tables, widths and exponents).

* `limb`, `limbRow`: the two limbs of an integer at `2 ^ L`, and the packed row
  `∑ l, limb (z l) • Arow l`.
* `absColumnSum`: `∑ a < N, |C a| * W a`.
* `ceilInv s n`: an integer above `2 ^ s / n`.
* `classExponent`: the exponent `e` of the weight `2 ^ (-e)` of a rate class, with
  `e c + e c' ≤ rateExponent c c'`.
* `gramDefect`, `gramEntry`, `gramSum`: the entries and the sum of the Gram test.
* `residueCenter`, `residueWidth`, `residueEnvelope`, `residueEntry`, `residueColumn`,
  `residueSum`: the entries, the column sums and the sum of the residual test.

## Relations

`productRow`, `biasRow`, `natSum` (SymLean) are the packed row combination, the row of biases
and the sum that the kernel evaluates. `Capture/Limbs.lean` proves what a limb row holds,
`Capture/Envelope.lean` the envelope with the weights of `classExponent`, and
`Capture/Sums.lean` what the two sums bound and what `absColumnSum` computes. The modules of
`ExactCert/Capture/` evaluate the programs on the November data: the two sums of (4.76)
(`Sum*`) and, with level 8's `intSum` for sums of integers, the bound of the next eigenvalue of
Section 6.3 from below (`Next*`).

## What stays open

Nothing here: a definition proves nothing. This module has no proofs, so that a certificate
that evaluates the programs does not depend on a proof.
-/

@[expose] public section

open CAS.Numerics

namespace NavierStokes.Nonuniqueness.Exact.Ball.Capture

/-- Limb `h` of the integer `z` at `2 ^ L`: the remainder `z % 2 ^ L` for `h = 0` and the
quotient `z / 2 ^ L` otherwise, so that `z` is the quotient times `2 ^ L` plus the remainder. -/
def limb (L h : ℕ) (z : ℤ) : ℤ :=
  cond (Nat.beq h 0) (z % ((2 ^ L : ℕ) : ℤ)) (z / ((2 ^ L : ℕ) : ℤ))

/-- The packed row `∑ l < N, limb L h (z l) • Arow l` of `N` signed slots of `w` bits: the
product of the matrix whose columns are the rows `Arow` with limb `h` of the column `z`. -/
def limbRow (w N L h : ℕ) (Arow : ℕ → ℕ) (z : ℕ → ℤ) : ℕ :=
  productRow w N (2 ^ L) 0 Arow (fun l ↦ limb L h (z l)) (biasRow w N)

/-- The weighted sum `∑ a < N, |C a| * W a` of the absolute values of a column of integers. -/
def absColumnSum (N : ℕ) (C : ℕ → ℤ) (W : ℕ → ℕ) : ℕ :=
  natSum N fun a ↦ (C a).natAbs * W a

/-- An integer above `2 ^ s / n`: the quotient rounded down, plus one. -/
def ceilInv (s n : ℕ) : ℕ := 2 ^ s / n + 1

/-- The exponent `e` of the weight `2 ^ (-e)` of the rate class `c`: `31`, `28`, `26`, `23` for
the classes `0` to `3` and `17` for the last class. The sum of two exponents is at most the
exponent of the remainder constant of the two classes. -/
def classExponent (c : ℕ) : ℕ :=
  cond (Nat.beq c 0) 31 (cond (Nat.beq c 1) 28 (cond (Nat.beq c 2) 26 (cond (Nat.beq c 3) 23 17)))

/-- The numerator of `|G₀ i j - δᵢⱼ λ̄ᵢ|` for the Gram entries `G0` and the eigenvalue
numerators `Lam` moved to the grid of `G0` by `2 ^ g`. -/
def gramDefect (g : ℕ) (G0 : ℕ → ℕ → ℤ) (Lam : ℕ → ℕ) (i j : ℕ) : ℕ :=
  (G0 i j - cond (Nat.beq i j) ((Lam i * 2 ^ g : ℕ) : ℤ) 0).natAbs

/-- The numerator of the bound of the entry `(i, j)` of the Gram test: the defect at the centre
and the three terms of the envelope on the weighted column sums `IM`, `IA`, `IL`, each moved to
one common grid. -/
def gramEntry (a b c d eA eR : ℕ) (D : ℕ → ℕ → ℕ) (IM IA IL : ℕ → ℕ) (i j : ℕ) : ℕ :=
  D i j * 2 ^ a + eA * IM i * IM j * 2 ^ b + eR * IA i * IA j * 2 ^ c + IL i * IL j * 2 ^ d

/-- The sum `∑ i j < m, E i j ² t i t j` of the Gram test, with `t i` an integer above
`2 ^ s / Lam i`. -/
def gramSum (m s : ℕ) (E : ℕ → ℕ → ℕ) (Lam : ℕ → ℕ) : ℕ :=
  natSum m fun i ↦ natSum m fun j ↦ E i j ^ 2 * ceilInv s (Lam i) * ceilInv s (Lam j)

/-- The numerator of the residual at the centre, `|(c X) k j - λ̄ⱼ elo k X k j|`, for the
products `T` of the centre with the scaled columns, the numerators `Cn` of the columns and the
lower energy numerators `ElO` over `dE`. -/
def residueCenter (dE cμ g : ℕ) (T Cn : ℕ → ℕ → ℤ) (p ElO Lam : ℕ → ℕ) (k j : ℕ) : ℕ :=
  (((dE * 2 ^ cμ * 2 ^ p k : ℕ) : ℤ) * T k j - ((Lam j * ElO k * 2 ^ g : ℕ) : ℤ) * Cn k j).natAbs

/-- The numerator of the width term `λ̄ⱼ (ehi k - elo k) |X k j|` of the residual. -/
def residueWidth (g : ℕ) (Cn : ℕ → ℕ → ℤ) (ElO EhI Lam : ℕ → ℕ) (k j : ℕ) : ℕ :=
  Lam j * (EhI k - ElO k) * 2 ^ g * (Cn k j).natAbs

/-- The numerator of the envelope of the row `k` against the column `j`: the three rank-one
terms with the row weights `W1 k`, `W2 k`, `2 ^ p k` and the column sums `IM j`, `IA j`,
`IL j`. -/
def residueEnvelope (a b c eA eR : ℕ) (p W1 W2 IM IA IL : ℕ → ℕ) (k j : ℕ) : ℕ :=
  eA * W1 k * IM j * 2 ^ a + eR * W2 k * IA j * 2 ^ b + 2 ^ p k * IL j * 2 ^ c

/-- The numerator of the bound of the entry `(k, j)` of the residual test: centre and width
moved by `2 ^ x` to the grid of the envelope, plus `dE` times the envelope. -/
def residueEntry (x dE : ℕ) (Rc Rw Re : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  (Rc k j + Rw k j) * 2 ^ x + dE * Re k j

/-- The sum `∑ k < N, E k j ² v k` of the column `j` of the residual test, with `v k` an integer
above `2 ^ Y / ElO k`. -/
def residueColumn (N Y : ℕ) (E : ℕ → ℕ → ℕ) (ElO : ℕ → ℕ) (j : ℕ) : ℕ :=
  natSum N fun k ↦ E k j ^ 2 * ceilInv Y (ElO k)

/-- The sum `∑ j < m, SP j t j ²` of the residual test over the columns, with `t j` an integer
above `2 ^ s / Lam j`. -/
def residueSum (m s : ℕ) (SP Lam : ℕ → ℕ) : ℕ :=
  natSum m fun j ↦ SP j * ceilInv s (Lam j) ^ 2

end NavierStokes.Nonuniqueness.Exact.Ball.Capture

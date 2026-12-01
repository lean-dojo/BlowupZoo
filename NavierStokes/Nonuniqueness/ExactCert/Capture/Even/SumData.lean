/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Params
public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.SumPrograms
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RatePrograms
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Data
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenNodeMag
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenModeBounds
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public import CAS.Numerics.Tactic
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6Params
public meta import NavierStokes.Nonuniqueness.Exact.Ball.Capture.SumPrograms
public meta import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RatePrograms
public meta import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Data
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenNodeMag
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenModeBounds
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables

/-!
# The data of the two sums of (4.76) for the even sector

## Motivation

The display (4.76) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) bounds `ε₃` and `ε₄` by
`2.8·10⁻⁷`. For the even sector these are the Gram test and the residual test of the `18` stored
eigenvectors against the matrices `A`, `B` of (6.6). Which integers do the two tests use?

## The idea

The pairing matrix, which is `A` up to the signs of the raw modes, is the scaled centre of
`Rows.lean` up to an envelope of three rank-one terms. Lean computes, when this module is
elaborated: the exact products of the centre with the scaled eigenvectors, in two limbs of `50`
bits for each column; the Gram matrix of the centre on the eigenvectors; and three weighted sums
of the absolute values of each eigenvector. The energies come from the narrow table of the squared
norms. Nothing here is a proof: the kernel checks every table in the modules `SumT*`, `SumCol` and
`SumG*`. The column sums of the residual test are in `SumPData.lean`.

## Main results

Definitions only (one example, the even sector and the November data).

* `evenSumTLit`, `evenSumT`: the limb rows and the exact products.
* `evenSumW1`, `evenSumW2`, `evenSumIM`, `evenSumIA`, `evenSumIL`: the weights of the modes and
  the weighted column sums.
* `evenSumGLit`, `evenSumG0`: the Gram rows of the centre.
* `evenSumElO`, `evenSumEhI`: the bounds of the energies.
* `evenSumGramEntry`, `evenSumResEntry`: the entries of the two tests.

## Relations

The programs are in `Exact/Ball/Capture/SumPrograms.lean`; `evenCenterRows` (`Rows.lean`),
`evenK6Cnum`, `evenValLit` (`Vectors.lean`); level 8's `evenCapP`, `evenCapR`, `evenNodeMag`,
`evenAmp`, `evenRadialMode`; `evenRateClass` (`Pairing/RatePrograms.lean`); `evenNormLo`,
`evenNormHi` (`ExactCert/BallNorms/Even/Data.lean`). `Sums.lean` says what the tables mean.

## What stays open

Nothing here: the tables are checked elsewhere. Written by
`Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Capture NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The numerator of the coordinate `k` of the signed eigenvector `j` (the sign of the raw mode
times the stored coefficient) on the grid `2 ^ (-97)`, read at natural indices. -/
def evenSumCn (k j : ℕ) : ℤ := extendMatrix evenK6Cnum k j

/-- The scaled numerator `Cnum k j · 2 ^ p_k`. -/
def evenSumCt (k j : ℕ) : ℤ := evenSumCn k j * 2 ^ evenCapP k

/-- Limb row `c`: the packed product of the centre with limb `c % 2` of the scaled column
`c / 2`. -/
def evenSumTRow (c : ℕ) : ℕ :=
  limbRow 104 1257 50 (c % 2) evenCenterRows.getNat fun l ↦ evenSumCt l (c / 2)

/-- The `36` limb rows, computed during elaboration. -/
def evenSumTLit : ℕ := computed_nat% (packSlots (104 * 1257) 36 evenSumTRow)

/-- The product `∑ l, c_kl · Cnum l j · 2 ^ p_l` of the centre with the scaled column `j`, from
its two limb rows. -/
def evenSumT (k j : ℕ) : ℤ :=
  signedSlot 104 k (slot (104 * 1257) (2 * j + 1) evenSumTLit) * ((2 ^ 50 : ℕ) : ℤ) +
    signedSlot 104 k (slot (104 * 1257) (2 * j) evenSumTLit)

/-- The first weight of a mode: `r (mag + 9 · 2 ^ 42)`, for the frame scale numerator `r` and the
node magnitude `mag`. -/
def evenSumW1 (a : ℕ) : ℕ := evenCapR a * (evenNodeMag a + 9 * 2 ^ 42)

/-- The second weight of a mode: `r · amp · 2 ^ (31 - e)`, for the amplitude `amp` and the exponent
`e` of the rate class of the mode. -/
def evenSumW2 (a : ℕ) : ℕ :=
  evenCapR a * evenAmp a * 2 ^ (31 - classExponent (evenRateClass a))

/-- The sums `∑ a, |Cnum a j| W1 a` of the `18` columns, computed during elaboration. -/
def evenSumIMLit : ℕ := computed_nat% (packSlots 256 18 fun j ↦
  absColumnSum 1257 (fun a ↦ evenSumCn a j) evenSumW1)

/-- The sums `∑ a, |Cnum a j| W2 a` of the `18` columns, computed during elaboration. -/
def evenSumIALit : ℕ := computed_nat% (packSlots 256 18 fun j ↦
  absColumnSum 1257 (fun a ↦ evenSumCn a j) evenSumW2)

/-- The sums `∑ a, |Cnum a j| 2 ^ p_a` of the `18` columns, computed during elaboration. -/
def evenSumILLit : ℕ := computed_nat% (packSlots 256 18 fun j ↦
  absColumnSum 1257 (fun a ↦ evenSumCn a j) fun a ↦ 2 ^ evenCapP a)

/-- The first weighted sum of the column `j`. -/
def evenSumIM (j : ℕ) : ℕ := slot 256 j evenSumIMLit

/-- The second weighted sum of the column `j`. -/
def evenSumIA (j : ℕ) : ℕ := slot 256 j evenSumIALit

/-- The third weighted sum of the column `j`. -/
def evenSumIL (j : ℕ) : ℕ := slot 256 j evenSumILLit

/-- The Gram rows `C̃ᵀ (c C̃)` of the centre on the scaled eigenvectors, computed during
elaboration. -/
def evenSumGLit : ℕ := computed_nat% (packSlots (267 * 18) 18 fun i ↦
  if h : i < 18 then packedMatMulRow 267
    (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
    (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows. -/
def evenSumGRows (i : ℕ) : ℕ := slot (267 * 18) i evenSumGLit

/-- The Gram entry `(i, j)` of the centre, on the grid `2 ^ (-240)`. -/
def evenSumG0 (i j : ℕ) : ℤ := signedSlot 267 j (evenSumGRows i)

/-- The numerator of the stored eigenvalue `j` on the grid `2 ^ (-54)`, as a natural number. -/
def evenSumLam (j : ℕ) : ℕ := Int.toNat (signedSlot 59 j evenValLit)

/-- The lower bound of the energy of the mode `k`, times `200 * 2 ^ 202`, from the root numerator
and the narrow table of the squared norms. -/
def evenSumElO (k : ℕ) : ℕ :=
  (((evenRadialMode k).numerator - 1) ^ 2 * 200 + 2 ^ 138) * evenNormLo k

/-- The upper bound of the energy of the mode `k`, times `200 * 2 ^ 202`. -/
def evenSumEhI (k : ℕ) : ℕ :=
  (((evenRadialMode k).numerator + 1) ^ 2 * 200 + 2 ^ 138) * evenNormHi k

/-- The numerator of the bound of the entry `(i, j)` of the Gram test, over `2 ^ 462`. -/
def evenSumGramEntry : ℕ → ℕ → ℕ :=
  gramEntry 222 0 42 222 955393 2
    (gramDefect 186 evenSumG0 evenSumLam) evenSumIM evenSumIA evenSumIL

/-- The numerator of the bound of the entry `(k, j)` of the residual test, over
`200 * 2 ^ 202 · 2 ^ 365`. -/
def evenSumResEntry : ℕ → ℕ → ℕ :=
  residueEntry 168 (200 * 2 ^ 202)
    (residueCenter (200 * 2 ^ 202) 54 (40 + 2 * 3) evenSumT evenSumCn evenCapP evenSumElO
      evenSumLam)
    (residueWidth (40 + 2 * 3) evenSumCn evenSumElO evenSumEhI evenSumLam)
    (residueEnvelope 0 42 222 955393 2 evenCapP evenSumW1 evenSumW2
      evenSumIM evenSumIA evenSumIL)

end NavierStokes.Nonuniqueness.Exact.November

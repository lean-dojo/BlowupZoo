/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6Params
public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.SumPrograms
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RatePrograms
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Data
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddNodeMag
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddModeBounds
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public import CAS.Numerics.Tactic
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6Params
public meta import NavierStokes.Nonuniqueness.Exact.Ball.Capture.SumPrograms
public meta import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RatePrograms
public meta import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Data
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddNodeMag
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddModeBounds
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables

/-!
# The data of the two sums of (4.76) for the odd sector

## Motivation

The display (4.76) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) bounds `ε₃` and `ε₄` by
`2.8·10⁻⁷`. For the odd sector these are the Gram test and the residual test of the `25` stored
eigenvectors against the matrices `A`, `B` of (6.6). Which integers do the two tests use?

## The idea

The pairing matrix, which is `A` up to the signs of the raw modes, is the scaled centre of
`Rows.lean` up to an envelope of three rank-one terms. Lean computes, when this module is
elaborated: the exact products of the centre with the scaled eigenvectors, in two limbs of `49`
bits for each column; the Gram matrix of the centre on the eigenvectors; and three weighted sums
of the absolute values of each eigenvector. The energies come from the narrow table of the squared
norms. For the mode `0`, the field `e_z`, the energy is `η₂ · 4π · 32³ / 3` and its two bounds
`oddSumEz0`, `oddSumEz1` come from `20` digits of `π`. Nothing here is a proof: the kernel checks
every table in the modules `SumT*`, `SumCol` and `SumG*`. The column sums of the residual test are
in `SumPData.lean`.

## Main results

Definitions only (one example, the odd sector and the November data).

* `oddSumTLit`, `oddSumT`: the limb rows and the exact products.
* `oddSumW1`, `oddSumW2`, `oddSumIM`, `oddSumIA`, `oddSumIL`: the weights of the modes and the
  weighted column sums.
* `oddSumGLit`, `oddSumG0`: the Gram rows of the centre.
* `oddSumElO`, `oddSumEhI`: the bounds of the energies, with `oddSumEz0`, `oddSumEz1` for `e_z`.
* `oddSumGramEntry`, `oddSumResEntry`: the entries of the two tests.

## Relations

The programs are in `Exact/Ball/Capture/SumPrograms.lean`; `oddCenterRows` (`Rows.lean`),
`oddK6Cnum`, `oddValLit` (`Vectors.lean`); level 8's `oddCapP`, `oddCapR`, `oddNodeMag`, `oddAmp`,
`oddRadialMode`; `oddRateClass` (`Pairing/RatePrograms.lean`); `oddNormLo`, `oddNormHi`
(`ExactCert/BallNorms/Odd/Data.lean`). `Sums.lean` says what the tables mean.

## What stays open

Nothing here: the tables are checked elsewhere. Written by
`Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Capture NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The numerator of the coordinate `k` of the signed eigenvector `j` (the sign of the raw mode
times the stored coefficient) on the grid `2 ^ (-98)`, read at natural indices. -/
def oddSumCn (k j : ℕ) : ℤ := extendMatrix oddK6Cnum k j

/-- The scaled numerator `Cnum k j · 2 ^ p_k`. -/
def oddSumCt (k j : ℕ) : ℤ := oddSumCn k j * 2 ^ oddCapP k

/-- Limb row `c`: the packed product of the centre with limb `c % 2` of the scaled column
`c / 2`. -/
def oddSumTRow (c : ℕ) : ℕ :=
  limbRow 107 1260 49 (c % 2) oddCenterRows.getNat fun l ↦ oddSumCt l (c / 2)

/-- The `50` limb rows, computed during elaboration. -/
def oddSumTLit : ℕ := computed_nat% (packSlots (107 * 1260) 50 oddSumTRow)

/-- The product `∑ l, c_kl · Cnum l j · 2 ^ p_l` of the centre with the scaled column `j`, from
its two limb rows. -/
def oddSumT (k j : ℕ) : ℤ :=
  signedSlot 107 k (slot (107 * 1260) (2 * j + 1) oddSumTLit) * ((2 ^ 49 : ℕ) : ℤ) +
    signedSlot 107 k (slot (107 * 1260) (2 * j) oddSumTLit)

/-- The first weight of a mode: `r (mag + 9 · 2 ^ 42)`, for the frame scale numerator `r` and the
node magnitude `mag`. -/
def oddSumW1 (a : ℕ) : ℕ := oddCapR a * (oddNodeMag a + 9 * 2 ^ 42)

/-- The second weight of a mode: `r · amp · 2 ^ (31 - e)`, for the amplitude `amp` and the exponent
`e` of the rate class of the mode. -/
def oddSumW2 (a : ℕ) : ℕ :=
  oddCapR a * oddAmp a * 2 ^ (31 - classExponent (oddRateClass a))

/-- The sums `∑ a, |Cnum a j| W1 a` of the `25` columns, computed during elaboration. -/
def oddSumIMLit : ℕ := computed_nat% (packSlots 256 25 fun j ↦
  absColumnSum 1260 (fun a ↦ oddSumCn a j) oddSumW1)

/-- The sums `∑ a, |Cnum a j| W2 a` of the `25` columns, computed during elaboration. -/
def oddSumIALit : ℕ := computed_nat% (packSlots 256 25 fun j ↦
  absColumnSum 1260 (fun a ↦ oddSumCn a j) oddSumW2)

/-- The sums `∑ a, |Cnum a j| 2 ^ p_a` of the `25` columns, computed during elaboration. -/
def oddSumILLit : ℕ := computed_nat% (packSlots 256 25 fun j ↦
  absColumnSum 1260 (fun a ↦ oddSumCn a j) fun a ↦ 2 ^ oddCapP a)

/-- The first weighted sum of the column `j`. -/
def oddSumIM (j : ℕ) : ℕ := slot 256 j oddSumIMLit

/-- The second weighted sum of the column `j`. -/
def oddSumIA (j : ℕ) : ℕ := slot 256 j oddSumIALit

/-- The third weighted sum of the column `j`. -/
def oddSumIL (j : ℕ) : ℕ := slot 256 j oddSumILLit

/-- The Gram rows `C̃ᵀ (c C̃)` of the centre on the scaled eigenvectors, computed during
elaboration. -/
def oddSumGLit : ℕ := computed_nat% (packSlots (267 * 25) 25 fun i ↦
  if h : i < 25 then packedMatMulRow 267
    (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
    (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows. -/
def oddSumGRows (i : ℕ) : ℕ := slot (267 * 25) i oddSumGLit

/-- The Gram entry `(i, j)` of the centre, on the grid `2 ^ (-236)`. -/
def oddSumG0 (i j : ℕ) : ℤ := signedSlot 267 j (oddSumGRows i)

/-- The numerator of the stored eigenvalue `j` on the grid `2 ^ (-54)`, as a natural number. -/
def oddSumLam (j : ℕ) : ℕ := Int.toNat (signedSlot 61 j oddValLit)

/-- A lower bound of the energy `η₂ · 4π · 32³ / 3` of `e_z` times `200 * 2 ^ 202`, from
`3.14159265358979323846 < π`. -/
def oddSumEz0 : ℕ :=
  882262191569719590382322736708110788089446670732822842260062647448

/-- An upper bound of the energy of `e_z` times `200 * 2 ^ 202`, from
`π < 3.14159265358979323847`. -/
def oddSumEz1 : ℕ :=
  882262191569719590385131064485938979734724484804387387121899849993

/-- The lower bound of the energy of the mode `k`, times `200 * 2 ^ 202`, from the root numerator
and the narrow table of the squared norms;
for the mode `0`, the field `e_z`, it is `oddSumEz0`. -/
def oddSumElO (k : ℕ) : ℕ :=
  cond (Nat.beq k 0) oddSumEz0
    ((((oddRadialMode k).numerator - 1) ^ 2 * 200 + 2 ^ 138) * oddNormLo k)

/-- The upper bound of the energy of the mode `k`, times `200 * 2 ^ 202`;
for the mode `0` it is `oddSumEz1`. -/
def oddSumEhI (k : ℕ) : ℕ :=
  cond (Nat.beq k 0) oddSumEz1
    ((((oddRadialMode k).numerator + 1) ^ 2 * 200 + 2 ^ 138) * oddNormHi k)

/-- The numerator of the bound of the entry `(i, j)` of the Gram test, over `2 ^ 464`. -/
def oddSumGramEntry : ℕ → ℕ → ℕ :=
  gramEntry 228 0 42 228 955393 2
    (gramDefect 182 oddSumG0 oddSumLam) oddSumIM oddSumIA oddSumIL

/-- The numerator of the bound of the entry `(k, j)` of the residual test, over
`200 * 2 ^ 202 · 2 ^ 366`. -/
def oddSumResEntry : ℕ → ℕ → ℕ :=
  residueEntry 174 (200 * 2 ^ 202)
    (residueCenter (200 * 2 ^ 202) 54 (40 + 2 * 0) oddSumT oddSumCn oddCapP oddSumElO
      oddSumLam)
    (residueWidth (40 + 2 * 0) oddSumCn oddSumElO oddSumEhI oddSumLam)
    (residueEnvelope 0 42 228 955393 2 oddCapP oddSumW1 oddSumW2
      oddSumIM oddSumIA oddSumIL)

end NavierStokes.Nonuniqueness.Exact.November

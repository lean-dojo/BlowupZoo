/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumData
public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.SumPrograms
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RatePrograms
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Data
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenNodeMag
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenModeBounds
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public import CAS.Numerics.Tactic
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumData
public meta import NavierStokes.Nonuniqueness.Exact.Ball.Capture.SumPrograms
public meta import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RatePrograms
public meta import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.Data
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenNodeMag
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenModeBounds
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables

/-!
# One more vector of the even sector, for the next eigenvalue from below

## Motivation

Section 6.3 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 64) prints the eigenvalue that follows
the `18` retained ones of the even matrix problem, `λ^U_19 ≈ 0.449`. From above it is bounded by
the test of p. 33. A bound from below needs a subspace of dimension `19` on which the quotient `uᵀ
A u / uᵀ B u` is large, and `eig.mat` stores `18` vectors only. Which vector is added, and which
integers describe it?

## The idea

The new vector is an approximate eigenvector number `19` of the scaled centre, computed in
floating point and rounded to the grid of the stored eigenvectors. It is stored as text and proves
nothing. From it Lean computes the exact product of the centre with the vector, in two limbs, and
this module defines the integer sums of the test: the Gram entry of the centre on the vector, its
three weighted sums for the envelope of the pairing matrix, the energy of the vector at the upper
bounds of the energies, and its `B`-products with the stored eigenvectors. `NextCheck.lean` checks
them in the kernel.

## Main results

Definitions only (one example, the even sector and the November data).

* `evenNextRow`, `evenNextXn`, `evenNextXt`: the new vector.
* `evenNextTLit`, `evenNextT`, `evenNextG0`: the product with the centre and the Gram entry.
* `evenNextIM`, `evenNextIA`, `evenNextIL`, `evenNextSB`, `evenNextBJ`, `evenNextWJ`: the sums.

## Relations

The text is `ExactCert/Capture/Data/even-next.hex`, written by
`Computation/Exact/ball-capture-next.py`. The programs are `limbRow`, `absColumnSum`
(`Exact/Ball/Capture/SumPrograms.lean`) and level 8's `intSum` (`Ball/RadialCoefficients.lean`);
the weights and the energies are those of the sums of (4.76) (`evenSumW1`, `evenSumW2`,
`evenSumElO`, `evenSumEhI` in `SumData.lean`). `Next.lean` says what the sums mean.

## What stays open

Nothing here: the sums are checked in `NextCheck.lean`. Written by
`Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Capture NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The numerators of one more vector of the even sector, an approximate eigenvector number
`19` of the matrix problem (6.6), on the grid `2 ^ (-97)` (`Data/even-next.hex`). The vector is a
witness: it was computed in floating point and proves nothing by itself. -/
def evenNextRow : Binary64WordTree 1 :=
  hex_rows% 100 1257 (include_str "../Data/even-next.hex")

/-- The numerator of the coordinate `k` of the new vector times the sign of the raw mode. -/
def evenNextXn (k : ℕ) : ℤ := signedSlot 100 k (evenNextRow.getNat 0)

/-- The scaled numerator `Xn k · 2 ^ p_k` of the new vector. -/
def evenNextXt (k : ℕ) : ℤ := evenNextXn k * 2 ^ evenCapP k

/-- Limb row `h`: the packed product of the centre with limb `h` of the scaled new vector. -/
def evenNextTRow (h : ℕ) : ℕ := limbRow 104 1257 50 h evenCenterRows.getNat evenNextXt

/-- The two limb rows, computed during elaboration. -/
def evenNextTLit : ℕ := computed_nat% (packSlots (104 * 1257) 2 evenNextTRow)

/-- The product `∑ l, c_kl · Xn l · 2 ^ p_l` of the centre with the scaled new vector. -/
def evenNextT (k : ℕ) : ℤ :=
  signedSlot 104 k (slot (104 * 1257) 1 evenNextTLit) * ((2 ^ 50 : ℕ) : ℤ) +
    signedSlot 104 k (slot (104 * 1257) 0 evenNextTLit)

/-- The Gram entry `x̃ᵀ c x̃` of the centre on the scaled new vector, on the grid `2 ^ (-240)`. -/
def evenNextG0 : ℤ := intSum 1257 fun k ↦ evenNextXt k * evenNextT k

/-- The first weighted sum of the absolute values of the new vector. -/
def evenNextIM : ℕ := absColumnSum 1257 evenNextXn evenSumW1

/-- The second weighted sum of the absolute values of the new vector. -/
def evenNextIA : ℕ := absColumnSum 1257 evenNextXn evenSumW2

/-- The third weighted sum of the absolute values of the new vector. -/
def evenNextIL : ℕ := absColumnSum 1257 evenNextXn fun a ↦ 2 ^ evenCapP a

/-- The sum `∑ k, EhI k · Xn k ²`: an upper bound of `xᵀ B x` times `(200 * 2 ^ 202) · 2 ^ 194`. -/
def evenNextSB : ℕ := absColumnSum 1257 evenNextXn fun k ↦ evenSumEhI k * (evenNextXn k).natAbs

/-- The sum `∑ k, ElO k · Cnum k j · Xn k`: the `B`-product of the stored eigenvector `j` with the
new vector at the lower energies, times `(200 * 2 ^ 202) · 2 ^ 194`. -/
def evenNextBJ (j : ℕ) : ℤ :=
  intSum 1257 fun k ↦ ((evenSumElO k : ℕ) : ℤ) * evenSumCn k j * evenNextXn k

/-- The sum `∑ k, (EhI k - ElO k) · |Cnum k j| · |Xn k|`: the width of the `B`-product of the stored
eigenvector `j` with the new vector. -/
def evenNextWJ (j : ℕ) : ℕ :=
  absColumnSum 1257 (fun k ↦ evenSumCn k j) fun k ↦
    (evenSumEhI k - evenSumElO k) * (evenNextXn k).natAbs

end NavierStokes.Nonuniqueness.Exact.November

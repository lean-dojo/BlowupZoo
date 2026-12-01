/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumData
public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.SumPrograms
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RatePrograms
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Data
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddNodeMag
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddModeBounds
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public import CAS.Numerics.Tactic
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64
public meta import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumData
public meta import NavierStokes.Nonuniqueness.Exact.Ball.Capture.SumPrograms
public meta import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RatePrograms
public meta import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.Data
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddNodeMag
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddModeBounds
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables

/-!
# One more vector of the odd sector, for the next eigenvalue from below

## Motivation

Section 6.3 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 64) prints the eigenvalue that follows
the `25` retained ones of the odd matrix problem, `λ^v_26 ≈ 0.444`. From above it is bounded by
the test of p. 33. A bound from below needs a subspace of dimension `26` on which the quotient `uᵀ
A u / uᵀ B u` is large, and `eig.mat` stores `25` vectors only. Which vector is added, and which
integers describe it?

## The idea

The new vector is an approximate eigenvector number `26` of the scaled centre, computed in
floating point and rounded to the grid of the stored eigenvectors. It is stored as text and proves
nothing. From it Lean computes the exact product of the centre with the vector, in two limbs, and
this module defines the integer sums of the test: the Gram entry of the centre on the vector, its
three weighted sums for the envelope of the pairing matrix, the energy of the vector at the upper
bounds of the energies, and its `B`-products with the stored eigenvectors. `NextCheck.lean` checks
them in the kernel.

## Main results

Definitions only (one example, the odd sector and the November data).

* `oddNextRow`, `oddNextXn`, `oddNextXt`: the new vector.
* `oddNextTLit`, `oddNextT`, `oddNextG0`: the product with the centre and the Gram entry.
* `oddNextIM`, `oddNextIA`, `oddNextIL`, `oddNextSB`, `oddNextBJ`, `oddNextWJ`: the sums.

## Relations

The text is `ExactCert/Capture/Data/odd-next.hex`, written by
`Computation/Exact/ball-capture-next.py`. The programs are `limbRow`, `absColumnSum`
(`Exact/Ball/Capture/SumPrograms.lean`) and level 8's `intSum` (`Ball/RadialCoefficients.lean`);
the weights and the energies are those of the sums of (4.76) (`oddSumW1`, `oddSumW2`, `oddSumElO`,
`oddSumEhI` in `SumData.lean`). `Next.lean` says what the sums mean.

## What stays open

Nothing here: the sums are checked in `NextCheck.lean`. Written by
`Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Capture NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The numerators of one more vector of the odd sector, an approximate eigenvector number
`26` of the matrix problem (6.6), on the grid `2 ^ (-98)` (`Data/odd-next.hex`). The vector is a
witness: it was computed in floating point and proves nothing by itself. -/
def oddNextRow : Binary64WordTree 1 :=
  hex_rows% 100 1260 (include_str "../Data/odd-next.hex")

/-- The numerator of the coordinate `k` of the new vector times the sign of the raw mode. -/
def oddNextXn (k : ℕ) : ℤ := signedSlot 100 k (oddNextRow.getNat 0)

/-- The scaled numerator `Xn k · 2 ^ p_k` of the new vector. -/
def oddNextXt (k : ℕ) : ℤ := oddNextXn k * 2 ^ oddCapP k

/-- Limb row `h`: the packed product of the centre with limb `h` of the scaled new vector. -/
def oddNextTRow (h : ℕ) : ℕ := limbRow 107 1260 49 h oddCenterRows.getNat oddNextXt

/-- The two limb rows, computed during elaboration. -/
def oddNextTLit : ℕ := computed_nat% (packSlots (107 * 1260) 2 oddNextTRow)

/-- The product `∑ l, c_kl · Xn l · 2 ^ p_l` of the centre with the scaled new vector. -/
def oddNextT (k : ℕ) : ℤ :=
  signedSlot 107 k (slot (107 * 1260) 1 oddNextTLit) * ((2 ^ 49 : ℕ) : ℤ) +
    signedSlot 107 k (slot (107 * 1260) 0 oddNextTLit)

/-- The Gram entry `x̃ᵀ c x̃` of the centre on the scaled new vector, on the grid `2 ^ (-236)`. -/
def oddNextG0 : ℤ := intSum 1260 fun k ↦ oddNextXt k * oddNextT k

/-- The first weighted sum of the absolute values of the new vector. -/
def oddNextIM : ℕ := absColumnSum 1260 oddNextXn oddSumW1

/-- The second weighted sum of the absolute values of the new vector. -/
def oddNextIA : ℕ := absColumnSum 1260 oddNextXn oddSumW2

/-- The third weighted sum of the absolute values of the new vector. -/
def oddNextIL : ℕ := absColumnSum 1260 oddNextXn fun a ↦ 2 ^ oddCapP a

/-- The sum `∑ k, EhI k · Xn k ²`: an upper bound of `xᵀ B x` times `(200 * 2 ^ 202) · 2 ^ 196`. -/
def oddNextSB : ℕ := absColumnSum 1260 oddNextXn fun k ↦ oddSumEhI k * (oddNextXn k).natAbs

/-- The sum `∑ k, ElO k · Cnum k j · Xn k`: the `B`-product of the stored eigenvector `j` with the
new vector at the lower energies, times `(200 * 2 ^ 202) · 2 ^ 196`. -/
def oddNextBJ (j : ℕ) : ℤ :=
  intSum 1260 fun k ↦ ((oddSumElO k : ℕ) : ℤ) * oddSumCn k j * oddNextXn k

/-- The sum `∑ k, (EhI k - ElO k) · |Cnum k j| · |Xn k|`: the width of the `B`-product of the stored
eigenvector `j` with the new vector. -/
def oddNextWJ (j : ℕ) : ℕ :=
  absColumnSum 1260 (fun k ↦ oddSumCn k j) fun k ↦
    (oddSumEhI k - oddSumElO k) * (oddNextXn k).natAbs

end NavierStokes.Nonuniqueness.Exact.November

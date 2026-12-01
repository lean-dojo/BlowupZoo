/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.SectorData
public import CAS.Numerics.MatrixPositivity

/-!
# The programs of the sector data of the rows of the fields

## Motivation

The rows in `θ` of the frame components of the retained eigenfunctions `ψ̄_j` of Hou, Wang and
Yang (arXiv:2509.25116v3, Section 6.3, pp. 63-64) at a node of the radial rule are computed by
level 8's kernel `gramPsiSums` from a list of group rows. Which numbers does the kernel read for
a table of eigenvectors other than level 8's own, and which finite tests go with them?

## The idea

This module has the definitions that a certificate module evaluates, and one lemma about
literals. The coefficient of a mode `k` in a field `a` is an integer numerator of the coordinate
on the grid `2⁻⁹⁶` times level 8's weight `wfixOf` of the mode on the grid `2⁻⁶⁴`; the group rows
are level 8's `groupCwRow` of these coefficients. Three tests bound what the error estimate
needs: every coefficient is at most `2¹⁶³`, two weighted sums of the numerators of a field are
below given bounds, and one sum of weights of the modes is below a given bound. The certificate
modules import this module and level 8's tables only, so a change in a proof does not make the
kernel repeat a check.

## Main results

Definitions for every table of numerators and every list of groups (scope: all), and one lemma.

* `rowCw`: the coefficient `2¹⁶⁰ C_{k a} w_k`.
* `groupRows`: the groups with their coefficient rows and angular rows, the list of a `GramData`.
* `cwRowOk`, `fieldSumsOk`, `weightSumOk`: the three tests.
* `groupEntry_eq` (all coefficients, strides and groups): a triple of biased literals of a
  group, with the biases removed, is the entry of the group in `groupRows`.

## Relations

`wfixOf`, `groupCwRow` are level 8's (`NavierStokes/Nonuniqueness/Ball/QGram/SectorData.lean`),
`angRowZ` is of `QGram/Kernel.lean`. Level 8's `oddCw`, `evenCw` are `rowCw` for its own
numerators, and its `oddGramGroupData`, `evenGramGroupData` are `groupRows` of them; its
`oddEntry_eq`, `evenEntry_eq` are the two cases of `groupEntry_eq`. `FieldRows.lean` of this
folder proves what the tests give. `natAll`, `natSum` are SymLean's.

## What stays open

Nothing here beyond the one lemma: a definition proves nothing.
-/

@[expose] public section

open CAS.Numerics
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-- The coefficient `2 ^ 160 C_{k a} w_k` of mode `k` in field `a`: the numerator `num k a` of the
coordinate on the grid `2 ^ (-96)` times the weight `wfixOf` of the mode on the grid
`2 ^ (-64)`. -/
def rowCw (mode : ℕ → RadialMode) (num : ℕ → ℕ → ℤ) (k a : ℕ) : ℤ :=
  num k a * wfixOf (mode k)

/-- The groups of the list `L` with their coefficient rows for the coefficients `cw` (`nF`
fields at the field stride `F`) and the angular rows of their degree: the group list of a
`GramData`. -/
def groupRows (L : List ModeGroup) (cw : ℕ → ℕ → ℤ) (F nF : ℕ) : List (ModeGroup × ℤ × ℤ × ℤ) :=
  L.map fun g ↦
    (g, groupCwRow cw F nF g.start g.size, angRowZ false g.degree, angRowZ true g.degree)

/-- Whether the coefficients `cw k a` of mode `k` in the fields `a < m` are at most `2 ^ 163` in
absolute value. -/
def cwRowOk (cw : ℕ → ℕ → ℤ) (m k : ℕ) : Bool :=
  CAS.Numerics.natAll m fun a ↦ Nat.ble (cw k a).natAbs (2 ^ 163)

/-- Whether the two weighted sums of the numerators of field `a` over the modes `k < N`,
`∑ₖ |num k a| W k d k` and `∑ₖ |num k a| W k A k (d k + 1)`, are at most `s1 / 100 · 2 ^ 160`
and `s2 · 2 ^ 180`. -/
def fieldSumsOk (num : ℕ → ℕ → ℤ) (N : ℕ) (W A d : ℕ → ℕ) (s1 s2 a : ℕ) : Bool :=
  Nat.ble (100 * natSum N fun k ↦ (num k a).natAbs * (W k * d k)) (s1 * 2 ^ 160) &&
    Nat.ble (natSum N fun k ↦ (num k a).natAbs * (W k * A k * (d k + 1))) (s2 * 2 ^ 180)

/-- Whether the sum `∑ₖ W k A k (d k + 1)` over the modes `k < N` is at most `s3 · 2 ^ 84`. -/
def weightSumOk (N : ℕ) (W A d : ℕ → ℕ) (s3 : ℕ) : Bool :=
  Nat.ble (natSum N fun k ↦ W k * A k * (d k + 1)) (s3 * 2 ^ 84)

/-- **The entry of a group from its literals.** If `c`, `a0`, `a1` are the coefficient row and the
two angular rows of the group `g` plus their biases, then removing the biases gives the entry of
`g` in `groupRows`. -/
theorem groupEntry_eq (cw : ℕ → ℕ → ℤ) (F nF : ℕ) {g : ModeGroup} {c a0 a1 : ℕ}
    (hc : (c : ℤ) = Int.add (groupCwRow cw F nF g.start g.size) (zBias 256 (F * g.size)))
    (h0 : (a0 : ℤ) = Int.add (angRowZ false g.degree) (zBias 128 199))
    (h1 : (a1 : ℤ) = Int.add (angRowZ true g.degree) (zBias 128 199)) :
    (g, Int.sub (c : ℤ) (zBias 256 (F * g.size)), Int.sub (a0 : ℤ) (zBias 128 199),
        Int.sub (a1 : ℤ) (zBias 128 199)) =
      (g, groupCwRow cw F nF g.start g.size, angRowZ false g.degree, angRowZ true g.degree) := by
  rw [hc, h0, h1]
  simp only [Int.add_def, Int.Internal.Linear.sub_fold, add_sub_cancel_right]

end NavierStokes.Nonuniqueness.Exact.Forcing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallNodes
public import Upstream.SymLean.Numerics.ArctanRotation
public import Upstream.SymLean.Numerics.OffsetWords

/-!
# The words of `cos (kβ)`, `sin (kβ)` at a node of the ball rule

## Motivation

The row programs of `Exact/OddPrograms/` read a node only through a literal of 64-bit offset
words of `cos (kβ)` and `sin (kβ)` (`SpectralProfile.betaWord`). At the nodes of a mesh the
literal is a stored table. The enclosures of the raw residual columns of the odd family of Hou,
Wang and Yang in the ball of radius `32` (arXiv:2509.25116v3, (4.78), p. 43) run the same
programs at the nodes `r = 32 u / v` of a Gauss rule in the radius, where
`β = arctan (r / 22) = arctan (16 u / (11 v))` is no node of a mesh. Which program gives the
literal of such a node, for the frequencies `k < 1404` that the programs read?

## The idea

`cos 2β = (121 v² - 256 u²) / D` and `sin 2β = 352 u v / D` with `D = 121 v² + 256 u²` are
rational, so the cosines and sines of the even multiples `2mβ` come from the rounded powers of
a rotation, as in level 8 for `m ≤ 300`: the rows of `702` numbers `2^102 + 2^100 cos 2mβ` and
`2^102 + 2^100 sin 2mβ` (`ballWordRows`). `cos β = 11 v / √D` and `sin β = 16 u / √D` are not
rational; one integer square root gives them on the grid `2^-100` (`ballBetaTrig`). The odd
multiples follow by the addition formulas: with `x`, `y` the numbers of `2mβ` without their
bias and `c`, `s` those of `β`, `x c - y s` is `2^200 cos ((2m+1)β)` and `x s + y c` is
`2^200 sin ((2m+1)β)`, up to the errors of the factors (`angleSumCos`, `angleSumSin`, with the
bias `2^202`).

Each of the four numbers of an `m` is rounded to the offset word `2^63 + round (2^62 ·)`
(`offsetWord`, from the grid `2^-100` by `38` bits and from the grid `2^-200` by `138` bits),
and the four words stand side by side in a block of `256` bits (`ballWordBlock`). The literal
is the row of the `702` blocks (`ballWords`): the word of `cos (kβ)` is the slot `2k` of width
`64`, the word of `sin (kβ)` the slot `2k + 1`, for `k < 1404`, which is the layout that
`betaWord 351 lit i k 1` reads.

This module has the definitions that a certificate module evaluates, and nothing else.

## Main results

Definitions only (scope: all natural numbers `u`, `v`).

* `ballWordRows u v`: the two rotation rows of the even multiples, `702` slots of width `104`.
* `ballBetaTrig u v`: `2^100 cos β` and `2^100 sin β`, rounded.
* `angleSumCos c s X Y`, `angleSumSin c s X Y`: the biased products of the addition formulas.
* `ballWordBlock u v m`: the four words of the frequencies `2m` and `2m + 1`.
* `ballWords u v`: the literal of `1404` pairs of words.

## Relations

`FiniteRank.ballNodeCos`, `ballNodeSin`, `ballNodeDen`
(`Profile/FiniteRank/IntermediateBallNodes.lean`), whose `ballModeRows` is the cosine row of
`301` entries with the same base; SymLean's `rotationRowsStrict`
(`CAS/Numerics/RotationIteration.lean`), `slot`, `packSlots` (`CAS/Numerics/PackedSlots.lean`),
and the staged `arctanTrig` (`Upstream/SymLean/Numerics/ArctanRotation.lean`), `offsetWord`,
`wordQuad` (`Upstream/SymLean/Numerics/OffsetWords.lean`). The words are sound by
`abs_betaModesOf_ballWords_sub_le` (`NodeWords.lean`).

## What stays open

Nothing here: a definition proves nothing. The kernel computes the literal of a node in about
0.3 s (measured at two nodes).
-/

@[expose] public section

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballNodeDen ballNodeCos ballNodeSin)

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-- The rows of the biased `2^102 + 2^100 cos 2mβ` and `2^102 + 2^100 sin 2mβ`, `m ≤ 701`, at
the node `r = 32 u / v`, where `tan β = 16 u / (11 v)`: the rounded powers of the rotation by
`2β` from level 8's base, in slots of width `104`. -/
def ballWordRows (u v : ℕ) : ℕ × ℕ :=
  rotationRowsStrict 100 (2 ^ 102) (ballNodeCos u v) (ballNodeSin u v) 104 702

/-- `2^100 cos β` and `2^100 sin β` at `β = arctan (16 u / (11 v))`, each rounded to an
integer: `cos β = 11 v / √D` and `sin β = 16 u / √D` with `D = 121 v² + 256 u²`, from the
integer square root of `4^102 D`. -/
def ballBetaTrig (u v : ℕ) : ℕ × ℕ :=
  arctanTrig 100 (Nat.mul 16 u) (Nat.mul 11 v) (Nat.sqrt (Nat.mul (4 ^ 102) (ballNodeDen u v)))

/-- The biased cosine of a sum of two angles on the grid `2^-200`: for `X = 2^102 + x`,
`Y = 2^102 + y` it is `2^202 + x c - y s`, when this number is not negative. -/
def angleSumCos (c s X Y : ℕ) : ℕ :=
  Nat.sub (Nat.add (2 ^ 202) (Nat.add (Nat.mul X c) (Nat.mul (2 ^ 102) s)))
    (Nat.add (Nat.mul (2 ^ 102) c) (Nat.mul Y s))

/-- The biased sine of a sum of two angles on the grid `2^-200`: for `X = 2^102 + x`,
`Y = 2^102 + y` it is `2^202 + x s + y c`, when this number is not negative. -/
def angleSumSin (c s X Y : ℕ) : ℕ :=
  Nat.sub (Nat.add (2 ^ 202) (Nat.add (Nat.mul X s) (Nat.mul Y c)))
    (Nat.add (Nat.mul (2 ^ 102) s) (Nat.mul (2 ^ 102) c))

/-- **The four words of the frequencies `2m` and `2m + 1`** at the node `r = 32 u / v`, side
by side in slots of width `64`: the offset words of `cos (2mβ)`, `sin (2mβ)`, `cos ((2m+1)β)`
and `sin ((2m+1)β)`. -/
def ballWordBlock (u v m : ℕ) : ℕ :=
  wordQuad 64
    (offsetWord 38 (slot 104 m (ballWordRows u v).1))
    (offsetWord 38 (slot 104 m (ballWordRows u v).2))
    (offsetWord 138 (angleSumCos (ballBetaTrig u v).1 (ballBetaTrig u v).2
      (slot 104 m (ballWordRows u v).1) (slot 104 m (ballWordRows u v).2)))
    (offsetWord 138 (angleSumSin (ballBetaTrig u v).1 (ballBetaTrig u v).2
      (slot 104 m (ballWordRows u v).1) (slot 104 m (ballWordRows u v).2)))

/-- **The `1404` pairs of offset words of `cos (kβ)`, `sin (kβ)`, `k < 1404`, at
`β = arctan (16 u / (11 v))`**: the slot `2k` of width `64` holds
`2^63 + round (2^62 cos (kβ))` and the slot `2k + 1` the same for the sine, up to one unit. -/
def ballWords (u v : ℕ) : ℕ := packSlots 256 702 (ballWordBlock u v)

end NavierStokes.Nonuniqueness.Exact.OddBall

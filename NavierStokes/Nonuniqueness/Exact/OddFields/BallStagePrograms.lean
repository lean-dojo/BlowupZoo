/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.StagePrograms
public import NavierStokes.Nonuniqueness.Determinant.OddBallVelTables

/-!
# The kernel programs of the first stage of a stored odd field at a node of the ball rule

## Motivation

The cross matrix `X` behind the bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, pp. 43-44 and p. 46; the bound is used on pp. 40 and 46) pairs the fields
`Q ψ̄_a` with the 25 odd inverse fields `Φ_b` over the ball of radius 32. The ball rule needs
the frame components of a stored odd field at the radius `r = 32 u / v`. Which program does the
kernel run for the sums over the radial index there, when the mass rule has such a program at
its own nodes only (`Exact/OddFields/StagePrograms.lean`)?

## The idea

A frame component at the radius `r` is `cos β` times a component of the stored layout at the
compactified radius `β = arctan (r / 22)`. Only the numbers that multiply the data rows change:
the data rows, the offsets, the rounding and the width of the mass program stay. So the first
stage is the old combination with other numbers (`stageWith`), and the factor `cos β` goes into
the numbers. They depend on the node only and serve all fields.

At a ball node `cos 2β` and `sin 2β` are rational, and level 8's rotation rows
`Determinant.velBallModes u v` hold `2^72 + 2^70 cos 2jβ` and `2^72 + 2^70 sin 2jβ` for
`j ≤ 302`. Two kinds of node modes on the grid `2^-62` with the offset `2^82` come from them:

* `cos β cos((2m+1)β) = (cos 2mβ + cos (2m+2)β) / 2`, with no weight: level 8's
  `Determinant.velBallMode`;
* `cos β sin(2jβ)`: the rotation sine `j` times one weight a node, `⌊2^64 cos β⌋`, an integer
  square root (`ballCosWeight`, `ballSinMode`).

The number of a term of the radial component or the swirl is a node mode over `2^10` with the
offset `2^53` (`ballModeCoef`). The number of a term of the polar component is the combination
of three node modes with the weights `6`, `2m+3`, `-(2m+1)` (sines) or `6`, `2m+2`, `-2m`
(cosines) of four times the divergence of a radial mode, over `2^11`, with the offset
`(4M+10) 2^52` (`ballDivCoef`). These are the scales and the offsets of the mass program, so
its data rows and its rounding are used as they are. The numbers of one component are packed
once a node into a row of slots of 64 bits (`ballCoefs`), and the first stage reads them from
that row (`ballStageOf`, `ballStage`).

This module has definitions only, so that a change in a proof does not make the kernel repeat a
check.

## Main results

Definitions only (scope: all nodes `u`, `v`, all numbers of radial modes `M`, all data rows,
slot widths `w` and roundings `r`).

* `stageWith`: the first stage with the numbers and the offset as arguments.
* `ballCosWeight`, `ballSinMode`: the weight `⌊2^64 cos β⌋` and the node mode of a sine.
* `ballModeCoef`, `ballDivCoef`, `ballCoefOf`: the number of a term from the node modes.
* `ballCoefsOf`, `ballCoefs`, `ballCoef`: the packed row of the numbers of a component at a
  node, and one number read from it.
* `ballStageOf`, `ballStage`: the rounded first stage of a component at a node.

## Relations

`stageData`, `stageCount`, `stageOffset` (`Exact/OddFields/StagePrograms.lean`), `roundRow`
(`Exact/Trial/MassRowPrograms.lean`) and SymLean's `packedRowCombination`, `packSlots`, `slot`
are used as they are; `stage` of `StagePrograms.lean` is `stageWith` at the numbers of the mass
rule. `Determinant.velBallModes`, `Determinant.velBallMode` (`Determinant/OddBallVelTables.lean`)
and `Determinant.oddBallDen` (`Determinant/OddBallRows.lean`) are level 8's; `ballCosWeight` is
the twin of level 8's `FiniteRank.ballWeight` (`Profile/FiniteRank/IntermediateBallNodes.lean`)
for the weight `cos β`. The meaning of the numbers is proved in `BallStageCoefs.lean` and the
meaning of the first stage in `BallStageSound.lean` of this folder. The angular conversion of
the rounded row is in `BallRowPrograms.lean`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.Determinant (velBallModes velBallMode oddBallDen)

/-! ### The first stage with any numbers -/

/-- The first stage of component `c` with the numbers `coef` and their offset `off` as
arguments: the packed combination of the data rows of the component, rounded by `2^r` into
slots of 127 bits (scope: all widths, roundings, numbers, offsets and rows). `stage` is the
case of the numbers `stageCoef` of the mass rule. -/
def stageWith (w r M off : ℕ) (coef : ℕ → ℕ) (rad sw : ℕ → ℕ) (c : ℕ) : ℕ :=
  roundRow w r (packedRowCombination w 150 (stageCount M c) off coef (stageData w M rad sw c))

/-! ### The node modes -/

/-- `⌊2^64 cos β⌋` at the node `r = 32 u / v`, `β = arctan (16 u / (11 v))`: the integer square
root of `⌊2^128 · 121 v² / (121 v² + 256 u²)⌋`. Twin of level 8's `ballWeight`. -/
def ballCosWeight (u v : ℕ) : ℕ :=
  Nat.sqrt (Nat.div (Nat.mul (2 ^ 128) (Nat.mul 121 (Nat.mul v v))) (oddBallDen u v))

/-- The biased node mode `2^62 cos β sin(2jβ) + 2^82`, rounded down, from the weight
`W = ⌊2^64 cos β⌋` and the row `S` of the rotation sines `2^72 + 2^70 sin 2jβ` in slots of 74
bits: `⌊((S_j - 2^72) W + 2^154) / 2^72⌋`. Twin of level 8's `velBallMode` for the sines. -/
def ballSinMode (W S j : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.add (Nat.mul (slot 74 j S) W) (2 ^ 154)) (Nat.mul (2 ^ 72) W)) (2 ^ 72)

/-! ### The numbers of the terms -/

/-- The number of a term of the radial component or the swirl from its node mode `X` (offset
`2^82`, grid `2^-62`): the mode over `2^10`, on the grid `2^-52` with the offset `2^53`. -/
def ballModeCoef (X : ℕ) : ℕ := Nat.sub (Nat.div X (2 ^ 10)) (Nat.sub (2 ^ 72) (2 ^ 53))

/-- The number of a term of the polar component from three node modes `X₁`, `X₂`, `X₀` (offset
`2^82`, grid `2^-62`) and the weights `6`, `b`, `-c` of four times the divergence of a radial
mode: `⌊(6 X₁ + b X₂ + c (2^83 - X₀)) / 2^11⌋` on the grid `2^-51`, with the offset moved from
`(6 + b + c) 2^71` to `(4M+10) 2^52`. -/
def ballDivCoef (M b c X₁ X₂ X₀ : ℕ) : ℕ :=
  Nat.sub
    (Nat.div (Nat.add (Nat.add (Nat.mul 6 X₁) (Nat.mul b X₂)) (Nat.mul c (Nat.sub (2 ^ 83) X₀)))
      (2 ^ 11))
    (Nat.sub (Nat.mul (Nat.add (Nat.add 6 b) c) (2 ^ 71)) (Nat.mul (4 * M + 10) (2 ^ 52)))

/-- The number of the term `k` of the first stage of component `c` (`0` radial, `1` polar, `2`
swirl) at a ball node, from the rows `C`, `S` of the rotation cosines and sines and the weight
`W`. With `m = k` for the later columns (`k < M`, and every `k` of the swirl) and `m = k - M`
for the first column: `cos β sin((2m+2)β)` or `cos β cos((2m+1)β)` over `2^10` for the radial
component and the swirl, and `cos β` times four times the divergence of the radial mode over
`2^11` for the polar component. -/
def ballCoefOf (C S W M c k : ℕ) : ℕ :=
  cond (Nat.beq c 2) (ballModeCoef (ballSinMode W S (k + 1)))
    (cond (Nat.beq c 1)
      (cond (Nat.blt k M)
        (ballDivCoef M (2 * k + 3) (2 * k + 1) (ballSinMode W S (k + 1))
          (ballSinMode W S (k + 2)) (ballSinMode W S k))
        (ballDivCoef M (2 * (k - M) + 2) (2 * (k - M)) (velBallMode C (k - M))
          (velBallMode C (k - M + 1)) (velBallMode C (k - M - 1))))
      (cond (Nat.blt k M) (ballModeCoef (ballSinMode W S (k + 1)))
        (ballModeCoef (velBallMode C (k - M)))))

/-- The packed row of the numbers of component `c` from the rotation rows `C`, `S` and the
weight `W`: slot `k` of 64 bits is the number of the term `k < stageCount M c`. -/
def ballCoefsOf (C S W M c : ℕ) : ℕ := packSlots 64 (stageCount M c) (ballCoefOf C S W M c)

/-- The packed row of the numbers of component `c` at the node `r = 32 u / v`: slot `k` of 64
bits is the number of the term `k < stageCount M c`. It depends on `(u, v, M, c)` only, so the
kernel forms it once a node. -/
def ballCoefs (u v M c : ℕ) : ℕ :=
  ballCoefsOf (velBallModes u v).1 (velBallModes u v).2 (ballCosWeight u v) M c

/-- The number of the term `k` of component `c` at the node `r = 32 u / v`, read from the
packed row. -/
def ballCoef (u v M c k : ℕ) : ℕ := slot 64 k (ballCoefs u v M c)

/-! ### The rounded first stage at a ball node -/

/-- The first stage of component `c` with the numbers read from a packed row `R` of slots of 64
bits and the offsets of the mass rule at a node. The row is an argument, so that compiled code
forms it once and not at every term. -/
def ballStageOf (w r M R : ℕ) (rad sw : ℕ → ℕ) (c : ℕ) : ℕ :=
  stageWith w r M (stageOffset M false (Nat.beq c 1)) (fun k ↦ slot 64 k R) rad sw c

/-- The first stage of component `c` (`0` radial, `1` polar, `2` swirl) of a stored odd field
with `M` radial modes at the node `r = 32 u / v`: 150 slots of 127 bits. It is `stageWith` at
the numbers `ballCoef u v M c` and the offset `stageOffset M false (Nat.beq c 1)`. -/
def ballStage (w r u v M : ℕ) (rad sw : ℕ → ℕ) (c : ℕ) : ℕ :=
  ballStageOf w r M (ballCoefs u v M c) rad sw c

end NavierStokes.Nonuniqueness.Exact.OddFields

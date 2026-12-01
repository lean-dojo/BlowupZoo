/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.PackedSignedRows

/-!
# The integer angular rows and the moment row of the operator rows

## Motivation

The row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43) multiplies
vectors of scalars with rows of coefficients in `θ` of the angular functions of the fields and
of the profile, and pairs products of rows with the moments of `sin θ` on `[0, π/2]`. Which
integers are these rows, as functions that the kernel and compiled code both evaluate?

## The idea

On the window `2L` (slots `0, …, 4L`, centre `2L`) the angular function of the column `l` of
every family is a cosine or a sine series whose coefficient at the offset `d` from the centre is
an explicit rational number. For the Legendre families it is a rational multiple of
`C(2(N+j), N+j) C(2(N-j), N-j) / 2^(4N)` with `N = l + 1`, `d = ±2j` (level 8's
`conversionNumerator` over `2^(4L+1)`, at both offsets); for the other families it is an integer
or a half integer. `angEntry` is this coefficient times `2^q`, rounded to the nearest integer
(half up) for the Legendre families and exact for the others. The families, by index `κ`:

* `0`: the scalar rows `P_{2l+2}(cos θ)`; `1`: their `θ` derivatives; `2`: the scalar rows times
  the eigenvalue `μ_l = (2l+2)(2l+3)`;
* `3`: the polar rows over `4 μ_l`; `4`: their `θ` derivatives over `4 μ_l`; `5`: the polar rows
  over `4`;
* `6`: `sin ((2l+1)θ)`; `7`: its derivative; `8`: its quotient by `sin θ`; `9`: its angular
  Laplacian rows;
* `10`: `cos 2lθ`; `11`: `sin 2lθ`; `12`: `-2l sin 2lθ`;
* `13`: minus the polar rows over `2 μ_l`; `14`: minus their `θ` derivatives over `2 μ_l` (the
  scale of the polar stencil of a profile).

The moment of `cos (dθ) sin θ` on `[0, π/2]` is `1` for `d = 0`, `-1/(d² - 1)` for even `d`,
`1/(d + 1)` for `d ≡ 1` and `-1/(d - 1)` for `d ≡ 3` modulo `4`; `quarterMoment` is `2^r₀` times
it, rounded.

## Main results

Definitions only (scope: all `L`, all tables of central binomial coefficients, all scales).

* `roundDiv`, `legendreEntry`, `angEntry`, `angRow`: an entry and a row of a family.
* `quarterMoment`, `momentRow`: a moment and the signed moment row.

## Relations

The exact rows are level 8's `profScalarLaurent`, `profScalarDerivLaurent`, `profPolarLaurent`,
`profPolarDerivLaurent`, `profSwirlLaurent`, `profSwirlDerivLaurent`, `profSwirlQuotLaurent`
(`NavierStokes/Nonuniqueness/Determinant/ProfileLaurent.lean`), `evenSwirlLapLaurent`
(`EvenResidual/AngularNumerators.lean`), `pressLaurent`, `pressDerivLaurent`
(`EvenResidual/PressureLaurent.lean`), with `conversionNumerator`
(`Profile/AngularConversionRows.lean`). The rows are used by `OperatorKernel.series`
(`Exact/InverseResidual/OperatorRowPrograms.lean`).

## What stays open

Nothing is proved here: that an entry is within half a unit of `2^q` times the exact
coefficient is not in this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics

/-- `x / y` rounded to the nearest integer, half up, for `0 < y`. -/
def roundDiv (x : ℤ) (y : ℕ) : ℤ :=
  Int.fdiv (Int.add (Int.mul 2 x) (Int.ofNat y)) (Int.ofNat (Nat.mul 2 y))

/-- `2^q num C(2(N+j), N+j) C(2(N-j), N-j) / (den 2^(4N))` with `N = l + 1`, rounded, from the
table `cb` of central binomial coefficients. -/
def legendreEntry (cb : ℕ → ℕ) (q l j : ℕ) (num : ℤ) (den : ℕ) : ℤ :=
  roundDiv (Int.mul num (Int.ofNat (Nat.mul (Nat.mul (cb (Nat.add (Nat.add l 1) j))
      (cb (Nat.sub (Nat.add l 1) j))) (Nat.pow 2 q))))
    (Nat.mul den (Nat.pow 2 (Nat.mul 4 (Nat.add l 1))))

/-- The entry at the slot `i` of the row of the column `l` of the family `κ` on the window `2L`,
on the grid `2^-q`. -/
def angEntry (cb : ℕ → ℕ) (q L κ l i : ℕ) : ℤ :=
  let T := Nat.mul 2 L
  let pos := Nat.ble T i
  let d := cond pos (Nat.sub i T) (Nat.sub T i)
  let sg : ℤ := cond pos 1 (-1)
  let j := Nat.div d 2
  let even := Nat.beq (Nat.mod d 2) 0
  let μ := Nat.mul (Nat.add (Nat.mul 2 l) 2) (Nat.add (Nat.mul 2 l) 3)
  let sj : ℤ := Int.mul sg (Int.ofNat j)
  let one : ℤ := Int.ofNat (Nat.pow 2 q)
  let half : ℤ := Int.ofNat (Nat.pow 2 (Nat.sub q 1))
  cond (Nat.ble κ 5 || Nat.ble 13 κ)
    (cond (even && Nat.ble j (Nat.add l 1))
      (cond (Nat.beq κ 0) (legendreEntry cb q l j 1 1) <|
        cond (Nat.beq κ 1) (legendreEntry cb q l j (Int.mul (-2) sj) 1) <|
        cond (Nat.beq κ 2) (legendreEntry cb q l j (Int.ofNat μ) 1) <|
        cond (Nat.beq κ 3) (legendreEntry cb q l j (Int.mul 2 sj) (Nat.mul 4 μ)) <|
        cond (Nat.beq κ 4) (legendreEntry cb q l j (Int.ofNat (Nat.mul j j)) μ) <|
        cond (Nat.beq κ 5) (legendreEntry cb q l j sj 2) <|
        cond (Nat.beq κ 13) (legendreEntry cb q l j (Int.neg sj) μ)
          (legendreEntry cb q l j (Int.neg (Int.ofNat (Nat.mul 2 (Nat.mul j j)))) μ)) 0)
    (cond (Nat.beq κ 6) (cond (Nat.beq d (Nat.add (Nat.mul 2 l) 1)) (Int.mul sg half) 0) <|
      cond (Nat.beq κ 7) (cond (Nat.beq d (Nat.add (Nat.mul 2 l) 1))
        (Int.mul (Int.ofNat (Nat.add (Nat.mul 2 l) 1)) half) 0) <|
      cond (Nat.beq κ 8) (cond (even && Nat.ble j l) one 0) <|
      cond (Nat.beq κ 9) (cond (!even && Nat.ble j l)
        (Int.neg (Int.mul sg (Int.mul (Int.ofNat (cond (Nat.beq j l)
          (Nat.mul (Nat.add (Nat.mul 2 l) 1) (Nat.add l 1)) (Nat.add (Nat.mul 2 j) 1))) one))) 0) <|
      cond (Nat.beq κ 10) (cond (Nat.beq d (Nat.mul 2 l)) (cond (Nat.beq l 0) one half) 0) <|
      cond (Nat.beq κ 11) (cond (Nat.beq d (Nat.mul 2 l) && !Nat.beq l 0) (Int.mul sg half) 0)
        (cond (Nat.beq d (Nat.mul 2 l) && !Nat.beq l 0)
          (Int.neg (Int.mul sg (Int.mul (Int.ofNat l) one))) 0))

/-- The biased row of the column `l` of the family `κ`: `4L + 1` slots of width `W`. -/
def angRow (cb : ℕ → ℕ) (W q L κ l : ℕ) : ℕ :=
  biasedPack W (Nat.add (Nat.mul 4 L) 1) (angEntry cb q L κ l)

/-- `2^r₀` times the moment of `cos (dθ) sin θ` on `[0, π/2]`, rounded: `2^r₀` for `d = 0`,
`-2^r₀ / (d² - 1)` for even `d`, `2^r₀ / (d + 1)` for `d ≡ 1` and `-2^r₀ / (d - 1)` for `d ≡ 3`
modulo `4`. -/
def quarterMoment (r₀ d : ℕ) : ℤ :=
  let one : ℤ := Int.ofNat (Nat.pow 2 r₀)
  cond (Nat.beq d 0) one <|
  cond (Nat.beq (Nat.mod d 2) 0) (Int.neg (roundDiv one (Nat.sub (Nat.mul d d) 1))) <|
  cond (Nat.beq (Nat.mod d 4) 1) (roundDiv one (Nat.add d 1))
    (Int.neg (roundDiv one (Nat.sub d 1)))

/-- The biased moment row on the window `Tm`: at the slot `k` the moment of the offset
`|k - Tm|`; `2 Tm + 1` slots of width `W`. -/
def momentRow (W r₀ Tm : ℕ) : ℕ :=
  biasedPack W (Nat.add (Nat.mul 2 Tm) 1) fun k ↦
    quarterMoment r₀ (cond (Nat.ble Tm k) (Nat.sub k Tm) (Nat.sub Tm k))

end NavierStokes.Nonuniqueness.Exact.InverseResidual

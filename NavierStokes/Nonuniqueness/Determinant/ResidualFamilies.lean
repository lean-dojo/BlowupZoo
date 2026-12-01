/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.EnergyRowPack

/-!
# The angular rows of the residual kernel

The residual kernel combines first-stage values with rows of exponential coefficients on the
window `300` (`601` slots `t`, frequency `t - 300`), eleven field families and seven profile
families. `resNum f l t / resDen f l` is the exact coefficient of the family `f` at the angular
index `l` (`l < 150`) and the slot `t`:

* field families (odd spherical modes `l`): `0` the scalar rows `S_l`, `1` `P̂_l = -P_l / (2μ_l)`,
  `2` `-P'_l / (2μ_l)`, `3` the swirl rows `sin ((2l+2)θ)`, `4` their angular Laplacian rows,
  `5` their `θ` derivatives, `6` the swirl quotients by `sin θ`, `7` the pressure rows
  `cos ((2l+1)θ)`, `8` their `θ` derivatives, `9` `μ_l S_l`, `10` `μ_l P̂_l = -P_l / 2`;
* profile families (even modes): `11` the scalar rows, `12` their `θ` derivatives, `13` the
  polar rows with the overwrite factor `-1 / (2 (2l+2)(2l+3))`, `14` their derivatives, `15` the
  swirl rows `sin ((2l+1)θ)`, `16` their derivatives, `17` the swirl quotients.

`resRowInt f l t` rounds `2^52` times the coefficient to the nearest integer (`symRound`), with the
central binomial coefficients read from `centralBinomLiteral`. Every family has frequencies of
one parity (`resFamOdd`), and `resFamRow f l` packs only the coefficients of that parity
(`resFamLen f` of them) in biased slots of `160` bits, above a low slot holding a small value
distinct for every row (`famDummy`), so that the rows and the combinations of them differ in their
lowest bits.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis CAS.Numerics NavierStokes.SpectralProfile

/-- `evenCosineInt N j` from the stored central binomial coefficients. -/
def evenCosineFast (N j : ℕ) : ℕ :=
  cond (Nat.ble j N) (Nat.mul (cond (Nat.beq j 0) 1 2)
    (Nat.mul (slot 640 (N + j) centralBinomLiteral) (slot 640 (N - j) centralBinomLiteral))) 0

/-- The denominator of the even conversions on the Laurent window: `2 · 4^(2l+2)`. -/
def evenConvDen (l : ℕ) : ℕ := 2 * 4 ^ (2 * l + 2)

/-- The distance `|t - 300|` of a slot from the middle. -/
def resDist (t : ℕ) : ℕ := Nat.add (Nat.sub t 300) (Nat.sub 300 t)

/-- `1` right of the middle, `-1` left of it. -/
def resSide (t : ℕ) : ℤ := cond (Nat.ble 300 t) 1 (-1)

/-- The numerators of the families. -/
def resNum (f l t : ℕ) : ℤ :=
  let d := resDist t
  let odd := Nat.beq (d % 2) 1
  let even := Nat.beq (d % 2) 0
  cond (Nat.beq f 0) (cond odd (oddCosineFast l (d / 2) : ℤ) 0) <|
  cond (Nat.beq f 1) (cond odd (-(resSide t * d * oddCosineFast l (d / 2))) 0) <|
  cond (Nat.beq f 2) (cond odd (-((d : ℤ) ^ 2 * oddCosineFast l (d / 2))) 0) <|
  cond (Nat.beq f 3) (cond (Nat.beq d (2 * l + 2)) (resSide t) 0) <|
  cond (Nat.beq f 4) (cond (even && Nat.ble 2 d && Nat.ble d (2 * l)) (-(2 * resSide t * d)) (cond
      (Nat.beq d (2 * l + 2)) (-(resSide t * ((2 * l + 2) * (2 * l + 3) : ℕ))) 0)) <|
  cond (Nat.beq f 5) (cond (Nat.beq d (2 * l + 2)) ((l + 1 : ℕ) : ℤ) 0) <|
  cond (Nat.beq f 6) (cond (odd && Nat.ble d (2 * l + 1)) 1 0) <|
  cond (Nat.beq f 7) (cond (Nat.beq d (2 * l + 1)) 1 0) <|
  cond (Nat.beq f 8) (cond (Nat.beq d (2 * l + 1)) (-(resSide t * (2 * l + 1 : ℕ))) 0) <|
  cond (Nat.beq f 9) (cond odd (((2 * l + 1) * (2 * l + 2) * oddCosineFast l (d / 2) : ℕ) : ℤ) 0) <|
  cond (Nat.beq f 10) (cond odd (-(resSide t * d * oddCosineFast l (d / 2))) 0) <|
  cond (Nat.beq f 11) (cond even (cond (Nat.beq d 0) 2 1 * (evenCosineFast (l + 1) (d / 2) : ℤ)) 0)
      <|
  cond (Nat.beq f 12) (cond even (-(resSide t * d * evenCosineFast (l + 1) (d / 2))) 0) <|
  cond (Nat.beq f 13) (cond even (-(resSide t * d * evenCosineFast (l + 1) (d / 2))) 0) <|
  cond (Nat.beq f 14) (cond even (-((d : ℤ) ^ 2 * evenCosineFast (l + 1) (d / 2))) 0) <|
  cond (Nat.beq f 15) (cond (Nat.beq d (2 * l + 1)) (resSide t) 0) <|
  cond (Nat.beq f 16) (cond (Nat.beq d (2 * l + 1)) ((2 * l + 1 : ℕ) : ℤ) 0) <|
  cond (even && Nat.ble d (2 * l)) 1 0

/-- The denominators of the families. -/
def resDen (f l : ℕ) : ℕ :=
  cond (Nat.beq f 0) (convDen l) <|
  cond (Nat.beq f 1) (convDen l * muDen l) <|
  cond (Nat.beq f 2) (convDen l * muDen l) <|
  cond (Nat.beq f 3) (2) <|
  cond (Nat.beq f 4) (2) <|
  cond (Nat.beq f 5) (1) <|
  cond (Nat.beq f 6) (1) <|
  cond (Nat.beq f 7) (2) <|
  cond (Nat.beq f 8) (2) <|
  cond (Nat.beq f 9) (convDen l) <|
  cond (Nat.beq f 10) (2 * convDen l) <|
  cond (Nat.beq f 11) (evenConvDen l) <|
  cond (Nat.beq f 12) (evenConvDen l) <|
  cond (Nat.beq f 13) (evenConvDen l * (2 * ((2 * l + 2) * (2 * l + 3)))) <|
  cond (Nat.beq f 14) (evenConvDen l * (2 * ((2 * l + 2) * (2 * l + 3)))) <|
  cond (Nat.beq f 15) (2) <|
  cond (Nat.beq f 16) (2) <|
  1

/-- `2^52` times the coefficient, rounded to the nearest integer. -/
def resRowInt (f l t : ℕ) : ℤ := symRound ((2 ^ 52 : ℕ) * resNum f l t) (resDen f l)

/-- The value of the low slot of a stored row, distinct for every family and index: the kernel
hashes a natural number by its lowest 64 bits, and rows whose lowest slot is the same constant would
all collide. -/
def famDummy (f l : ℕ) : ℤ := ((151 * f + l + 1 : ℕ) : ℤ)

/-- The frequencies of the family `f` are odd: the field families `0, 1, 2, 6, 7, 8, 9, 10` and the
profile families `15, 16`; the others have even frequencies. -/
def resFamOdd (f : ℕ) : Bool :=
  Nat.blt f 3 || (Nat.ble 6 f && Nat.blt f 11) || Nat.beq f 15 || Nat.beq f 16

/-- The number of coefficients of one parity on the window `300`: `300` odd, `301` even. -/
def resFamLen (f : ℕ) : ℕ := cond (resFamOdd f) 300 301

/-- The slots of a stored row: `famDummy f l` in slot `0`, then the coefficients of the parity of
the family, slot `c + 1` holding the coefficient of slot `2c` (even) or `2c + 1` (odd). -/
def resRowSlot (f l t : ℕ) : ℤ :=
  cond (Nat.beq t 0) (famDummy f l) (resRowInt f l (2 * (t - 1) + cond (resFamOdd f) 1 0))

/-- The stored row of the family `f` at the angular index `l`: `resFamLen f + 1` biased slots of
`160` bits, the low one holding `famDummy f l` and the others the coefficients of the parity of
the family (the other coefficients vanish). -/
def resFamRow (f l : ℕ) : ℕ := biasedPack 160 (resFamLen f + 1) (resRowSlot f l)

end NavierStokes.Nonuniqueness.Determinant

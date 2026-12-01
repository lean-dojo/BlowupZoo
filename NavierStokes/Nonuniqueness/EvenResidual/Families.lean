/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies

/-!
# The angular rows of the even residual kernel

The even fields have the angular parities of the profile, so the even residual kernel reads most
of its angular rows from the profile families of the residual kernel (`resFamRow 11` to
`resFamRow 17`: the scalar rows `S_l`, their `θ` derivatives `-P_l`, the polar rows
`-P_l / (2μ_l)` and their derivatives, the swirl rows `sin ((2l+1)θ)`, their derivatives and the
swirl quotients, with `μ_l = (2l+2)(2l+3)`). `evenNum f l t / evenDen f l` is the exact coefficient
of the six further families at the angular index `l` and the slot `t` of the window `300`
(frequency `t - 300`):

* `0` `μ_l S_l`, `1` `μ_l (-P_l / (2μ_l)) = -P_l / 2`;
* `2` the angular Laplacian numerators of the swirl rows, `∑_{f < 2l+1} -2f sin (fθ) -
  (2l+1)(2l+2) sin ((2l+1)θ)` over odd `f`;
* `3` the pressure rows `cos (2lθ)`, `4` their `θ` derivatives `-2l sin (2lθ)`, `5` the rows
  `sin (2lθ)` of the polar component of the subtracted table.

`evenFamRow f l` packs the coefficients of the parity of the family (`evenFamLen f`, all even but
the Laplacian rows) as `resFamRow` does, at `2^52` in biased slots of `160` bits above a low slot
distinct from those of the residual families.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open PDE.Analysis CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Determinant

/-- `μ_l = (2l+2)(2l+3)`. -/
def evenMu (l : ℕ) : ℕ := (2 * l + 2) * (2 * l + 3)

/-- The numerators of the six even families. -/
def evenNum (f l t : ℕ) : ℤ :=
  let d := resDist t
  let odd := Nat.beq (d % 2) 1
  let even := Nat.beq (d % 2) 0
  cond (Nat.beq f 0) (cond even
      (cond (Nat.beq d 0) 2 1 * ((evenMu l * evenCosineFast (l + 1) (d / 2) : ℕ) : ℤ)) 0) <|
  cond (Nat.beq f 1) (cond even (-(resSide t * d * evenCosineFast (l + 1) (d / 2))) 0) <|
  cond (Nat.beq f 2) (cond (odd && Nat.blt d (2 * l + 1)) (-(2 * resSide t * d)) (cond
      (Nat.beq d (2 * l + 1)) (-(resSide t * ((2 * l + 1) * (2 * l + 2) : ℕ))) 0)) <|
  cond (Nat.beq f 3) (cond (Nat.beq d (2 * l)) (cond (Nat.beq l 0) 2 1) 0) <|
  cond (Nat.beq f 4) (cond (Nat.beq d (2 * l)) (-(resSide t * (2 * l : ℕ))) 0) <|
  cond (Nat.beq d (2 * l) && Nat.blt 0 l) (resSide t) 0

/-- The denominators of the six even families. -/
def evenDen (f l : ℕ) : ℕ :=
  cond (Nat.beq f 0) (evenConvDen l) <|
  cond (Nat.beq f 1) (2 * evenConvDen l) <|
  2

/-- `2^52` times the coefficient, rounded to the nearest integer. -/
def evenRowInt (f l t : ℕ) : ℤ := symRound ((2 ^ 52 : ℕ) * evenNum f l t) (evenDen f l)

/-- The value of the low slot of a stored row, distinct for every family and index and from the
low slots `famDummy` of the residual families. -/
def evenDummy (f l : ℕ) : ℤ := ((151 * (f + 18) + l + 1 : ℕ) : ℤ)

/-- The frequencies of the family `f` are odd: the Laplacian rows `2`. -/
def evenFamOdd (f : ℕ) : Bool := Nat.beq f 2

/-- The number of coefficients of one parity on the window `300`: `300` odd, `301` even. -/
def evenFamLen (f : ℕ) : ℕ := cond (evenFamOdd f) 300 301

/-- The slots of a stored row: `evenDummy f l` in slot `0`, then the coefficients of the parity of
the family, slot `c + 1` holding the coefficient of slot `2c` (even) or `2c + 1` (odd). -/
def evenRowSlot (f l t : ℕ) : ℤ :=
  cond (Nat.beq t 0) (evenDummy f l) (evenRowInt f l (2 * (t - 1) + cond (evenFamOdd f) 1 0))

/-- The stored row of the even family `f` at the angular index `l`: `evenFamLen f + 1` biased
slots of `160` bits. -/
def evenFamRow (f l : ℕ) : ℕ := biasedPack 160 (evenFamLen f + 1) (evenRowSlot f l)

end NavierStokes.Nonuniqueness.EvenResidual

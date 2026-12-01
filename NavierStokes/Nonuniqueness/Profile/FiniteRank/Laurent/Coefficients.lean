/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ThetaConversionRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.AngularRows

/-!
# Cosine coefficients of the angular parts of the even velocity tables

At a fixed `β` every velocity factor of a decaying field is `sin^σ θ` times a cosine series in
`θ` (`σ = 0` or `1`). The angular parts come in six cosine kinds `κ`; the coefficient of
`cos (f θ)` is `± cosNumer L κ l f / cosDenom L κ` with the sign `cosSign κ`:

* `0`: the radial part, `conversionNumerator L l (f/2)` at even `f`;
* `1`: the `θ`-derivative of the radial part over `sin θ`, `-quotientConversionNumerator L l s`
  at `f = 2s + 1`;
* `2`: the polar part over `sin θ`, `quotientConversionNumerator L l s` at `f = 2s + 1`;
* `3`: the `θ`-derivative of the polar part, `f² conversionNumerator L l (f/2)` at even `f`;
* `4`: the `θ`-derivative of the swirl part, `2l + 1` at `f = 2l + 1`;
* `5`: the swirl part over `sin θ`, `swirlQuotientWeight l (f/2)` at even `f`.

The Laurent coefficients on the window `T` (`a/2` at `T ± f`, `a` at `T` for `f = 0`), scaled by
`2^q` and divided by the angular scale of the two polar kinds (`kindScale`), are rounded to the
nearest integer, halves away from zero (`laurentCoeffInt`). `laurentSlotOf` is the same
coefficient as a slot of width `W` with the bias `slotBias W`, with the numerators read from the
stored conversion rows (`L = 150`); it is what the stored Laurent rows hold.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open NavierStokes.SpectralProfile CAS.Numerics

/-- The absolute value of the numerator of the coefficient of `cos (f θ)` in the cosine kind `κ`
of index `l`. -/
def cosNumer (L κ l f : ℕ) : ℕ :=
  match κ with
  | 0 => if f % 2 = 0 then conversionNumerator L l (f / 2) else 0
  | 1 => if f % 2 = 1 then quotientConversionNumerator L l (f / 2) else 0
  | 2 => if f % 2 = 1 then quotientConversionNumerator L l (f / 2) else 0
  | 3 => if f % 2 = 0 then f ^ 2 * conversionNumerator L l (f / 2) else 0
  | 4 => if f = 2 * l + 1 then 2 * l + 1 else 0
  | _ => if f % 2 = 0 then swirlQuotientWeight l (f / 2) else 0

/-- The sign of the kind `κ`: negative for the `θ`-derivative of the radial part. -/
def cosSign (κ : ℕ) : ℤ := if κ = 1 then -1 else 1

/-- The common denominator of the kind `κ`: `2^(4L)` for the four conversion kinds, else `1`. -/
def cosDenom (L κ : ℕ) : ℕ := if κ < 4 then 2 ^ (4 * L) else 1

/-- The angular scale of the kind `κ`: `4 (2l+2)(2l+3)` for the two polar kinds, else `1`. -/
def kindScale (κ l : ℕ) : ℕ := if κ = 2 ∨ κ = 3 then 4 * ((2 * l + 2) * (2 * l + 3)) else 1

/-- The frequency `|i - T|` of the index `i` of a window `T`. -/
def freqOf (T i : ℕ) : ℕ := if T ≤ i then i - T else T - i

/-- `n / d` rounded to the nearest natural number, halves up. -/
def roundNat (n d : ℕ) : ℕ := (2 * n + d) / (2 * d)

/-- The absolute value of the rounded Laurent coefficient of index `i` on the window `T`, scaled
by `2^q` and divided by `kindScale κ l`. -/
def laurentCoeffNat (L T q κ l i : ℕ) : ℕ :=
  roundNat (2 ^ q * cosNumer L κ l (freqOf T i) * (if freqOf T i = 0 then 2 else 1))
    (2 * cosDenom L κ * kindScale κ l)

/-- The rounded Laurent coefficient of index `i` on the window `T`. -/
def laurentCoeffInt (L T q κ l i : ℕ) : ℤ := cosSign κ * laurentCoeffNat L T q κ l i

/-! ### The coefficients from the stored rows -/

/-- `cosNumer 150 κ l f` read from the stored conversion row `cr` and quotient row `qr` of the
index `l`. -/
def cosNumerOf (cr qr κ l f : ℕ) : ℕ :=
  match κ with
  | 0 => cond (Nat.beq (f % 2) 0) (Nat.sub (slot 840 (f / 2) cr) (slotBias 840)) 0
  | 1 => cond (Nat.beq (f % 2) 1) (Nat.sub (slot 856 (f / 2) qr) (slotBias 856)) 0
  | 2 => cond (Nat.beq (f % 2) 1) (Nat.sub (slot 856 (f / 2) qr) (slotBias 856)) 0
  | 3 => cond (Nat.beq (f % 2) 0)
      (Nat.mul (Nat.mul f f) (Nat.sub (slot 840 (f / 2) cr) (slotBias 840))) 0
  | 4 => cond (Nat.beq f (2 * l + 1)) (2 * l + 1) 0
  | _ => cond (Nat.beq (f % 2) 0) (swirlQuotientWeight l (f / 2)) 0

/-- The rounded coefficient from the stored rows, natural-number operations only. -/
def laurentCoeffOf (cr qr T q κ l i : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul 2 (Nat.mul (Nat.shiftLeft (cosNumerOf cr qr κ l (freqOf T i)) q)
      (cond (Nat.beq (freqOf T i) 0) 2 1))) (Nat.mul (Nat.mul 2 (cosDenom 150 κ)) (kindScale κ l)))
    (Nat.mul 2 (Nat.mul (Nat.mul 2 (cosDenom 150 κ)) (kindScale κ l)))

/-- The stored slot of the coefficient: the rounded coefficient with the bias `slotBias W`
(below it for the negative kind `1`). -/
def laurentSlotOf (cr qr W T q κ l i : ℕ) : ℕ :=
  cond (Nat.beq κ 1) (Nat.sub (slotBias W) (laurentCoeffOf cr qr T q κ l i))
    (Nat.add (slotBias W) (laurentCoeffOf cr qr T q κ l i))

end NavierStokes.Nonuniqueness.FiniteRank.Laurent

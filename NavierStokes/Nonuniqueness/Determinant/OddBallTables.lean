/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.OddBallRows
public import NavierStokes.Nonuniqueness.Ball.QGram.TableKernel

/-!
# The odd tables at the ball nodes as table rows

For the table kernel of the ball rule (`Ball.tableNodeOut`): at the node `r = 32 u / v`, the six
packed rows of the frozen table of the odd field `a` over the normalization `(4π)^(-1/2)`
(`oddBallTables u v a`), component `i`, cosine part and sine part, `601` two-sided slots on the
grid `2^-48`. The odd tables have the modes `cos (2l+1)θ` (radial), `sin (2l+1)θ` (polar) and
`sin (2l+2)θ` (swirl), so the cosine row of component `0` and the sine rows of components `1`, `2`
carry the coefficients and the other three rows vanish.

The coefficients of a component at the node, for all fields at once, are the slots of
`oddBallPacked` (offset by `2^90`); the packed row of a field is formed in `ℕ` as the difference
of two sums over the angular index (`oddBallRowPack`): powers of two and products of naturals are
fast in the kernel, signed and power arithmetic on integers of `77,000` bits is not. The packed
coefficients are formed once per node and shared by the fields.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The packed elementary row of the frequency `f` with the coefficient `p - n`, the part with
`p`: `p` at the slot `300 + f`, and `p` (cosine row) or `n` (sine row) at `300 - f`. -/
def oddBallPN (cosRow : Bool) (f p n : ℕ) : ℕ :=
  Nat.add (Nat.mul p (2 ^ (128 * (300 + f)))) (Nat.mul (cond cosRow p n) (2 ^ (128 * (300 - f))))

/-- The packed row of the component `k` of the field `a` from the packed coefficients `P`, with
the coefficients `-c` (the table is subtracted): the difference of two sums in `ℕ`. -/
def oddBallRowPack (P k a : ℕ) (cosRow : Bool) : ℤ :=
  let W := slotWindow 256 (150 * a) 150 P
  Int.sub
    (Int.ofNat (natSum 150 fun l ↦ oddBallPN cosRow (oddBallFreq k l)
      (Nat.sub (2 ^ 90) (slot 256 l W)) (Nat.sub (slot 256 l W) (2 ^ 90))))
    (Int.ofNat (natSum 150 fun l ↦ oddBallPN cosRow (oddBallFreq k l)
      (Nat.sub (slot 256 l W) (2 ^ 90)) (Nat.sub (2 ^ 90) (slot 256 l W))))

/-- The six table rows of the field `a` from the packed coefficients of the three components. -/
def oddBallTablesOf (P0 P1 P2 a : ℕ) : Ball.TableRows :=
  if a < 25 then
    ⟨oddBallRowPack P0 0 a true, 0, 0, oddBallRowPack P1 1 a false, 0, oddBallRowPack P2 2 a false⟩
  else ⟨0, 0, 0, 0, 0, 0⟩

/-- **The table rows of the odd field `a` at the node `r = 32 u / v`** (`0` for `a ≥ 25`). For
compiled evaluation pass
`oddBallTablesOf (oddBallPacked 0 u v) (oddBallPacked 1 u v) (oddBallPacked 2 u v)`, so that the
packed coefficients are formed once. -/ def oddBallTables (u v : ℕ) : ℕ → Ball.TableRows :=
oddBallTablesOf (oddBallPacked 0 u v) (oddBallPacked 1 u v) (oddBallPacked 2 u v)

end NavierStokes.Nonuniqueness.Determinant

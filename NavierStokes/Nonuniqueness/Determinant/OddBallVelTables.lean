/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.OddBallRows
public import NavierStokes.Nonuniqueness.Determinant.ResidualInstance
public import NavierStokes.Nonuniqueness.Ball.QGram.TableKernel

/-!
# The odd frozen velocities at the ball nodes as table rows

For the cross kernel of the ball rule (`Ball.crossNodeOut` of
`NavierStokes.Nonuniqueness.Ball.QGram.CrossKernel`): at the node `r = 32 u / v`, the six packed
rows of the velocity of the frozen odd field `a` over the normalization `(4π)^(-1/2)`
(`velBallTables u v a`), component `i`, cosine part and sine part, `601` two-sided slots on the grid
`2^-48`. The velocity tables of an odd field have the angular families `S_l` (radial, a cosine
series of odd frequencies), `P̂_l` (polar, a sine series of odd frequencies) and `sin ((2l+2)θ)`
(swirl), and the frame components are `cos β` times the tables, so the cosine row of component `0`
and the sine rows of components `1`, `2` carry the coefficients and the other three rows vanish.

The program reuses the field passes of the residual kernel: the first stage of the velocity
sources `0`, `1`, `2` (the data rows of a kernel `K`: `residualKernel` for the stored odd fields,
a record update of it with the data rows of a shifted family for the eigenvalue bracket) against
the modes
`2^62 cos β cos ((2m+1)β) = 2^61 (cos 2mβ + cos (2m+2)β)` of the node, formed from two
neighbouring rotation modes (`velBallMode`), so that no square root is needed; then the passes
`1`, `4`, `10` of the residual kernel (`U_0`, `U_1`, `U_2` on the families `0`, `1`, `3`) give the
series on the window `300` at `2^100` (`ResidualKernel.fieldSeriesOf`); each coefficient is
rounded to `2^-48` half away from zero, so that the rows keep the exact symmetry of the series, and
negated (the frozen fields are `-(4π)^(-1/2)` times the stored ones) and placed at its slot
`2q + par` (`velBallRowPack`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The rows of the biased `2^72 + 2^70 cos 2mβ` and `2^72 + 2^70 sin 2mβ`, `m ≤ 302`, in slots of
width `74`. -/
def velBallModes (u v : ℕ) : ℕ × ℕ :=
  rotationRowsStrict 70 (2 ^ 72) (oddBallCos u v) (oddBallSin u v) 74 303

/-- The biased mode `2^62 cos β cos ((2m+1)β) + 2^82 = 2^61 (cos 2mβ + cos (2m+2)β) + 2^82`,
rounded down, from the rotation modes `M`. -/
def velBallMode (M m : ℕ) : ℕ :=
  Nat.add (Nat.div (Nat.add (slot 74 m M) (slot 74 (m + 1) M)) (2 ^ 9)) (Nat.sub (2 ^ 82) (2 ^ 64))

/-- The first stage of the velocity source `src` of the kernel `K` at the node of the modes `M`. -/
def velBallStage (K : ResidualKernel) (M src : ℕ) : ℕ :=
  packedRevComb 128 3750 (K.nrows src) (2 ^ 82) (velBallMode M) (K.data src) (K.dataSum src)

/-- The first-stage vectors of the passes at a ball node: the vectors `0`, `3`, `6` of the
velocity sources, `0` otherwise. -/
def velBallSt (S0 S1 S2 v : ℕ) : ℕ :=
  cond (Nat.beq v 0) S0 (cond (Nat.beq v 3) S1 (cond (Nat.beq v 6) S2 0))

/-- The positive part of the coefficient `q` of a series `S` (signed slots `q + 1` of width `160`
at `2^100`) rounded to the grid `2^-48`, half away from zero. -/
def velBallPos (S q : ℕ) : ℕ :=
  cond (Nat.ble (2 ^ 159) (slot 160 (q + 1) S))
    (Nat.div (Nat.add (Nat.sub (slot 160 (q + 1) S) (2 ^ 159)) (2 ^ 51)) (2 ^ 52)) 0

/-- The negative part of the rounded coefficient `q` of a series `S`. -/
def velBallNeg (S q : ℕ) : ℕ :=
  cond (Nat.ble (2 ^ 159) (slot 160 (q + 1) S)) 0
    (Nat.div (Nat.add (Nat.sub (2 ^ 159) (slot 160 (q + 1) S)) (2 ^ 51)) (2 ^ 52))

/-- The two-sided table row of the negated series `S` of parity `par` with `n` coefficients, the
coefficient `q` at the slot `2q + par`: the difference of two sums in `ℕ`. -/
def velBallRowPack (S par n : ℕ) : ℤ :=
  Int.sub
    (Int.ofNat (natSum n fun q ↦ Nat.mul (velBallNeg S q) (2 ^ (128 * (2 * q + par)))))
    (Int.ofNat (natSum n fun q ↦ Nat.mul (velBallPos S q) (2 ^ (128 * (2 * q + par)))))

/-- The six table rows of the field `a` from the first stages of the three velocity sources. -/
def velBallTablesOf (S0 S1 S2 a : ℕ) : Ball.TableRows :=
  if a < 25 then
    ⟨velBallRowPack (residualKernel.fieldSeriesOf (velBallSt S0 S1 S2) a 0 1) 1 300, 0, 0,
      velBallRowPack (residualKernel.fieldSeriesOf (velBallSt S0 S1 S2) a 0 4) 1 300, 0,
      velBallRowPack (residualKernel.fieldSeriesOf (velBallSt S0 S1 S2) a 0 10) 0 301⟩
  else ⟨0, 0, 0, 0, 0, 0⟩

/-- **The table rows of the frozen odd velocity `a` of the kernel `K` at the node
`r = 32 u / v`** (`0` for `a ≥ 25`). For compiled evaluation pass `velBallTablesOf` of the three
stages, so that the stages are formed once. -/ def velBallTables (K : ResidualKernel) (u v : ℕ) : ℕ
→ Ball.TableRows := velBallTablesOf (velBallStage K (velBallModes u v).1 0) (velBallStage K
(velBallModes u v).1 1) (velBallStage K (velBallModes u v).1 2)

end NavierStokes.Nonuniqueness.Determinant

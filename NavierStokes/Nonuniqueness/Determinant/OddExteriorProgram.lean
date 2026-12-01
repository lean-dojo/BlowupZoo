/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorLiteralsData
public import NavierStokes.Nonuniqueness.Determinant.OddBallRows
public import CAS.Numerics.PackedLinearAlgebra
public import Mathlib.Data.Nat.Dist

/-!
# The exterior energy of the odd tables as a natural-number program

The odd version of `FiniteRank.extValue`. For the field `a` and the component `k` of the table
`P` with the stored coefficients `C_{m l}` (the slot `150 a + l` of the row `m` of the data source
`4 + k` of the residual kernel, `m ≤ 300`, `l < 150`) the program computes

`∑_m ∑_{l'} (∑_l C_{m l} M̂(l, l')) (∑_{m'} Ĵ(m, m') C_{m' l'})`

with `M̂(l, l') = μ̂_{|l - l'|} ± μ̂_{l + l' + δ}` (`δ = 1`, and `2` for the swirl) and
`Ĵ(m, m') = Ĵ_{|m - m'|} - Ĵ_{m + m' + 1}`, the moments of the odd modes
(`NavierStokes.Nonuniqueness.Determinant.OddExteriorMoments`). The rows of `Ĵ` are a window of the
even literal `jSym` and one of `oddJNeg`, the rows of `M̂` windows of the even literals of `μ̂`
spread to slots of width `128`; the rows `C M̂` and `Ĵ C` are packed row combinations of width `128`
and the row products are natural sums (`oddExtValue`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The sign `±1` of the sum term of the `θ` moments of the odd component `k`. -/
def oddSignInt (k : ℕ) : ℤ := cond (Nat.beq k 0) 1 (-1)

/-- The shift of the sum term of the `θ` moments of the odd component `k`: `2` for the swirl,
`1` otherwise. -/
def oddShiftNat (k : ℕ) : ℕ := cond (Nat.beq k 2) 2 1

/-- The odd `θ` matrix `M̂(l, l') = μ̂_{|l - l'|} ± μ̂_{l + l' + δ}` of the component `k`. -/
def oddThetaMatrix (k l l' : ℕ) : ℤ :=
  FiniteRank.exteriorLiterals.muHat (Nat.dist l l') +
    oddSignInt k * FiniteRank.exteriorLiterals.muHat (l + l' + oddShiftNat k)

/-- The odd `β` matrix `Ĵ(m, m') = Ĵ_{|m - m'|} - Ĵ_{m + m' + 1}`. -/
def oddBetaMatrix (m m' : ℕ) : ℤ :=
  FiniteRank.exteriorLiterals.jHat (Nat.dist m m') - oddJLiterals.jHat (m + m' + 1)

/-- The row `Ĵ(m, ·)` with the slots `Ĵ(m, m') + 2^65` of width `66`. -/
def oddBetaRow (m : ℕ) : ℕ :=
  slotWindow 66 (300 - m) 301 FiniteRank.exteriorLiterals.jSym +
    slotWindow 66 (m + 1) 301 oddJNeg

/-- The row `M̂(l, ·)` of the component `k` with the slots `M̂(l, l') + 2^91` of width `92`. -/
def oddThetaRow (k l : ℕ) : ℕ :=
  slotWindow 92 (149 - l) 150 FiniteRank.exteriorLiterals.muSym +
    slotWindow 92 (l + oddShiftNat k) 150
      (cond (Nat.beq k 0) FiniteRank.exteriorLiterals.muPos FiniteRank.exteriorLiterals.muNeg)

/-- The row `M̂(l, ·)` in slots of width `128`, biased by `2^127`. -/
def oddThetaRowW (k l : ℕ) : ℕ :=
  spread 92 128 8 (oddThetaRow k l) + constSlots 128 150 (2 ^ 127 - 2 ^ 91)

/-- The window of the field `a` in the row `m` of the component `k` of `P`: `150` slots of
width `128`. -/
def oddCoeffWindow (a k m : ℕ) : ℕ :=
  slotWindow 128 (150 * a) 150 ((oddPData k).getD (300 - m) 0)

/-- The row `m` of `C M̂`. -/
def oddLeftRow (a k m : ℕ) : ℕ :=
  packedRowCombination 128 150 150 (slotBias 128) (fun l ↦ slot 128 l (oddCoeffWindow a k m))
    (oddThetaRowW k)

/-- The row `m` of `Ĵ C`. -/
def oddRightRow (a k m : ℕ) : ℕ :=
  packedRowCombination 128 150 301 (slotBias 66) (fun m' ↦ slot 66 m' (oddBetaRow m))
    (oddCoeffWindow a k)

/-- `∑_l (x_l - 2^127)(y_l - 2^127)` over the slots of two rows of width `128`, by natural
sums. -/
def oddRowDot (x y : ℕ) : ℤ :=
  Int.sub (Int.ofNat (Nat.add (natSum 150 fun l ↦ Nat.mul (slot 128 l x) (slot 128 l y))
      (Nat.mul 150 (2 ^ 254))))
    (Int.ofNat (Nat.mul (2 ^ 127) (Nat.add (natSum 150 fun l ↦ slot 128 l x)
      (natSum 150 fun l ↦ slot 128 l y))))

/-- **The odd exterior program** of the field `a` and the component `k`. -/
def oddExtValue (a k : ℕ) : ℤ :=
  FiniteRank.intSum 301 fun m ↦ oddRowDot (oddLeftRow a k m) (oddRightRow a k m)

end NavierStokes.Nonuniqueness.Determinant

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.EnergyRowPack
public import NavierStokes.Nonuniqueness.Determinant.ResidualExactSeries
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyKernel
public import CAS.Numerics.PackedListComb
public import CAS.Numerics.PackedSignedRows

/-!
# The kernel check of the remainder of the shifted tables

The tables `Q_a` subtracted from the residuals of a shifted family approximate `P_a / 4 - μ W_a`,
with `P_a` the table of the route at the spectral parameter `0` and `W_a` the odd-sine
coefficients of the weighted velocity of the stored field `a`. The kernel bounds the remainder
`Q - P / 4 + μ W` row by row in an integer form, built from:

* the `β` sums `∑_k D_k tanCosCoeff k i` of the data rows `D_k` of a source (`tanRow`), from one
  alternating suffix sum (`altSuffix`);
* the angular conversion rounded at `2^64` (`convRound`), stored as packed rows of `150` slots;
* the check of the row `i` of a component (`remainderRowCheck`): for the swirl the exact integer
  `d (4q - p) + 4n T` of `4d · 2^37` times the remainder, for the radial and polar components the
  integer `d 2^64 (4q - p) ± 4n ∑_l T_l R_l` of each field, through slot dots with the stored
  conversion rows.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted

open CAS.Numerics Finset

set_option linter.missingDocs true

/-! ### The rounded angular conversion -/

/-- The denominator of the conversion entries of the radial (`c = 0`) and polar components:
`4^(2l+1)`, and `2 μ_l 4^(2l+1)` with `μ_l = (2l+1)(2l+2)`. -/
def convRoundDen (c l : ℕ) : ℕ :=
  cond (Nat.beq c 0) (Nat.pow 4 (2 * l + 1))
    (Nat.mul (Nat.mul 2 (Nat.mul (2 * l + 1) (2 * l + 2))) (Nat.pow 4 (2 * l + 1)))

/-- The numerator of the conversion entries: `oddCosineInt l j`, and `(2j+1)` times it for the
polar component, from the stored central binomial coefficients. -/
def convRoundNum (c l j : ℕ) : ℕ :=
  cond (Nat.beq c 0) (Determinant.oddCosineFast l j)
    (Nat.mul (2 * j + 1) (Determinant.oddCosineFast l j))

/-- The conversion entry rounded at `2^64`: the nearest integer to `2^64` times the numerator over
the denominator. -/
def convRound (c l j : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul (Nat.pow 2 65) (convRoundNum c l j)) (convRoundDen c l))
    (Nat.mul 2 (convRoundDen c l))

/-- The packed row of the rounded conversion entries of `l`, `150` slots of `128` bits. -/
def convRoundRow (c l : ℕ) : ℕ := packSlots 128 150 (convRound c l)

/-! ### The checks -/

/-- The signed row of a biased row of `3750` slots of `128` bits. -/
def zRow (x : ℕ) : ℤ := Int.sub (Int.ofNat x) (zBias 128 3750)

/-- The alternating sum `∑_{t < c} (-1)^(c-1-t) D (N - 1 - t)` of the last `c` of `N` rows, from
the top. -/
def altSuffix (D : ℕ → ℤ) (N c : ℕ) : ℤ :=
  Nat.rec (motive := fun _ ↦ ℤ) 0 (fun t v ↦ Int.sub (D (Nat.sub (Nat.sub N 1) t)) v) c

/-- The row `i` of the `β` sums `∑_k D_k tanCosCoeff k i` of the data rows of the source `src`:
`D_i - 2 ∑_{k > i} (-1)^(k-i-1) D_k`. -/
def tanRow (T : ℕ → ℕ → ℕ) (src i : ℕ) : ℤ :=
  Int.sub (zRow (T src i))
    (Int.mul 2 (altSuffix (fun k ↦ zRow (T src k)) (Determinant.srcRows 300 src)
      (Nat.sub (Nat.sub (Determinant.srcRows 300 src) 1) i)))

/-- The shift `2^44` of every slot of a window of `150` slots. -/
def tanShift : ℤ := Int.ofNat (constSlots 128 150 (Nat.pow 2 44))

/-- The mixed row of the field `a`: the window `a` of `G` plus `s` times `∑_l t_l R_l`, with `t`
the window `a` of the row `ts` (read through the shift `2^44`) and `R_l` the rows `rows` of sum
`rowSum`. -/
def mixRow (rows : List ℕ) (rowSum : ℕ) (s G ts : ℤ) (a : ℕ) : ℤ :=
  Int.add (zRestrict 128 3750 (Nat.mul 150 a) 150 G)
    (Int.mul s (Int.sub
      (Int.ofNat (slotDot 128
        (Int.toNat (Int.add (zRestrict 128 3750 (Nat.mul 150 a) 150 ts) tanShift)) rows))
      (Int.ofNat (Nat.mul (Nat.pow 2 44) rowSum))))

/-- The check of the row `i` of the component `k` of the remainder of the tables `Q` against the
data rows `T`, for the shift `n / d`, with the guard exponents `gMix` of the radial and polar
rows and `gSw` of the swirl rows: the rows of `Q` and `P` have entries at most `2^40`, the `β` sums
at most `2^44`, and the integer remainders at most `2^(g-1)`. The conversion rows of the component
`k < 2` are `rows k`, of sum `rowSum k`. -/
def remainderRowCheck (T Q : ℕ → ℕ → ℕ) (rows : ℕ → List ℕ) (rowSum : ℕ → ℕ)
    (n d gMix gSw k i : ℕ) : Bool :=
  signedGuardCheck 128 41 3750 (Q k i) &&
    signedGuardCheck 128 41 3750 (Determinant.residualKernel.dataRow (4 + k) i) &&
    zGuard 128 3750 45 (tanRow T k i) &&
    cond (Nat.ble 2 k)
      (zGuard 128 3750 gSw (Int.add
        (Int.mul (Int.ofNat d) (Int.sub (Int.mul 4 (zRow (Q k i)))
          (zRow (Determinant.residualKernel.dataRow (4 + k) i))))
        (Int.mul (Int.ofNat (Nat.mul 4 n)) (tanRow T k i))))
      (natAll 25 fun a ↦ zGuard 128 150 gMix (mixRow (rows k) (rowSum k)
        (cond (Nat.beq k 0) (Int.ofNat (Nat.mul 4 n)) (Int.neg (Int.ofNat (Nat.mul 4 n))))
        (Int.mul (Int.ofNat (Nat.mul d (Nat.pow 2 64))) (Int.sub (Int.mul 4 (zRow (Q k i)))
          (zRow (Determinant.residualKernel.dataRow (4 + k) i))))
        (tanRow T k i) a))

end NavierStokes.Nonuniqueness.Shifted

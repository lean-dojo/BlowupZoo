/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowPrograms
public import NavierStokes.Nonuniqueness.Exact.Transport.OrbitWeightPrograms

/-!
# The kernel test of a node of a pairing of two fields known through rows

## Motivation

The pairing `∫ ⟨F, H⟩` of two fields known through tables is a sum over the nodes `a π / N` of
the period: the weight of the node times the integral in `θ` of the product of the tables
there, and that integral is, up to a proved distance, one integer `pairForm` of the packed
rows of the two tables at the node. A family of kernel checks, one node each, has to hand over
that integer and the weight. Which test of a node does the kernel run, against which stored
numbers, so that the rows of the node are computed once?

## The idea

The kernel computes the rows of the node, and with them the exact form, in any case. What it
needs from outside is a number to compare the form with, and that number need not be exact: a
stored integer `g` with a tolerance `τ` that the test computes from `g` and from the stored
sizes of the rows passes if `(g - τ) 2^h ≤ form ≤ (g + τ) 2^h`. So the stored numbers can
come from floating point, and no second exact evaluation of the rows is needed. The sum over
the nodes then uses the two ends of each form.

The tolerance of a stored number is `|g| / 2^rel + s_x s_y / 2^q + fl` for caps `s_x`, `s_y`
of the sums of absolute values of the rows, which the test checks too: a relative part for
the floats, a part in the size of the rows for forms that cancel, and a floor. The layout of
the stored numbers of a node belongs to the family; the tests here take the numbers as
arguments. The test of the weight of a node compares two stored ends, on integers, with the
ends of `periodWeightLower`, `periodWeightUpper` and the first twenty decimals of `π`. A row
of a difference of two tables, `x - c y` with the row `y` on a smaller window, is formed on
integers (`subScaledRow`), so that its form with itself needs no difference of three forms.

This module has definitions only, so that a change in a proof does not make the kernel repeat
a test.

## Main results

Definitions only (scope: all records with a moment row, all windows, all meshes and words, all
rows).

* `pairForm`: the form of two triples of packed rows.
* `nodeWeightLowNum`, `nodeWeightUpNum`, `nodeWeightCheck`: the ends of the weight of a node
  over `orbitDen NB g * orbitPiDen NB`, and the test of two stored ends over `E`.
* `formTolerance`, `formLow`, `formHigh`: the tolerance of a stored form and its two ends.
* `subScaledRow`: the packed row `x - c y`, with `y` moved to the window of `x`.
* `pairFormsCheck`: the test of `n` forms of a node against stored numbers and two caps.

## Relations

`OperatorKernel.rowForm` (`Exact/InverseResidual/OperatorRowPrograms.lean`) is the form of two
rows of the even program; `periodWeightUpper`, `periodWeightLower`
(`ExactCert/EigenResidual/PeriodWeights.lean`) and `orbitDen`, `orbitPiDen`, `piUp20`,
`piLow20` (`Exact/Transport/OrbitWeightPrograms.lean`) are the programs of the weights of the
period rule. What `pairForm` is near is `abs_integral_sum_mul_sin_sub_pairForm_le`
(`NodePairing.lean`); what a passed test proves is in `NodeSound.lean`. The even family of
(4.77) stores exact rounded forms that compiled code computes (`storedOk`); here compiled code
is as slow as the kernel, so the stored numbers are approximate and come with a tolerance.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.RowPairing

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.InverseResidual
  NavierStokes.Nonuniqueness.Exact.EigenResidual NavierStokes.Nonuniqueness.Exact.Transport

/-! ### The form of two triples of rows -/

/-- **The pairing form of two triples of packed rows** on the windows `T`, `S`, with the moment
row of the record `Mo`: the form of the two cosine rows (component `0`) less the forms of the
two pairs of sine rows (components `1`, `2`). -/
def pairForm (Mo : OperatorKernel) (T S : ℕ) (X Y : ℕ → ℤ) : ℤ :=
  Int.sub (Int.sub (Mo.rowForm T S (X 0) (Y 0)) (Mo.rowForm T S (X 1) (Y 1)))
    (Mo.rowForm T S (X 2) (Y 2))

/-! ### The weight of a node -/

/-- The numerator of the lower end of the weight of the node `a` of the period rule with
`N = 2 NB`, over `orbitDen NB g * orbitPiDen NB`: the lower end of `periodWeightLower` and `π`
rounded down in its 20 decimals. -/
def nodeWeightLowNum (NB lit g a : ℕ) : ℤ :=
  Int.add (Int.mul (pairValue (periodWeightLower NB lit g a)) (Int.ofNat (orbitPiDen NB)))
    (Int.ofNat (Nat.mul piLow20 (orbitDen NB g)))

/-- The numerator of the upper end of the weight of the node `a` of the period rule with
`N = 2 NB`, over `orbitDen NB g * orbitPiDen NB`: the upper end of `periodWeightUpper` and `π`
rounded up in its 20 decimals. -/
def nodeWeightUpNum (NB lit g a : ℕ) : ℤ :=
  Int.add (Int.mul (pairValue (periodWeightUpper NB lit g a)) (Int.ofNat (orbitPiDen NB)))
    (Int.ofNat (Nat.mul piUp20 (orbitDen NB g)))

/-- **The test of two stored ends of the weight of the node `a`**: `wl / E` is at most the lower
end and the upper end is at most `wu / E`, compared on integers. -/
def nodeWeightCheck (NB lit g E a : ℕ) (wl wu : ℤ) : Bool :=
  decide (Int.mul wl (Int.ofNat (Nat.mul (orbitDen NB g) (orbitPiDen NB))) ≤
      Int.mul (Int.ofNat E) (nodeWeightLowNum NB lit g a)) &&
    decide (Int.mul (Int.ofNat E) (nodeWeightUpNum NB lit g a) ≤
      Int.mul wu (Int.ofNat (Nat.mul (orbitDen NB g) (orbitPiDen NB))))

/-! ### The test of the forms of a node -/

/-- **The tolerance of a stored form `g`** at a node with the caps `sx`, `sy` of the rows:
`|g| / 2^rel + sx sy / 2^q + fl`, the quotients rounded down. -/
def formTolerance (rel q fl : ℕ) (g : ℤ) (sx sy : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.shiftRight (Int.natAbs g) rel) (Nat.shiftRight (Nat.mul sx sy) q)) fl

/-- The lower end `(g - τ) 2^h` of a form with the stored number `g` and the tolerance `τ`. -/
def formLow (h : ℕ) (g : ℤ) (τ : ℕ) : ℤ :=
  Int.mul (Int.sub g (Int.ofNat τ)) (Int.ofNat (Nat.pow 2 h))

/-- The upper end `(g + τ) 2^h` of a form with the stored number `g` and the tolerance `τ`. -/
def formHigh (h : ℕ) (g : ℤ) (τ : ℕ) : ℤ :=
  Int.mul (Int.add g (Int.ofNat τ)) (Int.ofNat (Nat.pow 2 h))

/-- **The packed row `x - c y`**, in slots of width `W`, for a row `y` that sits `d` slots
lower than `x` (a row on a window smaller by `d`): `y` is moved up by `d` slots. -/
def subScaledRow (W d : ℕ) (c x y : ℤ) : ℤ := Int.sub x (Int.mul c (zUp W d y))

/-- **The test of `n` forms of a node against stored numbers.** `X j k` and `Y j k` are the
rows of the component `k` of the two tables of the form `j`, on the windows `T` and `S`. The
test, for every `j < n`: the sums of absolute values of the three rows `X j k` are at most
`sx`, those of the three rows `Y j k` at most `sy`, and the form `pairForm Mo T S (X j) (Y j)`
lies between `formLow` and `formHigh` of the stored number `g j` with the tolerance
`formTolerance rel q fl (g j) sx sy`. -/
def pairFormsCheck (Mo : OperatorKernel) (T S h rel q fl n : ℕ) (X Y : ℕ → ℕ → ℤ) (g : ℕ → ℤ)
    (sx sy : ℕ) : Bool :=
  natAll n (fun j ↦
    natAll 3 (fun k ↦ Nat.ble (zAbsSum Mo.W (Nat.add (Nat.mul 2 T) 1) (X j k)) sx) &&
    natAll 3 (fun k ↦ Nat.ble (zAbsSum Mo.W (Nat.add (Nat.mul 2 S) 1) (Y j k)) sy) &&
    decide (formLow h (g j) (formTolerance rel q fl (g j) sx sy) ≤
      pairForm Mo T S (X j) (Y j)) &&
    decide (pairForm Mo T S (X j) (Y j) ≤
      formHigh h (g j) (formTolerance rel q fl (g j) sx sy)))

end NavierStokes.Nonuniqueness.Exact.RowPairing

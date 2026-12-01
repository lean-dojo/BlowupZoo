/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.TableRows

/-!
# The rows of the conversion tables of the odd angular layout

## Motivation

The stored eigenfunction has the angular functions `P_{2l+1}(cos θ)` in its radial component,
their derivatives in its polar component and `sin ((2l+2)θ)` in its swirl. The row program reads
their expansions in cosines and sines from packed rows (`OddTables`). Which natural-number
programs produce these rows?

## The idea

Each row has a definition in natural-number operations that compiled code evaluates once, when
the module that stores the row is elaborated, and that the kernel can evaluate again.

* A conversion row is `oddConvRowOf`: slot `j` holds
  `2 C(2(l+j+1), l+j+1) C(2(l-j), l-j) 2^(4L-4l-2)` for `j ≤ l`, the numerator over `2^(4L)` of
  the coefficient of `cos ((2j+1)θ)` in `P_{2l+1}(cos θ)`, read from a table of central binomial
  coefficients.
* A quotient row is `oddQuotRowOf`: slot `s` holds the numerator of the coefficient of
  `cos (2sθ)` in `-∂_θ P_{2l+1}(cos θ) / sin θ`, the suffix sum `∑_{j ≥ s} (2j+1) c_j` of the
  conversion numerators `c_j`, doubled for `s ≥ 1`. It comes from
  `sin ((2j+1)θ) / sin θ = 1 + 2 ∑_{1 ≤ t ≤ j} cos (2tθ)`.
* A swirl row is `oddSwirlRowOf`: slot `t` holds the weight `2` of `cos ((2t+1)θ)` in
  `sin ((2l+2)θ) / sin θ` for `t ≤ l`.
* The identity rows are `identRowOf` of the profile's tables, as it is.

## Main results

All for every number `L` of modes, every row index and every width (scope: all).

* `oddConversionNumeratorOf`, `oddConvRowOf`: the conversion rows.
* `oddQuotRowStep`, `oddQuotRowAux`, `oddQuotRowOf`: the quotient rows.
* `oddSwirlRowOf`: the swirl rows.

## Relations

These are the twins of `conversionNumeratorOf`, `convRowOf`, `quotRowOf` and `swirlRowOf` of
`Residual.TableRows` for the odd Legendre layout. The integer `PDE.Analysis.oddCosineInt l j` is
`2 C(2(l+j+1), l+j+1) C(2(l-j), l-j)`. The stored rows of the November eigenpair are in
`EigenResidual.OddConvRows`, `OddQuotRows`, `OddSwirlRows` and `OddIdentRows`, and
`EigenResidual.Instance` joins them. The Python mirror of the rows is `EigenMirror.__init__` in
`Computation/Exact/generate-eigen-residual.py`.

## What stays open

Nothing is proved here. That the slots of the stored rows are the numbers they stand for is
`oddTables_sound` (`EigenResidual.OddSound`), by kernel tests of the stored rows. The row
programs of this module are not proved to produce these numbers, and nothing needs that.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics

/-! ### Conversion rows -/

/-- The numerator over `2^(4L)` of the coefficient of `cos ((2j+1)θ)` in `P_{2l+1}(cos θ)`, from
a table `lit` of central binomial coefficients in slots of `wb` bits, with natural-number
operations only: `2 C(2(l+j+1), l+j+1) C(2(l-j), l-j) 2^(4L-4l-2)` for `j ≤ l`, and `0`
otherwise. For every `L`, `l` and `j`. -/
def oddConversionNumeratorOf (wb lit L l j : ℕ) : ℕ :=
  cond (Nat.ble j l)
    (Nat.mul (Nat.mul (Nat.mul 2 (slot wb (l + j + 1) lit)) (slot wb (l - j) lit))
      (Nat.shiftLeft 1 (Nat.sub (Nat.mul 4 L) (Nat.add (Nat.mul 4 l) 2)))) 0

/-- The biased row `l` of the odd conversion numerators over `2^(4L)`: `L` slots of width
`wc`. -/
def oddConvRowOf (wb lit wc L l : ℕ) : ℕ :=
  packSlots wc L fun j ↦ oddConversionNumeratorOf wb lit L l j + slotBias wc

/-! ### Quotient rows -/

/-- One step of the suffix sums of an odd quotient row. From the sum over the indices above
`s` and the packed slots above `s`, it gives the sum from `s` on and the packed slots from `s`
on. The slot `s` holds the sum for `s = 0` and twice the sum otherwise. -/
def oddQuotRowStep (wb lit wq L l s : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let a := acc.1 + (2 * s + 1) * oddConversionNumeratorOf wb lit L l s
  (a, acc.2 + Nat.shiftLeft (cond (Nat.beq s 0) a (2 * a) + slotBias wq) (wq * s))

/-- The suffix sums of an odd quotient row after `i` steps, from `s = L - 1` downward. -/
def oddQuotRowAux (wb lit wq L l : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | i + 1 => oddQuotRowStep wb lit wq L l (L - 1 - i) (oddQuotRowAux wb lit wq L l i)

/-- The biased row `l` of the odd quotient numerators over `2^(4L)`: `L` slots of width `wq`.
Slot `s` holds `∑_{j ≥ s} (2j+1) c_j` for `s = 0` and twice this sum for `s ≥ 1`, with `c_j` the
conversion numerators of the row `l`. -/
def oddQuotRowOf (wb lit wq L l : ℕ) : ℕ := (oddQuotRowAux wb lit wq L l L).2

/-! ### Swirl rows -/

/-- The biased row `l` of the weights of `cos ((2t+1)θ)` in `sin ((2l+2)θ) / sin θ`: `L` slots
of 240 bits, with `2` for `t ≤ l` and `0` otherwise. -/
def oddSwirlRowOf (L l : ℕ) : ℕ := packSlots 240 L fun t ↦ cond (Nat.ble t l) 2 0 + slotBias 240

end NavierStokes.Nonuniqueness.Exact.EigenResidual

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows

/-!
# The integer ends that the stored value of a node gives

## Motivation

The node tests of the pairings of the odd residual columns for (4.78) and (4.87) of Hou, Wang
and Yang (arXiv:2509.25116v3, p. 43) compare three kinds of forms with stored numbers and a
tolerance (`fieldsCheck`, `normCheck` of `NodeCheck.lean`). The sums over the nodes are formed
from the two ends of each form and the two ends of the weight of the node. Which integers are
these ends, as functions that the kernel can add up?

## The idea

A stored number `g` with the tolerance `τ` of its test gives the ends `(g - τ) 2^h` and
`(g + τ) 2^h` (`formLow`, `formHigh`); the shifts `h` and the tolerances are those of the three
tests. The factor `2^h` is the same at every node, so the sums over the nodes are formed from
the ends `g - τ`, `g + τ` on the grid of the stored numbers (`gridLow`, `gridHigh`): the kernel
adds up numbers of 96 bits, not multiples of `2^332`. The weight of a node lies between the two
stored integers of the family of the raw residual over one denominator.

## Main results

Definitions, for one example (the November data at the mesh `2008`), and two identities for
all stored numbers.

* `pairingTolerance`, `columnTolerance`, `normTolerance`: the tolerances of the three tests.
* `pairingLow`, `pairingHigh`: the ends of the form `⟨R_p, V⟩` of the field `p` at a node.
* `columnLow`, `columnHigh`: the ends of the form `⟨T_p, T_p⟩`.
* `normLow`, `normHigh`: the ends of the form `⟨V, V⟩`.
* `gridLow`, `gridHigh`, `formLow_eq_gridLow_mul`, `formHigh_eq_gridHigh_mul` (all `h`, `g`,
  `τ`): an end of a form is its end on the grid times `2^h`.
* `pairingLowGrid`, `pairingHighGrid`, `columnLowGrid`, `columnHighGrid`, `normLowGrid`,
  `normHighGrid`: the six ends on the grid; an `example` states that each stored end is its end
  on the grid times `2^332`, `2^474` or `2^180`.
* `weightLow`, `weightUp`: the integer ends of `quarterPeriodWeight 4016 a` over
  `EigenResidual.eigenWeightDen`.

## Relations

`formLow`, `formHigh`, `formTolerance` (`Exact/RowPairing/NodePrograms.lean`) at the numbers of
`fieldsCheck` and `normCheck` (`NodeCheck.lean`); `EigenResidual.eigenWeightLowerIntPair`,
`eigenWeightUpperIntPair` (`ExactCert/EigenResidual/PeriodWeightRows.lean`), which
`eigenWeightLower_le_quarterPeriodWeight` and `quarterPeriodWeight_le_eigenWeightUpper` compare
with the weights. That the forms lie between these ends when the tests pass is in
`PeriodSums.lean`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.RowPairing
  NavierStokes.Nonuniqueness.Exact.EigenResidual

/-- The tolerance of the test of the form `⟨R_p, V⟩` of the field `p` at a node with the
stored value `L` (`fieldsCheck`). -/
def pairingTolerance (L p : ℕ) : ℕ :=
  formTolerance 36 292 4 (storedForm L p) (storedCapX L) (storedCapY L)

/-- The tolerance of the test of the form `⟨T_p, T_p⟩` of the field `p` at a node with the
stored value `L` (`fieldsCheck`). -/
def columnTolerance (L p : ℕ) : ℕ :=
  formTolerance 36 434 4 (storedForm L (Nat.add 25 p)) (max (storedCapX L) (storedCapT L))
    (storedCapT L)

/-- The tolerance of the test of the form `⟨V, V⟩` at a node with the stored value `L`
(`normCheck`). -/
def normTolerance (L : ℕ) : ℕ :=
  formTolerance 36 140 4 (storedForm L 50) (storedCapY L) (storedCapY L)

/-- The lower end of the form `⟨R_p, V⟩` of the field `p` at a node with the stored value
`L`. -/
def pairingLow (L p : ℕ) : ℤ :=
  formLow 332 (storedForm L p) (pairingTolerance L p)

/-- The upper end of the form `⟨R_p, V⟩` of the field `p` at a node with the stored value
`L`. -/
def pairingHigh (L p : ℕ) : ℤ :=
  formHigh 332 (storedForm L p) (pairingTolerance L p)

/-- The lower end of the form `⟨T_p, T_p⟩` of the field `p` at a node with the stored value
`L`. -/
def columnLow (L p : ℕ) : ℤ :=
  formLow 474 (storedForm L (Nat.add 25 p)) (columnTolerance L p)

/-- The upper end of the form `⟨T_p, T_p⟩` of the field `p` at a node with the stored value
`L`. -/
def columnHigh (L p : ℕ) : ℤ :=
  formHigh 474 (storedForm L (Nat.add 25 p)) (columnTolerance L p)

/-- The lower end of the form `⟨V, V⟩` at a node with the stored value `L`. -/
def normLow (L : ℕ) : ℤ :=
  formLow 180 (storedForm L 50) (normTolerance L)

/-- The upper end of the form `⟨V, V⟩` at a node with the stored value `L`. -/
def normHigh (L : ℕ) : ℤ :=
  formHigh 180 (storedForm L 50) (normTolerance L)

/-! ### The ends on the grid of the stored numbers -/

/-- The lower end `g - τ` of a form on the grid of its stored number `g`, with the tolerance
`τ`. -/
def gridLow (g : ℤ) (τ : ℕ) : ℤ := Int.sub g (Int.ofNat τ)

/-- The upper end `g + τ` of a form on the grid of its stored number `g`, with the tolerance
`τ`. -/
def gridHigh (g : ℤ) (τ : ℕ) : ℤ := Int.add g (Int.ofNat τ)

/-- The lower end of a form is its end on the grid times `2^h`. -/
theorem formLow_eq_gridLow_mul (h : ℕ) (g : ℤ) (τ : ℕ) :
    formLow h g τ = gridLow g τ * ((2 ^ h : ℕ) : ℤ) := rfl

/-- The upper end of a form is its end on the grid times `2^h`. -/
theorem formHigh_eq_gridHigh_mul (h : ℕ) (g : ℤ) (τ : ℕ) :
    formHigh h g τ = gridHigh g τ * ((2 ^ h : ℕ) : ℤ) := rfl

/-- The lower end of the form `⟨R_p, V⟩` on the grid: `pairingLow L p` is this times `2^332`. -/
def pairingLowGrid (L p : ℕ) : ℤ :=
  gridLow (storedForm L p) (pairingTolerance L p)

/-- The upper end of the form `⟨R_p, V⟩` on the grid: `pairingHigh L p` is this times
`2^332`. -/
def pairingHighGrid (L p : ℕ) : ℤ :=
  gridHigh (storedForm L p) (pairingTolerance L p)

/-- The lower end of the form `⟨T_p, T_p⟩` on the grid: `columnLow L p` is this times
`2^474`. -/
def columnLowGrid (L p : ℕ) : ℤ :=
  gridLow (storedForm L (Nat.add 25 p)) (columnTolerance L p)

/-- The upper end of the form `⟨T_p, T_p⟩` on the grid: `columnHigh L p` is this times
`2^474`. -/
def columnHighGrid (L p : ℕ) : ℤ :=
  gridHigh (storedForm L (Nat.add 25 p)) (columnTolerance L p)

/-- The lower end of the form `⟨V, V⟩` on the grid: `normLow L` is this times `2^180`. -/
def normLowGrid (L : ℕ) : ℤ :=
  gridLow (storedForm L 50) (normTolerance L)

/-- The upper end of the form `⟨V, V⟩` on the grid: `normHigh L` is this times `2^180`. -/
def normHighGrid (L : ℕ) : ℤ :=
  gridHigh (storedForm L 50) (normTolerance L)

/-- The six stored ends are their ends on the grid times the power of two of their form, for
every stored value `L` and every field `p`. -/
example (L p : ℕ) :
    pairingLow L p = pairingLowGrid L p * ((2 ^ 332 : ℕ) : ℤ) ∧
      pairingHigh L p = pairingHighGrid L p * ((2 ^ 332 : ℕ) : ℤ) ∧
      columnLow L p = columnLowGrid L p * ((2 ^ 474 : ℕ) : ℤ) ∧
      columnHigh L p = columnHighGrid L p * ((2 ^ 474 : ℕ) : ℤ) ∧
      normLow L = normLowGrid L * ((2 ^ 180 : ℕ) : ℤ) ∧
      normHigh L = normHighGrid L * ((2 ^ 180 : ℕ) : ℤ) :=
  ⟨formLow_eq_gridLow_mul 332 _ _, formHigh_eq_gridHigh_mul 332 _ _,
    formLow_eq_gridLow_mul 474 _ _, formHigh_eq_gridHigh_mul 474 _ _,
    formLow_eq_gridLow_mul 180 _ _, formHigh_eq_gridHigh_mul 180 _ _⟩

/-! ### The ends of the weights -/

/-- The integer lower end of the weight `quarterPeriodWeight 4016 a` over `eigenWeightDen`. -/
def weightLow (a : ℕ) : ℤ := pairValue (eigenWeightLowerIntPair a)

/-- The integer upper end of the weight `quarterPeriodWeight 4016 a` over `eigenWeightDen`. -/
def weightUp (a : ℕ) : ℤ := pairValue (eigenWeightUpperIntPair a)

end NavierStokes.Nonuniqueness.Exact.OddPairing

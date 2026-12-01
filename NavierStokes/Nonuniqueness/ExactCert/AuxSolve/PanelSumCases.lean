/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.BallRule.PanelSumPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.TotalSums

/-!
# The sums of the ball family of the odd residual columns as cases of the general programs

## Motivation

The ball family of the raw residual columns of the odd family of Hou, Wang and Yang
(arXiv:2509.25116v3, (4.78), p. 43) has its own programs for the sum of a panel and for the
total of the panels (`ExactCert/OddBall/PanelSums.lean`, `TotalSums.lean`), written before the
programs for any family (`Exact/BallRule/PanelSumPrograms.lean`). Are they cases of the
general programs, and are the two statements about them cases of the general statements?

## The idea

Yes, and Lean checks it. The family has `64` panels, `930` pair slots, the scales
`OddBall.panelScale`, and five blocks whose outputs lie side by side in slots of width
`128 · 931` of the stored number of a node; the outputs of the block `g` are the slots `g`.
With these arguments the programs of the family and the general programs are the same terms,
so four equations hold by definition, and the two statements of the family follow from the
general ones in one step each. The type of each of these two `example`s is read from the
theorem of the family, so that no statement is copied by hand.

## Main results

All for one example, the ball family of the odd residual columns of the November data.

* Four `example`s: `OddBall.panelSumInt`, `panelSumNat` are `panelPairSumInt`,
  `panelPairSumNat` at `OddBall.panelScale`, `64`, `930` and the slots `g` of the stored outputs;
  `OddBall.totalSumInt`, `totalSumNat` are `panelTotalInt 64 930`, `panelTotalNat 64 930`.
* Two `example`s: `OddBall.panelSumInt_eq` follows from `panelPairSumInt_eq`, and
  `OddBall.signedSlot_total_eq` from `totalSlot_eq_panelSlotSum_of_panelTotal`.

## Relations

`panelPairSumInt`, `panelPairSumNat`, `panelPairSumInt_eq`, `panelTotalInt`, `panelTotalNat`,
`totalSlot_eq_panelSlotSum_of_panelTotal` (`Exact/BallRule/PanelSumPrograms.lean`);
`OddBall.panelScale`, `panelSumInt`, `panelSumNat`, `panelSumInt_eq`
(`ExactCert/OddBall/PanelSums.lean`); `OddBall.totalSumInt`, `totalSumNat`,
`sum_scaledNodeWeight_le`, `signedSlot_total_eq` (`ExactCert/OddBall/TotalSums.lean`);
`OddBall.ballOut`, `ballBlockOut` (`ExactCert/OddBall/NodeFacts.lean`). Nothing imports this
module.

## What stays open

The family keeps its copies of the programs and its two proofs; they can be replaced by the
general ones once `ExactCert/OddBall/PanelSums.lean` imports
`Exact/BallRule/PanelSumPrograms.lean`, and its panel modules, which evaluate the programs,
are then checked again. `OddBall.weightSumOk` is
`scaledWeightSumOk OddBall.panelScale 64 OddBall.scaledWeightBound` by definition. That equation
is not stated here: both sides are closed programs, and a comparison of two closed programs
can make the elaborator evaluate the sum of the `2048` weights.
-/

@[expose] public section

open CAS.Numerics

namespace NavierStokes.Nonuniqueness.Exact.BallRule

/-! ### The programs -/

/-- The sum of a panel of the ball family of the odd residual columns is the program for any
family at the scales `OddBall.panelScale`, `64` panels and `930` slots, on the slots `g` of the
stored outputs of the nodes. -/
example (p g : ℕ) (out : ℕ → ℕ) :
    OddBall.panelSumInt p g out =
      panelPairSumInt OddBall.panelScale 64 930 p fun i ↦ slot (128 * 931) g (out i) :=
  rfl

/-- The literal of a panel of the ball family of the odd residual columns is the natural
number of the program for any family. -/
example (p g : ℕ) (out : ℕ → ℕ) :
    OddBall.panelSumNat p g out =
      panelPairSumNat OddBall.panelScale 64 930 p fun i ↦ slot (128 * 931) g (out i) :=
  rfl

/-- The total of a block of the ball family of the odd residual columns is the total of the
stored sums of `64` panels with `930` slots. -/
example (sums : ℕ → ℕ) : OddBall.totalSumInt sums = panelTotalInt 64 930 sums :=
  rfl

/-- The literal of the total of a block of the ball family of the odd residual columns is the
natural number of the program for any family. -/
example (sums : ℕ → ℕ) : OddBall.totalSumNat sums = panelTotalNat 64 930 sums :=
  rfl

/-! ### The two statements -/

/-- `OddBall.panelSumInt_eq` follows from `panelPairSumInt_eq`: the outputs of the block `g`
are the slots `g` of the outputs of the nodes. -/
example : type_of% @OddBall.panelSumInt_eq := by
  intro p g out h
  have h' : ∀ i < 32, OddBall.ballBlockOut g p i = slot (128 * 931) g (out i) := fun i hi ↦ by
    rw [OddBall.ballBlockOut, h i hi]
  exact panelPairSumInt_eq OddBall.panelScale 64 930 p h'

/-- `OddBall.signedSlot_total_eq` follows from `totalSlot_eq_panelSlotSum_of_panelTotal` with
the bound `OddBall.sum_scaledNodeWeight_le` of the weights of that family. -/
example : type_of% @OddBall.signedSlot_total_eq := by
  intro g sums hsums T hT k hk
  exact totalSlot_eq_panelSlotSum_of_panelTotal (S := OddBall.scaledWeightBound) (n := 930)
    (by norm_num) OddBall.sum_scaledNodeWeight_le OddBall.scaledWeightBound_le
    (OddBall.ballBlockOut g) hsums hT hk

end NavierStokes.Nonuniqueness.Exact.BallRule

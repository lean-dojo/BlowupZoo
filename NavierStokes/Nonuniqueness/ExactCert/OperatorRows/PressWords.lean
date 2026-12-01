/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck00
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck01
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck02
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck03
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck04
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck05
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck06
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck07
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck08
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck09
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck10
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck11
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck12
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck13
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck14
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck15
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck16
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressCheck17

/-!
# The stored pressure rows hold the pressure words of the 18 even inverse fields

## Motivation

The row program of the operator family of
(4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
reads the pressure of the fields from the literal `opPressLit`. Is every slot the number of the
authors' file?

## The idea

The 18 kernel checks `opPress_check00` to `opPress_check17` are put together: the value of the
pressure word `(m, l)` of the field `j` is the signed slot `150 j + l` of the stored row `m`
over `2^103`.

## Main results

One example (the November data).

* `opPress_value`: the statement, for `j < 18`, `m < 300`, `l < 150`.

## Relations

`cast_value_of_pressWordsCheck` (`Exact/InverseResidual/PressureWordRows.lean`). The pressure
coefficient of `rawInverseEven j` (`Exact/Candidates/InverseEven.lean`) is the value of the
word. The stored rows are the field `pr` of the record `operatorKernelOf`
(`Exact/InverseResidual/NovemberOperator.lean`).

## What stays open

Nothing in this module.
Written by `Computation/Exact/generate-operator-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- **The stored pressure rows are the pressure of the files**, for the 18 even inverse
fields: the value of the pressure word `(m, l)` of the field `j` is the signed slot
`150 j + l` of the stored row `m` over `2^103`. -/
theorem opPress_value {j m l : ℕ} (hj : j < 18) (hm : m < 300) (hl : l < 150) :
    ((Data.value (Data.InverseEven.field j).p m l : ℚ) : ℝ) =
      (signedSlot 186 (150 * j + l) (slotLookup (186 * 2700) 0 9 opPressLit m) : ℝ) /
        2 ^ 103 := by
  interval_cases j
  · exact cast_value_of_pressWordsCheck opPress_check00 hm hl
  · exact cast_value_of_pressWordsCheck opPress_check01 hm hl
  · exact cast_value_of_pressWordsCheck opPress_check02 hm hl
  · exact cast_value_of_pressWordsCheck opPress_check03 hm hl
  · exact cast_value_of_pressWordsCheck opPress_check04 hm hl
  · exact cast_value_of_pressWordsCheck opPress_check05 hm hl
  · exact cast_value_of_pressWordsCheck opPress_check06 hm hl
  · exact cast_value_of_pressWordsCheck opPress_check07 hm hl
  · exact cast_value_of_pressWordsCheck opPress_check08 hm hl
  · exact cast_value_of_pressWordsCheck opPress_check09 hm hl
  · exact cast_value_of_pressWordsCheck opPress_check10 hm hl
  · exact cast_value_of_pressWordsCheck opPress_check11 hm hl
  · exact cast_value_of_pressWordsCheck opPress_check12 hm hl
  · exact cast_value_of_pressWordsCheck opPress_check13 hm hl
  · exact cast_value_of_pressWordsCheck opPress_check14 hm hl
  · exact cast_value_of_pressWordsCheck opPress_check15 hm hl
  · exact cast_value_of_pressWordsCheck opPress_check16 hm hl
  · exact cast_value_of_pressWordsCheck opPress_check17 hm hl

end NavierStokes.Nonuniqueness.Exact.November

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck02
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck03
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck04
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck05
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck06
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck07
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck08
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck09
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck10
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck11
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck12
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck13
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck14
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck15
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck16
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck17
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck18
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck19
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck20
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck21
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck22
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck23
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCheck24
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound02
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound03
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound04
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound05
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound06
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound07
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound08
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound09
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound10
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound11
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound12
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound13
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound14
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound15
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound16
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound17
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound18
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound19
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound20
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound21
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound22
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound23
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataBound24
import Mathlib.Tactic.IntervalCases

/-!
# The checks of the data rows of the November odd inverse fields, for every field

## Motivation

The checks of the data rows of the November odd inverse fields are one theorem a field. A
statement about the field `j` needs them as one statement for every `j`.

## The idea

The cases `j = 0, …, 24` are the theorems of the modules `DataCheck‹j›.lean` and
`DataBound‹j›.lean`.

## Main results

* `velocityWords_check`, `pressureWords_check`, `velocityBound_check`, `pressureBound_check`
  (scope: the 25 fields of the November data): the rows hold the numerators of the stored words,
  and the numerators are at most `2^110` (velocity) and `2^113` (pressure).

## Relations

`fieldWordsCheck` (`ExactCert/Interaction/WordRows.lean`), `pressureWordsCheck`
(`DataPrograms.lean`), `OddFields.rowsBoundCheck` (`ExactCert/OddFields/Bounds.lean`). Used by
`DataSound.lean`.

## What stays open

Nothing beyond the checks.

Written by `Computation/Exact/generate-odd-program-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics NavierStokes.Nonuniqueness.Exact NavierStokes.Nonuniqueness.Exact.OddFields

/-- The radial and swirl rows of every field hold the exact numerators on the grid `2^111` of its
stored words: the 25 kernel checks. -/
theorem velocityWords_check : ∀ j < 25,
    fieldWordsCheck 224 111 300 150 (Data.InverseOdd.field j) (rad j) (sw j) = true := by
  intro j hj
  interval_cases j
  exacts [velocityWords_check00, velocityWords_check01, velocityWords_check02,
    velocityWords_check03, velocityWords_check04, velocityWords_check05,
    velocityWords_check06, velocityWords_check07, velocityWords_check08,
    velocityWords_check09, velocityWords_check10, velocityWords_check11,
    velocityWords_check12, velocityWords_check13, velocityWords_check14,
    velocityWords_check15, velocityWords_check16, velocityWords_check17,
    velocityWords_check18, velocityWords_check19, velocityWords_check20,
    velocityWords_check21, velocityWords_check22, velocityWords_check23,
    velocityWords_check24]

/-- The pressure rows of every field hold the exact numerators on the grid `2^111` of its stored
words: the 25 kernel checks. -/
theorem pressureWords_check : ∀ j < 25,
    pressureWordsCheck 224 111 300 150 (Data.InverseOdd.field j) (pr j) = true := by
  intro j hj
  interval_cases j
  exacts [pressureWords_check00, pressureWords_check01, pressureWords_check02,
    pressureWords_check03, pressureWords_check04, pressureWords_check05,
    pressureWords_check06, pressureWords_check07, pressureWords_check08,
    pressureWords_check09, pressureWords_check10, pressureWords_check11,
    pressureWords_check12, pressureWords_check13, pressureWords_check14,
    pressureWords_check15, pressureWords_check16, pressureWords_check17,
    pressureWords_check18, pressureWords_check19, pressureWords_check20,
    pressureWords_check21, pressureWords_check22, pressureWords_check23,
    pressureWords_check24]

/-- The numerators of the radial and swirl rows of every field are at most `2^110` in absolute
value: the 25 kernel checks. -/
theorem velocityBound_check : ∀ j < 25,
    rowsBoundCheck 224 300 (2 ^ 110) (rad j) (sw j) = true := by
  intro j hj
  interval_cases j
  exacts [velocityBound_check00, velocityBound_check01, velocityBound_check02,
    velocityBound_check03, velocityBound_check04, velocityBound_check05,
    velocityBound_check06, velocityBound_check07, velocityBound_check08,
    velocityBound_check09, velocityBound_check10, velocityBound_check11,
    velocityBound_check12, velocityBound_check13, velocityBound_check14,
    velocityBound_check15, velocityBound_check16, velocityBound_check17,
    velocityBound_check18, velocityBound_check19, velocityBound_check20,
    velocityBound_check21, velocityBound_check22, velocityBound_check23,
    velocityBound_check24]

/-- The numerators of the pressure rows of every field are at most `2^113` in absolute value: the 25
kernel checks. -/
theorem pressureBound_check : ∀ j < 25,
    rowsBoundCheck 224 300 (2 ^ 113) (pr j) (pr j) = true := by
  intro j hj
  interval_cases j
  exacts [pressureBound_check00, pressureBound_check01, pressureBound_check02,
    pressureBound_check03, pressureBound_check04, pressureBound_check05,
    pressureBound_check06, pressureBound_check07, pressureBound_check08,
    pressureBound_check09, pressureBound_check10, pressureBound_check11,
    pressureBound_check12, pressureBound_check13, pressureBound_check14,
    pressureBound_check15, pressureBound_check16, pressureBound_check17,
    pressureBound_check18, pressureBound_check19, pressureBound_check20,
    pressureBound_check21, pressureBound_check22, pressureBound_check23,
    pressureBound_check24]

end NavierStokes.Nonuniqueness.Exact.OddPrograms

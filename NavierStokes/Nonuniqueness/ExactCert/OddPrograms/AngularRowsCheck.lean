/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck00x00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck00x01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck00x02
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck01x00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck01x01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck01x02
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck02x00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck02x01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck02x02
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck03x00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck03x01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck03x02
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck04x00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck04x01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck04x02
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck05x00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck05x01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck05x02
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck06x00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck06x01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck06x02
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck07x00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck07x01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck07x02
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck08x00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck08x01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck08x02
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck09x00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck09x01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck09x02
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck10x00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck10x01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck10x02
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck11x00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck11x01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck11x02
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck12x00
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck12x01
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularCheck12x02
import Mathlib.Tactic.IntervalCases

/-!
# Every stored angular row of the odd fields is the row of its program

## Motivation

The records of the row program of the residual of the November odd fields read their angular
rows from thirteen literals (`AngularRows.lean`). A statement about a series needs every row as
the row of the program, whose entries are level 8's exact fractions rounded on the grid `2^-80`
(`oddAngEntry`).

## The idea

The rows are kernel checks, 50 rows a module (`AngularCheck‹κ›x‹c›.lean`). This module puts them
together by family and then for all families.

## Main results

* `oddLam0_row` to `oddLam12_row` (the 150 columns): one family each.
* `oddLam_row`: `slotLookup (224 * 601) 0 8 (oddLam κ) l = oddAngRow 224 κ l` for `κ < 13`, `l <
  150`.

## Relations

The left side is the field `lam` of the record `residualBase` (`Records.lean`). The right side
is `oddAngRow` (`Exact/OddPrograms/AngularRowPrograms.lean`).

## What stays open

Nothing in this module. That a row of the program is near the exact coefficients is not part of
this family.

Written by `Computation/Exact/generate-odd-program-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics

/-- Every stored row of the family `0` of the odd fields is the row of the program. -/
theorem oddLam0_row {l : ℕ} (hl : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam0 l = oddAngRow 224 0 l := by
  rcases Nat.lt_or_ge l 50 with h | h
  · exact oddLam0_rows00 (by omega) (by omega)
  rcases Nat.lt_or_ge l 100 with h | h
  · exact oddLam0_rows01 (by omega) (by omega)
  exact oddLam0_rows02 (by omega) (by omega)

/-- Every stored row of the family `1` of the odd fields is the row of the program. -/
theorem oddLam1_row {l : ℕ} (hl : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam1 l = oddAngRow 224 1 l := by
  rcases Nat.lt_or_ge l 50 with h | h
  · exact oddLam1_rows00 (by omega) (by omega)
  rcases Nat.lt_or_ge l 100 with h | h
  · exact oddLam1_rows01 (by omega) (by omega)
  exact oddLam1_rows02 (by omega) (by omega)

/-- Every stored row of the family `2` of the odd fields is the row of the program. -/
theorem oddLam2_row {l : ℕ} (hl : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam2 l = oddAngRow 224 2 l := by
  rcases Nat.lt_or_ge l 50 with h | h
  · exact oddLam2_rows00 (by omega) (by omega)
  rcases Nat.lt_or_ge l 100 with h | h
  · exact oddLam2_rows01 (by omega) (by omega)
  exact oddLam2_rows02 (by omega) (by omega)

/-- Every stored row of the family `3` of the odd fields is the row of the program. -/
theorem oddLam3_row {l : ℕ} (hl : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam3 l = oddAngRow 224 3 l := by
  rcases Nat.lt_or_ge l 50 with h | h
  · exact oddLam3_rows00 (by omega) (by omega)
  rcases Nat.lt_or_ge l 100 with h | h
  · exact oddLam3_rows01 (by omega) (by omega)
  exact oddLam3_rows02 (by omega) (by omega)

/-- Every stored row of the family `4` of the odd fields is the row of the program. -/
theorem oddLam4_row {l : ℕ} (hl : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam4 l = oddAngRow 224 4 l := by
  rcases Nat.lt_or_ge l 50 with h | h
  · exact oddLam4_rows00 (by omega) (by omega)
  rcases Nat.lt_or_ge l 100 with h | h
  · exact oddLam4_rows01 (by omega) (by omega)
  exact oddLam4_rows02 (by omega) (by omega)

/-- Every stored row of the family `5` of the odd fields is the row of the program. -/
theorem oddLam5_row {l : ℕ} (hl : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam5 l = oddAngRow 224 5 l := by
  rcases Nat.lt_or_ge l 50 with h | h
  · exact oddLam5_rows00 (by omega) (by omega)
  rcases Nat.lt_or_ge l 100 with h | h
  · exact oddLam5_rows01 (by omega) (by omega)
  exact oddLam5_rows02 (by omega) (by omega)

/-- Every stored row of the family `6` of the odd fields is the row of the program. -/
theorem oddLam6_row {l : ℕ} (hl : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam6 l = oddAngRow 224 6 l := by
  rcases Nat.lt_or_ge l 50 with h | h
  · exact oddLam6_rows00 (by omega) (by omega)
  rcases Nat.lt_or_ge l 100 with h | h
  · exact oddLam6_rows01 (by omega) (by omega)
  exact oddLam6_rows02 (by omega) (by omega)

/-- Every stored row of the family `7` of the odd fields is the row of the program. -/
theorem oddLam7_row {l : ℕ} (hl : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam7 l = oddAngRow 224 7 l := by
  rcases Nat.lt_or_ge l 50 with h | h
  · exact oddLam7_rows00 (by omega) (by omega)
  rcases Nat.lt_or_ge l 100 with h | h
  · exact oddLam7_rows01 (by omega) (by omega)
  exact oddLam7_rows02 (by omega) (by omega)

/-- Every stored row of the family `8` of the odd fields is the row of the program. -/
theorem oddLam8_row {l : ℕ} (hl : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam8 l = oddAngRow 224 8 l := by
  rcases Nat.lt_or_ge l 50 with h | h
  · exact oddLam8_rows00 (by omega) (by omega)
  rcases Nat.lt_or_ge l 100 with h | h
  · exact oddLam8_rows01 (by omega) (by omega)
  exact oddLam8_rows02 (by omega) (by omega)

/-- Every stored row of the family `9` of the odd fields is the row of the program. -/
theorem oddLam9_row {l : ℕ} (hl : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam9 l = oddAngRow 224 9 l := by
  rcases Nat.lt_or_ge l 50 with h | h
  · exact oddLam9_rows00 (by omega) (by omega)
  rcases Nat.lt_or_ge l 100 with h | h
  · exact oddLam9_rows01 (by omega) (by omega)
  exact oddLam9_rows02 (by omega) (by omega)

/-- Every stored row of the family `10` of the odd fields is the row of the program. -/
theorem oddLam10_row {l : ℕ} (hl : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam10 l = oddAngRow 224 10 l := by
  rcases Nat.lt_or_ge l 50 with h | h
  · exact oddLam10_rows00 (by omega) (by omega)
  rcases Nat.lt_or_ge l 100 with h | h
  · exact oddLam10_rows01 (by omega) (by omega)
  exact oddLam10_rows02 (by omega) (by omega)

/-- Every stored row of the family `11` of the odd fields is the row of the program. -/
theorem oddLam11_row {l : ℕ} (hl : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam11 l = oddAngRow 224 11 l := by
  rcases Nat.lt_or_ge l 50 with h | h
  · exact oddLam11_rows00 (by omega) (by omega)
  rcases Nat.lt_or_ge l 100 with h | h
  · exact oddLam11_rows01 (by omega) (by omega)
  exact oddLam11_rows02 (by omega) (by omega)

/-- Every stored row of the family `12` of the odd fields is the row of the program. -/
theorem oddLam12_row {l : ℕ} (hl : l < 150) :
    slotLookup (224 * 601) 0 8 oddLam12 l = oddAngRow 224 12 l := by
  rcases Nat.lt_or_ge l 50 with h | h
  · exact oddLam12_rows00 (by omega) (by omega)
  rcases Nat.lt_or_ge l 100 with h | h
  · exact oddLam12_rows01 (by omega) (by omega)
  exact oddLam12_rows02 (by omega) (by omega)

/-- **Every stored angular row of the odd fields is the row of the program**, for the 13 families
and the 150 columns. -/
theorem oddLam_row {κ l : ℕ} (hκ : κ < 13) (hl : l < 150) :
    slotLookup (224 * 601) 0 8 (oddLam κ) l = oddAngRow 224 κ l := by
  interval_cases κ
  · exact oddLam0_row hl
  · exact oddLam1_row hl
  · exact oddLam2_row hl
  · exact oddLam3_row hl
  · exact oddLam4_row hl
  · exact oddLam5_row hl
  · exact oddLam6_row hl
  · exact oddLam7_row hl
  · exact oddLam8_row hl
  · exact oddLam9_row hl
  · exact oddLam10_row hl
  · exact oddLam11_row hl
  · exact oddLam12_row hl

end NavierStokes.Nonuniqueness.Exact.OddPrograms

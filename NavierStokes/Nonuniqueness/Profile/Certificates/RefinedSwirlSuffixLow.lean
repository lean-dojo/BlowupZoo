/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.GradientData
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.GradientData -- shake: keep

/-!
# Stored swirl suffix columns of the refined candidate, rows 0 to 639

The kernel compares every swirl word of the rows 0 to 639 with two consecutive
slots of its stored suffix column (`refinedSwirlSuffixBlockCheck`, one block of `64` rows per
check), and the padding slots of every column (`refinedSwirlSuffixPaddingCheck`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Blocks `0 ≤ b < 10` check swirl rows `0 ≤ m < 640` in all `150` columns.
Consecutive signed `168`-bit suffix slots `m+3` and `m+4` differ by the exact binary64 grid
numerator at scale `2^136`, whose absolute value is at most `2^140`. All `64` rows in
each of these `10` blocks are checked. -/
theorem refinedSwirlSuffixBlockCheck_low (b : Fin 10) :
    refinedSwirlSuffixBlockCheck (b + 0) = true := by
  revert b
  cega [fast, batch := 1]

/-- In each of the `150` swirl suffix columns of `168`-bit biased slots, slots `0` through
`3` agree and slots `1203` through `1208` have signed value zero. These are the bottom repeats
and vanishing top padding for the suffix sums of `1200` coefficient rows. -/
theorem refinedSwirlSuffixPaddingCheck_all (l : Fin 150) :
    refinedSwirlSuffixPaddingCheck l = true := by
  revert l
  cega [fast, batch := 50]

end NavierStokes.SpectralProfile

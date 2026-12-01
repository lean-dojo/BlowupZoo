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
# Stored radial suffix columns of the refined candidate, rows 640 to 1199

The kernel compares every radial word of the rows 640 to 1199 with two consecutive
slots of its stored suffix column (`refinedRadialSuffixBlockCheck`, one block of `64` rows per
check).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Blocks `10 ≤ b < 19` check radial rows `640 ≤ m < 1200` in all `150` columns.
Consecutive signed `768`-bit suffix slots `m+3` and `m+4` differ by the exact binary64 grid
numerator at scale `2^136`, whose absolute value is at most `2^140`. The block checks omit
indices `m ≥ 1200`, including the unused part of the final block. -/
theorem refinedRadialSuffixBlockCheck_high (b : Fin 9) :
    refinedRadialSuffixBlockCheck (b + 10) = true := by
  revert b
  cega [fast, batch := 1]

end NavierStokes.SpectralProfile

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassMomentColumns
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassMomentColumns -- shake: keep

/-!
# The bound of the rounded coefficients

Every rounded coefficient `massConv c l k` is below `2^68` (`cega [fast]`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenMass

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- All rounded conversion coefficients `massConv c l k`, for `c < 3`, `l < 150` and `k < 151`, are
below `2^68`. -/
theorem massConvBound_check : massConvBoundCheck = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.FiniteRank.EvenMass

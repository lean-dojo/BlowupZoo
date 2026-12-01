/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.RightRangesBalls
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.IntegralBlocks
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.RightRangesBalls
public meta import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.IntegralBlocks

/-!
# Checks of the normalized right-collar rows and their integral

The sixty-three normalized rows pass `rightBallCheck`, and their integral matrix passes
`rightIntegralPairCheck`.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics

/-- The normalized rows pass the ball check. -/
theorem right_rows_checked : natAll 63 (fun k ↦ rightBallCheck (0 + k)) = true := by
  cega [fast]

/-- The integral matrix of the normalized rows passes the pair check. -/
theorem right_integral_checked : rightIntegralPairCheck = true := by
  cega [fast]

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

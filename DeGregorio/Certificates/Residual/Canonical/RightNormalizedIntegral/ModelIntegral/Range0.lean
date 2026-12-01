/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntegral.UnitsBalls
public meta import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntegral.UnitsBalls
public import CAS.Numerics.Tactic

/-!
# Ball budgets of the ordinary model panels among `3968` to `5375`, block by block

One of the three shards of the same form, one range of panels per file. The three checks
`units_range_0`, `units_range_1` and `units_range_2` are computations that the kernel runs (`cega`).
`natSum_fastPanelUnits_le` in
`DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntegral.Budget` joins the
shards.
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

/-- The ball bounds of the ordinary panels of the blocks `31` to `34` sum to at most
`1997383791412`. -/
theorem units_range_0 :
    natSum 4 (fun b ↦ natSum 128 (fun k ↦ fastPanelUnits 192 (31 + b) k)) ≤ 1997383791412 := by
  cega [fast]

/-- The ball bounds of the ordinary panels of the blocks `35` to `38` sum to at most
`4354853054028`. -/
theorem units_range_1 :
    natSum 4 (fun b ↦ natSum 128 (fun k ↦ fastPanelUnits 192 (35 + b) k)) ≤ 4354853054028 := by
  cega [fast]

/-- The ball bounds of the ordinary panels of the blocks `39` to `41` sum to at most
`5885697238253`. -/
theorem units_range_2 :
    natSum 3 (fun b ↦ natSum 128 (fun k ↦ fastPanelUnits 192 (39 + b) k)) ≤ 5885697238253 := by
  cega [fast]

end DeGregorio.Certificates.Residual.RightNormalizedIntegral

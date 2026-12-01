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
# Ball budgets of the ordinary model panels among `5376` to `6783`, block by block

One of the three shards of the same form, one range of panels per file. The three checks
`units_range_3`, `units_range_4` and `units_range_5` are computations that the kernel runs (`cega`).
`natSum_fastPanelUnits_le` in
`DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntegral.Budget` joins the
shards.
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

/-- The ball bounds of the ordinary panels of the blocks `42` to `45` sum to at most
`13924457544477`. -/
theorem units_range_3 :
    natSum 4 (fun b ↦ natSum 128 (fun k ↦ fastPanelUnits 192 (42 + b) k)) ≤ 13924457544477 := by
  cega [fast]

/-- The ball bounds of the ordinary panels of the blocks `46` to `49` sum to at most
`26453569074446`. -/
theorem units_range_4 :
    natSum 4 (fun b ↦ natSum 128 (fun k ↦ fastPanelUnits 192 (46 + b) k)) ≤ 26453569074446 := by
  cega [fast]

/-- The ball bounds of the ordinary panels of the blocks `50` to `52` sum to at most
`35604827021286`. -/
theorem units_range_5 :
    natSum 3 (fun b ↦ natSum 128 (fun k ↦ fastPanelUnits 192 (50 + b) k)) ≤ 35604827021286 := by
  cega [fast]

end DeGregorio.Certificates.Residual.RightNormalizedIntegral

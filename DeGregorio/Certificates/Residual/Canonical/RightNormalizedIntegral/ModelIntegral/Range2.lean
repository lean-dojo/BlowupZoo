/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntegral.UnitsBalls
public meta import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntegral.UnitsBalls
public import CAS.Numerics.Tactic

/-! # Ball budgets of the ordinary model panels among `6784` to `8063`, block by block -/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

/-- The ball bounds of the ordinary panels of the blocks `53` to `56` sum to at most
`97784220087526`. -/
theorem units_range_6 :
    natSum 4 (fun b ↦ natSum 128 (fun k ↦ fastPanelUnits 192 (53 + b) k)) ≤ 97784220087526 := by
  cega [fast]

/-- The ball bounds of the ordinary panels of the blocks `57` to `59` sum to at most
`207084520959150`. -/
theorem units_range_7 :
    natSum 3 (fun b ↦ natSum 128 (fun k ↦ fastPanelUnits 192 (57 + b) k)) ≤ 207084520959150 := by
  cega [fast]

/-- The ball bounds of the ordinary panels of the blocks `60` to `61` sum to at most
`776032756036728`. -/
theorem units_range_8 :
    natSum 2 (fun b ↦ natSum 128 (fun k ↦ fastPanelUnits 192 (60 + b) k)) ≤ 776032756036728 := by
  cega [fast]

/-- The ball bounds of the ordinary panels of the blocks `62` to `62` sum to at most
`5011292544257888`. -/
theorem units_range_9 :
    natSum 1 (fun b ↦ natSum 128 (fun k ↦ fastPanelUnits 192 (62 + b) k)) ≤ 5011292544257888 := by
  cega [fast]

end DeGregorio.Certificates.Residual.RightNormalizedIntegral

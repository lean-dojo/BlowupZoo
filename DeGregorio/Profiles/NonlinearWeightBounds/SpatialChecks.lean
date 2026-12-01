/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.NonlinearWeightBounds.Pairs
public meta import DeGregorio.Profiles.NonlinearWeightBounds.Pairs
public import CAS.Numerics.Tactic

/-!
# Natural-number checks of the outer-region panels

The differential control tests of the origin panels, the right panels and the right half used
by the spatial margin, evaluated on pairs of natural numbers, pass on every panel of their
ranges.
-/

@[expose] public section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open CAS.Numerics

/-- The two origin-panel control tests of `OriginPanelCheck i` on pairs. -/
def originPanelPairCheck (i : ℕ) : Bool :=
  let H := hermitePairs i
  let S := shiftedPairs H i 0
  lowerNonneg (lowerControls 0 (-4) 1 H S) &&
    (Nat.beq i 0 || lowerNonneg (lowerControls (-5) 5 (-1) H S))

/-- The two right-panel control tests of `RightPanelCheck i` on pairs. -/
def rightPanelPairCheck (i : ℕ) : Bool :=
  let H := hermitePairs i
  let S := shiftedPairs H i 8000
  lowerNonneg (lowerControls 0 (-2) 1 H S) &&
    lowerNonneg (lowerControls (-6) 4 (-1) H S)

/-- The spatial right-half control tests on pairs: profile monotonicity, and from panel `4800`
on the sharper right factor inequality. -/
def rightSpatialPanelPairCheck (i : ℕ) : Bool :=
  let H := hermitePairs i
  let S := shiftedPairs H i 8000
  lowerNonneg (lowerControls 0 (-1) 0 H S) &&
    (Nat.blt i 4800 || lowerNonneg (lowerControls (-18) 16 (-5) H S))

/-- The indices `0` to `799` pass the origin-panel checks. -/
theorem origin_panel_pairs_0 : natAll 800 (fun k ↦ originPanelPairCheck (0 + k)) = true := by
  cega [fast]

/-- The indices `800` to `1599` pass the origin-panel checks. -/
theorem origin_panel_pairs_1 : natAll 800 (fun k ↦ originPanelPairCheck (800 + k)) = true := by
  cega [fast]

/-- The indices `1600` to `2399` pass the origin-panel checks. -/
theorem origin_panel_pairs_2 : natAll 800 (fun k ↦ originPanelPairCheck (1600 + k)) = true := by
  cega [fast]

/-- The indices `2400` to `3199` pass the origin-panel checks. -/
theorem origin_panel_pairs_3 : natAll 800 (fun k ↦ originPanelPairCheck (2400 + k)) = true := by
  cega [fast]

/-- The indices `4800` to `5599` pass the right-panel checks. -/
theorem right_panel_pairs_0 : natAll 800 (fun k ↦ rightPanelPairCheck (4800 + k)) = true := by
  cega [fast]

/-- The indices `5600` to `6399` pass the right-panel checks. -/
theorem right_panel_pairs_1 : natAll 800 (fun k ↦ rightPanelPairCheck (5600 + k)) = true := by
  cega [fast]

/-- The indices `6400` to `7199` pass the right-panel checks. -/
theorem right_panel_pairs_2 : natAll 800 (fun k ↦ rightPanelPairCheck (6400 + k)) = true := by
  cega [fast]

/-- The indices `7200` to `7999` pass the right-panel checks. -/
theorem right_panel_pairs_3 : natAll 800 (fun k ↦ rightPanelPairCheck (7200 + k)) = true := by
  cega [fast]

/-- The indices `4000` to `4999` pass the spatial right-half checks. -/
theorem right_spatial_panel_pairs_0 :
    natAll 1000 (fun k ↦ rightSpatialPanelPairCheck (4000 + k)) = true := by
  cega [fast]

/-- The indices `5000` to `5999` pass the spatial right-half checks. -/
theorem right_spatial_panel_pairs_1 :
    natAll 1000 (fun k ↦ rightSpatialPanelPairCheck (5000 + k)) = true := by
  cega [fast]

/-- The indices `6000` to `6999` pass the spatial right-half checks. -/
theorem right_spatial_panel_pairs_2 :
    natAll 1000 (fun k ↦ rightSpatialPanelPairCheck (6000 + k)) = true := by
  cega [fast]

/-- The indices `7000` to `7999` pass the spatial right-half checks. -/
theorem right_spatial_panel_pairs_3 :
    natAll 1000 (fun k ↦ rightSpatialPanelPairCheck (7000 + k)) = true := by
  cega [fast]

end DeGregorio.Profiles.NonlinearWeightBounds

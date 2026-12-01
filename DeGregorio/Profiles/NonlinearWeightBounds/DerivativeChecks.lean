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
# Natural-number checks of the derivative-weight panels

`psiPanelPairCheck i` evaluates the two profile-ratio checks and the cross-weight check of a
panel on pairs of natural numbers. The cross-weight polynomial `x³ - 100 x`, scaled by `800³`,
has the forms `crossForms i`. The checks pass on all 8000 panels, in eight ranges.
-/

@[expose] public section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open GlobalReplay CAS.Numerics

/-- The forms of `x³ - 100 x` on panel `i`, scaled by `800³`: `e₀ = i³ - 64000000 i`,
`e₁ = 3 i² - 64000000`, `e₂ = 3 i` and `e₃ = 1`. -/
def crossForms (i : ℕ) : ControlForms :=
  ⟨(Nat.mul (Nat.mul i i) i, Nat.mul 64000000 i), (Nat.mul 3 (Nat.mul i i), 64000000),
    (Nat.mul 3 i, 0), (1, 0)⟩

/-- The cross-weight control `640000 l + 4 denominator q` from a lower control `l` and a
polynomial control `q`. -/
def crossPair (l q : ℕ × ℕ) : ℕ × ℕ :=
  pairAdd (pairSmul 640000 l) (pairSmul (Nat.mul 4 denominator) q)

/-- The checks of one derivative-weight panel on pairs: both profile-ratio controls and the
four cross-weight controls are nonnegative. -/
def psiPanelPairCheck (i : ℕ) : Bool :=
  let H := hermitePairs i
  let S := shiftedPairs H i (cond (Nat.blt i 4000) 0 8000)
  let X := lowerControls (-1225) 0 0 H (shiftedPairs H i 0)
  let F := crossForms i
  lowerNonneg (lowerControls (-4) 3 0 H S) && lowerNonneg (lowerControls (-4) (-3) 0 H S) &&
    pairNonneg (crossPair X.l0 F.control0) && pairNonneg (crossPair X.l1 F.control1) &&
    pairNonneg (crossPair X.l2 F.control2) && pairNonneg (crossPair X.l3 F.control3)

/-- The indices `0` to `999` pass the derivative-weight checks. -/
theorem psi_panel_pairs_0 : natAll 1000 (fun k ↦ psiPanelPairCheck (0 + k)) = true := by
  cega [fast]

/-- The indices `1000` to `1999` pass the derivative-weight checks. -/
theorem psi_panel_pairs_1 : natAll 1000 (fun k ↦ psiPanelPairCheck (1000 + k)) = true := by
  cega [fast]

/-- The indices `2000` to `2999` pass the derivative-weight checks. -/
theorem psi_panel_pairs_2 : natAll 1000 (fun k ↦ psiPanelPairCheck (2000 + k)) = true := by
  cega [fast]

/-- The indices `3000` to `3999` pass the derivative-weight checks. -/
theorem psi_panel_pairs_3 : natAll 1000 (fun k ↦ psiPanelPairCheck (3000 + k)) = true := by
  cega [fast]

/-- The indices `4000` to `4999` pass the derivative-weight checks. -/
theorem psi_panel_pairs_4 : natAll 1000 (fun k ↦ psiPanelPairCheck (4000 + k)) = true := by
  cega [fast]

/-- The indices `5000` to `5999` pass the derivative-weight checks. -/
theorem psi_panel_pairs_5 : natAll 1000 (fun k ↦ psiPanelPairCheck (5000 + k)) = true := by
  cega [fast]

/-- The indices `6000` to `6999` pass the derivative-weight checks. -/
theorem psi_panel_pairs_6 : natAll 1000 (fun k ↦ psiPanelPairCheck (6000 + k)) = true := by
  cega [fast]

/-- The indices `7000` to `7999` pass the derivative-weight checks. -/
theorem psi_panel_pairs_7 : natAll 1000 (fun k ↦ psiPanelPairCheck (7000 + k)) = true := by
  cega [fast]

end DeGregorio.Profiles.NonlinearWeightBounds

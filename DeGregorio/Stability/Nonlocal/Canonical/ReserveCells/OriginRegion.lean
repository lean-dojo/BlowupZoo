/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Origin
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Regions

/-!
# Positive canonical reserve on the entire origin region

The normalized endpoint calculation meets the checked interior cells at
`1/50`. Their closed boundaries leave no uncovered knot or transition point.
-/

@[expose] public section

noncomputable section

open Set DeGregorio.Profiles _root_.DeGregorio.LinearStability

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "R₀" => interactionReserve 10 c₀ c₀ u₀ (deriv u₀) (deriv f₀)
  originCutoff rightCutoff φ (deriv φ)

/-- The exact canonical reserve is positive everywhere on the origin cutoff plateau. -/
theorem reserve_pos_origin {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 4) : 0 < R₀ x := by
  by_cases hcut : x ≤ 1 / 50
  · exact Origin.reserve_pos ⟨hx.1, hcut⟩
  · exact reserve_pos_origin_region ⟨(lt_of_not_ge hcut).le, hx.2⟩

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells

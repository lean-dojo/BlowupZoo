/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Cover
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Soundness
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Table

/-!
# Positive canonical reserve on two closed regions

The 6320 checked cells cover `[1/50,4]` and `[6,248/25]`. Each finite check
uses whole-cell enclosures of the exact canonical profile and velocity.
The cutoff transition `(4,6)` and the two endpoint collars have their own
bounds.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum
open DeGregorio.Profiles DeGregorio.Certificates.Residual
open _root_.DeGregorio.LinearStability

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "R₀" => interactionReserve 10 c₀ c₀ u₀ (deriv u₀) (deriv f₀)
  originCutoff rightCutoff φ (deriv φ)

/-- The canonical reserve is strictly positive between `1/50` and `4`. -/
theorem reserve_pos_origin_region {x : ℝ} (hx : x ∈ Icc (1 / 50 : ℝ) 4) :
    0 < R₀ x := by
  have hx' : x ∈ Icc ((16 : ℝ) / 800) (((16 + 3184 : ℕ) : ℝ) / 800) := by
    norm_num at *
    exact hx
  obtain ⟨i, hlo, hhi, hcell⟩ := exists_cell_mem_block (by norm_num) (by norm_num) hx'
  exact reserve_pos_of_check
    (CAS.Numerics.of_rangeAll Checks.origin_checked i hlo hhi) hcell

/-- The canonical reserve is strictly positive between `6` and `248/25`. -/
theorem reserve_pos_right_region {x : ℝ} (hx : x ∈ Icc (6 : ℝ) (248 / 25)) :
    0 < R₀ x := by
  have hx' : x ∈ Icc ((4800 : ℝ) / 800) (((4800 + 3136 : ℕ) : ℝ) / 800) := by
    norm_num at *
    exact hx
  obtain ⟨i, hlo, hhi, hcell⟩ := exists_cell_mem_block (by norm_num) (by norm_num) hx'
  exact reserve_pos_of_check
    (CAS.Numerics.of_rangeAll Checks.right_checked i hlo hhi) hcell

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells

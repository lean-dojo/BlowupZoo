/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.OriginRegion
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.Soundness
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.Table

/-!
# Positive canonical reserve through the cutoff transition

The 1,600 transition checks meet the two plateau certificates at four and six.
Together with the normalized origin estimate, they prove reserve positivity
on `(0,248/25]`. Only the right support collar remains outside this region.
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

/-- The canonical reserve is strictly positive from four to six. -/
private theorem reserve_pos_transition {x : ℝ} (hx : x ∈ Icc (4 : ℝ) 6) : 0 < R₀ x := by
  have hx' : x ∈ Icc ((3200 : ℝ) / 800) (((3200 + 1600 : ℕ) : ℝ) / 800) := by
    norm_num at *
    exact hx
  obtain ⟨i, hlo, hhi, hcell⟩ := exists_cell_mem_block (by norm_num) (by norm_num) hx'
  exact Transition.reserve_pos_of_check
    (CAS.Numerics.of_rangeAll Transition.transition_checked i hlo hhi) hcell

/-- The origin estimate and 7,920 cell checks cover everything up to the right collar. -/
theorem reserve_pos_before_right_collar {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) (248 / 25)) : 0 < R₀ x := by
  by_cases h4 : x ≤ 4
  · exact reserve_pos_origin ⟨hx.1, h4⟩
  by_cases h6 : x ≤ 6
  · exact reserve_pos_transition ⟨(lt_of_not_ge h4).le, h6⟩
  · exact reserve_pos_right_region ⟨(lt_of_not_ge h6).le, hx.2⟩

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells

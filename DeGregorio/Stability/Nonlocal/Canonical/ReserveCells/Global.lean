/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right.Certificate
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.TransitionRegion

/-!
# Positive canonical reserve on the full open support

The normalized endpoint estimates close both collars. The intervening closed
cells cover the two plateau regions and the cutoff transition, including
every spline knot.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, the positivity of the reserve `R(ω̄) = -D(ω̄) - A(ω̄) - 0.3` of (4.33).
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

/-- Every point of the explicit right collar belongs to a normalized closed cell. -/
private theorem exists_right_cell {x : ℝ} (hx : x ∈ Ico (248 / 25 : ℝ) 10) :
    ∃ j : Fin 64, (Right.coordinate j).MemReal x := by
  have hblock : x ∈ Icc ((7936 : ℝ) / 800) (((7936 + 64 : ℕ) : ℝ) / 800) := by
    norm_num
    exact ⟨hx.1, hx.2.le⟩
  obtain ⟨i, hi, hi', hcell⟩ :=
    exists_cell_mem_block (base := 7936) (count := 64) (by norm_num) (by norm_num) hblock
  let j : Fin 64 := ⟨i.val - 7936, by omega⟩
  have he : Right.cellIndex j = i := by
    apply Fin.ext
    dsimp [Right.cellIndex, j]
    omega
  refine ⟨j, ?_⟩
  simpa only [Right.coordinate, he, inputs] using hcell

/-- The canonical reserve has a uniform positive floor on the entire right collar. -/
private theorem one_hundredth_lt_reserve_right {x : ℝ} (hx : x ∈ Ico (248 / 25 : ℝ) 10) :
    (1 / 100 : ℝ) < R₀ x := by
  obtain ⟨j, hj⟩ := exists_right_cell hx
  exact Right.one_hundredth_lt_reserve j hj hx.2

/-- The exact canonical profile has strictly positive reserve throughout its open support. -/
theorem reserve_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) : 0 < R₀ x := by
  by_cases hright : x ≤ 248 / 25
  · exact reserve_pos_before_right_collar ⟨hx.1, hright⟩
  · exact lt_trans (by norm_num) (one_hundredth_lt_reserve_right
      ⟨(lt_of_not_ge hright).le, hx.2⟩)

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells

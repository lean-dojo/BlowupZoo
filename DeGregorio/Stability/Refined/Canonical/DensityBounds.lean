/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.DensityChecks
public import DeGregorio.Stability.Refined.Canonical.DensityOrigin
public import DeGregorio.Stability.Refined.Canonical.DensityRight

/-!
# The canonical refined derivative density

The two endpoint collars use regularized quotient formulas. Between them,
7904 closed canonical cells give the density bound, including every spline
knot. All numerical and analytic premises are discharged here.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 8.2, the bound `S₁ < -0.25` of (8.28).
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles Set _root_.DeGregorio.LinearStability Nonlocal.Canonical.ReserveCells

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "D₂" => derivativeDampingCoefficient c₀ u₀ (deriv u₀) ψ (deriv ψ)

/-- The canonical S₁ density satisfies the paper bound on the whole open support. -/
theorem derivativeDensity_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    Refined.derivativeDensity D₂ ψ x ≤ -(1 / 4 : ℝ) * ψ x := by
  by_cases hl : x ≤ (1 / 10 : ℝ)
  · exact DensityOrigin.derivativeDensity_le ⟨hx.1, hl⟩
  by_cases hr : (499 / 50 : ℝ) ≤ x
  · exact DensityRight.derivativeDensity_le ⟨hr, hx.2⟩
  have hblock :
      x ∈ Icc (((80 : ℕ) : ℝ) / 800) (((80 + 7904 : ℕ) : ℝ) / 800) := by
    norm_num
    exact ⟨(lt_of_not_ge hl).le, (lt_of_not_ge hr).le⟩
  obtain ⟨i, hlo, hhi, hcell⟩ :=
    exists_cell_mem_block (base := 80) (count := 7904)
      (by norm_num) (by norm_num) hblock
  exact derivativeDensity_le_of_cell_check i (by omega)
    (derivativeDensityCellCheck_interior i hlo hhi) hx hcell

end DeGregorio.Stability.Refined.Canonical

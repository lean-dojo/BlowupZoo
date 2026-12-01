/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.EndpointBounds
public import DeGregorio.Stability.Refined.Canonical.ReserveBounds
public import DeGregorio.Stability.Refined.Canonical.ReserveChecks
import DeGregorio.Stability.Nonlocal.ProfileDomain

/-!
# Positivity of the canonical refined boundary weight

The regular-panel replay and the endpoint factorizations cover the whole open
interval, including spline knots and the step cutoff. They leave at least half
the vorticity energy weight available for the six refined boundary vectors.
This proves the positivity field of the fixed refined certificate.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 8.2, the bound `S₂ < 7` and the reserve `S₃ = 7.5 - S₂` of (8.29).
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles CAS.Splines Set MeasureTheory
open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "A₀" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)
local notation "W₀" => Refined.boundaryWeight 10 A₀ refinedCoefficientRightDeriv φ

/-- The fixed refined reserve retains half of the canonical vorticity weight. -/
theorem half_energyWeight_le_boundaryWeight {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    (1 / 2) * φ x ≤ W₀ x := by
  by_cases hleft : x < 1 / 800
  · exact half_energyWeight_le_boundaryWeight_origin ⟨hx.1, hleft⟩
  by_cases hright : 3999 / 400 ≤ x
  · exact half_energyWeight_le_boundaryWeight_right ⟨hright, hx.2⟩
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_Ico (by norm_num)
    (show x ∈ Ico (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) from
      ⟨by simpa only [referenceMesh_endpoints.1] using hx.1.le, by
        simpa only [referenceMesh_endpoints.2] using hx.2⟩)
  have hl : (i.val : ℝ) / 800 ≤ x := hi.1
  have hr : x < ((i.val : ℝ) + 1) / 800 := by
    simpa only [referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot,
      Fin.val_succ, Nat.cast_add, Nat.cast_one] using hi.2
  have hlo : 1 ≤ i.val := by
    have h : (0 : ℝ) < (i.val : ℝ) := by linarith
    have h' : 0 < i.val := by exact_mod_cast h
    omega
  have hhi : i.val < 7998 := by
    have h : (i.val : ℝ) < 7998 := by linarith
    exact_mod_cast h
  exact half_energyWeight_le_boundaryWeight_on_regular_panel i
    (all_regular_panels i.val hlo hhi) hx hi

/-- The canonical refined boundary weight is positive throughout the open interval. -/
theorem boundaryWeight_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) : 0 < W₀ x := by
  have hφ : 0 < φ x := EvolvedSpatial.energyWeight_pos hx
  exact (mul_pos (by norm_num) hφ).trans_le (half_energyWeight_le_boundaryWeight hx)

/-- The positivity condition required by the fixed refined certificate. -/
theorem ae_boundaryWeight_pos : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 10), 0 < W₀ x :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ boundaryWeight_pos hx

end DeGregorio.Stability.Refined.Canonical

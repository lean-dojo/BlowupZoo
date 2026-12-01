/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.EnergyWeights.Comparison

/-!
# Comparison interpolation on the coarse profile mesh

Fifty fine comparison panels make one paper panel. Bounds on all weighted
curvature values in that closed paper panel therefore bound its interpolant.
Only affine convexity is used; monotonicity of the nodal data is unnecessary.
-/

@[expose] public noncomputable section

namespace DeGregorio.Stability.Refined.Canonical.Margins

open Set CAS.Splines Profiles
open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀

/-- The interpolant has its prescribed value at every comparison node. -/
private theorem coefficient_at_knot {j : ℕ} (hj : j ≤ 360000) :
    Comparison.coefficient (Comparison.knot j) = Comparison.nodalValue j := by
  rcases lt_or_eq_of_le hj with hj | rfl
  · rw [Comparison.coefficient_eq_panel hj
      ⟨le_rfl, Comparison.strictMono_knot.monotone (Nat.le_succ j)⟩]
    simp
  · exact clampedLinear_eq_right Comparison.strictMono_knot Comparison.nodalValue
      360000 le_rfl

/-- A common interval for a contiguous block of nodes also contains its interpolant. -/
private theorem coefficient_mem_of_nodes {a b : ℕ} (hb : b ≤ 360000) {l u x : ℝ}
    (hx : x ∈ Icc (Comparison.knot a) (Comparison.knot b))
    (hnode : ∀ j ∈ Icc a b, Comparison.nodalValue j ∈ Icc l u) :
    Comparison.coefficient x ∈ Icc l u := by
  have hab : a ≤ b := Comparison.strictMono_knot.le_iff_le.mp (hx.1.trans hx.2)
  rcases lt_or_eq_of_le hx.2 with hxb | rfl
  · obtain ⟨j, hj, hp⟩ := exists_mem_interpolation_panel
      (a := Comparison.knot) (n := b)
      ⟨(Comparison.strictMono_knot.monotone (Nat.zero_le a)).trans hx.1, hxb⟩
    have haj : a ≤ j := by
      by_contra h
      have hja : j + 1 ≤ a := by omega
      exact (not_lt_of_ge
        ((Comparison.strictMono_knot.monotone hja).trans hx.1)) hp.2
    have h := Comparison.coefficient_enclosure_of_nodal (hj.trans_le hb)
      ⟨hp.1, hp.2.le⟩ (hnode j ⟨haj, hj.le⟩)
      (hnode (j + 1) ⟨haj.trans (Nat.le_succ j), hj⟩)
    simpa only [sub_self, mul_zero, zero_mul, add_zero] using h
  · rw [coefficient_at_knot hb]
    exact hnode b ⟨hab, le_rfl⟩

/-- The left coarse endpoint is a fine node after the comparison clamp. -/
private theorem panelLeft_eq_comparison_knot (i : Fin 8000) (hi : 400 ≤ i.val) :
    referenceMesh.panelLeft i = Comparison.knot (50 * (i.val - 400)) := by
  simp only [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.knot,
    Fin.val_castSucc, Comparison.knot, Nat.cast_mul, Nat.cast_sub hi, Nat.cast_ofNat]
  cas

/-- Advancing fifty fine intervals gives the next coarse endpoint. -/
private theorem panelRight_eq_comparison_knot (i : Fin 8000) (hi : 400 ≤ i.val) :
    referenceMesh.panelRight i = Comparison.knot (50 * (i.val - 400) + 50) := by
  simp only [referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot,
    Fin.val_succ, Comparison.knot, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hi,
    Nat.cast_ofNat, Nat.cast_one]
  cas

/-- A weighted-curvature bound on a closed coarse cell bounds the comparison function. -/
theorem coefficient_mem_of_weighted_curvature (i : Fin 8000)
    (hi : 400 ≤ i.val) (hi' : i.val < 7600) {l u x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))
    (hcurv : ∀ y ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i),
      deriv (deriv u₀) y * ψ y ∈ Icc l u) :
    Comparison.coefficient x ∈ Icc l u := by
  rw [panelLeft_eq_comparison_knot i hi, panelRight_eq_comparison_knot i hi] at hx
  apply coefficient_mem_of_nodes (by omega : 50 * (i.val - 400) + 50 ≤ 360000) hx
  intro j hj
  apply hcurv
  rw [panelLeft_eq_comparison_knot i hi, panelRight_eq_comparison_knot i hi]
  exact ⟨Comparison.strictMono_knot.monotone hj.1,
    Comparison.strictMono_knot.monotone hj.2⟩

end DeGregorio.Stability.Refined.Canonical.Margins

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.CurvatureDerivative
public import DeGregorio.Stability.Nonlocal.Canonical.Curvature.InteriorCells

/-!
# From coarse curvature signs to every fine comparison slope

The function sampled by K is continuous across coarse spline knots. Its
derivative is only needed in each open coarse panel. Each of the 360000 fine
comparison intervals lies in one of the 7200 closed coarse panels, so the
mean value theorem transfers those continuum signs to all nodal differences.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open PDE.Analysis CAS.Splines Profiles Set
open _root_.DeGregorio.LinearStability
open Nonlocal.Canonical.Curvature (referencePanel_ne_knot)

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀

/-- The logarithmic derivative of the canonical derivative-energy weight. -/
def curvatureWeightLogDeriv (x : ℝ) : ℝ :=
  deriv f₀ x / (-f₀ x) - (100 + x ^ 2) / (x * (100 - x ^ 2))

/-- The derivative of the sampled weighted curvature, with the positive weight removed. -/
def weightedCurvatureFactor (x : ℝ) : ℝ :=
  curvatureDerivFormula x + curvatureFormula x * curvatureWeightLogDeriv x

/-- The rational factor is the logarithmic derivative, throughout the support. -/
private theorem deriv_weight_eq_mul_curvatureWeightLogDeriv {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 10) :
    deriv ψ x = ψ x * curvatureWeightLogDeriv x := by
  have hf := (interpolatedProfile_exactSlopes_neg hx).ne
  have hx0 := hx.1.ne'
  have hgap : 100 - x ^ 2 ≠ 0 := ne_of_gt (by nlinarith [hx.1, hx.2])
  rw [deriv_derivativeEnergyWeight_exactSlopes hx]
  unfold derivativeEnergyWeight curvatureWeightLogDeriv
  cas

/-- Positivity of the factor gives the derivative sign inside any coarse panel. -/
private theorem weighted_curvature_monotoneOn_panel (i : Fin 8000)
    (hi : 400 ≤ i.val) (hi' : i.val < 7600)
    (hfactor : ∀ x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i),
      0 ≤ weightedCurvatureFactor x) :
    MonotoneOn (fun x ↦ deriv (deriv u₀) x * ψ x)
      (Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) := by
  have hsubset : Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) ⊆ Ioo (0 : ℝ) 10 := by
    intro x hx
    have hl : (400 : ℝ) ≤ i.val := by exact_mod_cast hi
    have hr : (i.val : ℝ) + 1 ≤ 7600 := by exact_mod_cast (show i.val + 1 ≤ 7600 by omega)
    change (i.val : ℝ) / 800 ≤ x ∧ x ≤ ((i.val + 1 : ℕ) : ℝ) / 800 at hx
    push_cast at hx
    constructor <;> linarith [hx.1, hx.2]
  have hw : ContinuousOn ψ (Ioo (0 : ℝ) 10) := by
    intro x hx
    exact (hasDerivAt_derivativeEnergyWeight_exactSlopes hx).continuousAt.continuousWithinAt
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    ((continuousOn_velocity_curvature.mul hw).mono hsubset)
    (f' := fun x ↦ ψ x * weightedCurvatureFactor x)
  · intro x hx
    rw [interior_Icc] at hx
    have hs := hsubset ⟨hx.1.le, hx.2.le⟩
    have h := hasDerivAt_weighted_curvature_of_ne_knots hs (referencePanel_ne_knot i hx)
    rw [deriv_weight_eq_mul_curvatureWeightLogDeriv hs] at h
    convert h.hasDerivWithinAt using 1
    unfold weightedCurvatureFactor
    ring
  · intro x hx
    rw [interior_Icc] at hx
    have hs := hsubset ⟨hx.1.le, hx.2.le⟩
    exact mul_nonneg (derivativeEnergyWeight_pos hs
      (interpolatedProfile_exactSlopes_neg hs)).le (hfactor x hx)

/-- All fine nodes are ordered once the factor signs hold on the coarse panels. -/
theorem nodal_mono_of_coarse_factors
    (hfactor : ∀ i : Fin 8000, 400 ≤ i.val → i.val < 7600 →
      ∀ x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i),
        0 ≤ weightedCurvatureFactor x) :
    ∀ i < 360000, Comparison.nodalValue i ≤ Comparison.nodalValue (i + 1) := by
  intro i hi
  let j : Fin 8000 := ⟨400 + i / 50, by omega⟩
  have hj : 400 ≤ j.val := by dsimp [j]; omega
  have hj' : j.val < 7600 := by dsimp [j]; omega
  have hn (k : ℕ) (hk : i ≤ k) (hk' : k ≤ i + 1) :
      Comparison.knot k ∈ Icc (referenceMesh.panelLeft j) (referenceMesh.panelRight j) := by
    have hlo : 50 * (i / 50) ≤ k := by omega
    have hhi : k ≤ 50 * (i / 50 + 1) := by omega
    have hlo' : 50 * ((i / 50 : ℕ) : ℝ) ≤ k := by exact_mod_cast hlo
    have hhi' : (k : ℝ) ≤ 50 * (((i / 50 : ℕ) : ℝ) + 1) := by exact_mod_cast hhi
    change (j.val : ℝ) / 800 ≤ 1 / 2 + (k : ℝ) / 40000 ∧
      1 / 2 + (k : ℝ) / 40000 ≤ ((j.val + 1 : ℕ) : ℝ) / 800
    dsimp only [j]
    push_cast
    constructor <;> linarith
  exact weighted_curvature_monotoneOn_panel j hj hj' (hfactor j hj hj')
    (hn i le_rfl (by omega)) (hn (i + 1) (by omega) le_rfl)
    (Comparison.strictMono_knot.monotone (by omega))

end DeGregorio.Stability.Refined.Canonical

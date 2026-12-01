/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.AdjointRemainderAzimuthalParts
public import NavierStokes.Unforced.CellReduction.AdjointEntryDefs

/-!
# The three complex components of a vector and the linear maps that select them

A vector `x` of `ℝ³` has the complex components `x₀ + i x₁` (its horizontal part), `x₀ - i x₁` and
`x₂`, and a linear map of `ℝ³` moves each of them into the horizontal part.
`Breakdown.AdjointDefect.AzimuthalParts.Internal.componentMap` sends `x` to `(x₀, x₁, 0)`,
`(x₀, -x₁, 0)` or `(x₂, 0, 0)`, so that the horizontal part of `componentMap c ∘ W` is the complex
component `c` of `W`. With the weights `w = 1/2, 1/2, 1`, `⟨x, r⟩ = Σ_c w_c Re (conj(x_c) r_c)`.
`NavierStokes.Unforced.CellReduction.AdjointRemainderAzimuthalSliceBound` uses these maps.

## Motivation

An azimuthal remainder is given through the complex components `x₀ + i x₁`, `x₀ - i x₁` and
`x₂` of its values, while the mode inequality is stated for the horizontal part `x₀ + i x₁` of
a field. This module supplies linear maps that move each component into the horizontal part,
and the identities that recombine the three components. It serves the cell chain, in the step
from a cell system to an extended certificate (question `unforced`).

## The idea

`componentMap c` is the linear map of `ℝ³` that sends `x` to `(x₀, x₁, 0)`, `(x₀, -x₁, 0)` or
`(x₂, 0, 0)` for `c = 0, 1, 2`. The horizontal part of `componentMap c ∘ W` is the complex
component `c` of `W`. With the weights `1/2, 1/2, 1`, the weighted sum of
`|componentMap c x|²` is `|x|²`, the weighted sum of the square sums of `componentMap c ∘ M`
is the square sum of the matrix `M`, and `⟨x, r⟩ = Σ_c w_c Re (conj(x_c) r_c)`. A weak gradient
composed with a continuous linear map is the weak gradient of the composed field.

## Main results

* **definition** `Breakdown.AdjointDefect.AzimuthalParts.Internal.componentMap`: the linear map
  described above.
* **general lemma** `Breakdown.AdjointDefect.AzimuthalParts.Internal.componentMap_coords`,
  `Breakdown.AdjointDefect.AzimuthalParts.Internal.horizontal_componentMap`,
  `Breakdown.AdjointDefect.AzimuthalParts.Internal.componentMap_norm_sq`: the coordinates of
  `componentMap c x`, its horizontal part, and `|componentMap c x|² = |x_c|²`.
* **general lemma** `Breakdown.AdjointDefect.AzimuthalParts.Internal.weighted_squareSum`,
  `Breakdown.AdjointDefect.AzimuthalParts.Internal.inner_components`: the two recombination
  identities for matrices and for inner products.
* **general lemma** `Breakdown.AdjointDefect.AzimuthalParts.Internal.weakGradient_comp`: if `D` is
  the weak gradient of `V`, then `L ∘ D` is the weak gradient of `L ∘ V` for a continuous linear map
  `L` of `ℝ³`.
* **general lemma** `Breakdown.AdjointDefect.AzimuthalParts.Internal.ringPoint_rotation`: the
  rotation by `θ` about the axis sends the point with cylindrical coordinates `(ρ, 0, z)` to the
  point with coordinates `(ρ, θ, z)`.

and 2 further lemmas.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.AdjointRemainderAzimuthalParts` and
`NavierStokes.Unforced.CellReduction.AdjointEntryDefs`. The complex components and their
weights are `Breakdown.AdjointDefect.complexComponent` and
`Breakdown.AdjointDefect.componentWeight` of `NavierStokes.Unforced.CertCell.StatementDefs`.
`NavierStokes.Unforced.CellReduction.AdjointRemainderAzimuthalSlice` and
`NavierStokes.Unforced.CellReduction.AdjointRemainderAzimuthalSliceBound` use the results.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ENNReal ContDiff
open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown

namespace AdjointDefect

namespace AzimuthalParts

namespace Internal

open CellCert.Reduction

/-- The linear map of `ℝ³` that sends `x` to `(x₀, x₁, 0)`, `(x₀, -x₁, 0)` or `(x₂, 0, 0)` for
`c = 0, 1, 2`. The horizontal part of `componentMap c x` is the complex component `c` of `x`, that
is `x₀ + i x₁`, `x₀ - i x₁` or `x₂`. -/
def componentMap (c : Fin 3) : Space →L[ℝ] Space :=
  if c = 0 then
    (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).smulRight (unitVector 0)
      + (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).smulRight (unitVector 1)
  else if c = 1 then
    (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).smulRight (unitVector 0)
      - (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).smulRight (unitVector 1)
  else (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).smulRight (unitVector 0)

theorem componentMap_coords (c : Fin 3) (x : Space) :
    (componentMap c x) 0 = (if c = 2 then x 2 else x 0) ∧
      (componentMap c x) 1 = (if c = 0 then x 1 else if c = 1 then -x 1 else 0) ∧
      (componentMap c x) 2 = 0 := by
  fin_cases c <;> simp [componentMap, unitVector]

theorem horizontal_componentMap (c : Fin 3) (W : Space → Space) :
    horizontalPart (fun y => componentMap c (W y)) = fun y => complexComponent c (W y) := by
  funext y
  obtain ⟨h0, h1, -⟩ := componentMap_coords c (W y)
  simp only [horizontalPart, h0, h1]
  fin_cases c <;> simp [complexComponent] <;> ring

theorem componentMap_norm_sq (c : Fin 3) (x : Space) :
    ‖componentMap c x‖ ^ 2 = ‖complexComponent c x‖ ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := componentMap_coords c x
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h0, h1, h2, Complex.sq_norm]
  fin_cases c <;> simp [complexComponent, Complex.normSq_apply] <;> ring

theorem weighted_norm_sq (x : Space) :
    ∑ c : Fin 3, componentWeight c * ‖componentMap c x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [componentMap_norm_sq]
  simp [complexComponent, componentWeight, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem weighted_squareSum (M : Space →L[ℝ] Space) :
    ∑ c : Fin 3, componentWeight c * matSq ((componentMap c).comp M) = matSq M := by
  unfold matSq
  simp only [ContinuousLinearMap.comp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => weighted_norm_sq _

theorem inner_components (x r : Space) :
    inner ℝ x r = ∑ c : Fin 3, componentWeight c *
      (starRingEnd ℂ (complexComponent c x) * complexComponent c r).re := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, complexComponent, componentWeight, Complex.mul_re]
  ring

/-- If `D` is the weak gradient of `V`, then `L ∘ D` is the weak gradient of `L ∘ V` for a
continuous linear map `L` of `ℝ³`. -/
theorem weakGradient_comp (L : Space →L[ℝ] Space) {V : Space → Space}
    {D : Space → (Space →L[ℝ] Space)} (h : IsWeakGradient V D) :
    IsWeakGradient (fun y => L (V y)) (fun y => L.comp (D y)) := by
  obtain ⟨hV, hD, hI⟩ := h
  refine ⟨locallyIntegrable_clm L hV, locallyIntegrable_clm (ContinuousLinearMap.compL ℝ Space Space Space L) hD,
    fun φ hφ i => ?_⟩
  have hDi : LocallyIntegrable (fun y => D y (unitVector i)) volume :=
    locallyIntegrable_clm (ContinuousLinearMap.apply ℝ Space (unitVector i)) hD
  have i1 : Integrable (fun y => φ y • D y (unitVector i)) volume :=
    hDi.integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2
  have hdφ : Continuous (fun y => fderiv ℝ φ y (unitVector i)) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsφ : HasCompactSupport (fun y => fderiv ℝ φ y (unitVector i)) :=
    (hφ.2.fderiv ℝ).comp_left (g := fun M : Space →L[ℝ] ℝ => M (unitVector i)) (by simp)
  have i2 : Integrable (fun y => fderiv ℝ φ y (unitVector i) • V y) volume :=
    hV.integrable_smul_left_of_hasCompactSupport hdφ hsφ
  have e1 : (fun y => φ y • (L.comp (D y)) (unitVector i)) = fun y => L (φ y • D y (unitVector i)) := by
    funext y
    simp
  have e2 : (fun y => fderiv ℝ φ y (unitVector i) • L (V y)) = fun y => L (fderiv ℝ φ y (unitVector i) • V y) := by
    funext y
    simp
  rw [e1, e2, L.integral_comp_comm i1, L.integral_comp_comm i2, hI φ hφ i, map_neg]

/-- The rotation by `θ` about the axis sends the point with cylindrical coordinates `(ρ, 0, z)` to
the point with coordinates `(ρ, θ, z)`. -/
theorem ringPoint_rotation (ρ θ z : ℝ) : axisRotation θ (ringPoint ρ 0 z) = ringPoint ρ θ z := by
  ext i
  fin_cases i <;> simp [axisRotation, ringPoint, unitVector] <;> ring

end Internal

end AzimuthalParts

end AdjointDefect

end Breakdown

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Energy

/-!
# The gap weight `g₁` and the Hölder conversion (5.26) of the energy `E₁`

## Motivation

How does the energy `E₁` control the `C^{1/2}` seminorms of `ω₁ ψ₁` in `x₁` and in `x₂` on the
upper half-plane, as Part I (5.26) states? (step 4 of the outline, the bootstrap: the velocity is
bounded through these seminorms; question `bb-steps`)

## The idea

The energy `E₁` of (5.25) contains the Hölder seminorm of `ω₁ ψ₁` with the gap weight
`g₁ = holderGap 0` on the quadrant and the axis term `√2 ‖ω₁ φ₄‖`, both divided by `τ₁`. For
`ω₁` odd in `x₁` it controls the directional seminorms of `ω₁ ψ₁` on the whole upper half-plane:
`[ω₁ ψ₁]_{C_x^{1/2}(ℝ²₊)} ≤ τ₁ E₁` and `g₁(0, 1) [ω₁ ψ₁]_{C_y^{1/2}(ℝ²₊)} ≤ τ₁ E₁`. The first uses
the odd reflection with constant `√2` against the axis term `√2 ‖ω₁ φ₄‖`, the second the
homogeneity of `g₁`. The weight `ψ₁` is radial, so `ω₁ ψ₁` is odd in `x₁` when `ω₁` is.

For the gap weight `g₁` of Part I (C.1b), with `q₁ = (0.12, 0.01, 0.25)`,
`g₁(0, 1) = 1.025 / (√0.12 + 0.25)`, and the ratio `τ = g₁(1, 0) / g₁(0, 1)` is the parameter of
Lemmas 3.4 and 3.5 of Part I. The paper prints `τ = g₁(0, 1) / g₁(1, 0) ≈ 0.582`; the value
`0.582` is that of the inverse quotient `g₁(1, 0) / g₁(0, 1) = (√0.12 + 0.25) / 1.025`.

## Main results

* `holderGapCoeff_pos`: the gap parameters of (C.1b) are positive (all `i`, `j`).
* `holderGap_nonneg`, `holderGap_pos`: `gᵢ ≥ 0`, and `gᵢ > 0` off the origin (all `i`).
* `holderWeight_one_eq_two`: `ψ₂ = ψ₃` (Part I (C.1a)).
* `quadrant_eq`, `holderWeight_coordinateReflection`: the quadrant is the upper half-plane
  intersected with `{x₁ > 0}`, and the weights `ψᵢ` are even in `x₁`.
* `directionalSeminorm_zero_le_energy₁`, `ofReal_mul_directionalSeminorm_one_le_energy₁`: the
  conversion (5.26) in `x₁` and in `x₂` (all states with `ω₁` odd in `x₁`).

## Relations

The weights are defined in `Interfaces/Weights.lean` and the energy in `Interfaces/Energy.lean`.
The two conversions are `directionalSeminorm_upperHalfPlane_le` and
`ofReal_mul_directionalSeminorm_upperHalfPlane_le` of `Analysis/AnisotropicWeight.lean` for the
parameters of `g₁`, with the definition of `E₁`.

`Analysis/EnergyControl.lean` uses the two conversions to bound the control of the velocity
tables by `E₁` (`velocityControl_le_max_energy₁`). The positivity lemmas are used by the modules
on the Hölder components (`Stability/HolderLinear.lean`, `Stability/HolderLargeDistance.lean`,
`Stability/HolderEstimate.lean`, `Stability/BudgetNonneg.lean`) and by modules of
`EulerBlowup/Boundary/Stability/`. `Stability/HolderLinear.lean` and
`Stability/NonlinearHolderBounds.lean` use `holderWeight_one_eq_two`.

## What stays open

Nothing is assumed. No enclosure of the value of `τ` is proved in this module.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (5.25), (5.26), (C.1b), Lemmas 3.4
  and 3.5.
-/

@[expose] public section

noncomputable section

open Set PDE.Common
open scoped ENNReal NNReal

namespace Boussinesq.BoundaryBlowup

/-- The gap parameters of (C.1b) are positive. Every fact about the anisotropic weights asks for
it. Proof: by cases, from the decimal values. -/
theorem holderGapCoeff_pos (i j : Fin 3) : 0 < (holderGapCoeff i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> norm_num [holderGapCoeff]

/-- The gap weights are nonnegative. Proof: `anisotropicWeight_nonneg` with the positive parameters
of (C.1b). -/
theorem holderGap_nonneg (i : Fin 3) (h : ℝ^2) : 0 ≤ holderGap i h :=
  anisotropicWeight_nonneg (fun j ↦ holderGapCoeff_pos i j) h

/-- The gap weights are positive off the origin. Proof: `anisotropicWeight_pos` with the positive
parameters of (C.1b). -/
theorem holderGap_pos (i : Fin 3) {h : ℝ^2} (hh : h ≠ 0) : 0 < holderGap i h :=
  anisotropicWeight_pos (fun j ↦ holderGapCoeff_pos i j) hh

/-- `ψ₂ = ψ₃`: the Hölder weights of `η` and `ξ` coincide (Part I (C.1a)). The Hölder estimates
of `η₁` and `ξ₁` share their weight through it. Proof: the coefficients and exponents agree. -/
theorem holderWeight_one_eq_two : holderWeight 1 = holderWeight 2 := by
  funext x
  simp [holderWeight, holderWeightCoeff, holderWeightExponent]

/-- The open quadrant is the upper half-plane intersected with `{x₁ > 0}`. Proof: both sets are
given by the two conditions `x₁ > 0` and `x₂ > 0`. -/
theorem quadrant_eq : quadrant = coordinateUpperHalfSpace 1 ∩ {x | 0 < x 0} := by
  ext x
  simp only [quadrant, coordinateUpperHalfSpace, mem_inter_iff, mem_ofPred_eq]
  exact and_comm

/-- The weight `ψ₁` is even in `x₁`: it depends on `|x|` only. Proof: the reflection in `x₁`
preserves the norm. -/
theorem holderWeight_coordinateReflection (i : Fin 3) (x : ℝ^2) :
    holderWeight i (coordinateReflection 0 x) = holderWeight i x := by
  simp only [holderWeight, coordinateReflection,
    (coordinateReflectionLinearIsometryEquiv (0 : Fin 2)).norm_map]

variable {W₁ : PerturbationState}

/-- The axis term of `E₁` is the supremum of `|ω₁ ψ₁| |x₁|^{-1/2}` over the quadrant. -/
private theorem weightedNorm_axisWeight (W₁ : PerturbationState) :
    weightedNorm W₁.omega axisWeight =
      ⨆ x ∈ quadrant, ‖W₁.omega x * holderWeight 0 x‖ₑ / ‖x 0‖ₑ ^ (1 / 2 : ℝ) := by
  rw [weightedNorm, supNormOn]
  refine iSup_congr fun x => iSup_congr fun hx => ?_
  have hx0 : 0 < x 0 := hx.1
  rw [axisWeight, ← mul_assoc, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
    Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (abs_pos.2 hx0.ne') _), abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (abs_pos.2 hx0.ne') _), Real.rpow_neg (abs_nonneg _)]
  simp only [div_eq_mul_inv]

/-- The bound `max([ω₁ ψ₁]_{C_g₁(ℝ²₊₊)}, √2 ‖ω₁ φ₄‖) ≤ τ₁ E₁` contained in the definition (5.25). -/
private theorem max_le_energy₁ (W₁ : PerturbationState) :
    max (weightedHolder 0 W₁.omega) (ENNReal.ofReal √2 * weightedNorm W₁.omega axisWeight) ≤
      ENNReal.ofReal holderCoupling * energy₁ W₁ := by
  have hτ : (0 : ℝ) < holderCoupling := by norm_num [holderCoupling]
  calc max (weightedHolder 0 W₁.omega) (ENNReal.ofReal √2 * weightedNorm W₁.omega axisWeight)
      = ENNReal.ofReal holderCoupling * (ENNReal.ofReal (1 / holderCoupling) *
          max (weightedHolder 0 W₁.omega)
            (ENNReal.ofReal √2 * weightedNorm W₁.omega axisWeight)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hτ.le, mul_one_div_cancel hτ.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal holderCoupling * energy₁ W₁ :=
        mul_le_mul' le_rfl (le_max_right _ _)

/-- The odd reflection of `ω₁ ψ₁`. -/
private theorem odd_mul_holderWeight (hω : IsOddUnderCoordinateReflection 0 W₁.omega) :
    IsOddUnderCoordinateReflection 0 fun x => W₁.omega x * holderWeight 0 x := fun x => by
  simp only [hω x, holderWeight_coordinateReflection, neg_mul]

/-- The conversion (5.26) of Chen and Hou in the `x₁` direction:
`[ω₁ ψ₁]_{C_x^{1/2}(ℝ²₊)} ≤ τ₁ E₁` for `ω₁` odd in `x₁`. The control of the velocity tables is
stated with this seminorm. Proof: `directionalSeminorm_upperHalfPlane_le` for the odd function
`ω₁ ψ₁` bounds it by the larger of `[ω₁ ψ₁]_{g₁}` on the quadrant and `√2 ‖ω₁ φ₄‖`, and both are
at most `τ₁ E₁` by the definition (5.25). -/
theorem directionalSeminorm_zero_le_energy₁ (hω : IsOddUnderCoordinateReflection 0 W₁.omega) :
    HolderSpace.directionalSeminorm 0 (1 / 2) upperHalfPlane
        (fun x => W₁.omega x * holderWeight 0 x) ≤
      ENNReal.ofReal holderCoupling * energy₁ W₁ := by
  have h := directionalSeminorm_upperHalfPlane_le (fun j => holderGapCoeff_pos 0 j)
    (odd_mul_holderWeight hω)
  rw [← quadrant_eq] at h
  rw [← weightedNorm_axisWeight] at h
  exact h.trans (max_le_energy₁ W₁)

/-- The conversion (5.26) of Chen and Hou in the `x₂` direction:
`g₁(0, 1) [ω₁ ψ₁]_{C_y^{1/2}(ℝ²₊)} ≤ τ₁ E₁` for `ω₁` odd in `x₁`. Proof:
`ofReal_mul_directionalSeminorm_upperHalfPlane_le` bounds the left side by `[ω₁ ψ₁]_{g₁}` on the
quadrant, which is at most `τ₁ E₁` by the definition (5.25). -/
theorem ofReal_mul_directionalSeminorm_one_le_energy₁
    (hω : IsOddUnderCoordinateReflection 0 W₁.omega) :
    ENNReal.ofReal (holderGap 0 (EuclideanSpace.single 1 1)) *
        HolderSpace.directionalSeminorm 1 (1 / 2) upperHalfPlane
          (fun x => W₁.omega x * holderWeight 0 x) ≤
      ENNReal.ofReal holderCoupling * energy₁ W₁ := by
  have h := ofReal_mul_directionalSeminorm_upperHalfPlane_le
    (q := fun j => (holderGapCoeff 0 j : ℝ)) (odd_mul_holderWeight hω)
  rw [← quadrant_eq] at h
  exact h.trans ((le_max_left _ _).trans (max_le_energy₁ W₁))

end Boussinesq.BoundaryBlowup

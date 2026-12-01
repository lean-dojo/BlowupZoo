/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeDefs
public import PDE.Analysis.Calculus.ContDiff

/-!
# The factor `(1 - x²)² e^{ikθ}` is three times continuously differentiable off the origin

The phase `e^{ikθ}` of the angle about the axis has no limit on the axis, so key vectors carry it
with the factor `axisFactor x = (1 - x²)²`, `x = y₂/|y|`, which vanishes there.
`Breakdown.CertCell.GivenShape.angularFactor_contDiffOn` shows that for every integer `k` the
product is three times continuously differentiable on `ℝ³` without the origin. For `k ≥ 0` the proof
reduces it to the function `|z|⁴ (z/|z|)^k` of `z = y₀ + i y₁`, which
`PDE.Analysis.contDiff_three_norm_pow_four_smul_pow` covers.
`Breakdown.CertCell.GivenShape.typeOneKeySmooth_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` uses it away from the origin.

## Motivation

A key vector of a label that is not axisymmetric carries the factor `e^{ikθ}` of the angle
about the axis, which has no limit on the axis. Its components are multiplied by
`axisFactor x = (1 - x²)²`, with `x = y₂/|y|`, which vanishes on the axis. This module proves
that the product is three times continuously differentiable on `ℝ³` without the origin. It
serves the smoothness of the fields defined from shape data, in the cell layer (question
`unforced`).

## The idea

Put `z = y₀ + i y₁`. Then `1 - x² = |z|²/|y|²`, so for `m ≥ 0` the product is
`|y|⁻⁴ · |z|⁴ (z/|z|)^m`; for a negative index it is the conjugate of the product for the
opposite index. The function `z ↦ |z|⁴ (z/|z|)^m` on the plane is smooth off zero, vanishes
at zero and is positively homogeneous of degree four. A general lemma covers it: on a
finite dimensional space, a function that is `n` times continuously differentiable off the
origin, vanishes at the origin and is positively homogeneous of degree `n + 1` is `n` times
continuously differentiable everywhere. Indeed its derivative of order `a` is homogeneous
of degree `n + 1 - a`, hence bounded by `C |x|^(n + 1 - a)`, and an induction on `n` shows
that each derivative extends to the origin by zero.

## Main results

* **general lemma** `Breakdown.CertCell.GivenShape.angularFactor_contDiffOn`: for every integer `k`
  the function `y ↦ axisFactor (heightRatio y) * e^{i k · pointAngle y}` is three times
  continuously differentiable on the complement of the origin of `ℝ³`.
* **general lemma** `Breakdown.CertCell.GivenShape.angularFactor_contDiffAt`: the same at each point
  `y ≠ 0`.

There are 3 further public declarations.

## Relations

`axisFactor` and `pointAngle` are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`; the module imports
`NavierStokes.Unforced.CertCell.ShapeDefs`. The result at a point is used by
`NavierStokes.Unforced.CertCell.ShapeTypeOneDecay`, the result on the complement of the
origin by `NavierStokes.Unforced.CertCell.CellLayerJunctions`, and the lemmas on
homogeneous functions by `NavierStokes.Unforced.CellReduction.PotScalarOff`.

The module uses the shared lemmas `PDE.Analysis.contDiff_of_homogeneous`,
`PDE.Analysis.norm_iteratedFDeriv_le_of_homogeneous`,
`PDE.Analysis.contDiff_of_iteratedFDeriv_le_norm_pow` and
`PDE.Analysis.contDiff_three_norm_pow_four_smul_pow` of `PDE.Analysis.Calculus.ContDiff`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff Topology
open Filter Asymptotics

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

open CellCert.GivenFields (heightRatio)

namespace Internal

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem planeCoord_contDiff :
    ContDiff ℝ 3 (fun y : Space => ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I) := by
  have h0 : ContDiff ℝ 3 (fun y : Space => y 0) := contDiff_euclidean.1 contDiff_id 0
  have h1 : ContDiff ℝ 3 (fun y : Space => y 1) := contDiff_euclidean.1 contDiff_id 1
  exact (Complex.ofRealCLM.contDiff.comp h0).add
    ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)

theorem angularFactor_eq (m : ℕ) (y : Space) (hy : y ≠ 0) :
    axisFactor (heightRatio y) * Complex.exp (((((m : ℤ) : ℝ) * pointAngle y : ℝ) : ℂ) * Complex.I) =
      (‖y‖ ^ 4)⁻¹ • ((‖((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I‖ ^ 4) •
        (‖((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I‖⁻¹ •
          (((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I)) ^ m) := by
  set ζ : ℂ := ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I with hζ
  have hr0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have hr2 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hρ2 : ‖ζ‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [Complex.sq_norm, hζ, Complex.normSq_add_mul_I]
  have hq1 : 1 - (y 2 / ‖y‖) ^ 2 = ‖ζ‖ ^ 2 / ‖y‖ ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hr0), sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hr0),
      one_mul, hρ2, hr2]
    ring
  have hq : axisFactor (heightRatio y) = (((‖y‖ ^ 4)⁻¹ * ‖ζ‖ ^ 4 : ℝ) : ℂ) := by
    unfold axisFactor heightRatio
    rw [hq1]
    congr 1
    ring
  have hφ : pointAngle y = Complex.arg ζ := rfl
  rw [hq, hφ]
  by_cases hz : ζ = 0
  · rw [hz]
    simp
  · have hexp : Complex.exp (((((m : ℤ) : ℝ) * Complex.arg ζ : ℝ) : ℂ) * Complex.I) =
        (‖ζ‖⁻¹ • ζ) ^ m := by
      have h1 : (((((m : ℤ) : ℝ) * Complex.arg ζ : ℝ) : ℂ) * Complex.I) =
          (m : ℂ) * ((Complex.arg ζ : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [h1, Complex.exp_nat_mul]
      congr 1
      have h2 := Complex.norm_mul_exp_arg_mul_I ζ
      have hn : (‖ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
      rw [Complex.real_smul]
      push_cast
      rw [eq_inv_mul_iff_mul_eq₀ hn, h2]
    rw [hexp]
    simp only [Complex.real_smul]
    push_cast
    ring

end Internal

/-- For every integer `k`, `y ↦ axisFactor (heightRatio y) * e^{i k · pointAngle y}` is three times
continuously differentiable at each point `y ≠ 0` of `ℝ³`. -/
theorem angularFactor_contDiffAt (k : ℤ) {y : Space} (hy : y ≠ 0) :
    ContDiffAt ℝ 3 (fun y : Space =>
      axisFactor (heightRatio y) * Complex.exp ((((k : ℝ) * pointAngle y : ℝ) : ℂ) * Complex.I)) y := by
  have hnat : ∀ m : ℕ, ContDiffAt ℝ 3 (fun y : Space =>
      axisFactor (heightRatio y) * Complex.exp (((((m : ℤ) : ℝ) * pointAngle y : ℝ) : ℂ) * Complex.I)) y := by
    intro m
    have hG := (contDiff_three_norm_pow_four_smul_pow m).comp Internal.planeCoord_contDiff
    have hF : ContDiffAt ℝ 3 (fun y : Space => (‖y‖ ^ 4)⁻¹ •
        ((fun z : ℂ => (‖z‖ ^ 4) • (‖z‖⁻¹ • z) ^ m) ∘
          (fun y : Space => ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I)) y) y :=
      (((contDiffAt_norm ℝ hy).pow 4).inv (pow_ne_zero 4 (norm_ne_zero_iff.2 hy))).smul hG.contDiffAt
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    exact Internal.angularFactor_eq m z hz
  cases k with
  | ofNat m => exact hnat m
  | negSucc m =>
    have h := ((Complex.conjLIE.toContinuousLinearEquiv : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffAt
      y (hnat (m + 1))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, Complex.conjLIE_apply, map_mul]
    rw [← Complex.exp_conj]
    unfold axisFactor
    rw [Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 2
    push_cast
    ring

/-- For every integer `k`, `y ↦ axisFactor (heightRatio y) * e^{i k · pointAngle y}` is three times
continuously differentiable on `ℝ³` without the origin. -/
theorem angularFactor_contDiffOn (k : ℤ) :
    ContDiffOn ℝ 3 (fun y : Space =>
      axisFactor (heightRatio y) * Complex.exp ((((k : ℝ) * pointAngle y : ℝ) : ℂ) * Complex.I)) {0}ᶜ :=
  fun _ hy => (angularFactor_contDiffAt k hy).contDiffWithinAt

end GivenShape

end CertCell

end Breakdown

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.ProfileJets
public import BoussinesqBlowup.Boundary.FiniteRank.RangeJets
public import BoussinesqBlowup.Boundary.Stability.NonlinearVanishing
public import PDE.Fluid.Boussinesq.VorticityStream.OriginTaylor
public import PDE.FDeriv.PartialDeriv.Norm
import PDE.FDeriv.Calculus
import PDE.FDeriv.Reflection.Coordinate

/-!
# Taylor remainders of the nonlinear ranges at the origin

## Motivation

How close are the ranges `f_{χ,k}` of the nonlinear modes to their second-order Taylor
polynomials at the origin, and with which power of the distance `|x₀|` to the vertical axis? This
module proves the bound on the upper half disc of any radius. It concerns the modes of the
finite-rank split (step 2 of the outline) and is used only for 3D Euler, in the near-origin
estimate of the finite-rank comparison (step 4 of the Euler outline, the bootstrap; question
`bb-steps`).

## The idea

The module makes the second-order jets of `FiniteRank/RangeJets.lean` quantitative. Write
`x = (x₀, x₁)` with `x₀` the horizontal coordinate, and take every jet at the origin as a limit
from the open upper half-plane. Let `f` be `C³` up to the boundary with third partial derivatives
at most `M` on a half disc `{x₁ > 0, |x| < r}`. If `f` is odd in `x₀`, with `a = ∂₀f(0)` and
`p = ∂₀∂₁f(0)`, then `|f - a x₀ - p x₀ x₁| ≤ 4 M |x₀| |x|²` there. If `f` is even in `x₀` and zero
on the vertical axis, with `q = ∂₀²f(0)`, then `|f - (q/2) x₀²| ≤ 2 M x₀² |x|`. The first
derivatives have bounds of the same kind. These Taylor bounds are lemmas of PDEAtlas; this
module checks their hypotheses for the ranges of the nonlinear modes.

`f_{χ,1} = Δ((x₀ x₁³/6) χ_NF)` and `f_{χ,2} = x₀ x₁ χ_NF` are odd in `x₀`, and
`f_{χ,3} = (x₀²/2) χ_NF` is even and zero on the axis. They are smooth, so their third
derivatives are bounded on every disc, and their jets are those of the monomials
`q = (x₀ x₁, x₀ x₁, x₀²/2)`. Hence `|f_{χ,j} - qⱼ| ≤ K |x₀| |x|²` and `|∂(f_{χ,j} - qⱼ)| ≤ K |x|²`
on the upper half disc of any radius. The cutoff `χ_NF` is `1 + O(|x|⁴)`, not `1`, near the
origin, so the ranges are not the monomials.

This is an input of the near-origin estimate of the finite-rank comparison, Chen and Hou,
Part I, Section 6.4.9.

## Main results

* `isOddJetField_nonlinearRange_zero`, `isOddJetField_nonlinearRange_one`,
  `isEvenAxisJetField_nonlinearRange_two`: the three ranges are in the classes of the Taylor
  bounds (family: the three ranges `f_{χ,k}`).
* `contDiff_jetMonomial`, `jetMonomial_eq_zero_of_axis`, `partialDeriv_jetMonomial`: the
  monomials `q` are `C³`, vanish on the vertical axis and have the derivatives
  `jetMonomialDeriv` (family: the three monomials).
* `exists_abs_nonlinearRange_sub_jetMonomial_le`: on the upper half disc of radius `R`,
  `|f_{χ,j} - qⱼ| ≤ K |x₀| |x|²` and `|∂ₖ(f_{χ,j} - qⱼ)| ≤ K |x|²` for a constant `K` (family: the
  three ranges, all radii `R`).

## Relations

The statements use `contDiff_nonlinearRange`, `contDiff_nonlinearCutoff` and
`nonlinearRange_jets` of `FiniteRank/RangeJets.lean` and the monomials `jetMonomial` and
`jetMonomialDeriv` of `Stability/NonlinearVanishing.lean`. The Taylor bounds are
`Boussinesq.IsOddJetField.abs_sub_le_of_partialDeriv_three_le` and
`Boussinesq.IsEvenAxisJetField.abs_sub_le_of_partialDeriv_three_le` of PDEAtlas.

Only modules of 3D Euler use this module. `FiniteRankVelocityNear.lean` and
`FiniteRankVelocityComparison.lean` in `EulerBlowup/Boundary/Stability/` use
`exists_abs_nonlinearRange_sub_jetMonomial_le` for the difference of the 3D and the planar
velocity terms on the finite-rank part. `FiniteRankNearOrigin.lean`, `FiniteRankLocalNear.lean`
and `VelocityTermIncrement.lean` in the same folder use the lemmas on the monomials.

## What stays open

The constant `K` exists; it is not computed. The Taylor remainders of the profile and of its
strain range are not in this module.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Filter Set PDE PDE.Common IncompressibleFlow
open Boussinesq (IsSmoothToBoundary IsOddJetField IsEvenAxisJetField)
open scoped Topology ContDiff

set_option linter.missingDocs true

/-! ### The nonlinear ranges -/

section NonlinearRange

/-- The cutoff of the nonlinear modes is even in both coordinates. -/
theorem nonlinearCutoff_coordinateReflection (i : Fin 2) (y : ℝ^2) :
    nonlinearCutoff (coordinateReflection i y) = nonlinearCutoff y := by
  fin_cases i <;> simp [nonlinearCutoff, nearCutoff, coordinateReflection_apply_same,
    coordinateReflection_apply_of_ne, abs_neg]

private theorem contDiff_rangePotential :
    ContDiff ℝ ∞ (fun x : ℝ^2 ↦ x 0 * x 1 ^ 3 / 6 * nonlinearCutoff x) := by
  have h0 : ContDiff ℝ ∞ (fun x : ℝ^2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : ℝ^2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  exact ((h0.mul (h1.pow 3)).div_const 6).mul contDiff_nonlinearCutoff

/-- The vorticity range `f_{χ,1} = Δ((x y³/6) χ_NF)` is odd in both coordinates. -/
theorem isOddUnderCoordinateReflection_nonlinearRange_zero (i : Fin 2) :
    IsOddUnderCoordinateReflection i (nonlinearRange 0).omega := by
  intro y
  set g : ℝ^2 → ℝ := fun x ↦ x 0 * x 1 ^ 3 / 6 * nonlinearCutoff x with hg
  change laplacian g (coordinateReflection i y) = -laplacian g y
  have hodd : (fun z ↦ g (coordinateReflection i z)) = -g := by
    funext z
    simp only [hg, Pi.neg_apply, nonlinearCutoff_coordinateReflection]
    fin_cases i <;> simp [coordinateReflection_apply_same, coordinateReflection_apply_of_ne] <;>
      ring
  rw [← laplacian_comp_coordinateReflection i g y (contDiff_infty.1 contDiff_rangePotential 2),
    hodd, laplacian_neg]

private theorem contDiff_three_nonlinearRange (k : Fin 3) :
    ContDiff ℝ 3 ((nonlinearRange k).component k) :=
  contDiff_infty.1 (contDiff_nonlinearRange k k) 3

/-- The vorticity range `f_{χ,1}` is an odd jet field: `C³` up to the boundary and odd in the
horizontal coordinate. This is the hypothesis of the Taylor bound for odd fields in
`exists_abs_nonlinearRange_sub_jetMonomial_le`. Proof: the range is smooth, and the Laplacian of
a function that is odd under a coordinate reflection is odd. -/
theorem isOddJetField_nonlinearRange_zero : IsOddJetField 3 (nonlinearRange 0).omega where
  smooth := IsSmoothToBoundary.of_contDiffOn (contDiff_three_nonlinearRange 0).contDiffOn
  odd x _ := by rw [isOddUnderCoordinateReflection_nonlinearRange_zero 0 x]; ring

/-- The `η` range `f_{χ,2} = x y χ_NF` is an odd jet field: `C³` up to the boundary and odd in the
horizontal coordinate. This is the hypothesis of the Taylor bound for odd fields in
`exists_abs_nonlinearRange_sub_jetMonomial_le`. Proof: the range is smooth and the cutoff `χ_NF`
is even in both coordinates. -/
theorem isOddJetField_nonlinearRange_one : IsOddJetField 3 (nonlinearRange 1).eta where
  smooth := IsSmoothToBoundary.of_contDiffOn (contDiff_three_nonlinearRange 1).contDiffOn
  odd x _ := by
    change coordinateReflection 0 x 0 * coordinateReflection 0 x 1 *
        nonlinearCutoff (coordinateReflection 0 x) = -1 * (x 0 * x 1 * nonlinearCutoff x)
    rw [nonlinearCutoff_coordinateReflection, coordinateReflection_apply_same,
      coordinateReflection_apply_of_ne 0 1 (by decide)]
    ring

/-- The `ξ` range `f_{χ,3} = (x²/2) χ_NF` is an even jet field vanishing on the axis: `C³` up to
the boundary, even in the horizontal coordinate and zero on the vertical axis. This is the
hypothesis of the Taylor bound for even fields in `exists_abs_nonlinearRange_sub_jetMonomial_le`.
Proof: the range is smooth, the cutoff `χ_NF` is even and the factor `x²` vanishes on the axis. -/
theorem isEvenAxisJetField_nonlinearRange_two : IsEvenAxisJetField 3 (nonlinearRange 2).xi where
  smooth := IsSmoothToBoundary.of_contDiffOn (contDiff_three_nonlinearRange 2).contDiffOn
  even x _ := by
    change coordinateReflection 0 x 0 ^ 2 / 2 * nonlinearCutoff (coordinateReflection 0 x) =
      1 * (x 0 ^ 2 / 2 * nonlinearCutoff x)
    rw [nonlinearCutoff_coordinateReflection, coordinateReflection_apply_same]
    ring
  axis x _ hx0 := by
    change x 0 ^ 2 / 2 * nonlinearCutoff x = 0
    rw [hx0]
    ring

/-- The third partial derivatives of a `C³` function are bounded on every disc. -/
private theorem exists_abs_partialDeriv_three_le {f : ℝ^2 → ℝ} (hf : ContDiff ℝ 3 f) (R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ y : ℝ^2, ‖y‖ < R → ∀ j k l : Fin 2, |(∂[j] (∂[l] (∂[k] f))) y| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ^2) R).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ 3)).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun y hy j k l ↦ ?_⟩
  have h : ‖(∂[j] (∂[l] (∂[k] f))) y‖ ≤ ‖iteratedFDeriv ℝ 3 f y‖ :=
    norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [j, l, k] (hf.contDiffAt.of_le (by simp))
  rw [Real.norm_eq_abs] at h
  exact h.trans ((hM y (mem_closedBall_zero_iff.2 hy.le)).trans (le_max_left _ _))

/-- The horizontal derivative of a smooth function vanishing on the boundary tends to `0` at the
origin. -/
private theorem tendsto_partialDeriv_zero_of_boundary {f : ℝ^2 → ℝ} (hf : ContDiff ℝ 3 f)
    (hb : ∀ y : ℝ^2, y 1 = 0 → f y = 0) :
    Tendsto (∂[0] f) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
  have hc : Continuous (∂[0] f) := (hf.partialDeriv 0 (k := 2) (by norm_num)).continuous
  have h0 : (∂[0] f) 0 = 0 :=
    VanishesOnCoordinateHyperplane.partialDeriv_eq_zero_of_ne (i := 1) (by decide)
      (fun y hy ↦ hb y hy) (by simp [coordinateHyperplane])
      (hf.differentiable (by norm_num) 0)
  have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := upperHalfPlane))
  rwa [h0] at this

/-- The mixed or second horizontal derivative of a smooth function tends to its value. -/
private theorem tendsto_partialDeriv_partialDeriv {f : ℝ^2 → ℝ} (hf : ContDiff ℝ 3 f)
    (i j : Fin 2) : Tendsto (∂[i] (∂[j] f)) (𝓝[upperHalfPlane] 0) (𝓝 ((∂[i] (∂[j] f)) 0)) := by
  have hc : Continuous (∂[i] (∂[j] f)) :=
    ((hf.partialDeriv j (k := 2) (by norm_num)).partialDeriv i (k := 1)
      (by norm_num)).continuous
  exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The quadratic monomials `q = (x₀ x₁, x₀ x₁, x₀²/2)` are `C³`. The modules of 3D Euler on the
finite-rank part near the origin use it when they subtract the quadratic jet of a component
(`PerturbationState.jetRemainder`). Proof: products and powers of the coordinates. -/
theorem contDiff_jetMonomial (j : Fin 3) : ContDiff ℝ 3 (jetMonomial j) := by
  have h0 : ContDiff ℝ 3 (fun x : ℝ^2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 3 (fun x : ℝ^2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  fin_cases j
  · exact h0.mul h1
  · exact h0.mul h1
  · exact (h0.pow 2).div_const 2

/-- The quadratic monomials vanish on the vertical axis `x₀ = 0`. So a component that vanishes on
the axis still does after its quadratic jet is subtracted, which the modules of 3D Euler use for
`PerturbationState.jetRemainder`. Proof: each monomial has the factor `x₀`. -/
theorem jetMonomial_eq_zero_of_axis (j : Fin 3) {y : ℝ^2} (hy : y 0 = 0) :
    jetMonomial j y = 0 := by
  fin_cases j <;> simp [jetMonomial, hy]

/-- The derivatives of the quadratic monomials: `∂ⱼ qᵢ = jetMonomialDeriv i j`, that is
`(x₁, x₀)`, `(x₁, x₀)` and `(x₀, 0)`. It gives the derivative of a component minus its quadratic
jet, here and in `EulerBlowup/Boundary/Stability/FiniteRankNearOrigin.lean`. Proof: the product
rule in each of the six cases. -/
theorem partialDeriv_jetMonomial (i : Fin 3) (j : Fin 2) (x : ℝ^2) :
    (∂[j] (jetMonomial i)) x = jetMonomialDeriv i j x := by
  have d0 : DifferentiableAt ℝ (fun y : ℝ^2 ↦ y 0) x :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have d1 : DifferentiableAt ℝ (fun y : ℝ^2 ↦ y 1) x :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (x 0) (x 0) := by
    simpa using (hasDerivAt_pow 2 (x 0)).div_const 2
  fin_cases i <;> fin_cases j
  · change (∂[0] fun y : ℝ^2 ↦ y 0 * y 1) x = x 1
    rw [partialDeriv_mul d0 d1, partialDeriv_coord, partialDeriv_coord]
    simp
  · change (∂[1] fun y : ℝ^2 ↦ y 0 * y 1) x = x 0
    rw [partialDeriv_mul d0 d1, partialDeriv_coord, partialDeriv_coord]
    simp
  · change (∂[0] fun y : ℝ^2 ↦ y 0 * y 1) x = x 1
    rw [partialDeriv_mul d0 d1, partialDeriv_coord, partialDeriv_coord]
    simp
  · change (∂[1] fun y : ℝ^2 ↦ y 0 * y 1) x = x 0
    rw [partialDeriv_mul d0 d1, partialDeriv_coord, partialDeriv_coord]
    simp
  · change (∂[0] fun y : ℝ^2 ↦ (fun s : ℝ ↦ s ^ 2 / 2) (y 0)) x = x 0
    rw [partialDeriv_comp_coord 0 0 hsq.differentiableAt, hsq.deriv]
    simp
  · change (∂[1] fun y : ℝ^2 ↦ (fun s : ℝ ↦ s ^ 2 / 2) (y 0)) x = 0
    rw [partialDeriv_comp_coord 1 0 hsq.differentiableAt]
    simp

/-- **The ranges of the nonlinear modes against their monomials near the origin**: on the upper
half disc of radius `R`, `|f_{χ,j} - qⱼ| ≤ K |x₀| |x|²` and `|∂ₖ(f_{χ,j} - qⱼ)| ≤ K |x|²`, with
`q = (x₀ x₁, x₀ x₁, x₀²/2)` (`jetMonomial`): `f_{χ,1}`, `f_{χ,2}` are odd jet fields and `f_{χ,3}`
an even axis jet field with the jets of `q` (the cutoff `χ_NF` is `1 + O(|x|⁴)`, not `1`). The
comparison of the velocity terms on the finite-rank part for 3D Euler contains the differences
`qⱼ - f_{χ,j}` and uses this bound. Proof: the Taylor bounds of PDEAtlas for odd and for even jet
fields, with the third derivatives bounded on the disc; the jets are `1` by
`nonlinearRange_jets`, and the first-order jets vanish because `f_{χ,1}` and `f_{χ,2}` vanish on
the boundary. -/
theorem exists_abs_nonlinearRange_sub_jetMonomial_le (R : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ j, ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < R →
      |(nonlinearRange j).component j y - jetMonomial j y| ≤ K * (|y 0| * ‖y‖ ^ 2) ∧
      ∀ k : Fin 2, |(∂[k] fun y ↦ (nonlinearRange j).component j y - jetMonomial j y) y| ≤
        K * ‖y‖ ^ 2 := by
  have c0 := contDiff_three_nonlinearRange 0
  have c1 := contDiff_three_nonlinearRange 1
  have c2 := contDiff_three_nonlinearRange 2
  -- the third derivatives of the three ranges are bounded on the disc of radius `R`
  obtain ⟨M₀, hM₀, h₀⟩ := exists_abs_partialDeriv_three_le c0 R
  obtain ⟨M₁, hM₁, h₁⟩ := exists_abs_partialDeriv_three_le c1 R
  obtain ⟨M₂, hM₂, h₂⟩ := exists_abs_partialDeriv_three_le c2 R
  -- the second-order jets `∂₀∂₁f_{χ,1}(0)`, `∂₀∂₁f_{χ,2}(0)`, `∂₀²f_{χ,3}(0)` are `1`
  have j0 : (∂[0] (∂[1] (nonlinearRange 0).omega)) 0 = 1 := by
    simpa using (nonlinearRange_jets 0).1
  have j1 : (∂[0] (∂[1] (nonlinearRange 1).eta)) 0 = 1 := by
    simpa using (nonlinearRange_jets 1).2.1
  have j2 : (∂[0] (∂[0] (nonlinearRange 2).xi)) 0 = 1 := by
    simpa using (nonlinearRange_jets 2).2.2
  -- `∂₀f_{χ,1}` and `∂₀f_{χ,2}` tend to zero at the origin: the ranges vanish on the boundary
  have a0 : Tendsto (∂[0] (nonlinearRange 0).omega) (𝓝[upperHalfPlane] 0) (𝓝 0) :=
    tendsto_partialDeriv_zero_of_boundary c0 fun y hy ↦
      (isOddUnderCoordinateReflection_nonlinearRange_zero 1).vanishesOnCoordinateHyperplane
        (by simpa [coordinateHyperplane] using hy)
  have a1 : Tendsto (∂[0] (nonlinearRange 1).eta) (𝓝[upperHalfPlane] 0) (𝓝 0) :=
    tendsto_partialDeriv_zero_of_boundary c1 fun y hy ↦ by
      change y 0 * y 1 * nonlinearCutoff y = 0
      rw [hy]; ring
  -- the second derivatives are continuous, so the jets are also limits from the upper half-plane
  have p0 : Tendsto (∂[0] (∂[1] (nonlinearRange 0).omega)) (𝓝[upperHalfPlane] 0) (𝓝 1) := by
    have := tendsto_partialDeriv_partialDeriv c0 0 1
    rwa [show (nonlinearRange 0).component 0 = (nonlinearRange 0).omega from rfl, j0] at this
  have p1 : Tendsto (∂[0] (∂[1] (nonlinearRange 1).eta)) (𝓝[upperHalfPlane] 0) (𝓝 1) := by
    have := tendsto_partialDeriv_partialDeriv c1 0 1
    rwa [show (nonlinearRange 1).component 1 = (nonlinearRange 1).eta from rfl, j1] at this
  have p2 : Tendsto (∂[0] (∂[0] (nonlinearRange 2).xi)) (𝓝[upperHalfPlane] 0) (𝓝 1) := by
    have := tendsto_partialDeriv_partialDeriv c2 0 0
    rwa [show (nonlinearRange 2).component 2 = (nonlinearRange 2).xi from rfl, j2] at this
  set K := 4 * M₀ + 4 * M₁ + 2 * M₂ with hKdef
  refine ⟨K, by positivity, fun j y hy hyR ↦ ?_⟩
  have hy0 : |y 0| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 0
  have hn := norm_nonneg y
  have hyy : |y 0| * ‖y‖ ≤ ‖y‖ ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hy0 hn
  have hx2 : y 0 ^ 2 = |y 0| * |y 0| := by rw [← sq_abs, sq]
  -- the derivative of the difference
  have hd : ∀ k : Fin 2, (∂[k] fun y ↦ (nonlinearRange j).component j y - jetMonomial j y) y =
      (∂[k] ((nonlinearRange j).component j)) y - jetMonomialDeriv j k y := fun k ↦ by
    rw [partialDeriv_sub ((contDiff_three_nonlinearRange j).differentiable (by norm_num) y)
      ((contDiff_jetMonomial j).differentiable (by norm_num) y), partialDeriv_jetMonomial]
  simp only [hd]
  have up : ∀ {u M : ℝ}, M ≤ K → 0 ≤ u → M * u ≤ K * u := fun hMK hu ↦
    mul_le_mul_of_nonneg_right hMK hu
  have hM0 : 4 * M₀ ≤ K := by linarith
  have hM1 : 4 * M₁ ≤ K := by linarith
  have hM2 : 2 * M₂ ≤ K := by linarith
  have hM2' : M₂ ≤ K := by linarith
  fin_cases j
  -- `f_{χ,1}`: the Taylor bounds of an odd jet field with `a = 0` and `p = 1`
  · obtain ⟨v, d0, d1, -⟩ := isOddJetField_nonlinearRange_zero.abs_sub_le_of_partialDeriv_three_le
      hM₀ a0 p0 (fun z _ hz ↦ h₀ z hz) hy hyR
    simp only [zero_mul, sub_zero, one_mul] at v d0 d1
    refine ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · change |(nonlinearRange 0).omega y - y 0 * y 1| ≤ _
      calc _ ≤ 4 * M₀ * |y 0| * ‖y‖ ^ 2 := v
        _ = 4 * M₀ * (|y 0| * ‖y‖ ^ 2) := by ring
        _ ≤ _ := up hM0 (by positivity)
    · change |(∂[0] (nonlinearRange 0).omega) y - y 1| ≤ _
      exact d0.trans (up hM0 (by positivity))
    · change |(∂[1] (nonlinearRange 0).omega) y - y 0| ≤ _
      calc _ ≤ 2 * M₀ * |y 0| * ‖y‖ := d1
        _ = 2 * M₀ * (|y 0| * ‖y‖) := by ring
        _ ≤ 4 * M₀ * ‖y‖ ^ 2 := by nlinarith
        _ ≤ _ := up hM0 (by positivity)
  -- `f_{χ,2}`: the same bounds
  · obtain ⟨v, d0, d1, -⟩ := isOddJetField_nonlinearRange_one.abs_sub_le_of_partialDeriv_three_le
      hM₁ a1 p1 (fun z _ hz ↦ h₁ z hz) hy hyR
    simp only [zero_mul, sub_zero, one_mul] at v d0 d1
    refine ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · change |(nonlinearRange 1).eta y - y 0 * y 1| ≤ _
      calc _ ≤ 4 * M₁ * |y 0| * ‖y‖ ^ 2 := v
        _ = 4 * M₁ * (|y 0| * ‖y‖ ^ 2) := by ring
        _ ≤ _ := up hM1 (by positivity)
    · change |(∂[0] (nonlinearRange 1).eta) y - y 1| ≤ _
      exact d0.trans (up hM1 (by positivity))
    · change |(∂[1] (nonlinearRange 1).eta) y - y 0| ≤ _
      calc _ ≤ 2 * M₁ * |y 0| * ‖y‖ := d1
        _ = 2 * M₁ * (|y 0| * ‖y‖) := by ring
        _ ≤ 4 * M₁ * ‖y‖ ^ 2 := by nlinarith
        _ ≤ _ := up hM1 (by positivity)
  -- `f_{χ,3}`: the Taylor bounds of an even jet field vanishing on the axis, with `q = 1`
  · obtain ⟨v, d0, d1, -⟩ :=
      isEvenAxisJetField_nonlinearRange_two.abs_sub_le_of_partialDeriv_three_le hM₂ p2
        (fun z _ hz ↦ h₂ z hz) hy hyR
    simp only [one_mul] at v d0
    refine ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · change |(nonlinearRange 2).xi y - y 0 ^ 2 / 2| ≤ _
      rw [show y 0 ^ 2 / 2 = 1 / 2 * y 0 ^ 2 by ring]
      calc _ ≤ 2 * M₂ * y 0 ^ 2 * ‖y‖ := v
        _ = 2 * M₂ * |y 0| * (|y 0| * ‖y‖) := by rw [hx2]; ring
        _ ≤ 2 * M₂ * |y 0| * ‖y‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = 2 * M₂ * (|y 0| * ‖y‖ ^ 2) := by ring
        _ ≤ _ := up hM2 (by positivity)
    · change |(∂[0] (nonlinearRange 2).xi) y - y 0| ≤ _
      calc _ ≤ 2 * M₂ * |y 0| * ‖y‖ := d0
        _ = 2 * M₂ * (|y 0| * ‖y‖) := by ring
        _ ≤ 2 * M₂ * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hyy (by positivity)
        _ ≤ _ := up hM2 (by positivity)
    · change |(∂[1] (nonlinearRange 2).xi) y - 0| ≤ _
      rw [sub_zero]
      calc _ ≤ M₂ * y 0 ^ 2 := d1
        _ = M₂ * (|y 0| * |y 0|) := by rw [hx2]
        _ ≤ M₂ * ‖y‖ ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hy0 hy0 (abs_nonneg _) hn) hM₂
        _ ≤ _ := up hM2' (by positivity)

end NonlinearRange

end Boussinesq.BoundaryBlowup

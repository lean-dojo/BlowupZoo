/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.PotFluxRadialCell

/-!
# The radial part of a flux vector has its pointwise divergence as weak divergence

A flux vector has a part `u r̂` along the radial unit vector, where the potential scalar `u` is
piecewise smooth and singular on the axis. `Breakdown.PotentialShape.radialFluxPart_weakDivergence`
shows that, for a valid potential series, the pointwise divergence of this part is its weak
divergence: `∫ φ div(u r̂) = -∫ ∇φ · (u r̂)` for every test function `φ`. The divergence at `y` is
`|y|⁻¹` times the derivative of `s ↦ s² u(s y)` at `s = 1`, so the proof works along rays.
`NavierStokes.Unforced.CellReduction.PotentialPartsClosed` turns the result into
`Breakdown.PotentialShape.RadialFluxPartWeak`.

## Motivation

A flux vector has a part `u r̂` along the radial unit vector, where `u` is a potential
scalar, piecewise smooth and singular on the axis. Is the pointwise divergence of `u r̂` its
weak divergence? This module proves it. It serves the potentials of the adjoint defect in
the cell layer, for the clause `adjoint_defect` of the extended
certificate (question `unforced`).

## The idea

For a scalar `u` that is differentiable at `y ≠ 0`, the divergence of `u r̂` at `y` is
`|y|⁻¹` times the derivative of `s ↦ s² u(s y)` at `s = 1`. Suppose `u` is measurable and
bounded, `s ↦ s² u(s y)` is Lipschitz near `s = 1` with a constant that does not depend on
`y`, and `u` is differentiable almost everywhere. Then the divergence is at most `C/|y|`,
which is locally integrable in `ℝ³`, and the weak identity is the integration by parts along
rays of `NavierStokes.Unforced.CellReduction.PotFluxRadialWeak`. The module applies this to
the radial flux scalars of a potential series.

## Main results

* **all** `Breakdown.PotentialShape.radialFluxPart_weakDivergence`: for valid shape parameters
  and a valid potential series, each key, component and time, the field `g r̂` with `g` the
  radial flux component has locally integrable coordinates, is differentiable almost
  everywhere, has a locally integrable pointwise divergence, and satisfies
  `∫ φ div(g r̂) = -∫ ∇φ · (g r̂)` for every test function `φ`.
* **general lemma** `Breakdown.PotentialShape.Internal.RadialFlux.radialPart_of`: the same four
  statements for a scalar `u` with the three properties above.
* **general lemma** `Breakdown.PotentialShape.Internal.RadialFlux.radialPart_divergence`: the
  formula for the divergence of `u r̂` at a point `y ≠ 0` where `u` is differentiable.
* **general lemma** `Breakdown.PotentialShape.Internal.RadialFlux.ray_hasDerivAt`: the derivative of
  `s ↦ s² u(s y)` at `s = 1` is `∇u(y) · y + 2 u(y)`.
* **general lemma** `Breakdown.PotentialShape.Internal.RadialFlux.invNorm_locallyIntegrable`:
  `C/|y|` is locally integrable on `ℝ³`.

There are 3 further lemmas on the radial unit vector.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.PotFluxRadialCell`, which proves the
three properties for a potential scalar, and through it
`NavierStokes.Unforced.CellReduction.PotFluxRadialWeak`.
`NavierStokes.Unforced.CellReduction.PotentialPartsClosed` turns the result into
`Breakdown.PotentialShape.RadialFluxPartWeak`.

## What stays open

Nothing: the statement is proved for all valid potential series.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter Set

noncomputable section

namespace Breakdown

namespace PotentialShape

namespace Internal.RadialFlux

open CertCell CertCell.GivenShape AdjointDefect
open CellCert.GivenFields (radialVec)

theorem radialVec_sum (y : Space) : ∑ i : Fin 3, radialVec y i • unitVector i = ‖y‖⁻¹ • y := by
  ext j
  fin_cases j <;> simp [radialVec, unitVector, Fin.sum_univ_three, div_eq_inv_mul]

theorem radialVec_hasFDerivAt {y : Space} (hy : y ≠ 0) (i : Fin 3) :
    HasFDerivAt (fun x : Space => ((radialVec x i : ℝ) : ℂ))
      ((Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)).comp
        (fderiv ℝ SphericalDivInternal.radialField y)) y := by
  have h := (Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)).hasFDerivAt.comp y
    (SphericalDivInternal.radialField_diff hy).hasFDerivAt
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp [SphericalDivInternal.radialField_apply]

/-- If `u` is differentiable at `y`, the derivative of `s ↦ s² u(s y)` at `s = 1` is
`∇u(y) · y + 2 u(y)`. -/
theorem ray_hasDerivAt (u : Space → ℂ) {y : Space} (hu : DifferentiableAt ℝ u y) :
    HasDerivAt (fun s : ℝ => s ^ 2 • u (s • y)) (fderiv ℝ u y y + (2 : ℝ) • u y) 1 := by
  have hl : HasDerivAt (fun s : ℝ => s • y) y 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
  have hu1 : HasFDerivAt u (fderiv ℝ u y) ((1 : ℝ) • y) := by
    rw [one_smul]
    exact hu.hasFDerivAt
  have h := (hasDerivAt_pow 2 (1 : ℝ)).smul (hu1.comp_hasDerivAt (1 : ℝ) hl)
  refine h.congr_deriv ?_
  simp only [one_pow, one_smul, Function.comp_apply]
  norm_num

/-- At a point `y ≠ 0` where `u` is differentiable, the divergence of `u r̂` is `|y|⁻¹` times the
derivative of `s ↦ s² u(s y)` at `s = 1`. Here `r̂(x) = x/|x|` is the radial unit vector
`radialVec x`. -/
theorem radialPart_divergence (u : Space → ℂ) {y : Space} (hy : y ≠ 0) (hu : DifferentiableAt ℝ u y) :
    ∑ i : Fin 3, fderiv ℝ (fun x => u x * (radialVec x i : ℂ)) y (unitVector i) =
      (‖y‖⁻¹ : ℝ) • deriv (fun s : ℝ => s ^ 2 • u (s • y)) 1 := by
  have hprod : ∀ i : Fin 3, fderiv ℝ (fun x => u x * (radialVec x i : ℂ)) y (unitVector i) =
      u y * ((fderiv ℝ SphericalDivInternal.radialField y (unitVector i) i : ℝ) : ℂ) +
        (radialVec y i : ℂ) * fderiv ℝ u y (unitVector i) := by
    intro i
    have h : HasFDerivAt (fun x => u x * (radialVec x i : ℂ)) _ y :=
      hu.hasFDerivAt.mul (radialVec_hasFDerivAt hy i)
    rw [h.fderiv]
    simp [smul_eq_mul]
  have hdiv := SphericalDivInternal.div_radialField hy
  unfold divergenceAt at hdiv
  have hvec : ∑ i : Fin 3, (radialVec y i : ℂ) * fderiv ℝ u y (unitVector i) = fderiv ℝ u y (‖y‖⁻¹ • y) := by
    rw [← radialVec_sum y, map_sum]
    simp [map_smul, Complex.real_smul]
  rw [(ray_hasDerivAt u hu).deriv, Finset.sum_congr rfl (fun i _ => hprod i), Finset.sum_add_distrib,
    ← Finset.mul_sum, hvec, ← Complex.ofReal_sum, hdiv, map_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- `C/|y|` is locally integrable on `ℝ³`. -/
theorem invNorm_locallyIntegrable (C : ℝ) : LocallyIntegrable (fun y : Space => C * ‖y‖⁻¹) volume := by
  refine locallyIntegrable_iff.2 fun k hk => ?_
  obtain ⟨R, hR⟩ := hk.isBounded.subset_ball (0 : Space)
  have h : IntegrableOn (fun y : Space => C * ‖y‖⁻¹) (Metric.ball 0 R) volume :=
    (Breakdown.CellCert.PuncturedWeakInternal.invNorm_ball R).const_mul C
  exact h.mono_set hR

/-- A scalar `u` that is regular along rays gives a field `u r̂` whose pointwise divergence is its
weak divergence. We assume that `u` is measurable and bounded, that `s ↦ s² u(s y)` is Lipschitz on
`|s - 1| < 1/2` with one constant `C` for all `y ≠ 0`, and that `u` is differentiable almost
everywhere. The proof writes the divergence as `|y|⁻¹` times the derivative of `s ↦ s² u(s y)` at
`s = 1` (`radialPart_divergence`), bounds it by `C/|y|`, which is locally integrable, and takes the
weak identity from `radialWeak`. -/
theorem radialPart_of (u : Space → ℂ) (hu : Measurable u) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ y, ‖u y‖ ≤ B)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hSlopeBound : ∀ y : Space, y ≠ 0 →
      LipschitzOnWith (Real.toNNReal C) (fun s : ℝ => s ^ 2 • u (s • y)) (Metric.ball 1 (1 / 2)))
    (hd : ∀ᵐ y ∂(volume : Measure Space), y ≠ 0 ∧ DifferentiableAt ℝ u y) :
    (∀ i : Fin 3, LocallyIntegrable (fun y => u y * (radialVec y i : ℂ))) ∧
      (∀ᵐ y, ∀ i : Fin 3, DifferentiableAt ℝ (fun x => u x * (radialVec x i : ℂ)) y) ∧
      LocallyIntegrable (fun y => ∑ i : Fin 3, fderiv ℝ (fun x => u x * (radialVec x i : ℂ)) y (unitVector i)) ∧
      ∀ φ, IsTestFunction φ →
        ∫ y, (φ y : ℂ) * (∑ i : Fin 3, fderiv ℝ (fun x => u x * (radialVec x i : ℂ)) y (unitVector i)) =
          -∫ y, ∑ i : Fin 3, (fderiv ℝ φ y (unitVector i) : ℂ) * (u y * (radialVec y i : ℂ)) := by
  set D : Space → ℂ := fun y => deriv (fun s : ℝ => s ^ 2 • u (s • y)) 1 with hDdef
  have hDhas : ∀ᵐ y ∂(volume : Measure Space), HasDerivAt (fun s : ℝ => s ^ 2 • u (s • y)) (D y) 1 := by
    filter_upwards [hd] with y hy
    exact (ray_hasDerivAt u hy.2).differentiableAt.hasDerivAt
  have hDm : AEStronglyMeasurable D volume :=
    rayDeriv_aestronglyMeasurable u hu (hDhas.mono fun y hy => hy.differentiableAt)
  have hDb : ∀ y : Space, y ≠ 0 → ‖D y‖ ≤ C := by
    intro y hy
    have h := norm_deriv_le_of_lipschitzOn (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
      (hSlopeBound y hy)
    rwa [Real.coe_toNNReal _ hC0] at h
  have hdiv : ∀ᵐ y ∂(volume : Measure Space),
      ∑ i : Fin 3, fderiv ℝ (fun x => u x * (radialVec x i : ℂ)) y (unitVector i) = (‖y‖⁻¹ : ℝ) • D y := by
    filter_upwards [hd] with y hy
    exact radialPart_divergence u hy.1 hy.2
  have hrm : ∀ i : Fin 3, Measurable (fun y : Space => ((radialVec y i : ℝ) : ℂ)) := fun i =>
    Complex.measurable_ofReal.comp
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.measurable.div measurable_norm)
  refine ⟨fun i => ?_, ?_, ?_, fun φ hφ => ?_⟩
  · refine (locallyIntegrable_const B).mono (hu.mul (hrm i)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hB0]
    calc ‖u y‖ * |radialVec y i| ≤ B * 1 := mul_le_mul (hB y) (CellCert.GivenFields.radial_le y i) (abs_nonneg _) hB0
      _ = B := mul_one B
  · filter_upwards [hd] with y hy i
    exact hy.2.mul (radialVec_hasFDerivAt hy.1 i).differentiableAt
  · have hmain : LocallyIntegrable (fun y : Space => (‖y‖⁻¹ : ℝ) • D y) volume := by
      refine (invNorm_locallyIntegrable C).mono
        (measurable_norm.inv.aestronglyMeasurable.smul hDm) ?_
      filter_upwards [hd] with y hy
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg y)),
        abs_of_nonneg (mul_nonneg hC0 (inv_nonneg.2 (norm_nonneg y))), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hDb y hy.1) (inv_nonneg.2 (norm_nonneg y))
    exact hmain.congr (hdiv.mono fun y hy => hy.symm)
  · obtain ⟨-, hw⟩ := radialWeak u hu hB0 hB hC0 hSlopeBound D hDhas hDm φ hφ
    have hL : ∫ y, (φ y : ℂ) * (∑ i : Fin 3, fderiv ℝ (fun x => u x * (radialVec x i : ℂ)) y (unitVector i)) =
        ∫ y, φ y • ((‖y‖⁻¹ : ℝ) • D y) := by
      refine integral_congr_ae ?_
      filter_upwards [hdiv] with y hy
      rw [hy]
      exact Complex.real_smul.symm
    have hR : (fun y => ∑ i : Fin 3, (fderiv ℝ φ y (unitVector i) : ℂ) * (u y * (radialVec y i : ℂ))) =
        fun y => fderiv ℝ φ y (‖y‖⁻¹ • y) • u y := by
      funext y
      rw [← radialVec_sum y, map_sum, Complex.real_smul]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      push_cast
      ring
    rw [hL, hR, hw, neg_neg]

end Internal.RadialFlux

open CertCell CertCell.GivenShape AdjointDefect
open CellCert.GivenFields (radialVec)

open Internal.RadialFlux in
/-- For a valid potential series, the radial part `g r̂` of each flux vector has its pointwise
divergence as weak divergence. Here `g` is the radial flux component of a key of the series, at any
time. The proof is `radialPart_of` applied to that scalar, with `scalarValue_measurable`,
`scalarValue_bound`, `scalarValue_raySlopeBound` and `scalarValue_ae_differentiable` for its
hypotheses. -/
theorem radialFluxPart_weakDivergence (P : ShapeParams) (F : PotentialSeries) (hP : IsShapeParams P)
    (hF : IsPotentialSeries F) (κ : FieldKey) (hκ : κ ∈ F.keys) (c : PotComponent) (σ : ℝ) :
    (∀ i : Fin 3, LocallyIntegrable
      (fun y => componentValue P κ (F.data κ).radialFlux c σ y * (radialVec y i : ℂ))) ∧
    (∀ᵐ y, ∀ i : Fin 3, DifferentiableAt ℝ
      (fun x => componentValue P κ (F.data κ).radialFlux c σ x * (radialVec x i : ℂ)) y) ∧
    LocallyIntegrable (fun y => ∑ i : Fin 3, fderiv ℝ
      (fun x => componentValue P κ (F.data κ).radialFlux c σ x * (radialVec x i : ℂ)) y (unitVector i)) ∧
    ∀ φ, IsTestFunction φ →
      ∫ y, (φ y : ℂ) * (∑ i : Fin 3, fderiv ℝ
        (fun x => componentValue P κ (F.data κ).radialFlux c σ x * (radialVec x i : ℂ)) y (unitVector i)) =
      -∫ y, ∑ i : Fin 3, (fderiv ℝ φ y (unitVector i) : ℂ) *
        (componentValue P κ (F.data κ).radialFlux c σ y * (radialVec y i : ℂ)) := by
  obtain ⟨B, hB0, hB⟩ := scalarValue_bound P hP κ (labelAzimuth P.azimuthOrder κ.label + c.shift)
    c.carriesSine ((F.data κ).radialFlux c) σ
  obtain ⟨C, hC0, hC⟩ := scalarValue_raySlopeBound P hP κ (labelAzimuth P.azimuthOrder κ.label + c.shift)
    c.carriesSine ((F.data κ).radialFlux c) σ (hF.radialFlux_mesh κ hκ c).1
  exact radialPart_of (componentValue P κ (F.data κ).radialFlux c σ)
    (scalarValue_measurable P hP κ _ _ _ σ) hB0 hB hC0 hC
    (scalarValue_ae_differentiable P hP κ _ _ _ σ)

end PotentialShape

end Breakdown

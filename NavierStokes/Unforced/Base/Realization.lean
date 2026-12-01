/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Base.Framework
public import NavierStokes.Unforced.Space.Calculus

/-!
# What it means to realize the Navier–Stokes equations in an abstract framework

Velocity fields on `ℝ³` enter a framework through a map `embed` into its Hilbert space, with
`‖embed f‖² = ∫ |∇f|²` for smooth divergence-free fields `f` with decay. `Breakdown.Realization` is
this structure, and by its field `mild_of_weak`, `embed` sends a continuous curve of such fields
that solves the equations against divergence-free test fields to a mild solution of the framework.
`Breakdown.Freq.realization` of `NavierStokes.Unforced.FreqTr.Realization` is a realization, and
`Breakdown.ProfileOrbitHolds`, the proposition that a profile gives an orbit in every realization,
is stated here.

## Motivation

How do velocity fields on `ℝ³` enter the abstract framework of
`NavierStokes.Unforced.Base.Framework`? This module states the properties of an embedding of
fields into the Hilbert space under which a theorem about the framework is a theorem about the
Navier–Stokes equations. It serves the step from a profile to an orbit, and all seven headline
chains pass through it (question `unforced`).

## The idea

A `Realization` consists of a framework `F` on `X`, an action `rot` of the linear isometries of
`ℝ³` on `X` that commutes with `F`, and a map `embed` from fields to `X`. The fields in question
are smooth and divergence free with `|f| ≤ C/(1 + |y|)` and `|∇f| ≤ C/(1 + |y|)²`
(`IsDecayField`). On them `embed` respects differences, `‖embed f‖² = ∫ |∇f|²`, a field that is
not zero has a nonzero image, and `embed` turns rotations of `ℝ³` into `rot` and the dilation
`y ↦ √μ f (√μ y)` into `F.D μ`. The field `mild_of_weak` says: a curve of such fields that is
continuous in `X` and in `L²` differences and satisfies
`d/dt ∫ v·φ = -∫ ∇v : ∇φ - ∫ ((v·∇)v)·φ` for all divergence-free test fields `φ` is a mild
solution of `F`. This is the Navier–Stokes equation with viscosity one, tested against
divergence-free fields. A dense subspace `test` of `X` consists of images of test fields.

## Main results

Apart from the basic lemmas of its last section, the module has definitions only.

* **definition** `Breakdown.pushForward`, `Breakdown.dilateField`: the fields `y ↦ R (f (R⁻¹ y))`
  and `y ↦ √μ f (√μ y)`.
* **definition** `Breakdown.IsDecayField`: smooth, divergence free, `‖f y‖ ≤ C/(1 + ‖y‖)` and
  `‖∇f y‖ ≤ C/(1 + ‖y‖)²`.
* **definition** `Breakdown.IsTestField`: smooth, compactly supported, divergence free.
* **definition** `Breakdown.gradientPairing`, `Breakdown.advectionPairing`,
  `Breakdown.fieldPairing`: the integrals `∫ ∇u : ∇φ`, `∫ ((u·∇)u)·φ` and `∫ u·φ`.
* **definition** `Breakdown.Realization`: the structure described above.
* **definition** `Breakdown.ProfileOrbitHolds`: the proposition that, for every realization, a
  profile in the sense of `PeriodicSimilarityProfileExists` gives an orbit of the framework for
  the isometry `rot R` of some isometry `R` of `ℝ³`.
* **general lemma** `Breakdown.isDecayField_of_isTestField`, `Breakdown.decay_sub`,
  `Breakdown.fderiv_pushForward_apply`, `Breakdown.isTestField_add`, `Breakdown.isTestField_smul`
  and 5 more, in the last section of the file: basic facts that several modules use. Each has its
  own docstring.

## Relations

The module uses `Breakdown.MildFramework` of `NavierStokes.Unforced.Base.Framework`.
`Breakdown.Freq.realization` of `NavierStokes.Unforced.FreqTr.Realization` is a realization.
`Breakdown.profileOrbit_holds` of `NavierStokes.Unforced.Profile.Orbit` proves
`Breakdown.ProfileOrbitHolds`, and `Breakdown.breakdownOnSpace_of_exports` of
`NavierStokes.Unforced.Uniqueness.Main` takes it as a hypothesis. `Breakdown.IsTestField` and
`Breakdown.IsDecayField` are used in many other modules, among them modules of the folders
`Cert` and `CertTorus`.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here. A realization is
constructed in `NavierStokes.Unforced.FreqTr.Realization`, and the proposition
`Breakdown.ProfileOrbitHolds` is proved in `NavierStokes.Unforced.Profile.Orbit`. -/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

def pushForward (R : Space ≃ₗᵢ[ℝ] Space) (f : Space → Space) : Space → Space :=
  fun y => R (f (R.symm y))

def dilateField (μ : ℝ) (f : Space → Space) : Space → Space :=
  fun y => Real.sqrt μ • f (Real.sqrt μ • y)

/-- A decay field: `f` is smooth and divergence free on `ℝ³`, and for some `C`,
`‖f y‖ ≤ C/(1 + ‖y‖)` and `‖∇f y‖ ≤ C/(1 + ‖y‖)²` at every `y`. -/
def IsDecayField (f : Space → Space) : Prop :=
  ContDiff ℝ ∞ f ∧ (∀ y, divergenceAt f y = 0) ∧
    ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C / (1 + ‖y‖) ∧ ‖fderiv ℝ f y‖ ≤ C / (1 + ‖y‖) ^ 2

/-- A test field: `φ` is smooth, compactly supported and divergence free on `ℝ³`. -/
def IsTestField (φ : Space → Space) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ∀ y, divergenceAt φ y = 0

def gradientPairing (u φ : Space → Space) : ℝ :=
  ∫ x, ∑ i : Fin 3, inner ℝ (fderiv ℝ u x (unitVector i)) (fderiv ℝ φ x (unitVector i))

def advectionPairing (u φ : Space → Space) : ℝ :=
  ∫ x, inner ℝ (advectionAt u x) (φ x)

def fieldPairing (u φ : Space → Space) : ℝ :=
  ∫ x, inner ℝ (u x) (φ x)

/-- A realization: a framework `F` on `X` with a map `embed` from velocity fields on `ℝ³` to `X`.
For each linear isometry `R` of `ℝ³` there is an isometry `rot R` of `X` that commutes with `F`, and
on fields with `IsDecayField`, `embed` respects differences, has `‖embed f‖² = ∫ |∇f|²`, keeps a
nonzero field nonzero and turns `pushForward R` into `rot R` and `dilateField μ` into `F.D μ`. By
`mild_of_weak`, `embed` sends a curve of such fields that is continuous in `X` and in `L²`
differences and solves the equations against every `IsTestField` to a mild solution of `F`. -/
structure Realization (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] where
  F : MildFramework X
  rot : (Space ≃ₗᵢ[ℝ] Space) → X ≃ₗᵢ[ℝ] X
  rot_commutes : ∀ R, F.Commutes (rot R)
  embed : (Space → Space) → X
  embed_sub : ∀ f g, IsDecayField f → IsDecayField g → embed (f - g) = embed f - embed g
  embed_norm : ∀ f, IsDecayField f →
    ‖embed f‖ ^ 2 = ∫ y, ∑ i : Fin 3, ‖fderiv ℝ f y (unitVector i)‖ ^ 2
  embed_ne_zero : ∀ f, IsDecayField f → (∃ y, f y ≠ 0) → embed f ≠ 0
  embed_rot : ∀ R f, IsDecayField f → rot R (embed f) = embed (pushForward R f)
  embed_dilate : ∀ μ f, 0 < μ → IsDecayField f → F.D μ (embed f) = embed (dilateField μ f)
  mild_of_weak : ∀ (v : ℝ → Space → Space) (a b : ℝ), a < b →
    (∀ t ∈ Icc a b, IsDecayField (v t)) →
    ContinuousOn (fun t => embed (v t)) (Icc a b) →
    (∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, Integrable (fun x => ‖v t x - v t' x‖ ^ 2)) →
    (∀ t₀ ∈ Icc a b, Filter.Tendsto (fun t => ∫ x, ‖v t x - v t₀ x‖ ^ 2)
      (nhdsWithin t₀ (Icc a b)) (nhds 0)) →
    (∀ φ, IsTestField φ → ∀ t ∈ Ioo a b,
      HasDerivAt (fun τ => fieldPairing (v τ) φ)
        (-gradientPairing (v t) φ - advectionPairing (v t) φ) t) →
    (∀ φ, IsTestField φ → ContinuousOn (fun τ => fieldPairing (v τ) φ) (Icc a b)) →
    F.IsMildOnIcc (fun t => embed (v t)) a b
  test : Submodule ℝ X
  test_dense : Dense (test : Set X)
  test_spec : ∀ x ∈ test, ∃ φ, IsTestField φ ∧ embed φ = x

/-- The proposition that a profile gives an orbit in every realization. If
`PeriodicSimilarityProfileExists`, then for every realization there are `w`, `P` and a linear
isometry `R` of `ℝ³` such that `w` is an orbit of period `P` of the framework for the isometry
`rot R`. -/
def ProfileOrbitHolds : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (Rlz : Realization X), PeriodicSimilarityProfileExists →
    ∃ (w : ℝ → X) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space), Rlz.F.IsOrbit (Rlz.rot R) w P

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory Set Real in
open scoped ContDiff in
/-- For a linear isometry `R` of `ℝ³` and a differentiable field `U` on `ℝ³`, the derivative of
`pushForward R U`, the field `y ↦ R (U (R.symm y))`, at a point `y` in a direction `v` is
`R (fderiv ℝ U (R.symm y) (R.symm v))`. By the chain rule, since `R` and `R.symm` are linear. -/
theorem fderiv_pushForward_apply (R : Space ≃ₗᵢ[ℝ] Space) {U : Space → Space}
    (hU : Differentiable ℝ U) (y v : Space) :
    fderiv ℝ (Breakdown.pushForward R U) y v = R (fderiv ℝ U (R.symm y) (R.symm v)) := by
  have hs : HasFDerivAt (Breakdown.pushForward R U)
      ((R.toContinuousLinearEquiv : Space →L[ℝ] Space).comp ((fderiv ℝ U (R.symm y)).comp
        (R.symm.toContinuousLinearEquiv : Space →L[ℝ] Space))) y :=
    R.toContinuousLinearEquiv.hasFDerivAt.comp y
      ((hU (R.symm y)).hasFDerivAt.comp y R.symm.toContinuousLinearEquiv.hasFDerivAt)
  rw [hs.fderiv]
  rfl

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

/-- The sum `f + g` of two decay fields `f` and `g` on `ℝ³` (`IsDecayField`) is a decay field.
Smoothness and zero divergence pass to the sum, and the sum of the two constants bounds `f + g`
and its derivative. -/
theorem decay_add {f g : Space → Space} (hf : IsDecayField f) (hg : IsDecayField g) :
    IsDecayField (f + g) := by
  obtain ⟨hfc, hfd, C₁, hC₁⟩ := hf
  obtain ⟨hgc, hgd, C₂, hC₂⟩ := hg
  have hfD : Differentiable ℝ f := hfc.differentiable (by simp)
  have hgD : Differentiable ℝ g := hgc.differentiable (by simp)
  refine ⟨hfc.add hgc, fun y => ?_, C₁ + C₂, fun y => ⟨?_, ?_⟩⟩
  · have h1 := hfd y
    have h2 := hgd y
    unfold divergenceAt at *
    rw [fderiv_add (hfD y) (hgD y)]
    simp only [add_apply, PiLp.add_apply, Finset.sum_add_distrib]
    rw [h1, h2, add_zero]
  · calc ‖(f + g) y‖ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
      _ ≤ C₁ / (1 + ‖y‖) + C₂ / (1 + ‖y‖) := add_le_add (hC₁ y).1 (hC₂ y).1
      _ = (C₁ + C₂) / (1 + ‖y‖) := by rw [add_div]
  · rw [fderiv_add (hfD y) (hgD y)]
    calc ‖fderiv ℝ f y + fderiv ℝ g y‖ ≤ ‖fderiv ℝ f y‖ + ‖fderiv ℝ g y‖ := norm_add_le _ _
      _ ≤ C₁ / (1 + ‖y‖) ^ 2 + C₂ / (1 + ‖y‖) ^ 2 := add_le_add (hC₁ y).2 (hC₂ y).2
      _ = (C₁ + C₂) / (1 + ‖y‖) ^ 2 := by rw [add_div]

/-- Let `f` be a decay field on `ℝ³` (`IsDecayField f`: smooth, divergence free, and for some `C`,
`‖f y‖ ≤ C / (1 + ‖y‖)` and `‖fderiv ℝ f y‖ ≤ C / (1 + ‖y‖) ^ 2` for all `y`) and let `0 < m`.
Then `dilateField m f`, the field `y ↦ √m • f (√m • y)`, is a decay field. The two bounds follow
from `1 + ‖y‖ ≤ (1 + 1 / √m) * (1 + √m * ‖y‖)`. -/
theorem dilateDecay {f : Breakdown.Space → Breakdown.Space} (hf : IsDecayField f) {m : ℝ} (hm : 0 < m) :
    IsDecayField (Breakdown.dilateField m f) := by
  obtain ⟨h1, h2, C, hC⟩ := hf
  have hr : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  set r := Real.sqrt m with hrdef
  have hd : Breakdown.dilateField m f = fun y : Breakdown.Space => r • f (0 + r • y) := by
    funext y
    simp [Breakdown.dilateField, hrdef]
  have hdf : Differentiable ℝ f := h1.differentiable (by simp)
  have hC0 : 0 ≤ C := by
    have := (hC 0).1
    simp only [norm_zero, add_zero, div_one] at this
    exact (norm_nonneg _).trans this
  set κ := 1 + 1 / r with hκ
  have hκ0 : 0 < κ := by positivity
  rw [hd]
  refine ⟨(h1.comp (contDiff_const.add (contDiff_id.const_smul r))).const_smul r, fun y => ?_,
    C * (r * κ + r ^ 2 * κ ^ 2), fun y => ⟨?_, ?_⟩⟩
  · rw [divergence_affine hdf, h2, mul_zero]
  · have hN : ‖r • y‖ = r * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hD : 0 < 1 + r * ‖y‖ := by positivity
    have hND : 1 + ‖y‖ ≤ κ * (1 + r * ‖y‖) := by
      have : κ * (1 + r * ‖y‖) = 1 + ‖y‖ + (r * ‖y‖ + 1 / r) := by
        rw [hκ]; field_simp; ring
      rw [this]; have : 0 ≤ r * ‖y‖ + 1 / r := by positivity
      linarith
    have hb := (hC (0 + r • y)).1
    rw [zero_add, hN] at hb
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, zero_add]
    calc r * ‖f (r • y)‖ ≤ r * (C / (1 + r * ‖y‖)) := mul_le_mul_of_nonneg_left hb hr.le
      _ ≤ C * (r * κ + r ^ 2 * κ ^ 2) / (1 + ‖y‖) := by
        rw [mul_div_assoc', div_le_div_iff₀ hD (by positivity)]
        have e1 : r * C * (1 + ‖y‖) ≤ r * C * (κ * (1 + r * ‖y‖)) :=
          mul_le_mul_of_nonneg_left hND (by positivity)
        have e2 : 0 ≤ C * (r ^ 2 * κ ^ 2) * (1 + r * ‖y‖) := by positivity
        nlinarith
  · have hN : ‖r • y‖ = r * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hD : 0 < 1 + r * ‖y‖ := by positivity
    have hND : 1 + ‖y‖ ≤ κ * (1 + r * ‖y‖) := by
      have : κ * (1 + r * ‖y‖) = 1 + ‖y‖ + (r * ‖y‖ + 1 / r) := by
        rw [hκ]; field_simp; ring
      rw [this]; have : 0 ≤ r * ‖y‖ + 1 / r := by positivity
      linarith
    have hND2 : (1 + ‖y‖) ^ 2 ≤ κ ^ 2 * (1 + r * ‖y‖) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hND 2
    have hb := (hC (0 + r • y)).2
    rw [zero_add, hN] at hb
    rw [fderiv_affine hdf, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), zero_add]
    calc r * r * ‖fderiv ℝ f (r • y)‖ ≤ r * r * (C / (1 + r * ‖y‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ C * (r * κ + r ^ 2 * κ ^ 2) / (1 + ‖y‖) ^ 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have e1 : r * r * C * (1 + ‖y‖) ^ 2 ≤ r * r * C * (κ ^ 2 * (1 + r * ‖y‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hND2 (by positivity)
        have e2 : 0 ≤ C * (r * κ) * (1 + r * ‖y‖) ^ 2 := by positivity
        nlinarith

/-- Every test field `φ` on `ℝ³` (`IsTestField φ`: smooth, with compact support, divergence free) is
a decay field: `‖φ y‖ ≤ C / (1 + ‖y‖)` and `‖fderiv ℝ φ y‖ ≤ C / (1 + ‖y‖) ^ 2` for some `C`.
The continuous function `(1 + ‖y‖) ^ 2 * (‖φ y‖ + ‖fderiv ℝ φ y‖)` has compact support, so it is
bounded. -/
theorem isDecayField_of_isTestField {φ : Space → Space} (h : IsTestField φ) : IsDecayField φ := by
  refine ⟨h.1, h.2.2, ?_⟩
  have h0 : Continuous φ := h.1.continuous
  have h1 : Continuous (fderiv ℝ φ) := h.1.continuous_fderiv (by simp)
  have hc : Continuous fun y => (1 + ‖y‖) ^ 2 * (‖φ y‖ + ‖fderiv ℝ φ y‖) := by fun_prop
  have hk : HasCompactSupport fun y => (1 + ‖y‖) ^ 2 * (‖φ y‖ + ‖fderiv ℝ φ y‖) :=
    (h.2.1.norm.add (h.2.1.fderiv ℝ).norm).mul_left
  obtain ⟨K, hK⟩ := hc.bounded_above_of_compact_support hk
  refine ⟨K, fun y => ?_⟩
  have hy : (1 + ‖y‖) ^ 2 * (‖φ y‖ + ‖fderiv ℝ φ y‖) ≤ K := (Real.le_norm_self _).trans (hK y)
  have a := norm_nonneg (φ y)
  have b := norm_nonneg (fderiv ℝ φ y)
  have r := norm_nonneg y
  have hp : 0 < 1 + ‖y‖ := by positivity
  constructor
  · rw [le_div_iff₀ hp]
    nlinarith [mul_nonneg a r, mul_nonneg (mul_nonneg a r) r, mul_nonneg b (sq_nonneg (1 + ‖y‖))]
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg a (sq_nonneg (1 + ‖y‖))]

/-- The zero field on `ℝ³` is a test field (`IsTestField`): it is smooth, has compact support and is
divergence free. -/
theorem isTest_zero : IsTestField (0 : Space → Space) := by
  refine ⟨contDiff_const, HasCompactSupport.zero, fun y => ?_⟩
  simp [divergenceAt]

/-- The sum `f + g` of two test fields `f` and `g` on `ℝ³` (`IsTestField`) is a test field: smooth,
with compact support and divergence free. The divergence is additive on differentiable fields. -/
theorem isTestField_add {f g : Space → Space} (hf : IsTestField f) (hg : IsTestField g) :
    IsTestField (f + g) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun y => ?_⟩
  have hfy := hf.2.2 y
  have hgy := hg.2.2 y
  unfold divergenceAt at hfy hgy ⊢
  have e : fderiv ℝ (f + g) y = fderiv ℝ f y + fderiv ℝ g y :=
    fderiv_add (hf.1.differentiable (by simp) y) (hg.1.differentiable (by simp) y)
  rw [e]
  simp only [_root_.add_apply, PiLp.add_apply, Finset.sum_add_distrib, hfy, hgy,
    add_zero]

/-- For every real `c` and every test field `f` on `ℝ³` (`IsTestField f`), the multiple `c • f` is a
test field. The divergence of `c • f` is `c` times the divergence of `f`. -/
theorem isTestField_smul (c : ℝ) {f : Space → Space} (hf : IsTestField f) :
    IsTestField (c • f) := by
  refine ⟨hf.1.const_smul c, hf.2.1.smul_left (f := fun _ => c), fun y => ?_⟩
  have hfy := hf.2.2 y
  unfold divergenceAt at hfy ⊢
  have e : fderiv ℝ (c • f) y = c • fderiv ℝ f y :=
    fderiv_const_smul (hf.1.differentiable (by simp) y) c
  rw [e]
  simp only [_root_.smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hfy,
    mul_zero]

/-- A test field `φ` on `ℝ³` (`IsTestField φ`) is differentiable at every point `y` of `ℝ³`. -/
theorem diffAt_test {φ : Space → Space} (hφ : IsTestField φ) (y : Space) :
    DifferentiableAt ℝ φ y :=
  (hφ.1.differentiable (by simp)).differentiableAt

end

open MeasureTheory Set Real in
open scoped ENNReal ContDiff SchwartzMap FourierTransform in
/-- The difference `f - g` of two decay fields `f` and `g` on `ℝ³` (`IsDecayField`) is a decay
field. Smoothness and zero divergence pass to the difference, and the sum of the two constants
bounds `f - g` and its derivative. -/
theorem decay_sub {f g : Space → Space} (hf : IsDecayField f) (hg : IsDecayField g) :
    IsDecayField (f - g) := by
  obtain ⟨hf1, hf2, C, hC⟩ := hf
  obtain ⟨hg1, hg2, D, hD⟩ := hg
  have e : ∀ y, fderiv ℝ (f - g) y = fderiv ℝ f y - fderiv ℝ g y := fun y =>
    fderiv_sub ((hf1.differentiable (by simp)) y) ((hg1.differentiable (by simp)) y)
  refine ⟨hf1.sub hg1, fun y => ?_, C + D, fun y => ⟨?_, ?_⟩⟩
  · have a := hf2 y
    have b := hg2 y
    simp only [divergenceAt, e] at a b ⊢
    simp [Finset.sum_sub_distrib, a, b]
  · calc ‖(f - g) y‖ ≤ ‖f y‖ + ‖g y‖ := norm_sub_le _ _
      _ ≤ C / (1 + ‖y‖) + D / (1 + ‖y‖) := add_le_add (hC y).1 (hD y).1
      _ = (C + D) / (1 + ‖y‖) := by ring
  · calc ‖fderiv ℝ (f - g) y‖ ≤ ‖fderiv ℝ f y‖ + ‖fderiv ℝ g y‖ := by rw [e]; exact norm_sub_le _ _
      _ ≤ C / (1 + ‖y‖) ^ 2 + D / (1 + ‖y‖) ^ 2 := add_le_add (hC y).2 (hD y).2
      _ = (C + D) / (1 + ‖y‖) ^ 2 := by ring

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal Topology in
/-- For a linear isometry `R` of `ℝ³`, an almost everywhere strongly measurable field `f` on `ℝ³`
and a real `ρ`, the fields `pushForward R f` and `f` have the same `L⁶` norm (`eLpNorm` with
exponent `6`) on the open ball of centre `0` and radius `ρ`. The isometry preserves the norm,
Lebesgue measure and the ball. -/
theorem ballNormRot (R : Breakdown.Space ≃ₗᵢ[ℝ] Breakdown.Space) {f : Breakdown.Space → Breakdown.Space}
    (hf : AEStronglyMeasurable f volume) (ρ : ℝ) :
    eLpNorm (Breakdown.pushForward R f) 6 (volume.restrict (Metric.ball (0 : Breakdown.Space) ρ)) =
      eLpNorm f 6 (volume.restrict (Metric.ball (0 : Breakdown.Space) ρ)) := by
  have h1 : eLpNorm (Breakdown.pushForward R f) 6 (volume.restrict (Metric.ball (0 : Breakdown.Space) ρ)) =
      eLpNorm (f ∘ (R.symm : Breakdown.Space → Breakdown.Space)) 6
        (volume.restrict (Metric.ball (0 : Breakdown.Space) ρ)) := by
    have hg : AEStronglyMeasurable (f ∘ (R.symm : Breakdown.Space → Breakdown.Space)) volume :=
      hf.comp_measurePreserving R.symm.measurePreserving
    refine eLpNorm_congr_norm_ae (R.continuous.comp_aestronglyMeasurable hg).restrict hg.restrict
      (Eventually.of_forall fun y => ?_)
    simp [Breakdown.pushForward]
  have hmp : MeasurePreserving (R.symm : Breakdown.Space → Breakdown.Space)
      (volume.restrict (Metric.ball (0 : Breakdown.Space) ρ))
      (volume.restrict (Metric.ball (0 : Breakdown.Space) ρ)) := by
    have := (R.symm.measurePreserving).restrict_preimage
      (s := Metric.ball (0 : Breakdown.Space) ρ) Metric.isOpen_ball.measurableSet
    rwa [ballPreimageRot] at this
  rw [h1, eLpNorm_comp_measurePreserving hf.restrict hmp]

end Breakdown

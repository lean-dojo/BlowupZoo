/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Localized.CorrectionProfile
import EulerBlowup.Boundary.Localized.Gradient
import PDE.Fluid.Euler.Axisymmetric.CylinderStreamExistence
import PDE.Fluid.Incompressible.HalfPlane.WeightedStreamBounds
import PDE.FDeriv.Laplacian.Product
import PDE.FDeriv.Laplacian.Congruence
import PDE.FDeriv.Laplacian.Regularity
import PDE.FDeriv.Calculus
import PDE.FDeriv.Reflection.Coordinate
import PDE.FDeriv.PartialDeriv.Energy
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import PDE.Spaces.Sobolev.Boundary.Geometry.HalfSpace

/-!
# Pointwise bounds for the corrected source (Part I, Proposition 6.9)

## Motivation

Proposition 6.9 says that the corrected localization error `Z` is small in the weighted space
`X₁`. Which pointwise bounds of `Z` and of its gradient, near the origin and far from it, give
this, and from which bounds of the stream function do they follow? (step 2 of the Euler outline,
the elliptic estimates; question `bb-euler`)

## The idea

Chen and Hou, Part I, Proposition 6.9, show that the sources `Z₁,₄ + Z₂,₄` of the localized
equation (6.19) with `i = 4`, after the rank-one correction

```text
Z = Z₁,₄ + Z₂,₄ - ∂_xy Z₂,₄(0) (-Δκ),   κ = -(x y³/6) χ,
```

are small in the weighted space `X₁` of the Boussinesq energy, (6.34). The profile `κ` and the
corrected source `Z` are defined in `Localized/CorrectionProfile.lean`. Near the origin
`-Δκ = x y`, which removes the quadratic term `∂_xy Z₂,₄(0) x y` of `Z₂,₄`
(`neg_laplacian_correctionProfile`); and `∂_xy Z₂,₄(0) = (3/4) C_l² ∂_xy φ†(0)`
(`mixedDeriv_potentialSource_zero`).

This module proves the pointwise estimates behind (6.34), assuming the conclusions of
Propositions 6.6-6.8 with a common constant `B` (the gradient bound on `|x| ≤ 2R₂`, the improved
bound (6.25) for `8S ≤ |x| ≤ R₁/2`, the Hessian bound on `|x| ≤ R₃`, the expansion of
Proposition 6.8 with `α = 1` on `|x| ≤ 2`, and `|∂_xy φ†(0)| ≤ B`), with `β = 1/16` and the
weighted vorticity bound `M`. With `D = C_l S (B + M)` and `E = C_l (B + M)`:

* `|Z(x)| ≤ K D x₀ |x|²` and `|∇Z(x)| ≤ K D |x|²` for `|x| ≤ 1` in the quadrant;
* `|Z(x)| |x|^{1/16} ≤ K D` for `|x| ≥ 1`;
* `|Z(x)| ≤ K E x₀` in the quadrant and `|∇Z(x)| ≤ K E` on the closed upper half-plane
  (`exists_correctedSource_pointwise`).

These are the bounds (6.37)-(6.39) of the printed proof, in the form in which they are proved
here: near the origin the factor `x₀` comes from oddness, the negative powers on the support of
`Z₁,₄` use the lower bound `|x| ≥ R₄`, and the logarithm of Lemma 6.4 is absorbed by
`t^{1/16} (1 + |log t|) ≤ 17` on `(0, 1]`.

The upper half-plane is split into the regions `|x| < 3`, `3 ≤ |x| < 8S`, `8S ≤ |x| ≤ 2R₄` and
`|x| > 2R₄`. In each region the value and the gradient of every factor of `Z` are bounded at the
point, and the bounds are combined by the product rule; beyond `2R₄` the source vanishes. The
commutator part `Z₁,₄` is supported where the cutoff `χ₄` varies, in `R₄ ≤ |x| ≤ 2R₄`. Near the
origin the expansion of Proposition 6.8 and `-Δκ = x y` give the order `|x|³`. The bound by `x₀`
follows from the gradient bound along horizontal segments, since `Z` is odd in `x₀` and so
vanishes on the axis.

## Main results

* `exists_correctedSource_pointwise`: there are `ν > 0` and an absolute constant `K` such that
  for **all** supported rescaled streams with `C_l (1 + S) < ν`, all `M` and `B` with the stated
  bounds of `Ω†` and of `φ†`, the corrected source `Z` is `C¹` and satisfies the five bounds
  above.
* `mixedDeriv_potentialSource_zero`: `∂_xy Z₂,₄(0) = (3/4) C_l² ∂_xy φ†(0)` for all supported
  rescaled streams.

## Relations

The localized quantities (`weightedStream`, `localCutoff`, `commutatorSource`,
`potentialSource`) are defined in `Localized/Setting.lean`, and the profile `κ` with
`correctedSource` in `Localized/CorrectionProfile.lean`.

`Localized/Correction.lean` supplies the hypotheses from Propositions 6.6-6.8 and turns the
pointwise bounds into Proposition 6.9. `Velocity/MainTerms.lean` uses
`mixedDeriv_potentialSource_zero` to identify the rank-one term of the main stream.

## What stays open

Nothing in this module. The conclusions of Propositions 6.6-6.8 are hypotheses here; they are
proved in `Localized/Gradient.lean`, `Localized/Hessian.lean` and `Localized/Expansion.lean`. The
constant `K` is `2^40 (1 + C_χ + C_κ)` with two constants of the cutoffs that are not computed,
and `ν = 4⁻⁶`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Proposition 6.9, (6.34)-(6.39).
-/

@[expose] public noncomputable section

open PDE (laplacian)
open Set Filter Metric GreenFunction SobolevSpace
open scoped Topology

open SobolevSpace.Approximation (radialCutoff)

open PDE (norm_partialDeriv_le_norm_fderiv partialDeriv_comp_coord partialDeriv_congr_nhds
  partialDeriv_mul partialDeriv_add partialDeriv_sum)
open Euler.Cylinder (differentiableAt_comp_coord)
open SobolevSpace.HalfSpace (closure_upper_two)
open Real (rpow_le_self_of_one_le rpow_le_self_of_le_one)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

local notation "𝐑" => PDE.Common.coordinateReflection

/-! ### Value and derivative bounds at a point -/

/-- `f` is differentiable at `x` with `|f x| ≤ v` and `‖Df(x)‖ ≤ d`. -/
private def Bnd (f : ℝ^2 → ℝ) (x : ℝ^2) (v d : ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧ |f x| ≤ v ∧ ‖fderiv ℝ f x‖ ≤ d

private theorem Bnd.mul {f g : ℝ^2 → ℝ} {x : ℝ^2} {a da b db : ℝ} (hf : Bnd f x a da)
    (hg : Bnd g x b db) : Bnd (fun y ↦ f y * g y) x (a * b) (a * db + b * da) := by
  obtain ⟨hfd, hfv, hfD⟩ := hf
  obtain ⟨hgd, hgv, hgD⟩ := hg
  have ha : 0 ≤ a := (abs_nonneg _).trans hfv
  have hb : 0 ≤ b := (abs_nonneg _).trans hgv
  refine ⟨hfd.mul hgd, ?_, ?_⟩
  · rw [abs_mul]; exact mul_le_mul hfv hgv (abs_nonneg _) ha
  · rw [(hfd.hasFDerivAt.fun_mul hgd.hasFDerivAt).fderiv]
    calc ‖f x • fderiv ℝ g x + g x • fderiv ℝ f x‖
        ≤ ‖f x • fderiv ℝ g x‖ + ‖g x • fderiv ℝ f x‖ := norm_add_le _ _
      _ = |f x| * ‖fderiv ℝ g x‖ + |g x| * ‖fderiv ℝ f x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ a * db + b * da :=
          add_le_add (mul_le_mul hfv hgD (norm_nonneg _) ha) (mul_le_mul hgv hfD (norm_nonneg _) hb)

private theorem Bnd.add {f g : ℝ^2 → ℝ} {x : ℝ^2} {a da b db : ℝ} (hf : Bnd f x a da)
    (hg : Bnd g x b db) : Bnd (fun y ↦ f y + g y) x (a + b) (da + db) := by
  obtain ⟨hfd, hfv, hfD⟩ := hf
  obtain ⟨hgd, hgv, hgD⟩ := hg
  refine ⟨hfd.add hgd, (abs_add_le _ _).trans (add_le_add hfv hgv), ?_⟩
  rw [(hfd.hasFDerivAt.fun_add hgd.hasFDerivAt).fderiv]
  exact (norm_add_le _ _).trans (add_le_add hfD hgD)

private theorem Bnd.sub {f g : ℝ^2 → ℝ} {x : ℝ^2} {a da b db : ℝ} (hf : Bnd f x a da)
    (hg : Bnd g x b db) : Bnd (fun y ↦ f y - g y) x (a + b) (da + db) := by
  obtain ⟨hfd, hfv, hfD⟩ := hf
  obtain ⟨hgd, hgv, hgD⟩ := hg
  refine ⟨hfd.sub hgd, (abs_sub _ _).trans (add_le_add hfv hgv), ?_⟩
  rw [(hfd.hasFDerivAt.fun_sub hgd.hasFDerivAt).fderiv]
  exact (norm_sub_le _ _).trans (add_le_add hfD hgD)

private theorem Bnd.const_mul {f : ℝ^2 → ℝ} {x : ℝ^2} {a da : ℝ} (k : ℝ) (hf : Bnd f x a da) :
    Bnd (fun y ↦ k * f y) x (|k| * a) (|k| * da) := by
  obtain ⟨hfd, hfv, hfD⟩ := hf
  refine ⟨(differentiableAt_const k).mul hfd, ?_, ?_⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hfv (abs_nonneg _)
  · rw [(hfd.hasFDerivAt.const_mul k).fderiv, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hfD (abs_nonneg _)

private theorem Bnd.mono {f : ℝ^2 → ℝ} {x : ℝ^2} {a da a' da' : ℝ} (hf : Bnd f x a da)
    (ha : a ≤ a') (hda : da ≤ da') : Bnd f x a' da' :=
  ⟨hf.1, hf.2.1.trans ha, hf.2.2.trans hda⟩

private theorem Bnd.congr {f g : ℝ^2 → ℝ} {x : ℝ^2} {a da : ℝ} (h : f =ᶠ[𝓝 x] g)
    (hg : Bnd g x a da) : Bnd f x a da := by
  obtain ⟨hgd, hgv, hgD⟩ := hg
  refine ⟨hgd.congr_of_eventuallyEq h, ?_, ?_⟩
  · rw [h.eq_of_nhds]; exact hgv
  · rw [h.fderiv_eq]; exact hgD

private theorem Bnd.of_eventuallyEq_zero {f : ℝ^2 → ℝ} {x : ℝ^2} (h : f =ᶠ[𝓝 x] fun _ ↦ 0) :
    Bnd f x 0 0 :=
  Bnd.congr h ⟨differentiableAt_const _, by simp, by simp⟩

private theorem abs_partialDeriv_le_norm_fderiv (f : ℝ^2 → ℝ) (x : ℝ^2) (j : Fin 2) :
    |(∂[j] f) x| ≤ ‖fderiv ℝ f x‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_partialDeriv_le_norm_fderiv j f x

/-! ### The cutoff -/

private theorem contDiff_scaled (R : ℝ) (k : ℕ) :
    ContDiff ℝ k (radialCutoff (n := 2) R) := by
  exact SobolevSpace.Approximation.contDiff_radialCutoff (n := 2) R (k := (k : ℕ∞))

private theorem exists_cutoff_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ x : ℝ^2,
    Bnd (radialCutoff R) x 1 (C * R⁻¹) ∧
    (∀ j : Fin 2, Bnd (∂[j] (radialCutoff R)) x (C * R⁻¹) (C * R⁻¹ ^ 2)) ∧
    Bnd (laplacian (radialCutoff R)) x (C * R⁻¹ ^ 2) (C * R⁻¹ ^ 3) := by
  choose C₁ hC₁ using fun i : Fin 2 ↦
    SobolevSpace.Approximation.exists_abs_partialDeriv_radialCutoff_le (n := 2) i
  choose C₂ hC₂ using fun i j : Fin 2 ↦
    SobolevSpace.Approximation.exists_abs_partialDeriv_partialDeriv_radialCutoff_le (n := 2) i j
  choose C₃ hC₃ using fun i j k : Fin 2 ↦
    SobolevSpace.Approximation.exists_abs_partialDeriv_partialDeriv_partialDeriv_radialCutoff_le
      (n := 2) i j k
  obtain ⟨CL, hCL0, hCL⟩ := SobolevSpace.Approximation.exists_abs_laplacian_radialCutoff_le (n := 2)
  set A : ℝ := ∑ i, C₁ i + ∑ i, ∑ j, C₂ i j + ∑ i, ∑ j, ∑ k, C₃ i j k + CL
  have hC₁A : ∀ i, C₁ i ≤ A := fun i ↦ by
    have h1 : C₁ i ≤ ∑ i, C₁ i :=
      Finset.single_le_sum (fun i _ ↦ (hC₁ i).1) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i, ∑ j, C₂ i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hC₂ i j).1
    have h3 : 0 ≤ ∑ i, ∑ j, ∑ k, C₃ i j k := Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ (hC₃ i j k).1
    linarith
  have hC₂A : ∀ i j, C₂ i j ≤ A := fun i j ↦ by
    have h1 : C₂ i j ≤ ∑ j, C₂ i j :=
      Finset.single_le_sum (fun j _ ↦ (hC₂ i j).1) (Finset.mem_univ j)
    have h1' : ∑ j, C₂ i j ≤ ∑ i, ∑ j, C₂ i j :=
      Finset.single_le_sum (f := fun i ↦ ∑ j, C₂ i j)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hC₂ i j).1) (Finset.mem_univ i)
    have h0 : 0 ≤ ∑ i, C₁ i := Finset.sum_nonneg fun i _ ↦ (hC₁ i).1
    have h3 : 0 ≤ ∑ i, ∑ j, ∑ k, C₃ i j k := Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ (hC₃ i j k).1
    linarith
  have hC₃A : ∀ i j k, C₃ i j k ≤ A := fun i j k ↦ by
    have h1 : C₃ i j k ≤ ∑ k, C₃ i j k :=
      Finset.single_le_sum (fun k _ ↦ (hC₃ i j k).1) (Finset.mem_univ k)
    have h1' : ∑ k, C₃ i j k ≤ ∑ j, ∑ k, C₃ i j k :=
      Finset.single_le_sum (f := fun j ↦ ∑ k, C₃ i j k)
        (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ (hC₃ i j k).1) (Finset.mem_univ j)
    have h1'' : ∑ j, ∑ k, C₃ i j k ≤ ∑ i, ∑ j, ∑ k, C₃ i j k :=
      Finset.single_le_sum (f := fun i ↦ ∑ j, ∑ k, C₃ i j k)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ (hC₃ i j k).1)
        (Finset.mem_univ i)
    have h0 : 0 ≤ ∑ i, C₁ i := Finset.sum_nonneg fun i _ ↦ (hC₁ i).1
    have h2 : 0 ≤ ∑ i, ∑ j, C₂ i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hC₂ i j).1
    linarith
  have hCLA : CL ≤ A := by
    have h0 : 0 ≤ ∑ i, C₁ i := Finset.sum_nonneg fun i _ ↦ (hC₁ i).1
    have h2 : 0 ≤ ∑ i, ∑ j, C₂ i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hC₂ i j).1
    have h3 : 0 ≤ ∑ i, ∑ j, ∑ k, C₃ i j k := Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ (hC₃ i j k).1
    linarith
  have hA : 0 ≤ A := (hC₁ 0).1.trans (hC₁A 0)
  refine ⟨4 * A, by positivity, fun R hR x ↦ ⟨?_, fun j ↦ ?_, ?_⟩⟩
  · have hRi : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
    refine ⟨((contDiff_scaled R 1).differentiable one_ne_zero) x, ?_, ?_⟩
    · rw [abs_of_nonneg (SobolevSpace.Approximation.radialCutoff_nonneg R x)]
      exact SobolevSpace.Approximation.radialCutoff_le_one R x
    · refine (PDE.norm_fderiv_le_sum_norm_partialDeriv _ x).trans ?_
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      have h0 := (hC₁ 0).2 R hR x
      have h1 := (hC₁ 1).2 R hR x
      have hA0 : 0 ≤ A * R⁻¹ := mul_nonneg hA hRi
      linarith [mul_le_mul_of_nonneg_right (hC₁A 0) hRi, mul_le_mul_of_nonneg_right (hC₁A 1) hRi]
  · have hRi : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
    refine ⟨(((contDiff_scaled R 2).partialDeriv j (by norm_num) :
      ContDiff ℝ 1 _).differentiable one_ne_zero) x, ?_, ?_⟩
    · have := (hC₁ j).2 R hR x
      have hA0 : 0 ≤ A * R⁻¹ := mul_nonneg hA hRi
      linarith [mul_le_mul_of_nonneg_right (hC₁A j) hRi]
    · refine (PDE.norm_fderiv_le_sum_norm_partialDeriv _ x).trans ?_
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      have h0 := (hC₂ 0 j).2 R hR x
      have h1 := (hC₂ 1 j).2 R hR x
      have hR2 : 0 ≤ R⁻¹ ^ 2 := by positivity
      have hA0 : 0 ≤ A * R⁻¹ ^ 2 := mul_nonneg hA hR2
      linarith [mul_le_mul_of_nonneg_right (hC₂A 0 j) hR2,
        mul_le_mul_of_nonneg_right (hC₂A 1 j) hR2]
  · have hRi : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
    have hR2 : 0 ≤ R⁻¹ ^ 2 := by positivity
    have hR3 : 0 ≤ R⁻¹ ^ 3 := by positivity
    refine ⟨(((contDiff_scaled R 3).coordinate_laplacian (k := 1) (by norm_num)).differentiable
      one_ne_zero) x, ?_, ?_⟩
    · have := hCL R hR x
      have hA0 : 0 ≤ A * R⁻¹ ^ 2 := mul_nonneg hA hR2
      linarith [mul_le_mul_of_nonneg_right hCLA hR2]
    · refine (PDE.norm_fderiv_le_sum_norm_partialDeriv _ x).trans ?_
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      have hsum : ∀ i : Fin 2, (∂[i] (laplacian (radialCutoff R))) x =
          ∑ k : Fin 2, (∂[i] (∂[k] (∂[k] (radialCutoff R)))) x := by
        intro i
        have hfun : laplacian (radialCutoff (n := 2) R) =
            fun y ↦ ∑ k ∈ Finset.univ, (∂[k] (∂[k] (radialCutoff R))) y := by
          funext y; rfl
        rw [hfun, partialDeriv_sum Finset.univ (fun k _ ↦
          ((((contDiff_scaled R 3).partialDeriv k (by norm_num) : ContDiff ℝ 2 _).partialDeriv k
            (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero) x)]
      rw [hsum 0, hsum 1, Fin.sum_univ_two, Fin.sum_univ_two]
      have e1 := (hC₃ 0 0 0).2 R hR x
      have e2 := (hC₃ 0 1 1).2 R hR x
      have e3 := (hC₃ 1 0 0).2 R hR x
      have e4 := (hC₃ 1 1 1).2 R hR x
      have := abs_add_le ((∂[(0 : Fin 2)] (∂[(0 : Fin 2)] (∂[(0 : Fin 2)]
        (radialCutoff R)))) x)
        ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] (radialCutoff R)))) x)
      have := abs_add_le ((∂[(1 : Fin 2)] (∂[(0 : Fin 2)] (∂[(0 : Fin 2)]
        (radialCutoff R)))) x)
        ((∂[(1 : Fin 2)] (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] (radialCutoff R)))) x)
      nlinarith [mul_le_mul_of_nonneg_right (hC₃A 0 0 0) hR3,
        mul_le_mul_of_nonneg_right (hC₃A 0 1 1) hR3, mul_le_mul_of_nonneg_right (hC₃A 1 0 0) hR3,
        mul_le_mul_of_nonneg_right (hC₃A 1 1 1) hR3]

/-! ### The potential factor -/

/-- The factor `q = (3/4) C_l² / r²` of the potential source. -/
private def potentialFactor (c : ℝ) (x : ℝ^2) : ℝ :=
  3 / 4 * c ^ 2 / radius c x ^ 2

private theorem potentialSource_eq_mul (c : ℝ) (i : ℕ) (φ : ℝ^2 → ℝ) (x : ℝ^2) :
    potentialSource c i φ x =
      potentialFactor c x * weightedStream c φ x * localCutoff c i x := rfl

private def factorProfile (c t : ℝ) : ℝ := 3 / 4 * c ^ 2 / (1 - c * t) ^ 2

private theorem potentialFactor_eq (c : ℝ) :
    potentialFactor c = fun y : ℝ^2 ↦ factorProfile c (y 1) := rfl

private theorem hasDerivAt_factorProfile (c : ℝ) {t : ℝ} (ht : 1 - c * t ≠ 0) :
    HasDerivAt (factorProfile c) (3 / 2 * c ^ 3 / (1 - c * t) ^ 3) t := by
  have hu : HasDerivAt (fun t : ℝ ↦ 1 - c * t) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub 1
  have h := (hasDerivAt_const t (3 / 4 * c ^ 2)).div (hu.pow 2) (pow_ne_zero 2 ht)
  unfold factorProfile
  convert h using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem radius_bounds {c : ℝ} (hc : 0 ≤ c) {x : ℝ^2} (hx : c * |x 1| ≤ 1 / 2) :
    1 / 2 ≤ radius c x ∧ radius c x ≤ 3 / 2 := by
  unfold radius
  have := abs_le.mp (show |c * x 1| ≤ 1 / 2 by rwa [abs_mul, abs_of_nonneg hc])
  constructor <;> linarith [this.1, this.2]

private theorem bnd_potentialFactor {c : ℝ} (hc : 0 ≤ c) {x : ℝ^2} (hx : c * |x 1| ≤ 1 / 2) :
    Bnd (potentialFactor c) x (3 * c ^ 2) (12 * c ^ 3) := by
  obtain ⟨hr1, hr2⟩ := radius_bounds hc hx
  have hr0 : radius c x ≠ 0 := by linarith
  have hD := hasDerivAt_factorProfile c (t := x 1) hr0
  have hdiff : DifferentiableAt ℝ (potentialFactor c) x := by
    rw [potentialFactor_eq]
    exact differentiableAt_comp_coord (i := 1) hD.differentiableAt
  refine ⟨hdiff, ?_, ?_⟩
  · unfold potentialFactor
    have hsq : 1 / 4 ≤ radius c x ^ 2 := by nlinarith
    rw [abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg c]
  · refine (PDE.norm_fderiv_le_sum_norm_partialDeriv _ x).trans ?_
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [potentialFactor_eq, partialDeriv_comp_coord 0 1 hD.differentiableAt,
      partialDeriv_comp_coord 1 1 hD.differentiableAt, hD.deriv]
    simp only [zero_ne_one, ↓reduceIte, zero_smul, abs_zero, one_smul, zero_add]
    have hr : radius c x = 1 - c * x 1 := rfl
    rw [← hr, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2 * c ^ 3),
      abs_of_pos (by positivity : (0 : ℝ) < radius c x ^ 3), div_le_iff₀ (by positivity)]
    have hcube : 1 / 8 ≤ radius c x ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hr1 3
      norm_num at this ⊢; linarith
    nlinarith [pow_nonneg hc 3]

/-- `|q(x) - q(0)| ≤ 6 C_l³ y` for `0 ≤ y` and `C_l y ≤ 1/2`. -/
private theorem abs_potentialFactor_sub_le {c : ℝ} (hc : 0 ≤ c) {x : ℝ^2} (hx0 : 0 ≤ x 1)
    (hx : c * x 1 ≤ 1 / 2) : |potentialFactor c x - 3 / 4 * c ^ 2| ≤ 6 * c ^ 3 * x 1 := by
  have hcx : 0 ≤ c * x 1 := mul_nonneg hc hx0
  have hr : radius c x = 1 - c * x 1 := rfl
  have hr1 : 1 / 2 ≤ radius c x := by rw [hr]; linarith
  have hr2 : radius c x ≤ 1 := by rw [hr]; linarith
  have hsq : 1 / 4 ≤ radius c x ^ 2 := by nlinarith
  unfold potentialFactor
  have hkey : 3 / 4 * c ^ 2 / radius c x ^ 2 - 3 / 4 * c ^ 2 =
      3 / 4 * c ^ 2 * (c * x 1 * (2 - c * x 1)) / radius c x ^ 2 := by
    have hne : radius c x ≠ 0 := by linarith
    field_simp
    rw [hr]
    ring
  rw [hkey, abs_of_nonneg (by
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (by positivity) (mul_nonneg hcx (by linarith))), div_le_iff₀ (by positivity)]
  have h1 : c * x 1 * (2 - c * x 1) ≤ 2 * (c * x 1) := by nlinarith
  have h2 : 3 / 4 * c ^ 2 * (c * x 1 * (2 - c * x 1)) ≤ 3 / 2 * c ^ 3 * x 1 := by
    nlinarith [sq_nonneg c]
  nlinarith [mul_nonneg (pow_nonneg hc 3) hx0]

private theorem contDiffAt_potentialFactor {c : ℝ} {x : ℝ^2} (hx : radius c x ≠ 0) :
    ContDiffAt ℝ 2 (potentialFactor c) x := by
  unfold potentialFactor radius
  have hlin : ContDiffAt ℝ 2 (fun y : ℝ^2 ↦ 1 - c * y 1) x :=
    (contDiff_const.sub (contDiff_const.mul
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff)).contDiffAt
  exact contDiffAt_const.div (hlin.pow 2) (pow_ne_zero 2 hx)

/-! ### The weighted stream function near the origin -/

private theorem weightedStream_boundary {c : ℝ} {ω φ : ℝ^2 → ℝ} (hφ : IsRescaledStream c ω φ)
    {x : ℝ^2} (hx : x 1 = 0) : weightedStream c φ x = 0 := by
  simp [weightedStream, hφ.boundary x (Or.inl hx)]

private theorem weightedStream_axis {c : ℝ} {ω φ : ℝ^2 → ℝ} (hφ : IsRescaledStream c ω φ)
    {x : ℝ^2} (hx1 : 0 ≤ x 1) (hx0 : x 0 = 0) : weightedStream c φ x = 0 := by
  have hR : 𝐑 0 x = x := by
    ext k
    fin_cases k
    · simp [PDE.Common.coordinateReflection_apply_same, hx0]
    · exact PDE.Common.coordinateReflection_apply_of_ne 0 1 (by decide) x
  have h := weightedStream_coordinateReflection hφ hx1
  rw [hR] at h
  linarith

private theorem differentiableAt_partialDeriv_weightedStream {c : ℝ} (hc : 0 < c)
    {φ : ℝ^2 → ℝ} (hφ : ContDiff ℝ 2 φ) {x : ℝ^2} (hx : ‖x‖ < 1 / c) (j : Fin 2) :
    DifferentiableAt ℝ (∂[j] (weightedStream c φ)) x :=
  ((contDiffAt_weightedStream hc hφ hx).partialDeriv j (k := 1) (by norm_num)).differentiableAt
    one_ne_zero

/-- **The quadratic coefficient of `Z₂,₄`.** `∂_xy Z₂,₄(0) = (3/4) C_l² ∂_xy φ†(0)`: near the
origin `χ₄ = 1`, the factor `C_l²/r²` depends on `y` only and equals `C_l²` at the origin, and
`φ†(0) = 0`, `∂_x φ†(0) = 0` on the wall. -/
theorem mixedDeriv_potentialSource_zero {c S : ℝ} {ω φ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S ω φ) :
    (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource c 4 φ))) 0 =
      3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 := by
  have hc := hS.scale_pos
  have hφ := hS.stream
  have hR := cutoffRadius_pos hc 4
  set ρ : ℝ := min (cutoffRadius c 4) (1 / (2 * c))
  have hρ : 0 < ρ := lt_min hR (by positivity)
  have hhalf : 1 / (2 * c) < 1 / c := by
    rw [div_lt_div_iff₀ (by positivity) hc]; linarith
  have hU : ∀ y ∈ ball (0 : ℝ^2) ρ, ‖y‖ < 1 / c ∧ ‖y‖ < cutoffRadius c 4 ∧ radius c y ≠ 0 := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    have h1 : ‖y‖ < 1 / c := (hy.trans_le (min_le_right _ _)).trans hhalf
    refine ⟨h1, hy.trans_le (min_le_left _ _), (radius_pos_of_norm_lt hc h1).ne'⟩
  have hloc : ∀ y ∈ ball (0 : ℝ^2) ρ, potentialSource c 4 φ =ᶠ[𝓝 y]
      fun z ↦ potentialFactor c z * weightedStream c φ z := by
    intro y hy
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    rw [potentialSource_eq_mul, localCutoff_eq_one hc (hU z hz).2.1.le, mul_one]
  have h1 : ∂[(1 : Fin 2)] (potentialSource c 4 φ) =ᶠ[𝓝 0]
      fun y ↦ (∂[(1 : Fin 2)] (potentialFactor c)) y * weightedStream c φ y +
        potentialFactor c y * (∂[(1 : Fin 2)] (weightedStream c φ)) y := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with y hy
    rw [partialDeriv_congr_nhds 1 (hloc y hy),
      partialDeriv_mul ((contDiffAt_potentialFactor (hU y hy).2.2).differentiableAt (by norm_num))
        ((contDiffAt_weightedStream hc hφ.contDiff (hU y hy).1).differentiableAt (by norm_num))]
  have h0c : ‖(0 : ℝ^2)‖ < 1 / c := by simp only [norm_zero, one_div, inv_pos]; positivity
  have hr0 : radius c (0 : ℝ^2) ≠ 0 := by simp [radius]
  have hq := contDiffAt_potentialFactor hr0
  have hw := contDiffAt_weightedStream hc hφ.contDiff h0c
  have hdq1 : DifferentiableAt ℝ (∂[(1 : Fin 2)] (potentialFactor c)) 0 :=
    (hq.partialDeriv 1 (k := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdw1 := differentiableAt_partialDeriv_weightedStream hc hφ.contDiff h0c 1
  rw [partialDeriv_congr_nhds 0 h1,
    partialDeriv_add
      (f := fun y ↦ (∂[(1 : Fin 2)] (potentialFactor c)) y * weightedStream c φ y)
      (g := fun y ↦ potentialFactor c y * (∂[(1 : Fin 2)] (weightedStream c φ)) y)
      (hdq1.mul (hw.differentiableAt (by norm_num)))
      ((hq.differentiableAt (by norm_num)).mul hdw1),
    partialDeriv_mul hdq1 (hw.differentiableAt (by norm_num)),
    partialDeriv_mul (hq.differentiableAt (by norm_num)) hdw1]
  have hw0 : weightedStream c φ 0 = 0 := weightedStream_boundary hφ (by simp)
  have hvan : PDE.Common.VanishesOnCoordinateHyperplane (1 : Fin 2) (weightedStream c φ) :=
    fun y hy ↦ weightedStream_boundary hφ hy
  have hdw0 : (∂[(0 : Fin 2)] (weightedStream c φ)) 0 = 0 :=
    hvan.partialDeriv_eq_zero_of_ne (by decide) (by simp [PDE.Common.coordinateHyperplane])
      (hw.differentiableAt (by norm_num))
  have hdq0 : (∂[(0 : Fin 2)] (potentialFactor c)) 0 = 0 := by
    have hD := hasDerivAt_factorProfile c (t := (0 : ℝ^2) 1) (by simp)
    rw [potentialFactor_eq, partialDeriv_comp_coord 0 1 hD.differentiableAt]
    simp
  have hq0 : potentialFactor c 0 = 3 / 4 * c ^ 2 := by simp [potentialFactor, radius]
  rw [hw0, hdw0, hdq0, hq0]
  ring

/-! ### The hypotheses: conclusions of Propositions 6.6-6.8 -/

/-- The hypotheses of the pointwise estimates: the setting, the smallness `C_l (1 + S) < 4⁻⁶`,
the weighted vorticity bound with `α = 1`, `β = 1/16`, and the conclusions of Propositions
6.6-6.8 with a common constant `B`. -/
private structure Hyp (c S M B : ℝ) (ω φ : ℝ^2 → ℝ) : Prop where
  setting : IsSupportedRescaledStream c S ω φ
  small : c * (1 + S) < (4 ^ 6)⁻¹
  vort : ∀ y : ℝ^2, 0 < y 1 →
    |weightedVorticity c ω y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ)) ≤ M
  B_nonneg : 0 ≤ B
  grad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
    ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - 1 / 16 : ℝ))
  improved : ∀ x : ℝ^2, 0 ≤ x 1 → 8 * S ≤ ‖x‖ → ‖x‖ ≤ cutoffRadius c 1 / 2 →
    ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * (S ^ (3 - 1 / 16 : ℝ) / ‖x‖ ^ 2 +
      ‖x‖ ^ (1 - 1 / 16 : ℝ) * (c * S) ^ (2 - 1 / 16 : ℝ))
  hess : ∀ x : ℝ^2, 0 < x 1 → ‖x‖ ≤ cutoffRadius c 3 → ∀ i j : Fin 2,
    |(∂[i] (∂[j] (weightedStream c φ))) x| ≤ B
  expansion : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 →
    ‖fderiv ℝ (fun y ↦ weightedStream c φ y -
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 * (y 0 * y 1)) x‖ ≤
      B * ‖x‖ ^ (1 + 1 : ℝ) ∧
    |weightedStream c φ x -
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 * (x 0 * x 1)| ≤
      B * ‖x‖ ^ (2 + 1 : ℝ)
  mixed : |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0| ≤ B

section Hyp

variable {c S M B : ℝ} {ω φ : ℝ^2 → ℝ}

private theorem Hyp.c_pos (h : Hyp c S M B ω φ) : 0 < c := h.setting.scale_pos

private theorem Hyp.one_le (h : Hyp c S M B ω φ) : 1 ≤ S := h.setting.one_le

private theorem Hyp.cS_lt (h : Hyp c S M B ω φ) : c * S < 1 / 4096 := by
  have := h.small
  have hc := h.c_pos
  norm_num at this ⊢
  nlinarith

private theorem Hyp.c_lt (h : Hyp c S M B ω φ) : c < 1 / 4096 := by
  have := h.cS_lt
  have hc := h.c_pos
  nlinarith [h.one_le]

private theorem Hyp.M_nonneg (h : Hyp c S M B ω φ) : 0 ≤ M :=
  IncompressibleFlow.nonneg_of_weighted_le h.vort

private theorem cutoffRadius_four (c : ℝ) : cutoffRadius c 4 = (256 * c)⁻¹ := by
  unfold cutoffRadius; norm_num

private theorem inv_cutoffRadius_four (c : ℝ) : (cutoffRadius c 4)⁻¹ = 256 * c := by
  rw [cutoffRadius_four, inv_inv]

private theorem Hyp.eight_S_lt (h : Hyp c S M B ω φ) : 8 * S < cutoffRadius c 4 := by
  rw [cutoffRadius_four, lt_inv_comm₀ (by linarith [h.one_le]) (by linarith [h.c_pos])]
  have := h.cS_lt
  have hS := h.one_le
  rw [← one_div, lt_div_iff₀ (by positivity)]
  nlinarith

private theorem Hyp.three_lt (h : Hyp c S M B ω φ) : 3 < cutoffRadius c 4 := by
  rw [cutoffRadius_four, lt_inv_comm₀ (by norm_num) (by linarith [h.c_pos])]
  have := h.c_lt
  linarith

private theorem Hyp.two_R4_eq (h : Hyp c S M B ω φ) : 2 * cutoffRadius c 4 = (128 * c)⁻¹ := by
  rw [cutoffRadius_four]; have := h.c_pos; field_simp; norm_num

private theorem Hyp.two_R4_le_half (h : Hyp c S M B ω φ) :
    2 * cutoffRadius c 4 ≤ 1 / (2 * c) := two_mul_cutoffRadius_le h.c_pos (by norm_num)

private theorem Hyp.two_R4_le_R3 (h : Hyp c S M B ω φ) :
    2 * cutoffRadius c 4 ≤ cutoffRadius c 3 := by
  rw [cutoffRadius_succ]; have := cutoffRadius_pos h.c_pos 3; linarith

private theorem Hyp.two_R4_le_R1 (h : Hyp c S M B ω φ) :
    2 * cutoffRadius c 4 ≤ cutoffRadius c 1 / 2 := by
  have h1 : cutoffRadius c 4 = cutoffRadius c 1 / 64 := by
    rw [cutoffRadius_succ, cutoffRadius_succ, cutoffRadius_succ]; ring
  have := cutoffRadius_pos h.c_pos 1
  linarith

private theorem Hyp.two_R4_le_R2 (h : Hyp c S M B ω φ) :
    2 * cutoffRadius c 4 ≤ 2 * cutoffRadius c 2 := by
  have := cutoffRadius_anti h.c_pos (show 2 ≤ 4 by norm_num)
  linarith

private theorem Hyp.c_mul_le (h : Hyp c S M B ω φ) {x : ℝ^2}
    (hx : ‖x‖ ≤ 2 * cutoffRadius c 4) : c * ‖x‖ ≤ 1 / 128 := by
  have hc := h.c_pos
  rw [h.two_R4_eq] at hx
  calc c * ‖x‖ ≤ c * (128 * c)⁻¹ := mul_le_mul_of_nonneg_left hx hc.le
    _ = 1 / 128 := by field_simp

private theorem Hyp.c_mul_abs_le (h : Hyp c S M B ω φ) {x : ℝ^2}
    (hx : ‖x‖ ≤ 2 * cutoffRadius c 4) : c * |x 1| ≤ 1 / 2 := by
  have h1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
  have := h.c_mul_le hx
  nlinarith [h.c_pos]

private theorem Hyp.lt_inv_c (h : Hyp c S M B ω φ) {x : ℝ^2}
    (hx : ‖x‖ ≤ 2 * cutoffRadius c 4) : ‖x‖ < 1 / c := by
  have hc := h.c_pos
  have := h.c_mul_le hx
  rw [lt_div_iff₀ hc]
  linarith

private theorem Hyp.lt_inv_c_of_le_R2 (h : Hyp c S M B ω φ) {x : ℝ^2}
    (hx : ‖x‖ ≤ 2 * cutoffRadius c 2) : ‖x‖ < 1 / c := by
  have hc := h.c_pos
  have h2 := two_mul_cutoffRadius_le hc (show 1 ≤ 2 by norm_num)
  have : 1 / (2 * c) < 1 / c := by rw [div_lt_div_iff₀ (by positivity) hc]; linarith
  linarith

/-! ### Bounds for the pieces -/

/-- Near the origin: the stream function and its gradient from Proposition 6.6. -/
private theorem Hyp.bnd_w_near (h : Hyp c S M B ω φ) {x : ℝ^2} (hx1 : 0 ≤ x 1)
    (hx : ‖x‖ ≤ 2 * cutoffRadius c 2) :
    Bnd (weightedStream c φ) x (B * (‖x‖ * min ‖x‖ (‖x‖ ^ (1 - 1 / 16 : ℝ))))
      (B * min ‖x‖ (‖x‖ ^ (1 - 1 / 16 : ℝ))) := by
  have hc := h.c_pos
  have hφ := h.setting.stream
  refine ⟨(contDiffAt_weightedStream hc hφ.contDiff (h.lt_inv_c_of_le_R2 hx)).differentiableAt
    (by norm_num), ?_, h.grad x hx1 hx⟩
  have hmono : ∀ z ∈ closedBall (0 : ℝ^2) ‖x‖ ∩ {z | 0 ≤ z 1},
      ‖fderiv ℝ (weightedStream c φ) z‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - 1 / 16 : ℝ)) := by
    intro z hz
    have hzx : ‖z‖ ≤ ‖x‖ := by simpa using hz.1
    refine (h.grad z hz.2 (hzx.trans hx)).trans ?_
    apply mul_le_mul_of_nonneg_left _ h.B_nonneg
    exact min_le_min hzx (Real.rpow_le_rpow (norm_nonneg _) hzx (by norm_num))
  have hdiff : ∀ z ∈ closedBall (0 : ℝ^2) ‖x‖ ∩ {z | 0 ≤ z 1},
      DifferentiableAt ℝ (weightedStream c φ) z := by
    intro z hz
    have hzx : ‖z‖ ≤ ‖x‖ := by simpa using hz.1
    exact (contDiffAt_weightedStream hc hφ.contDiff
      (h.lt_inv_c_of_le_R2 (hzx.trans hx))).differentiableAt (by norm_num)
  have h0 : weightedStream c φ 0 = 0 := weightedStream_boundary hφ (by simp)
  have := abs_le_of_norm_fderiv_le_halfDisc hdiff h0 hmono (x := x) ⟨by simp, hx1⟩
  linarith [this, show B * min ‖x‖ (‖x‖ ^ (1 - 1 / 16 : ℝ)) * ‖x‖ =
    B * (‖x‖ * min ‖x‖ (‖x‖ ^ (1 - 1 / 16 : ℝ))) by ring]

/-- The far bound: Lemma 6.4 and the improved estimate (6.25). -/
private theorem Hyp.bnd_w_far (h : Hyp c S M B ω φ) {x : ℝ^2} (hx1 : 0 ≤ x 1)
    (hx8 : 8 * S ≤ ‖x‖) (hx : ‖x‖ ≤ 2 * cutoffRadius c 4) :
    Bnd (weightedStream c φ) x
      (48 * Real.pi * M * (1 + |Real.log (c * ‖x‖)|) * S ^ (2 - 1 / 16 : ℝ))
      (B * (S ^ (3 - 1 / 16 : ℝ) / ‖x‖ ^ 2 +
        ‖x‖ ^ (1 - 1 / 16 : ℝ) * (c * S) ^ (2 - 1 / 16 : ℝ))) := by
  have hc := h.c_pos
  refine ⟨(contDiffAt_weightedStream hc h.setting.stream.contDiff
    (h.lt_inv_c hx)).differentiableAt (by norm_num), ?_,
    h.improved x hx1 hx8 (hx.trans h.two_R4_le_R1)⟩
  have hcS : c * S < 1 / 4 := by linarith [h.cS_lt]
  exact abs_weightedStream_le_far h.setting hcS (α := 1) (by norm_num) (by norm_num)
    (by norm_num) h.vort hx1 (by linarith [h.one_le]) (hx.trans h.two_R4_le_half)

/-- The partial derivatives of `φ†`, from the gradient and the Hessian bound. -/
private theorem Hyp.bnd_pdw (h : Hyp c S M B ω φ) {x : ℝ^2} (hx1 : 0 < x 1)
    (hx : ‖x‖ ≤ 2 * cutoffRadius c 4) (j : Fin 2) :
    Bnd (∂[j] (weightedStream c φ)) x ‖fderiv ℝ (weightedStream c φ) x‖ (2 * B) := by
  refine ⟨differentiableAt_partialDeriv_weightedStream h.c_pos h.setting.stream.contDiff
    (h.lt_inv_c hx) j, abs_partialDeriv_le_norm_fderiv _ x j, ?_⟩
  refine (PDE.norm_fderiv_le_sum_norm_partialDeriv _ x).trans ?_
  rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  have h3 := hx.trans h.two_R4_le_R3
  linarith [h.hess x hx1 h3 0 j, h.hess x hx1 h3 1 j]

end Hyp

/-! ### Composite bounds -/

section Composite

variable {c S M B : ℝ} {ω φ : ℝ^2 → ℝ}

private theorem commutatorSource_four_eq (c : ℝ) (φ : ℝ^2 → ℝ) :
    commutatorSource c 4 φ = fun y ↦
      2 * ((∂[(0 : Fin 2)] (weightedStream c φ)) y * (∂[(0 : Fin 2)] (localCutoff c 4)) y +
        (∂[(1 : Fin 2)] (weightedStream c φ)) y * (∂[(1 : Fin 2)] (localCutoff c 4)) y) +
      weightedStream c φ y * laplacian (localCutoff c 4) y := by
  funext y
  simp [commutatorSource, Fin.sum_univ_two]

private theorem correctedSource_eq (c : ℝ) (φ : ℝ^2 → ℝ) :
    correctedSource c φ = fun y ↦ commutatorSource c 4 φ y +
      (potentialSource c 4 φ y -
        (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource c 4 φ))) 0 *
          -laplacian correctionProfile y) := by
  funext y
  unfold correctedSource
  ring

private theorem bnd_commutator {x : ℝ^2} {a da g dg k dk l dl : ℝ}
    (hw : Bnd (weightedStream c φ) x a da)
    (hdw : ∀ j : Fin 2, Bnd (∂[j] (weightedStream c φ)) x g dg)
    (hdχ : ∀ j : Fin 2, Bnd (∂[j] (localCutoff c 4)) x k dk)
    (hΔ : Bnd (laplacian (localCutoff c 4)) x l dl) :
    Bnd (commutatorSource c 4 φ) x (4 * g * k + a * l)
      (4 * (g * dk + k * dg) + (a * dl + l * da)) := by
  rw [commutatorSource_four_eq]
  refine (((((hdw 0).mul (hdχ 0)).add ((hdw 1).mul (hdχ 1))).const_mul 2).add
    (hw.mul hΔ)).mono ?_ ?_
  · rw [abs_two]; ring_nf; rfl
  · rw [abs_two]; ring_nf; rfl

private theorem bnd_potential {x : ℝ^2} {Q dQ a da dχ : ℝ}
    (hq : Bnd (potentialFactor c) x Q dQ) (hw : Bnd (weightedStream c φ) x a da)
    (hχ : Bnd (localCutoff c 4) x 1 dχ) :
    Bnd (potentialSource c 4 φ) x (Q * a) (Q * a * dχ + Q * da + a * dQ) := by
  have he : potentialSource c 4 φ =
      fun y ↦ potentialFactor c y * weightedStream c φ y * localCutoff c 4 y := rfl
  rw [he]
  refine ((hq.mul hw).mul hχ).mono (by ring_nf; rfl) (by ring_nf; rfl)

private theorem bnd_kappa {x : ℝ^2} {Cκ : ℝ} (hκ : Bnd (laplacian correctionProfile) x Cκ Cκ)
    (m : ℝ) : Bnd (fun y ↦ m * -laplacian correctionProfile y) x (|m| * Cκ) (|m| * Cκ) := by
  have he : (fun y ↦ m * -laplacian correctionProfile y) =
      fun y ↦ (-m) * laplacian correctionProfile y := by funext y; ring
  rw [he]
  simpa [abs_neg] using hκ.const_mul (-m)

/-- `|∂_xy Z₂,₄(0)| ≤ (3/4) C_l² B`. -/
private theorem Hyp.abs_mixed_le (h : Hyp c S M B ω φ) :
    |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource c 4 φ))) 0| ≤ 3 / 4 * c ^ 2 * B := by
  rw [mixedDeriv_potentialSource_zero h.setting, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4 * c ^ 2)]
  exact mul_le_mul_of_nonneg_left h.mixed (by positivity)

/-- The commutator source vanishes near points of the open disc of radius `R₄`. -/
private theorem commutatorSource_eventuallyEq_zero_of_lt {x : ℝ^2} (hc : 0 < c)
    (hx : ‖x‖ < cutoffRadius c 4) : commutatorSource c 4 φ =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hopen : IsOpen {y : ℝ^2 | ‖y‖ < cutoffRadius c 4} :=
    isOpen_lt continuous_norm continuous_const
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact commutatorSource_eq_zero hc φ (Or.inl hy)

end Composite

/-! ### Scalar inequalities on the support of `Z₁,₄` -/

private theorem sq_eq_rpow_mul_rpow {c : ℝ} (hc : 0 < c) :
    c ^ 2 = c ^ (31 / 16 : ℝ) * c ^ (1 / 16 : ℝ) := by
  rw [← Real.rpow_add hc]; norm_num

/-- The logarithmic term of Lemma 6.4 against `|x|^{1/16}`:
`c² · 48π M (1 + |log(c X)|) S^{31/16} · X^{1/16} ≤ 3264 M c S`. -/
private theorem far_value_le {c X S M : ℝ} (hc : 0 < c) (hX : 0 < X) (ht : c * X ≤ 1)
    (hS : 0 < S) (hcS : c * S ≤ 1) (hM : 0 ≤ M) :
    c ^ 2 * (48 * Real.pi * M * (1 + |Real.log (c * X)|) * S ^ (2 - 1 / 16 : ℝ)) *
        X ^ (1 / 16 : ℝ) ≤ 3264 * M * (c * S) := by
  have key : c ^ 2 * S ^ (2 - 1 / 16 : ℝ) * X ^ (1 / 16 : ℝ) =
      (c * S) ^ (31 / 16 : ℝ) * (c * X) ^ (1 / 16 : ℝ) := by
    rw [Real.mul_rpow hc.le hS.le, Real.mul_rpow hc.le hX.le,
      show (2 - 1 / 16 : ℝ) = 31 / 16 by norm_num, sq_eq_rpow_mul_rpow hc]
    ring
  have h17 : (c * X) ^ (1 / 16 : ℝ) * (1 + |Real.log (c * X)|) ≤ 17 :=
    (rpow_mul_one_add_abs_log_le (by positivity) ht (by norm_num)).trans (by norm_num)
  have hle : (c * S) ^ (31 / 16 : ℝ) ≤ c * S :=
    rpow_le_self_of_le_one (by positivity) hcS (by norm_num)
  have hpos : 0 ≤ (c * X) ^ (1 / 16 : ℝ) * (1 + |Real.log (c * X)|) := by positivity
  calc c ^ 2 * (48 * Real.pi * M * (1 + |Real.log (c * X)|) * S ^ (2 - 1 / 16 : ℝ)) *
        X ^ (1 / 16 : ℝ)
      = 48 * Real.pi * M * ((c * S) ^ (31 / 16 : ℝ) *
          ((c * X) ^ (1 / 16 : ℝ) * (1 + |Real.log (c * X)|))) := by
        rw [← mul_assoc ((c * S) ^ (31 / 16 : ℝ)), ← key]; ring
    _ ≤ 48 * 4 * M * ((c * S) * 17) := by
        gcongr
        · exact Real.pi_le_four
    _ = 3264 * M * (c * S) := by ring

/-- `c³ · 48π M (1 + |log(c X)|) S^{31/16} ≤ 3264 M c` for `S ≤ X`, `c X ≤ 1`. -/
private theorem far_value_deriv_le {c X S M : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (ht : c * X ≤ 1)
    (hS : 0 < S) (hSX : S ≤ X) (hM : 0 ≤ M) :
    c ^ 3 * (48 * Real.pi * M * (1 + |Real.log (c * X)|) * S ^ (2 - 1 / 16 : ℝ)) ≤
      3264 * M * c := by
  have key : c ^ 3 * S ^ (2 - 1 / 16 : ℝ) = c * c ^ (1 / 16 : ℝ) * (c * S) ^ (31 / 16 : ℝ) := by
    rw [Real.mul_rpow hc.le hS.le, show (2 - 1 / 16 : ℝ) = 31 / 16 by norm_num,
      show c ^ 3 = c * c ^ 2 by ring, sq_eq_rpow_mul_rpow hc]
    ring
  have h17 := rpow_mul_one_add_abs_log_le_of_le (u := c * S) (t := c * X) (by positivity)
    (mul_le_mul_of_nonneg_left hSX hc.le) ht
  have hc16 : c ^ (1 / 16 : ℝ) ≤ 1 := Real.rpow_le_one hc.le hc1 (by norm_num)
  calc c ^ 3 * (48 * Real.pi * M * (1 + |Real.log (c * X)|) * S ^ (2 - 1 / 16 : ℝ))
      = 48 * Real.pi * M * c * (c ^ (1 / 16 : ℝ) *
          ((c * S) ^ (31 / 16 : ℝ) * (1 + |Real.log (c * X)|))) := by
        rw [show c ^ 3 * (48 * Real.pi * M * (1 + |Real.log (c * X)|) *
            S ^ (2 - 1 / 16 : ℝ)) = 48 * Real.pi * M * (1 + |Real.log (c * X)|) *
            (c ^ 3 * S ^ (2 - 1 / 16 : ℝ)) by ring, key]
        ring
    _ ≤ 48 * 4 * M * c * (1 * 17) := by
        gcongr
        · exact Real.pi_le_four
    _ = 3264 * M * c := by ring

/-- The improved gradient bound against `c²`: `c² G ≤ 2 B c` for `8S ≤ X`. -/
private theorem far_grad_le {c X S B : ℝ} (hc : 0 < c) (hS1 : 1 ≤ S) (hX8 : 8 * S ≤ X)
    (ht : c * X ≤ 1) (hcS : c * S ≤ 1) (hB : 0 ≤ B) :
    c ^ 2 * (B * (S ^ (3 - 1 / 16 : ℝ) / X ^ 2 +
      X ^ (1 - 1 / 16 : ℝ) * (c * S) ^ (2 - 1 / 16 : ℝ))) ≤ 2 * B * c := by
  have hS : 0 < S := by linarith
  have hX : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have h1 : S ^ (3 - 1 / 16 : ℝ) / X ^ 2 ≤ S / 64 := by
    have hsplit : S ^ (3 - 1 / 16 : ℝ) = S ^ 2 * S ^ (1 - 1 / 16 : ℝ) := by
      rw [show (3 - 1 / 16 : ℝ) = 2 + (1 - 1 / 16) by norm_num, Real.rpow_add hS]; norm_num
    have hp : S ^ (1 - 1 / 16 : ℝ) ≤ S := rpow_le_self_of_one_le hS1 (by norm_num)
    have hX2 : 64 * S ^ 2 ≤ X ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num), hsplit]
    calc S ^ 2 * S ^ (1 - 1 / 16 : ℝ) * 64 ≤ S ^ 2 * S * 64 := by gcongr
      _ = S * (64 * S ^ 2) := by ring
      _ ≤ S * X ^ 2 := by gcongr
  have h2 : X ^ (1 - 1 / 16 : ℝ) * (c * S) ^ (2 - 1 / 16 : ℝ) ≤ X := by
    have hp : X ^ (1 - 1 / 16 : ℝ) ≤ X := rpow_le_self_of_one_le hX1 (by norm_num)
    have hq : (c * S) ^ (2 - 1 / 16 : ℝ) ≤ 1 := Real.rpow_le_one (by positivity) hcS (by norm_num)
    calc X ^ (1 - 1 / 16 : ℝ) * (c * S) ^ (2 - 1 / 16 : ℝ) ≤ X * 1 := by gcongr
      _ = X := mul_one X
  have e1 : c ^ 2 * (S / 64) ≤ c / 64 := by
    have : c ^ 2 * (S / 64) = c * (c * S) / 64 := by ring
    rw [this]; gcongr; nlinarith
  have e2 : c ^ 2 * X ≤ c := by
    have : c ^ 2 * X = c * (c * X) := by ring
    rw [this]; nlinarith
  calc c ^ 2 * (B * (S ^ (3 - 1 / 16 : ℝ) / X ^ 2 +
        X ^ (1 - 1 / 16 : ℝ) * (c * S) ^ (2 - 1 / 16 : ℝ)))
      ≤ c ^ 2 * (B * (S / 64 + X)) := by gcongr
    _ = B * (c ^ 2 * (S / 64) + c ^ 2 * X) := by ring
    _ ≤ B * (c / 64 + c) := by gcongr
    _ ≤ 2 * B * c := by nlinarith

/-- The improved gradient bound against `|x|^{1/16}`: `c G X^{1/16} ≤ 2 B c S` for `S ≤ X`. -/
private theorem far_grad_value_le {c X S B : ℝ} (hc : 0 < c) (hS : 0 < S) (hSX : S ≤ X)
    (ht : c * X ≤ 1) (hcS : c * S ≤ 1) (hB : 0 ≤ B) :
    c * (B * (S ^ (3 - 1 / 16 : ℝ) / X ^ 2 +
      X ^ (1 - 1 / 16 : ℝ) * (c * S) ^ (2 - 1 / 16 : ℝ))) * X ^ (1 / 16 : ℝ) ≤
        2 * B * (c * S) := by
  have hX : 0 < X := hS.trans_le hSX
  have h1 : S ^ (3 - 1 / 16 : ℝ) / X ^ 2 * X ^ (1 / 16 : ℝ) ≤ S := by
    have hsplit : S ^ (3 - 1 / 16 : ℝ) = S * S ^ (31 / 16 : ℝ) := by
      rw [show (3 - 1 / 16 : ℝ) = 1 + 31 / 16 by norm_num, Real.rpow_add hS, Real.rpow_one]
    have hXsplit : X ^ 2 = X ^ (31 / 16 : ℝ) * X ^ (1 / 16 : ℝ) := sq_eq_rpow_mul_rpow hX
    have hmono : S ^ (31 / 16 : ℝ) ≤ X ^ (31 / 16 : ℝ) :=
      Real.rpow_le_rpow hS.le hSX (by norm_num)
    have hXp : 0 < X ^ (31 / 16 : ℝ) := Real.rpow_pos_of_pos hX _
    have hXq : 0 < X ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hX _
    rw [hsplit, hXsplit]
    rw [show S * S ^ (31 / 16 : ℝ) / (X ^ (31 / 16 : ℝ) * X ^ (1 / 16 : ℝ)) *
        X ^ (1 / 16 : ℝ) = S * (S ^ (31 / 16 : ℝ) / X ^ (31 / 16 : ℝ)) by field_simp]
    calc S * (S ^ (31 / 16 : ℝ) / X ^ (31 / 16 : ℝ)) ≤ S * 1 := by
          gcongr; exact (div_le_one hXp).mpr hmono
      _ = S := mul_one S
  have h2 : X ^ (1 - 1 / 16 : ℝ) * (c * S) ^ (2 - 1 / 16 : ℝ) * X ^ (1 / 16 : ℝ) ≤ c * S / c := by
    have hXX : X ^ (1 - 1 / 16 : ℝ) * X ^ (1 / 16 : ℝ) = X := by
      rw [← Real.rpow_add hX]; norm_num
    have hq : (c * S) ^ (2 - 1 / 16 : ℝ) ≤ c * S :=
      rpow_le_self_of_le_one (by positivity) hcS (by norm_num)
    have hXc : X ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
    calc X ^ (1 - 1 / 16 : ℝ) * (c * S) ^ (2 - 1 / 16 : ℝ) * X ^ (1 / 16 : ℝ)
        = (X ^ (1 - 1 / 16 : ℝ) * X ^ (1 / 16 : ℝ)) * (c * S) ^ (2 - 1 / 16 : ℝ) := by ring
      _ = X * (c * S) ^ (2 - 1 / 16 : ℝ) := by rw [hXX]
      _ ≤ (1 / c) * (c * S) := by gcongr
      _ = c * S / c := by ring
  have hcS' : c * (c * S / c) = c * S := by field_simp
  calc c * (B * (S ^ (3 - 1 / 16 : ℝ) / X ^ 2 +
        X ^ (1 - 1 / 16 : ℝ) * (c * S) ^ (2 - 1 / 16 : ℝ))) * X ^ (1 / 16 : ℝ)
      = c * B * (S ^ (3 - 1 / 16 : ℝ) / X ^ 2 * X ^ (1 / 16 : ℝ) +
          X ^ (1 - 1 / 16 : ℝ) * (c * S) ^ (2 - 1 / 16 : ℝ) * X ^ (1 / 16 : ℝ)) := by ring
    _ ≤ c * B * (S + c * S / c) := by gcongr
    _ = B * (c * S) + B * (c * (c * S / c)) := by ring
    _ = 2 * B * (c * S) := by rw [hcS']; ring

/-! ### Mean value along horizontal segments -/

private theorem norm_le_of_abs_le {z x : ℝ^2} (h0 : |z 0| ≤ |x 0|) (h1 : |z 1| ≤ |x 1|) :
    ‖z‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  apply Real.sqrt_le_sqrt
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [mul_self_le_mul_self (abs_nonneg (z 0)) h0,
    mul_self_le_mul_self (abs_nonneg (z 1)) h1, sq_abs (z 0), sq_abs (x 0), sq_abs (z 1),
    sq_abs (x 1)]

/-- The mean value inequality along the horizontal segment from `(0, x₁)` to `x`. -/
private theorem abs_sub_axis_le {F : ℝ^2 → ℝ} {x : ℝ^2} (hx0 : 0 ≤ x 0) {L : ℝ}
    (hF : ∀ z : ℝ^2, z 1 = x 1 → 0 ≤ z 0 → z 0 ≤ x 0 →
      DifferentiableAt ℝ F z ∧ ‖fderiv ℝ F z‖ ≤ L) :
    |F x - F !₂[0, x 1]| ≤ L * x 0 := by
  set p : ℝ^2 := !₂[0, x 1]
  have hseg : ∀ z ∈ segment ℝ p x, z 1 = x 1 ∧ 0 ≤ z 0 ∧ z 0 ≤ x 0 := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have e0 : (a • p + b • x) 0 = b * x 0 := by simp [p]
    have e1 : (a • p + b • x) 1 = (a + b) * x 1 := by simp [p]; ring
    rw [e0, e1, hab, one_mul]
    exact ⟨rfl, mul_nonneg hb hx0, by nlinarith⟩
  have h := (convex_segment p x).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hF z (hseg z hz).1 (hseg z hz).2.1 (hseg z hz).2.2).1)
    (fun z hz ↦ (hF z (hseg z hz).1 (hseg z hz).2.1 (hseg z hz).2.2).2)
    (left_mem_segment ℝ p x) (right_mem_segment ℝ p x)
  have hn : ‖x - p‖ = x 0 := by
    have : x - p = !₂[x 0, 0] := by
      ext i; fin_cases i <;> simp [p]
    rw [this, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq_eq_abs, abs_of_nonneg hx0]
  rwa [hn, Real.norm_eq_abs] at h

private theorem norm_axis_le {z x : ℝ^2} (h1 : z 1 = x 1) (h0 : 0 ≤ z 0) (h0' : z 0 ≤ x 0) :
    ‖z‖ ≤ ‖x‖ :=
  norm_le_of_abs_le (by rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h0')]; exact h0')
    (by rw [h1])

private theorem bnd_coord (j : Fin 2) (x : ℝ^2) : Bnd (fun y : ℝ^2 ↦ y j) x ‖x‖ 1 := by
  refine ⟨(PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x j).differentiableAt,
    by simpa using PiLp.norm_apply_le x j, ?_⟩
  have he : (fun y : ℝ^2 ↦ y j) = ⇑(EuclideanSpace.proj j : ℝ^2 →L[ℝ] ℝ) := rfl
  rw [he, ContinuousLinearMap.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  simpa using PiLp.norm_apply_le v j

/-! ### The cutoff constants -/

/-- The derivative bounds of the cutoff `χ₄` and of `Δκ`, with `R₄⁻¹ = 256 C_l`. -/
private structure Cut (c Cχ Cκ : ℝ) : Prop where
  χ_nonneg : 0 ≤ Cχ
  κ_nonneg : 0 ≤ Cκ
  χ : ∀ x, Bnd (localCutoff c 4) x 1 (Cχ * (256 * c))
  dχ : ∀ x, ∀ j : Fin 2,
    Bnd (∂[j] (localCutoff c 4)) x (Cχ * (256 * c)) (Cχ * (256 * c) ^ 2)
  Δχ : ∀ x, Bnd (laplacian (localCutoff c 4)) x (Cχ * (256 * c) ^ 2) (Cχ * (256 * c) ^ 3)
  κ : ∀ x, Bnd (laplacian correctionProfile) x Cκ Cκ

private theorem exists_cut : ∃ Cχ Cκ : ℝ, ∀ c : ℝ, 0 < c → Cut c Cχ Cκ := by
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_cutoff_bounds
  obtain ⟨Cκ, hCκ0, hCκ⟩ := exists_bound_laplacian_correctionProfile
  refine ⟨Cχ, Cκ, fun c hc ↦ ?_⟩
  have hR := cutoffRadius_pos hc 4
  have hinv := inv_cutoffRadius_four c
  refine ⟨hCχ0, hCκ0, fun x ↦ ?_, fun x j ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have := (hCχ _ hR x).1; rwa [hinv] at this
  · have := (hCχ _ hR x).2.1 j; rwa [hinv] at this
  · have := (hCχ _ hR x).2.2; rwa [hinv] at this
  · refine ⟨(((contDiff_correctionProfile 3).coordinate_laplacian (k := 1)
      (by norm_num)).differentiable one_ne_zero) x, (hCκ x).1, (hCκ x).2⟩

/-- The constant of the pointwise estimates. -/
private def bigConst (Cχ Cκ : ℝ) : ℝ := 2 ^ 40 * (1 + Cχ + Cκ)

section Regions

variable {c S M B Cχ Cκ : ℝ} {ω φ : ℝ^2 → ℝ}

private theorem Hyp.three_le_R2 (h : Hyp c S M B ω φ) : 3 ≤ 2 * cutoffRadius c 2 := by
  have h1 := h.three_lt
  have h2 := h.two_R4_le_R2
  have := cutoffRadius_pos h.c_pos 4
  linarith

/-- **Region `|x| < 3`.** -/
private theorem Hyp.region_small (h : Hyp c S M B ω φ) (hK : Cut c Cχ Cκ) {x : ℝ^2}
    (hx1 : 0 < x 1) (hx : ‖x‖ < 3) :
    |correctedSource c φ x| * ‖x‖ ^ (1 / 16 : ℝ) ≤ bigConst Cχ Cκ * (c * S * (B + M)) ∧
      ‖fderiv ℝ (correctedSource c φ) x‖ ≤ bigConst Cχ Cκ * (c * (B + M)) := by
  have hc := h.c_pos
  have hc1 := h.c_lt
  have hB := h.B_nonneg
  have hM := h.M_nonneg
  have hS := h.one_le
  have hCχ := hK.χ_nonneg
  have hCκ := hK.κ_nonneg
  have hR4 := h.three_lt
  have hZ1 : Bnd (commutatorSource c 4 φ) x 0 0 :=
    Bnd.of_eventuallyEq_zero (commutatorSource_eventuallyEq_zero_of_lt hc (hx.trans hR4))
  have hxR2 : ‖x‖ ≤ 2 * cutoffRadius c 2 := hx.le.trans h.three_le_R2
  have hmin : min ‖x‖ (‖x‖ ^ (1 - 1 / 16 : ℝ)) ≤ ‖x‖ := min_le_left _ _
  have h9 : ‖x‖ * min ‖x‖ (‖x‖ ^ (1 - 1 / 16 : ℝ)) ≤ 9 := by
    nlinarith [norm_nonneg x, mul_le_mul_of_nonneg_left hmin (norm_nonneg x)]
  have hw := (h.bnd_w_near hx1.le hxR2).mono (a' := 9 * B) (da' := 3 * B)
    (by linarith [mul_le_mul_of_nonneg_left h9 hB])
    (by linarith [mul_le_mul_of_nonneg_left (hmin.trans hx.le) hB])
  have hx2 : ‖x‖ ≤ 2 * cutoffRadius c 4 := by linarith [cutoffRadius_pos hc 4]
  have hq := bnd_potentialFactor hc.le (h.c_mul_abs_le hx2)
  have hZ2 := bnd_potential hq hw (hK.χ x)
  have hκ := bnd_kappa (hK.κ x) ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource c 4 φ))) 0)
  have hm := h.abs_mixed_le
  have hZ := hZ1.add (hZ2.sub hκ)
  rw [← correctedSource_eq] at hZ
  obtain ⟨-, hv, hd⟩ := hZ
  set m := |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource c 4 φ))) 0|
  have hm0 : 0 ≤ m := abs_nonneg _
  have hc1' : c ≤ 1 := by linarith
  have hc2 : c ^ 2 ≤ c := pow_le_of_le_one hc.le hc1' (by norm_num)
  have hc3 : c ^ 3 ≤ c := pow_le_of_le_one hc.le hc1' (by norm_num)
  have hcS : c ^ 2 ≤ c * S := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (hc1'.trans hS) hc.le
  have hpow : ‖x‖ ^ (1 / 16 : ℝ) ≤ 3 := by
    rcases le_total ‖x‖ 1 with h1 | h1
    · linarith [Real.rpow_le_one (norm_nonneg x) h1 (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    · linarith [rpow_le_self_of_one_le h1 (by norm_num : (1 / 16 : ℝ) ≤ 1)]
  have hmκ : m * Cκ ≤ 3 / 4 * c ^ 2 * B * Cκ := mul_le_mul_of_nonneg_right hm hCκ
  have hBM : 0 ≤ B + M := add_nonneg hB hM
  have hK1 : 0 ≤ bigConst Cχ Cκ := by unfold bigConst; positivity
  have hP1 : c ^ 2 * B ≤ c * S * (B + M) :=
    (mul_le_mul hcS (by linarith) hB (by positivity))
  have hP2 : c * B ≤ c * (B + M) := mul_le_mul_of_nonneg_left (by linarith) hc.le
  constructor
  · have hv' : |correctedSource c φ x| ≤ (27 + Cκ) * (c ^ 2 * B) := by
      have := mul_nonneg (mul_nonneg (pow_nonneg hc.le 2) hB) hCκ
      linarith
    calc |correctedSource c φ x| * ‖x‖ ^ (1 / 16 : ℝ)
        ≤ (27 + Cκ) * (c ^ 2 * B) * 3 :=
          mul_le_mul hv' hpow (by positivity) (by positivity)
      _ = ((27 + Cκ) * 3) * (c ^ 2 * B) := by ring
      _ ≤ bigConst Cχ Cκ * (c * S * (B + M)) :=
          mul_le_mul (by unfold bigConst; linarith) hP1 (by positivity) hK1
  · have e1 : c ^ 3 * (B * Cχ) ≤ c * (B * Cχ) :=
      mul_le_mul_of_nonneg_right hc3 (mul_nonneg hB hCχ)
    have e2 : c ^ 2 * B ≤ c * B := mul_le_mul_of_nonneg_right hc2 hB
    have e3 : c ^ 3 * B ≤ c * B := mul_le_mul_of_nonneg_right hc3 hB
    have e4 : c ^ 2 * (B * Cκ) ≤ c * (B * Cκ) :=
      mul_le_mul_of_nonneg_right hc2 (mul_nonneg hB hCκ)
    have e5 := mul_nonneg (mul_nonneg hc.le hB) hCκ
    calc ‖fderiv ℝ (correctedSource c φ) x‖ ≤ (6912 * Cχ + 117 + Cκ) * (c * B) := by
          linarith
      _ ≤ bigConst Cχ Cκ * (c * (B + M)) :=
          mul_le_mul (by unfold bigConst; linarith) hP2 (by positivity) hK1

/-- **Region `3 ≤ |x| < 8S`.** -/
private theorem Hyp.region_middle (h : Hyp c S M B ω φ) (hK : Cut c Cχ Cκ) {x : ℝ^2}
    (hx1 : 0 < x 1) (hx3 : 3 ≤ ‖x‖) (hx : ‖x‖ < 8 * S) :
    |correctedSource c φ x| * ‖x‖ ^ (1 / 16 : ℝ) ≤ bigConst Cχ Cκ * (c * S * (B + M)) ∧
      ‖fderiv ℝ (correctedSource c φ) x‖ ≤ bigConst Cχ Cκ * (c * (B + M)) := by
  have hc := h.c_pos
  have hc1 : c ≤ 1 := by linarith [h.c_lt]
  have hB := h.B_nonneg
  have hM := h.M_nonneg
  have hS := h.one_le
  have hCχ := hK.χ_nonneg
  have hcS := h.cS_lt
  have hR4 := h.eight_S_lt
  have hZ1 : Bnd (commutatorSource c 4 φ) x 0 0 :=
    Bnd.of_eventuallyEq_zero (commutatorSource_eventuallyEq_zero_of_lt hc (hx.trans hR4))
  have hκ : Bnd (fun y ↦ (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource c 4 φ))) 0 *
      -laplacian correctionProfile y) x 0 0 := by
    refine Bnd.of_eventuallyEq_zero ?_
    filter_upwards [laplacian_correctionProfile_eventuallyEq_zero (by linarith)] with y hy
    simp [hy]
  have hx4 : ‖x‖ ≤ 2 * cutoffRadius c 4 := by linarith [cutoffRadius_pos hc 4]
  have hxR2 : ‖x‖ ≤ 2 * cutoffRadius c 2 := hx4.trans h.two_R4_le_R2
  set X := ‖x‖ with hXdef
  set Y := X ^ (1 - 1 / 16 : ℝ) with hYdef
  have hX1 : 1 ≤ X := by linarith
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (norm_nonneg x) _
  have hYX : Y ≤ X := rpow_le_self_of_one_le hX1 (by norm_num)
  have hmin : min X Y ≤ Y := min_le_right _ _
  have hw := (h.bnd_w_near hx1.le hxR2).mono (a' := B * (X * Y)) (da' := B * Y)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin (norm_nonneg x)) hB)
    (mul_le_mul_of_nonneg_left hmin hB)
  have hq := bnd_potentialFactor hc.le (h.c_mul_abs_le hx4)
  have hZ2 := bnd_potential hq hw (hK.χ x)
  have hZ := hZ1.add (hZ2.sub hκ)
  rw [← correctedSource_eq] at hZ
  obtain ⟨-, hv, hd⟩ := hZ
  have hCκ := hK.κ_nonneg
  have ht : c * X ≤ 1 := by
    have : c * X ≤ c * (8 * S) := mul_le_mul_of_nonneg_left hx.le hc.le
    linarith
  have hXY : X * Y ≤ X * X := mul_le_mul_of_nonneg_left hYX (by linarith)
  have hK1 : 0 ≤ bigConst Cχ Cκ := by unfold bigConst; positivity
  have hBM : 0 ≤ B + M := add_nonneg hB hM
  constructor
  · have hYZ : Y * X ^ (1 / 16 : ℝ) = X := by
      rw [hYdef, ← Real.rpow_add (by linarith)]; norm_num
    have hX2 : X * X ≤ 64 * (S * S) := by
      have := mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ X) hx.le
      linarith
    have hval : |correctedSource c φ x| * X ^ (1 / 16 : ℝ) ≤ 3 * c ^ 2 * B * (X * X) := by
      have hp : 0 ≤ X ^ (1 / 16 : ℝ) := Real.rpow_nonneg (norm_nonneg x) _
      calc |correctedSource c φ x| * X ^ (1 / 16 : ℝ)
          ≤ (0 + (3 * c ^ 2 * (B * (X * Y)) + 0)) * X ^ (1 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_right hv hp
        _ = 3 * c ^ 2 * B * (X * (Y * X ^ (1 / 16 : ℝ))) := by ring
        _ = 3 * c ^ 2 * B * (X * X) := by rw [hYZ]
    calc |correctedSource c φ x| * X ^ (1 / 16 : ℝ) ≤ 3 * c ^ 2 * B * (X * X) := hval
      _ ≤ 3 * c ^ 2 * B * (64 * (S * S)) :=
          mul_le_mul_of_nonneg_left hX2 (by positivity)
      _ = 192 * (c * S) * ((c * S) * B) := by ring
      _ ≤ 192 * 1 * ((c * S) * (B + M)) := by
          apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (by positivity) (by norm_num)
      _ ≤ bigConst Cχ Cκ * (c * S * (B + M)) := by
          rw [mul_one]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          unfold bigConst; linarith
  · have hcX : 0 ≤ c * X := mul_nonneg hc.le (by linarith)
    have g1 : c ^ 3 * (X * Y) ≤ c :=
      calc c ^ 3 * (X * Y) ≤ c ^ 3 * (X * X) := mul_le_mul_of_nonneg_left hXY (by positivity)
        _ = c * ((c * X) * (c * X)) := by ring
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left
          (by have := mul_le_mul ht ht hcX zero_le_one; linarith) hc.le
        _ = c := mul_one c
    have g2 : c ^ 2 * Y ≤ c :=
      calc c ^ 2 * Y ≤ c ^ 2 * X := mul_le_mul_of_nonneg_left hYX (by positivity)
        _ = c * (c * X) := by ring
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left ht hc.le
        _ = c := mul_one c
    have f1 := mul_le_mul_of_nonneg_right g1 (mul_nonneg hB hCχ)
    have f2 := mul_le_mul_of_nonneg_right g1 hB
    have f3 := mul_le_mul_of_nonneg_right g2 hB
    calc ‖fderiv ℝ (correctedSource c φ) x‖ ≤ (768 * Cχ + 15) * (c * B) := by
          linarith
      _ ≤ bigConst Cχ Cκ * (c * (B + M)) := by
          apply mul_le_mul _ (mul_le_mul_of_nonneg_left (by linarith) hc.le) (by positivity) hK1
          unfold bigConst; linarith

/-- **Region `8S ≤ |x| ≤ 2R₄`**, which contains the support of `Z₁,₄`. -/
private theorem Hyp.region_far (h : Hyp c S M B ω φ) (hK : Cut c Cχ Cκ) {x : ℝ^2}
    (hx1 : 0 < x 1) (hx8 : 8 * S ≤ ‖x‖) (hx : ‖x‖ ≤ 2 * cutoffRadius c 4) :
    |correctedSource c φ x| * ‖x‖ ^ (1 / 16 : ℝ) ≤ bigConst Cχ Cκ * (c * S * (B + M)) ∧
      ‖fderiv ℝ (correctedSource c φ) x‖ ≤ bigConst Cχ Cκ * (c * (B + M)) := by
  have hc := h.c_pos
  have hc1 : c ≤ 1 := by linarith [h.c_lt]
  have hB := h.B_nonneg
  have hM := h.M_nonneg
  have hS := h.one_le
  have hCχ := hK.χ_nonneg
  have hCκ := hK.κ_nonneg
  have hκ : Bnd (fun y ↦ (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource c 4 φ))) 0 *
      -laplacian correctionProfile y) x 0 0 := by
    refine Bnd.of_eventuallyEq_zero ?_
    filter_upwards [laplacian_correctionProfile_eventuallyEq_zero (by linarith)] with y hy
    simp [hy]
  have hw := h.bnd_w_far hx1.le hx8 hx
  have hdw : ∀ j : Fin 2, Bnd (∂[j] (weightedStream c φ)) x
      (B * (S ^ (3 - 1 / 16 : ℝ) / ‖x‖ ^ 2 + ‖x‖ ^ (1 - 1 / 16 : ℝ) * (c * S) ^ (2 - 1 / 16 : ℝ)))
      (2 * B) := fun j ↦ (h.bnd_pdw hx1 hx j).mono hw.2.2 le_rfl
  have hZ1 := bnd_commutator hw hdw (hK.dχ x) (hK.Δχ x)
  have hq := bnd_potentialFactor hc.le (h.c_mul_abs_le hx)
  have hZ2 := bnd_potential hq hw (hK.χ x)
  have hZ := hZ1.add (hZ2.sub hκ)
  rw [← correctedSource_eq] at hZ
  obtain ⟨-, hv, hd⟩ := hZ
  set X := ‖x‖ with hXdef
  set W := 48 * Real.pi * M * (1 + |Real.log (c * X)|) * S ^ (2 - 1 / 16 : ℝ) with hWdef
  set G := B * (S ^ (3 - 1 / 16 : ℝ) / X ^ 2 + X ^ (1 - 1 / 16 : ℝ) * (c * S) ^ (2 - 1 / 16 : ℝ))
    with hGdef
  have hX : 0 < X := by linarith
  have ht : c * X ≤ 1 := by linarith [h.c_mul_le hx]
  have hcS : c * S ≤ 1 := by linarith [h.cS_lt]
  have hSX : S ≤ X := by linarith
  have sc1 : c ^ 2 * W * X ^ (1 / 16 : ℝ) ≤ 3264 * M * (c * S) :=
    far_value_le hc hX ht (by linarith) hcS hM
  have sc2 : c ^ 3 * W ≤ 3264 * M * c := far_value_deriv_le hc hc1 ht (by linarith) hSX hM
  have sc3 : c ^ 2 * G ≤ 2 * B * c := far_grad_le hc hS hx8 ht hcS hB
  have sc4 : c * G * X ^ (1 / 16 : ℝ) ≤ 2 * B * (c * S) :=
    far_grad_value_le hc (by linarith) hSX ht hcS hB
  have hK1 : 0 ≤ bigConst Cχ Cκ := by unfold bigConst; positivity
  have hcSp : 0 ≤ c * S := by positivity
  constructor
  · have hp : 0 ≤ X ^ (1 / 16 : ℝ) := Real.rpow_nonneg hX.le _
    have k1 := mul_le_mul_of_nonneg_left sc4 hCχ
    have k2 := mul_le_mul_of_nonneg_left sc1 hCχ
    calc |correctedSource c φ x| * X ^ (1 / 16 : ℝ)
        ≤ (4 * G * (Cχ * (256 * c)) + W * (Cχ * (256 * c) ^ 2) + (3 * c ^ 2 * W + 0)) *
            X ^ (1 / 16 : ℝ) := mul_le_mul_of_nonneg_right hv hp
      _ = 1024 * (Cχ * (c * G * X ^ (1 / 16 : ℝ))) +
            65536 * (Cχ * (c ^ 2 * W * X ^ (1 / 16 : ℝ))) +
            3 * (c ^ 2 * W * X ^ (1 / 16 : ℝ)) := by ring
      _ ≤ 1024 * (Cχ * (2 * B * (c * S))) + 65536 * (Cχ * (3264 * M * (c * S))) +
            3 * (3264 * M * (c * S)) := by linarith
      _ ≤ bigConst Cχ Cκ * (c * S * (B + M)) := by
          unfold bigConst
          have := mul_nonneg (mul_nonneg hCχ hB) hcSp
          have := mul_nonneg (mul_nonneg hCχ hM) hcSp
          have := mul_nonneg hB hcSp
          have := mul_nonneg hM hcSp
          have := mul_nonneg (mul_nonneg hCκ hB) hcSp
          have := mul_nonneg (mul_nonneg hCκ hM) hcSp
          linarith
  · have k1 := mul_le_mul_of_nonneg_left sc3 hCχ
    have k2 := mul_le_mul_of_nonneg_left sc2 hCχ
    calc ‖fderiv ℝ (correctedSource c φ) x‖
        ≤ 4 * (G * (Cχ * (256 * c) ^ 2) + Cχ * (256 * c) * (2 * B)) +
            (W * (Cχ * (256 * c) ^ 3) + Cχ * (256 * c) ^ 2 * G) +
            (3 * c ^ 2 * W * (Cχ * (256 * c)) + 3 * c ^ 2 * G + W * (12 * c ^ 3) + 0) := hd
      _ = 327680 * (Cχ * (c ^ 2 * G)) + 2048 * (Cχ * (c * B)) +
            16777984 * (Cχ * (c ^ 3 * W)) + 3 * (c ^ 2 * G) + 12 * (c ^ 3 * W) := by ring
      _ ≤ 327680 * (Cχ * (2 * B * c)) + 2048 * (Cχ * (c * B)) +
            16777984 * (Cχ * (3264 * M * c)) + 3 * (2 * B * c) + 12 * (3264 * M * c) := by
          linarith
      _ ≤ bigConst Cχ Cκ * (c * (B + M)) := by
          unfold bigConst
          have := mul_nonneg (mul_nonneg hCχ hB) hc.le
          have := mul_nonneg (mul_nonneg hCχ hM) hc.le
          have := mul_nonneg hB hc.le
          have := mul_nonneg hM hc.le
          have := mul_nonneg (mul_nonneg hCκ hB) hc.le
          have := mul_nonneg (mul_nonneg hCκ hM) hc.le
          linarith

/-- **Region `|x| > 2R₄`**: the corrected source vanishes near `x`. -/
private theorem Hyp.correctedSource_eventuallyEq_zero (h : Hyp c S M B ω φ) {x : ℝ^2}
    (hx : 2 * cutoffRadius c 4 < ‖x‖) : correctedSource c φ =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hc := h.c_pos
  have hopen : IsOpen {y : ℝ^2 | 2 * cutoffRadius c 4 < ‖y‖} :=
    isOpen_lt continuous_const continuous_norm
  have h2 : 2 < ‖x‖ := by linarith [h.three_lt]
  filter_upwards [hopen.mem_nhds hx, laplacian_correctionProfile_eventuallyEq_zero h2] with y hy hκ
  rw [correctedSource_eq]
  simp only
  rw [commutatorSource_eq_zero hc φ (Or.inr hy), potentialSource_eq_zero hc φ hy.le, hκ]
  ring

/-- **Near the origin**, `|x| < 1` in the quadrant: the correction cancels the quadratic term
and the factor `x₀` comes from oddness. -/
private theorem Hyp.region_near (h : Hyp c S M B ω φ) {x : ℝ^2}
    (hxQ : x ∈ Boussinesq.BoundaryBlowup.quadrant) (hx : ‖x‖ < 1) :
    |correctedSource c φ x| ≤ 9 * (c ^ 2 * B) * (x 0 * ‖x‖ ^ 2) ∧
      ‖fderiv ℝ (correctedSource c φ) x‖ ≤ 39 * (c ^ 2 * B) * ‖x‖ ^ 2 := by
  have hc := h.c_pos
  have hc1 : c ≤ 1 := by linarith [h.c_lt]
  have hB := h.B_nonneg
  have hφ := h.setting.stream
  have hx0 : 0 < x 0 := hxQ.1
  have hx1 : 0 < x 1 := hxQ.2
  set w := weightedStream c φ
  set a := (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] w)) 0 with ha
  set g : ℝ^2 → ℝ := fun y ↦ w y - a * (y 0 * y 1) with hg
  have hm : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource c 4 φ))) 0 = 3 / 4 * c ^ 2 * a :=
    mixedDeriv_potentialSource_zero h.setting
  set F : ℝ^2 → ℝ := fun y ↦ potentialFactor c y * g y +
    a * ((potentialFactor c y - 3 / 4 * c ^ 2) * (y 0 * y 1)) with hF
  have hev : correctedSource c φ =ᶠ[𝓝 x] F := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    rw [mem_ball_zero_iff] at hy
    have hyR : ‖y‖ < cutoffRadius c 4 := hy.trans (by linarith [h.three_lt])
    rw [correctedSource, commutatorSource_eq_zero hc φ (Or.inl hyR), potentialSource_eq_mul,
      localCutoff_eq_one hc hyR.le, neg_laplacian_correctionProfile hy, hm]
    simp only [hF, hg]
    ring
  have hx2 : ‖x‖ ≤ 2 * cutoffRadius c 4 := by linarith [h.three_lt]
  have hcx : c * |x 1| ≤ 1 / 2 := h.c_mul_abs_le hx2
  have hq := bnd_potentialFactor hc.le hcx
  have hxx2 : ‖x‖ ≤ 2 := by linarith
  have hexp := h.expansion x hx1.le hxx2
  have hn3 : ‖x‖ ^ (2 + 1 : ℝ) = ‖x‖ ^ 3 := by
    rw [show (2 + 1 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hn2 : ∀ z : ℝ^2, ‖z‖ ^ (1 + 1 : ℝ) = ‖z‖ ^ 2 := fun z ↦ by
    rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hgdiff : ∀ z : ℝ^2, ‖z‖ ≤ 2 → DifferentiableAt ℝ g z := fun z hz ↦
    ((contDiffAt_weightedStream hc hφ.contDiff (h.lt_inv_c_of_le_R2
      (hz.trans (by linarith [h.three_le_R2])))).differentiableAt (by norm_num)).sub
      ((differentiableAt_const a).mul
        ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z 0).differentiableAt.mul
          (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z 1).differentiableAt))
  have hgB : Bnd g x (B * ‖x‖ ^ 3) (B * ‖x‖ ^ 2) :=
    ⟨hgdiff x hxx2, by rw [← hn3]; exact hexp.2, by rw [← hn2]; exact hexp.1⟩
  have hq0 : Bnd (fun y ↦ potentialFactor c y - 3 / 4 * c ^ 2) x (6 * c ^ 3 * ‖x‖)
      (12 * c ^ 3) := by
    refine ⟨hq.1.sub (differentiableAt_const _), ?_, ?_⟩
    · have h1 : x 1 ≤ ‖x‖ := by
        have := PiLp.norm_apply_le x 1
        simp only [Real.norm_eq_abs] at this
        linarith [le_abs_self (x 1)]
      have hcx' : c * x 1 ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (le_abs_self (x 1)) hc.le).trans hcx
      exact (abs_potentialFactor_sub_le hc.le hx1.le hcx').trans
        (mul_le_mul_of_nonneg_left h1 (by positivity))
    · rw [fderiv_sub_const]; exact hq.2.2
  have hp := (bnd_coord 0 x).mul (bnd_coord 1 x)
  have hFB := (hq.mul hgB).add ((hq0.mul hp).const_mul a)
  have hFd : ‖fderiv ℝ F x‖ ≤ 39 * (c ^ 2 * B) * ‖x‖ ^ 2 := by
    have hd := hFB.2.2
    have haB : |a| ≤ B := h.mixed
    have hxn : 0 ≤ ‖x‖ := norm_nonneg x
    have hxn1 : ‖x‖ ≤ 1 := hx.le
    have hcx1 : c * ‖x‖ ≤ 1 := by
      calc c * ‖x‖ ≤ 1 * 1 := mul_le_mul hc1 hxn1 hxn zero_le_one
        _ = 1 := one_mul 1
    have e1 : c ^ 3 * B * ‖x‖ ^ 3 ≤ c ^ 2 * B * ‖x‖ ^ 2 := by
      calc c ^ 3 * B * ‖x‖ ^ 3 = (c * ‖x‖) * (c ^ 2 * B * ‖x‖ ^ 2) := by ring
        _ ≤ 1 * (c ^ 2 * B * ‖x‖ ^ 2) := by gcongr
        _ = c ^ 2 * B * ‖x‖ ^ 2 := one_mul _
    have e2 : |a| * (c ^ 3 * ‖x‖ ^ 2) ≤ B * (c ^ 2 * ‖x‖ ^ 2) := by
      apply mul_le_mul haB _ (by positivity) hB
      have : c ^ 3 ≤ c ^ 2 := by
        calc c ^ 3 = c * c ^ 2 := by ring
          _ ≤ 1 * c ^ 2 := by gcongr
          _ = c ^ 2 := one_mul _
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hd' : ‖fderiv ℝ F x‖ ≤ 3 * c ^ 2 * (B * ‖x‖ ^ 2) + B * ‖x‖ ^ 3 * (12 * c ^ 3) +
        |a| * (6 * c ^ 3 * ‖x‖ * (‖x‖ * 1 + ‖x‖ * 1) + ‖x‖ * ‖x‖ * (12 * c ^ 3)) := hd
    have : |a| * (6 * c ^ 3 * ‖x‖ * (‖x‖ * 1 + ‖x‖ * 1) + ‖x‖ * ‖x‖ * (12 * c ^ 3)) =
        24 * (|a| * (c ^ 3 * ‖x‖ ^ 2)) := by ring
    rw [this] at hd'
    linarith
  have hFv : |F x| ≤ 9 * (c ^ 2 * B) * (x 0 * ‖x‖ ^ 2) := by
    have hgx : |g x| ≤ B * ‖x‖ ^ 2 * x 0 := by
      have hax : |g x - g !₂[0, x 1]| ≤ B * ‖x‖ ^ 2 * x 0 := by
        refine abs_sub_axis_le hx0.le fun z hz1 hz0 hz0' ↦ ?_
        have hzx := norm_axis_le hz1 hz0 hz0'
        refine ⟨hgdiff z (hzx.trans hxx2), ?_⟩
        have := (h.expansion z (by rw [hz1]; exact hx1.le) (hzx.trans hxx2)).1
        rw [hn2] at this
        exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzx 2) hB)
      have hgp : g !₂[0, x 1] = 0 := by
        have h0 : w !₂[0, x 1] = 0 := weightedStream_axis hφ (by simpa using hx1.le) (by simp)
        simp [hg, h0]
      rwa [hgp, sub_zero] at hax
    have hqx := hq.2.1
    have hq0x : |potentialFactor c x - 3 / 4 * c ^ 2| ≤ 6 * c ^ 3 * ‖x‖ := hq0.2.1
    have haB : |a| ≤ B := h.mixed
    have hpx : |x 0 * x 1| ≤ x 0 * ‖x‖ := by
      rw [abs_mul, abs_of_pos hx0]
      exact mul_le_mul_of_nonneg_left (by simpa using PiLp.norm_apply_le x 1) hx0.le
    have hF_eq : F x = potentialFactor c x * g x +
        a * ((potentialFactor c x - 3 / 4 * c ^ 2) * (x 0 * x 1)) := rfl
    rw [hF_eq]
    have t1 : |potentialFactor c x * g x| ≤ 3 * c ^ 2 * (B * ‖x‖ ^ 2 * x 0) := by
      rw [abs_mul]; exact mul_le_mul hqx hgx (abs_nonneg _) (by positivity)
    have t2 : |a * ((potentialFactor c x - 3 / 4 * c ^ 2) * (x 0 * x 1))| ≤
        B * (6 * c ^ 3 * ‖x‖ * (x 0 * ‖x‖)) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul haB (mul_le_mul hq0x hpx (abs_nonneg _) (by positivity))
        (by positivity) hB
    have t3 : B * (6 * c ^ 3 * ‖x‖ * (x 0 * ‖x‖)) ≤ 6 * (c ^ 2 * B) * (x 0 * ‖x‖ ^ 2) := by
      have : c ^ 3 ≤ c ^ 2 := by
        calc c ^ 3 = c * c ^ 2 := by ring
          _ ≤ 1 * c ^ 2 := by gcongr
          _ = c ^ 2 := one_mul _
      calc B * (6 * c ^ 3 * ‖x‖ * (x 0 * ‖x‖)) = 6 * c ^ 3 * (B * (x 0 * ‖x‖ ^ 2)) := by ring
        _ ≤ 6 * c ^ 2 * (B * (x 0 * ‖x‖ ^ 2)) := by gcongr
        _ = 6 * (c ^ 2 * B) * (x 0 * ‖x‖ ^ 2) := by ring
    calc |potentialFactor c x * g x + a * ((potentialFactor c x - 3 / 4 * c ^ 2) * (x 0 * x 1))|
        ≤ |potentialFactor c x * g x| +
          |a * ((potentialFactor c x - 3 / 4 * c ^ 2) * (x 0 * x 1))| := abs_add_le _ _
      _ ≤ 9 * (c ^ 2 * B) * (x 0 * ‖x‖ ^ 2) := by linarith
  exact ⟨by rw [hev.eq_of_nhds]; exact hFv, by rw [hev.fderiv_eq]; exact hFd⟩

end Regions

/-! ### Oddness -/

private theorem correctedSource_coordinateReflection {c S : ℝ} {ω φ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S ω φ) {x : ℝ^2} (hx : 0 < x 1) :
    correctedSource c φ (𝐑 0 x) = -correctedSource c φ x := by
  have hc := hS.scale_pos
  unfold correctedSource
  rw [commutatorSource_coordinateReflection hc (by norm_num) hS.stream hx,
    potentialSource_coordinateReflection hS.stream hx.le,
    laplacian_correctionProfile_coordinateReflection]
  ring

private theorem correctedSource_axis {c S : ℝ} {ω φ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S ω φ) {t : ℝ} (ht : 0 < t) :
    correctedSource c φ !₂[0, t] = 0 := by
  have hR : 𝐑 0 (!₂[0, t] : ℝ^2) = !₂[0, t] := by
    ext k
    fin_cases k
    · simp [PDE.Common.coordinateReflection_apply_same]
    · exact PDE.Common.coordinateReflection_apply_of_ne 0 1 (by decide) _
  have h := correctedSource_coordinateReflection hS (x := !₂[0, t]) (by simpa using ht)
  rw [hR] at h
  linarith

/-! ### The pointwise estimates -/

/-- **Pointwise bounds for the corrected source (Part I, Proposition 6.9).** There are `ν > 0`
and an absolute constant `K` such that the following holds. Let `φ` be a rescaled stream
function of `ω` with support size `S ≥ 1` (`IsSupportedRescaledStream`) and `C_l (1 + S) < ν`;
let `|Ω†(y)| (|y|⁻¹ + |y|^{1/16}) ≤ M` on the open upper half-plane; and assume the conclusions
of Propositions 6.6-6.8 with `β = 1/16`, `α = 1` and a common constant `B ≥ 0`: the gradient
bound `|∇φ†(x)| ≤ B min(|x|, |x|^{15/16})` for `|x| ≤ 2R₂`, the improved bound (6.25) for
`8S ≤ |x| ≤ R₁/2`, the Hessian bound `|∂ᵢ∂ⱼφ†| ≤ B` on `|x| ≤ R₃` (open half-plane), the
expansion `|∇(φ† - ∂_xyφ†(0) x y)| ≤ B |x|²`, `|φ† - ∂_xyφ†(0) x y| ≤ B |x|³` for `|x| ≤ 2`, and
`|∂_xy φ†(0)| ≤ B`. Then, with `D = C_l S (B + M)` and `E = C_l (B + M)`, the corrected source
`Z = Z₁,₄ + Z₂,₄ - ∂_xy Z₂,₄(0) (-Δκ)` of (6.34) is `C¹` and, in the open quadrant,
`|Z(x)| ≤ K D x₀ |x|²` and `|∇Z(x)| ≤ K D |x|²` for `|x| ≤ 1`,
`|Z(x)| |x|^{1/16} ≤ K D` for `|x| ≥ 1`, `|Z(x)| ≤ K E x₀`, and `|∇Z(x)| ≤ K E` on the closed
upper half-plane. These are the pointwise estimates (6.37)-(6.39) behind `‖Z‖_{X₁} ≲ C_l S M` and
`‖∇Z‖_∞ ≲ C_l M` of (6.34). -/
theorem exists_correctedSource_pointwise :
    ∃ ν K : ℝ, 0 < ν ∧ 0 ≤ K ∧
      ∀ ⦃c S M B : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄, IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
        (∀ y : ℝ^2, 0 < y 1 →
          |weightedVorticity c ω y| * (‖y‖ ^ (-1 : ℝ) + ‖y‖ ^ (1 / 16 : ℝ)) ≤ M) → 0 ≤ B →
        (∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 * cutoffRadius c 2 →
          ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - 1 / 16 : ℝ))) →
        (∀ x : ℝ^2, 0 ≤ x 1 → 8 * S ≤ ‖x‖ → ‖x‖ ≤ cutoffRadius c 1 / 2 →
          ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * (S ^ (3 - 1 / 16 : ℝ) / ‖x‖ ^ 2 +
            ‖x‖ ^ (1 - 1 / 16 : ℝ) * (c * S) ^ (2 - 1 / 16 : ℝ))) →
        (∀ x : ℝ^2, 0 < x 1 → ‖x‖ ≤ cutoffRadius c 3 → ∀ i j : Fin 2,
          |(∂[i] (∂[j] (weightedStream c φ))) x| ≤ B) →
        (∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 2 →
          ‖fderiv ℝ (fun y ↦ weightedStream c φ y -
              (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 * (y 0 * y 1)) x‖ ≤
            B * ‖x‖ ^ (1 + 1 : ℝ) ∧
          |weightedStream c φ x -
              (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0 * (x 0 * x 1)| ≤
            B * ‖x‖ ^ (2 + 1 : ℝ)) →
        |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (weightedStream c φ))) 0| ≤ B →
        ContDiff ℝ 1 (correctedSource c φ) ∧
        (∀ x ∈ Boussinesq.BoundaryBlowup.quadrant, ‖x‖ ≤ 1 →
          |correctedSource c φ x| ≤ K * (c * S * (B + M)) * x 0 * ‖x‖ ^ 2) ∧
        (∀ x ∈ Boussinesq.BoundaryBlowup.quadrant, ‖x‖ ≤ 1 →
          ‖fderiv ℝ (correctedSource c φ) x‖ ≤ K * (c * S * (B + M)) * ‖x‖ ^ 2) ∧
        (∀ x ∈ Boussinesq.BoundaryBlowup.quadrant, 1 ≤ ‖x‖ →
          |correctedSource c φ x| * ‖x‖ ^ (1 / 16 : ℝ) ≤ K * (c * S * (B + M))) ∧
        (∀ x ∈ Boussinesq.BoundaryBlowup.quadrant,
          |correctedSource c φ x| ≤ K * (c * (B + M)) * x 0) ∧
        (∀ x : ℝ^2, 0 ≤ x 1 → ‖fderiv ℝ (correctedSource c φ) x‖ ≤ K * (c * (B + M))) := by
  obtain ⟨Cχ, Cκ, hcut⟩ := exists_cut
  have hCχ := (hcut 1 one_pos).χ_nonneg
  have hCκ := (hcut 1 one_pos).κ_nonneg
  have hK0 : 0 ≤ bigConst Cχ Cκ := by unfold bigConst; positivity
  have hK39 : 39 ≤ bigConst Cχ Cκ := by unfold bigConst; norm_num; linarith
  refine ⟨(4 ^ 6)⁻¹, bigConst Cχ Cκ, by positivity, hK0, ?_⟩
  intro c S M B ω φ hS hν hM hB hgrad himp hhess hexp hmixed
  have h : Hyp c S M B ω φ := ⟨hS, hν, hM, hB, hgrad, himp, hhess, hexp, hmixed⟩
  have hK := hcut c h.c_pos
  set K := bigConst Cχ Cκ with hKdef
  have hc := h.c_pos
  have hMn := h.M_nonneg
  have hS1 := h.one_le
  have hφ := hS.stream
  have hcd : ContDiff ℝ 1 (correctedSource c φ) := by
    rw [correctedSource_eq]
    have hL : ContDiff ℝ 1 (laplacian correctionProfile) :=
      (contDiff_correctionProfile 3).coordinate_laplacian (by norm_num)
    exact (contDiff_commutatorSource hc (by norm_num) hφ.contDiff).add
      ((contDiff_potentialSource hc (by norm_num) hφ.contDiff).of_le (by norm_num) |>.sub
        (contDiff_const.mul hL.neg))
  have hE : 0 ≤ c * (B + M) := by positivity
  have hED : c * (B + M) ≤ c * S * (B + M) := by
    have : c ≤ c * S := le_mul_of_one_le_right hc.le hS1
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hE5 : ∀ x : ℝ^2, 0 < x 1 → ‖fderiv ℝ (correctedSource c φ) x‖ ≤ K * (c * (B + M)) := by
    intro x hx1
    rcases lt_or_ge ‖x‖ 3 with h3 | h3
    · exact (h.region_small hK hx1 h3).2
    rcases lt_or_ge ‖x‖ (8 * S) with h8 | h8
    · exact (h.region_middle hK hx1 h3 h8).2
    rcases le_or_gt ‖x‖ (2 * cutoffRadius c 4) with hR | hR
    · exact (h.region_far hK hx1 h8 hR).2
    · rw [(h.correctedSource_eventuallyEq_zero hR).fderiv_eq]
      simpa using mul_nonneg hK0 hE
  have hE3 : ∀ x : ℝ^2, 0 < x 1 →
      |correctedSource c φ x| * ‖x‖ ^ (1 / 16 : ℝ) ≤ K * (c * S * (B + M)) := by
    intro x hx1
    rcases lt_or_ge ‖x‖ 3 with h3 | h3
    · exact (h.region_small hK hx1 h3).1
    rcases lt_or_ge ‖x‖ (8 * S) with h8 | h8
    · exact (h.region_middle hK hx1 h3 h8).1
    rcases le_or_gt ‖x‖ (2 * cutoffRadius c 4) with hR | hR
    · exact (h.region_far hK hx1 h8 hR).1
    · rw [(h.correctedSource_eventuallyEq_zero hR).eq_of_nhds, abs_zero, zero_mul]
      positivity
  have hE4 : ∀ x ∈ Boussinesq.BoundaryBlowup.quadrant,
      |correctedSource c φ x| ≤ K * (c * (B + M)) * x 0 := by
    intro x hx
    have hax := abs_sub_axis_le (F := correctedSource c φ) hx.1.le (L := K * (c * (B + M)))
      fun z hz1 _ _ ↦ ⟨(hcd.differentiable one_ne_zero) z, hE5 z (by rw [hz1]; exact hx.2)⟩
    rwa [correctedSource_axis hS hx.2, sub_zero] at hax
  have hE5c : ∀ x : ℝ^2, 0 ≤ x 1 →
      ‖fderiv ℝ (correctedSource c φ) x‖ ≤ K * (c * (B + M)) := by
    have hclosed : IsClosed {y : ℝ^2 | ‖fderiv ℝ (correctedSource c φ) y‖ ≤ K * (c * (B + M))} :=
      isClosed_le (hcd.continuous_fderiv one_ne_zero).norm continuous_const
    have hsub : closure (HalfSpace.upper 2) ⊆
        {y : ℝ^2 | ‖fderiv ℝ (correctedSource c φ) y‖ ≤ K * (c * (B + M))} :=
      closure_minimal (fun y hy ↦ hE5 y hy) hclosed
    rw [closure_upper_two] at hsub
    exact fun x hx ↦ hsub hx
  refine ⟨hcd, fun x hx hx1 ↦ ?_, fun x hx hx1 ↦ ?_, fun x hx hx1 ↦ hE3 x hx.2, hE4,
    hE5c⟩
  · rcases lt_or_eq_of_le hx1 with hlt | heq
    · have hn := (h.region_near hx hlt).1
      have hc2 : c ^ 2 * B ≤ c * S * (B + M) := by
        have : c ^ 2 ≤ c * S := by
          rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith [h.c_lt]) hc.le
        exact mul_le_mul this (by linarith) hB (by positivity)
      have hp : 0 ≤ x 0 * ‖x‖ ^ 2 := mul_nonneg hx.1.le (by positivity)
      calc |correctedSource c φ x| ≤ 9 * (c ^ 2 * B) * (x 0 * ‖x‖ ^ 2) := hn
        _ ≤ K * (c * S * (B + M)) * (x 0 * ‖x‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ hp
            exact mul_le_mul (by linarith) hc2 (by positivity) hK0
        _ = K * (c * S * (B + M)) * x 0 * ‖x‖ ^ 2 := by ring
    · rw [heq, one_pow, mul_one]
      exact (hE4 x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hED hK0) hx.1.le)
  · rcases lt_or_eq_of_le hx1 with hlt | heq
    · have hn := (h.region_near hx hlt).2
      have hc2 : c ^ 2 * B ≤ c * S * (B + M) := by
        have : c ^ 2 ≤ c * S := by
          rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith [h.c_lt]) hc.le
        exact mul_le_mul this (by linarith) hB (by positivity)
      calc ‖fderiv ℝ (correctedSource c φ) x‖ ≤ 39 * (c ^ 2 * B) * ‖x‖ ^ 2 := hn
        _ ≤ K * (c * S * (B + M)) * ‖x‖ ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul hK39 hc2 (by positivity) hK0
    · rw [heq, one_pow, mul_one]
      exact (hE5 x hx.2).trans (mul_le_mul_of_nonneg_left hED hK0)

end Euler.BoundaryBlowup

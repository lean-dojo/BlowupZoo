/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Fluid.NavierStokes.Selfsimilar.GraphLinearizationCoefficient
public import PDE.Fluid.NavierStokes.Nonuniqueness.ClassicalEigen
public import PDE.Fluid.NavierStokes.Stationary.TestFieldRepresentative
import PDE.Analysis.Integration.CompactByPartsCoordinates
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import PDE.Analysis.MeasureTheory.Function.LocalL2

/-!
# The linearization of the self-similar equation tested from the left, for classical fields

## Motivation

The weak form of the linearized self-similar operator at a base `B` pairs a test field `φ` with
an element `v` of `H¹(ℝ³)³` through three forms: the gradient form, the convection form and the
tested drift. When `v` is represented by a field `V` that is smooth away from the origin, which
field does this pairing integrate `φ` against?

## The idea

Move every derivative from `φ` to `V`. The gradient term is integrated by parts once, which
gives `-∫ ΔV·φ`. The convection form of the divergence-free class of `φ` has two terms: in
`∫ ((B·∇)φ)·V` the derivative moves to `V`, because `div B = 0`; in `-∑ᵢⱼ ∫ Bᵢ φⱼ ∂ⱼVᵢ` it moves
to `B`, because `div φ = 0`. The drift term needs no integration by parts. A point is removable
in each step, so the fields need their regularity only away from the origin.

## Main results

* `sum_integral_mul_partialDeriv_mul_eq_neg` (all continuous `f`, `g` that are `C¹` away from
  the origin with locally integrable derivatives, all divergence-free test fields `φ`):
  `∑ⱼ ∫ f (∂ⱼ g) φⱼ = -∑ⱼ ∫ (∂ⱼ f) g φⱼ`.
* `gradientForm_add_convectionForm_add_testedDrift_eq_integral` (all bases `B` and all fields
  `V` with the stated regularity, all `v ∈ H¹(ℝ³)³` that `V` represents, all divergence-free
  test fields `φ`): the gradient form, the convection form and half the tested drift at
  `(φ, v)` add up to `∫ (½ ξ·∇V - ΔV - (B·∇)V + (∇B)ᵀ V)·φ`.

## Relations

Uses PDEAtlas's `integral_mul_partialDeriv_eq_neg_of_contDiffAt`,
`sum_integral_mul_mul_partialDeriv_eq`, `integrable_and_integral_eq_inner`,
`Selfsimilar.gradientForm_apply`, `Selfsimilar.testedDrift_apply_inner` and the staged
`Selfsimilar.convectionForm_of_divergence_eq_zero`. The left side is the hypothesis of
`DilationTestSpace.linearization_apply_eq_of_adjoint_tests`. The module belongs next to
`PDE/Fluid/NavierStokes/Nonuniqueness/ClassicalEigen.lean`. For the November eigenfunction it
gives the field `h₀` of (4.49) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 39) in the sense
of distributions.

## What stays open

Nothing.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

/-- A function on `ℝ³` that is a double sum of integrable functions at every point other than
the origin is integrable, and its integral is the double sum of the integrals. -/
private theorem integral_eq_sum_sum_of_ne_zero {g : ℝ^3 → ℝ} {f : Fin 3 → Fin 3 → ℝ^3 → ℝ}
    (hf : ∀ i j, Integrable (f i j) volume)
    (h : ∀ x : ℝ^3, x ≠ 0 → g x = ∑ i, ∑ j, f i j x) :
    Integrable g volume ∧ ∫ x, g x = ∑ i, ∑ j, ∫ x, f i j x := by
  have hae : g =ᵐ[volume] fun x ↦ ∑ i, ∑ j, f i j x := by
    filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx using h x hx
  have hrow (i : Fin 3) : Integrable (fun x ↦ ∑ j, f i j x) volume :=
    integrable_finsetSum _ fun j _ ↦ hf i j
  refine ⟨(integrable_finsetSum _ fun i _ ↦ hrow i).congr hae.symm,
    (integral_congr_ae hae).trans ((integral_finsetSum _ fun i _ ↦ hrow i).trans ?_)⟩
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hf i j

/-- **Transport by a divergence-free test field is skew**, for all functions `f`, `g` that are
continuous on `ℝ³` and `C¹` away from the origin with locally integrable partial derivatives,
and all smooth compactly supported divergence-free `φ`:

`∑ⱼ ∫ f (∂ⱼ g) φⱼ = -∑ⱼ ∫ (∂ⱼ f) g φⱼ`.

One integration by parts for the product `f g` in each direction gives
`∫ f g ∂ⱼφⱼ = -∫ ∂ⱼ(f g) φⱼ`. The sum of the left sides is `∫ f g div φ = 0`, and the product
rule holds away from the origin. -/
theorem sum_integral_mul_partialDeriv_mul_eq_neg {f g : ℝ^3 → ℝ} {φ : ℝ^3 → ℝ^3}
    (hfc : Continuous f) (hf : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 1 f x)
    (hfD : ∀ j, LocallyIntegrable (PDE.partialDeriv j f) volume)
    (hgc : Continuous g) (hg : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 1 g x)
    (hgD : ∀ j, LocallyIntegrable (PDE.partialDeriv j g) volume)
    (hφ : IsSolenoidalTestField φ) :
    ∑ j, ∫ x, f x * PDE.partialDeriv j g x * φ x j =
      -∑ j, ∫ x, PDE.partialDeriv j f x * g x * φ x j := by
  have hφj (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ φ y j) :=
    Stationary.contDiff_component hφ.1 j
  have hφjc (j : Fin 3) : HasCompactSupport (fun y ↦ φ y j) :=
    Stationary.hasCompactSupport_component hφ.2.1 j
  -- The product rule away from the origin.
  have hrule (j : Fin 3) (x : ℝ^3) (hx : x ≠ 0) : PDE.partialDeriv j (fun y ↦ f y * g y) x =
      PDE.partialDeriv j f x * g x + f x * PDE.partialDeriv j g x :=
    PDE.partialDeriv_mul ((hf x hx).differentiableAt (by simp))
      ((hg x hx).differentiableAt (by simp))
  have hprod (j : Fin 3) :
      LocallyIntegrable (PDE.partialDeriv j (fun y ↦ f y * g y)) volume := by
    refine (((hfD j).mul_continuous hgc).add ((hgD j).continuous_mul hfc)).congr ?_
    filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
    rw [Pi.add_apply, hrule j x hx]
  -- One integration by parts in each direction.
  have hibp (j : Fin 3) : ∫ x, f x * g x * PDE.partialDeriv j (fun y ↦ φ y j) x =
      -∫ x, PDE.partialDeriv j (fun y ↦ f y * g y) x * φ x j :=
    integral_mul_partialDeriv_eq_neg_of_contDiffAt (f := fun y ↦ f y * g y)
      (fun x hx ↦ (hf x hx).mul (hg x hx)) (hfc.mul hgc).locallyIntegrable j (hprod j) (hφj j)
      (hφjc j)
  have hI1 (j : Fin 3) : Integrable (fun x ↦ PDE.partialDeriv j f x * g x * φ x j) volume :=
    ((hfD j).mul_continuous hgc).integrable_mul_right_of_hasCompactSupport (hφj j).continuous
      (hφjc j)
  have hI2 (j : Fin 3) : Integrable (fun x ↦ f x * PDE.partialDeriv j g x * φ x j) volume :=
    ((hgD j).continuous_mul hfc).integrable_mul_right_of_hasCompactSupport (hφj j).continuous
      (hφjc j)
  have hsplit (j : Fin 3) : ∫ x, PDE.partialDeriv j (fun y ↦ f y * g y) x * φ x j =
      (∫ x, PDE.partialDeriv j f x * g x * φ x j) +
        ∫ x, f x * PDE.partialDeriv j g x * φ x j := by
    rw [← integral_add (hI1 j) (hI2 j)]
    refine integral_congr_ae ?_
    filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
    rw [hrule j x hx, add_mul]
  -- The left sides add up to `∫ f g div φ = 0`.
  have hint (j : Fin 3) :
      Integrable (fun x ↦ f x * g x * PDE.partialDeriv j (fun y ↦ φ y j) x) volume :=
    PDE.Analysis.integrable_mul_of_hasCompactSupport_right (hfc.mul hgc)
      ((hφj j).partialDeriv j (k := 0)).continuous ((hφjc j).partialDeriv j)
  have hzero : ∑ j, ∫ x, f x * g x * PDE.partialDeriv j (fun y ↦ φ y j) x = 0 := by
    rw [← integral_finsetSum _ fun j _ ↦ hint j]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans (integral_zero _ ℝ)
    rw [← Finset.mul_sum]
    change f x * g x * PDE.divergence φ x = 0
    rw [hφ.2.2 x, mul_zero]
  have hterm (j : Fin 3) : ∫ x, f x * g x * PDE.partialDeriv j (fun y ↦ φ y j) x =
      -((∫ x, PDE.partialDeriv j f x * g x * φ x j) +
        ∫ x, f x * PDE.partialDeriv j g x * φ x j) := by
    rw [hibp j, hsplit j]
  have hsum : ∑ j, -((∫ x, PDE.partialDeriv j f x * g x * φ x j) +
      ∫ x, f x * PDE.partialDeriv j g x * φ x j) = 0 :=
    (Finset.sum_congr rfl fun j _ ↦ (hterm j).symm).trans hzero
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib] at hsum
  linarith

/-- **The adjoint linearization of a field that is smooth away from the origin, in the sense of
distributions.** Let `B` be continuous on `ℝ³`, `C¹` and divergence free away from the origin,
with locally integrable first partial derivatives, and let `b` be its `L^∞` class. Let `V` be
continuous on `ℝ³` and `C²` away from the origin, with locally integrable first and diagonal
second partial derivatives, and let `v ∈ H¹(ℝ³)³` have the representative `V` and the classical
partial derivatives of `V` as weak gradient. Then for every smooth compactly supported
divergence-free `φ`

`∫ ∇φ : ∇v + ∫ ((b·∇)φ + (φ·∇)b)·v + ½ ∫ (ξ·∇v)·φ = ∫ (½ ξ·∇V - ΔV - (B·∇)V + (∇B)ᵀ V)·φ`.

The three terms on the left are `gradientForm`, `convectionForm b` and half of `testedDrift` of
PDEAtlas, the first two at `(φ, v)`. This is the hypothesis of
`DilationTestSpace.linearization_apply_eq_of_adjoint_tests`, with the `L²` pairing with the
field on the right as the functional.

The gradient term is integrated by parts once, which gives `-∫ ΔV·φ`. The convection form of
the divergence-free class of `φ` has two terms. In `∫ ((B·∇)φ)·V` the derivative moves to `V`,
because `div B = 0`. In `-∑ᵢⱼ ∫ Bᵢ φⱼ ∂ⱼVᵢ` it moves to `B`, because `div φ = 0`. The drift
term needs no integration by parts. In each step a point is removable. -/
theorem gradientForm_add_convectionForm_add_testedDrift_eq_integral {B V : ℝ^3 → ℝ^3}
    (b : Fin 3 → DerivLp 3 ∞ Set.univ) (hb : ∀ i, (b i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ B x i)
    (hBc : Continuous B) (hB : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 1 B x)
    (hBdiv : ∀ x : ℝ^3, x ≠ 0 → PDE.divergence B x = 0)
    (hBD : ∀ i j, LocallyIntegrable (PDE.partialDeriv j (fun x ↦ B x i)) volume)
    (hVc : Continuous V) (hV : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 2 V x)
    (hVD : ∀ i j, LocallyIntegrable (PDE.partialDeriv j (fun x ↦ V x i)) volume)
    (hVH : ∀ i j, LocallyIntegrable
      (PDE.partialDeriv j (PDE.partialDeriv j (fun x ↦ V x i))) volume)
    {v : H} (hv : Stationary.representative v =ᵐ[volume] V)
    (hvD : ∀ i j, (fun x ↦ Stationary.gradientRepresentative v x i j) =ᵐ[volume]
      PDE.partialDeriv j (fun x ↦ V x i))
    {φ : ℝ^3 → ℝ^3} (hφ : IsSolenoidalTestField φ) :
    Selfsimilar.gradientForm (Stationary.testFieldH1 φ hφ.1 hφ.2.1) v +
        Selfsimilar.convectionForm b (Stationary.testFieldH1 φ hφ.1 hφ.2.1) v +
        1 / 2 * Selfsimilar.testedDrift hφ.1.continuous hφ.2.1 v =
      ∫ x, ⟪(1 / 2 : ℝ) • fderiv ℝ V x x - PDE.laplacian V x - fderiv ℝ V x (B x) +
        (fderiv ℝ B x).adjoint (V x), φ x⟫ := by
  -- The components of `φ`, `V` and `B`.
  have hφi (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ φ y i) :=
    Stationary.contDiff_component hφ.1 i
  have hφic (i : Fin 3) : HasCompactSupport (fun y ↦ φ y i) :=
    Stationary.hasCompactSupport_component hφ.2.1 i
  have hVd {x : ℝ^3} (hx : x ≠ 0) : DifferentiableAt ℝ V x :=
    (hV x hx).differentiableAt (by simp)
  have hBd {x : ℝ^3} (hx : x ≠ 0) : DifferentiableAt ℝ B x :=
    (hB x hx).differentiableAt (by simp)
  have hVk (i : Fin 3) : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 2 (fun y ↦ V y i) x := fun x hx ↦
    (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x (hV x hx)
  have hBk (i : Fin 3) : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 1 (fun y ↦ B y i) x := fun x hx ↦
    (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x (hB x hx)
  have hVc' (i : Fin 3) : Continuous (fun x ↦ V x i) :=
    (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).continuous.comp hVc
  have hBc' (i : Fin 3) : Continuous (fun x ↦ B x i) :=
    (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).continuous.comp hBc
  -- Functions that represent the rows of `v`, the rows of the class of `φ`, and products with `b`.
  have hvB (i : Fin 3) : (wkpBaseCoordinateCLM (v i) : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ V x i := by
    filter_upwards [hv] with x hx
    rw [← hx]
    rfl
  have hvG (i j : Fin 3) : (wkpCoordinateCLM (singleDerivIndex 3 j) (v i) : ℝ^3 → ℝ) =ᵐ[volume]
      PDE.partialDeriv j (fun y ↦ V y i) := by
    filter_upwards [hvD i j] with x hx
    rw [← hx]
    rfl
  have hΦB (i : Fin 3) := Stationary.testFieldH1_base_ae hφ.1 hφ.2.1 i
  have hΦG (i j : Fin 3) := Stationary.testFieldH1_partial_ae hφ.1 hφ.2.1 i j
  have hmul (k : Fin 3) (u : DerivLp 3 2 Set.univ) {F : ℝ^3 → ℝ}
      (hu : (u : ℝ^3 → ℝ) =ᵐ[volume] F) :
      (mulLpLeft (b k) u : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ B x k * F x := by
    have h := mulLpLeft_apply_ae (b k) u
    simp only [domainMeasure, Measure.restrict_univ] at h
    filter_upwards [h, hb k, hu] with x h1 h2 h3
    rw [h1, h2, h3]
  -- Each pairing of the three forms is the integral of a product of functions.
  have hd (i j : Fin 3) :
      Integrable (fun x ↦ φ x i * x j * PDE.partialDeriv j (fun y ↦ V y i) x) volume ∧
        ∫ x, φ x i * x j * PDE.partialDeriv j (fun y ↦ V y i) x =
          inner ℝ (Selfsimilar.driftWeight hφ.1.continuous hφ.2.1 i j)
            (wkpCoordinateCLM (singleDerivIndex 3 j) (v i)) :=
    integrable_and_integral_eq_inner (Selfsimilar.driftWeight_ae hφ.1.continuous hφ.2.1 i j)
      (hvG i j) (Filter.Eventually.of_forall fun x ↦ by ring)
  have hg (i j : Fin 3) :
      Integrable (fun x ↦ PDE.partialDeriv j (fun y ↦ V y i) x *
          PDE.partialDeriv j (fun y ↦ φ y i) x) volume ∧
        ∫ x, PDE.partialDeriv j (fun y ↦ V y i) x * PDE.partialDeriv j (fun y ↦ φ y i) x =
          inner ℝ (wkpCoordinateCLM (singleDerivIndex 3 j)
              (Stationary.testFieldH1 φ hφ.1 hφ.2.1 i))
            (wkpCoordinateCLM (singleDerivIndex 3 j) (v i)) :=
    integrable_and_integral_eq_inner (hΦG i j) (hvG i j)
      (Filter.Eventually.of_forall fun x ↦ by ring)
  have hc1 (i j : Fin 3) :
      Integrable (fun x ↦ V x i * B x j * PDE.partialDeriv j (fun y ↦ φ y i) x) volume ∧
        ∫ x, V x i * B x j * PDE.partialDeriv j (fun y ↦ φ y i) x =
          inner ℝ (mulLpLeft (b j) (wkpCoordinateCLM (singleDerivIndex 3 j)
              (Stationary.testFieldH1 φ hφ.1 hφ.2.1 i)))
            (wkpBaseCoordinateCLM (v i)) :=
    integrable_and_integral_eq_inner (hmul j _ (hΦG i j)) (hvB i)
      (Filter.Eventually.of_forall fun x ↦ by ring)
  have hc2 (i j : Fin 3) :
      Integrable (fun x ↦ B x i * PDE.partialDeriv j (fun y ↦ V y i) x * φ x j) volume ∧
        ∫ x, B x i * PDE.partialDeriv j (fun y ↦ V y i) x * φ x j =
          inner ℝ (mulLpLeft (b i) (wkpBaseCoordinateCLM
              (Stationary.testFieldH1 φ hφ.1 hφ.2.1 j)))
            (wkpCoordinateCLM (singleDerivIndex 3 j) (v i)) :=
    integrable_and_integral_eq_inner (hmul i _ (hΦB j)) (hvG i j)
      (Filter.Eventually.of_forall fun x ↦ by ring)
  -- The integrands after the integrations by parts are integrable.
  have hs (i j : Fin 3) : Integrable
      (fun x ↦ PDE.partialDeriv j (PDE.partialDeriv j (fun y ↦ V y i)) x * φ x i) volume :=
    (hVH i j).integrable_mul_right_of_hasCompactSupport (hφi i).continuous (hφic i)
  have ht (i j : Fin 3) : Integrable
      (fun x ↦ B x j * PDE.partialDeriv j (fun y ↦ V y i) x * φ x i) volume :=
    ((hVD i j).continuous_mul (hBc' j)).integrable_mul_right_of_hasCompactSupport
      (hφi i).continuous (hφic i)
  have hq (i j : Fin 3) : Integrable
      (fun x ↦ PDE.partialDeriv j (fun y ↦ B y i) x * V x i * φ x j) volume :=
    ((hBD i j).mul_continuous (hVc' i)).integrable_mul_right_of_hasCompactSupport
      (hφi j).continuous (hφic j)
  -- The three integrations by parts.
  have hibp1 (i j : Fin 3) :
      ∫ x, PDE.partialDeriv j (fun y ↦ V y i) x * PDE.partialDeriv j (fun y ↦ φ y i) x =
        -∫ x, PDE.partialDeriv j (PDE.partialDeriv j (fun y ↦ V y i)) x * φ x i :=
    integral_mul_partialDeriv_eq_neg_of_contDiffAt (f := PDE.partialDeriv j (fun y ↦ V y i))
      (fun x hx ↦ PDE.contDiffAt_partialDeriv 1 (by norm_num; exact hVk i x hx) j) (hVD i j) j
      (hVH i j) (hφi i) (hφic i)
  have hrow (i : Fin 3) :
      ∫ x, (∑ j, B x j * PDE.partialDeriv j (fun y ↦ V y i) x) * φ x i =
        ∑ j, ∫ x, B x j * PDE.partialDeriv j (fun y ↦ V y i) x * φ x i := by
    rw [← integral_finsetSum _ fun j _ ↦ ht i j]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ Finset.sum_mul _ _ _)
  have hibp2 (i : Fin 3) : ∑ j, ∫ x, V x i * B x j * PDE.partialDeriv j (fun y ↦ φ y i) x =
      -∑ j, ∫ x, B x j * PDE.partialDeriv j (fun y ↦ V y i) x * φ x i :=
    (sum_integral_mul_mul_partialDeriv_eq hBc hB hBdiv (fun j ↦ hBD j j) (hVc' i)
      (fun x hx ↦ (hVk i x hx).of_le (by simp)) (hVD i) (hφi i) (hφic i)).trans
      (congrArg Neg.neg (hrow i))
  have hibp3 (i : Fin 3) : ∑ j, ∫ x, B x i * PDE.partialDeriv j (fun y ↦ V y i) x * φ x j =
      -∑ j, ∫ x, PDE.partialDeriv j (fun y ↦ B y i) x * V x i * φ x j :=
    sum_integral_mul_partialDeriv_mul_eq_neg (hBc' i) (hBk i) (hBD i) (hVc' i)
      (fun x hx ↦ (hVk i x hx).of_le (by simp)) (hVD i) hφ
  -- The four pairings with `φ` at a point other than the origin.
  have hptD (x : ℝ^3) (hx : x ≠ 0) : ⟪fderiv ℝ V x x, φ x⟫ =
      ∑ i, ∑ j, φ x i * x j * PDE.partialDeriv j (fun y ↦ V y i) x :=
    (real_inner_comm _ _).trans (PDE.inner_fderiv_apply_eq_sum (hVd hx) (φ x) x)
  have hptL (x : ℝ^3) (hx : x ≠ 0) : ⟪PDE.laplacian V x, φ x⟫ =
      ∑ i, ∑ j, PDE.partialDeriv j (PDE.partialDeriv j (fun y ↦ V y i)) x * φ x i := by
    rw [EuclideanSpace.real_inner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [laplacian_apply_of_contDiffAt (hV x hx) i, Finset.sum_mul]
  have hptT (x : ℝ^3) (hx : x ≠ 0) : ⟪fderiv ℝ V x (B x), φ x⟫ =
      ∑ i, ∑ j, B x j * PDE.partialDeriv j (fun y ↦ V y i) x * φ x i := by
    rw [EuclideanSpace.real_inner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PDE.Analysis.fderiv_apply_component (hVd hx), Finset.sum_mul]
  have hptQ (x : ℝ^3) (hx : x ≠ 0) : ⟪(fderiv ℝ B x).adjoint (V x), φ x⟫ =
      ∑ i, ∑ j, PDE.partialDeriv j (fun y ↦ B y i) x * V x i * φ x j := by
    rw [ContinuousLinearMap.adjoint_inner_left, PDE.inner_fderiv_apply_eq_sum (hBd hx)]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  -- The three forms as sums of integrals.
  have hdrift : Selfsimilar.testedDrift hφ.1.continuous hφ.2.1 v =
      ∑ i, ∑ j, ∫ x, φ x i * x j * PDE.partialDeriv j (fun y ↦ V y i) x := by
    rw [Selfsimilar.testedDrift_apply_inner]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ((hd i j).2).symm
  have hgrad : Selfsimilar.gradientForm (Stationary.testFieldH1 φ hφ.1 hφ.2.1) v =
      -∑ i, ∑ j, ∫ x, PDE.partialDeriv j (PDE.partialDeriv j (fun y ↦ V y i)) x * φ x i := by
    rw [Selfsimilar.gradientForm_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ ((hg i j).2).symm.trans (hibp1 i j)
  have hconv : Selfsimilar.convectionForm b (Stationary.testFieldH1 φ hφ.1 hφ.2.1) v =
      -(∑ i, ∑ j, ∫ x, B x j * PDE.partialDeriv j (fun y ↦ V y i) x * φ x i) +
        ∑ i, ∑ j, ∫ x, PDE.partialDeriv j (fun y ↦ B y i) x * V x i * φ x j := by
    rw [Selfsimilar.convectionForm_of_divergence_eq_zero b
      (Stationary.divergenceCLM_testFieldH1 hφ.1 hφ.2.1 hφ.2.2) v, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have e1 := (Finset.sum_congr rfl fun j _ ↦ ((hc1 i j).2).symm).trans (hibp2 i)
    have e2 := (Finset.sum_congr rfl fun j _ ↦ ((hc2 i j).2).symm).trans (hibp3 i)
    rw [Finset.sum_sub_distrib, e1, e2, sub_neg_eq_add]
  -- The right side, term by term.
  have hD : Integrable (fun x ↦ ⟪fderiv ℝ V x x, φ x⟫) volume ∧ ∫ x, ⟪fderiv ℝ V x x, φ x⟫ =
      ∑ i, ∑ j, ∫ x, φ x i * x j * PDE.partialDeriv j (fun y ↦ V y i) x :=
    integral_eq_sum_sum_of_ne_zero (fun i j ↦ (hd i j).1) hptD
  have hL : Integrable (fun x ↦ ⟪PDE.laplacian V x, φ x⟫) volume ∧
      ∫ x, ⟪PDE.laplacian V x, φ x⟫ =
        ∑ i, ∑ j, ∫ x, PDE.partialDeriv j (PDE.partialDeriv j (fun y ↦ V y i)) x * φ x i :=
    integral_eq_sum_sum_of_ne_zero hs hptL
  have hT : Integrable (fun x ↦ ⟪fderiv ℝ V x (B x), φ x⟫) volume ∧
      ∫ x, ⟪fderiv ℝ V x (B x), φ x⟫ =
        ∑ i, ∑ j, ∫ x, B x j * PDE.partialDeriv j (fun y ↦ V y i) x * φ x i :=
    integral_eq_sum_sum_of_ne_zero ht hptT
  have hQ : Integrable (fun x ↦ ⟪(fderiv ℝ B x).adjoint (V x), φ x⟫) volume ∧
      ∫ x, ⟪(fderiv ℝ B x).adjoint (V x), φ x⟫ =
        ∑ i, ∑ j, ∫ x, PDE.partialDeriv j (fun y ↦ B y i) x * V x i * φ x j :=
    integral_eq_sum_sum_of_ne_zero hq hptQ
  have hI1 : Integrable (fun x ↦ 1 / 2 * ⟪fderiv ℝ V x x, φ x⟫) volume := hD.1.const_mul _
  have hI2 : Integrable (fun x ↦ 1 / 2 * ⟪fderiv ℝ V x x, φ x⟫ - ⟪PDE.laplacian V x, φ x⟫)
      volume := hI1.sub hL.1
  have hI3 : Integrable (fun x ↦ 1 / 2 * ⟪fderiv ℝ V x x, φ x⟫ - ⟪PDE.laplacian V x, φ x⟫ -
      ⟪fderiv ℝ V x (B x), φ x⟫) volume := hI2.sub hT.1
  have hsplit : ∫ x, ⟪(1 / 2 : ℝ) • fderiv ℝ V x x - PDE.laplacian V x - fderiv ℝ V x (B x) +
        (fderiv ℝ B x).adjoint (V x), φ x⟫ =
      1 / 2 * (∫ x, ⟪fderiv ℝ V x x, φ x⟫) - (∫ x, ⟪PDE.laplacian V x, φ x⟫) -
        (∫ x, ⟪fderiv ℝ V x (B x), φ x⟫) + ∫ x, ⟪(fderiv ℝ B x).adjoint (V x), φ x⟫ := by
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    rw [integral_add hI3 hQ.1, integral_sub hI2 hT.1, integral_sub hI1 hL.1, integral_const_mul]
  linear_combination hgrad + hconv + (1 / 2 : ℝ) * hdrift - hsplit - (1 / 2 : ℝ) * hD.2 + hL.2 +
    hT.2 - hQ.2

end NavierStokes.Nonuniqueness

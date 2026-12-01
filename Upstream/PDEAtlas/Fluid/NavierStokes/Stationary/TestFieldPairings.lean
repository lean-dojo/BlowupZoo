/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
public import PDE.Analysis.MeasureTheory.Lp.RestrictedCoordinates
public import PDE.Fluid.NavierStokes.Selfsimilar.PairingIntegrals
public import PDE.Fluid.NavierStokes.Stationary.SolenoidalDensity
public import PDE.Fluid.NavierStokes.Stationary.TestFieldRepresentative
public import PDE.Fluid.NavierStokes.Stationary.Trilinear
public import PDE.Spaces.Sobolev.Variational.Spaces.WholeSpaceL2Pairing

/-!
# Pairings with a test field as integrals of functions

## Motivation

Definition 1 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 2) writes the weak form of the
Navier–Stokes equations with integrals of functions. PDEAtlas writes the same terms with inner
products in `L²` and with the convection form on `H¹`. Are they the same numbers when one
argument is a test field?

## The idea

Yes. A field `w` of `H¹(ℝⁿ)ⁿ` is a tuple of classes of functions. `representative w` and
`gradientRepresentative w` are functions chosen in these classes. For a smooth compactly
supported field `φ`, the `H¹` field `testFieldH1 φ` is represented by `φ` and by the classical
partial derivatives of `φ`.

The inner product of two classes of `L²(ℝⁿ)` is the integral of the product of any two
representatives. The inner product of `L²(ℝⁿ)ⁿ` is the sum of the inner products of the
components. A product of two square integrable functions is integrable, so the finite sums and
the integral can be exchanged. At each point the sum over the components is the inner product
of `ℝⁿ`.

A square integrable field `f` need not come from `H¹`: an initial datum is only in `L²`. We
define its class `l2Class f` in `L²(ℝⁿ)ⁿ` component by component. The mass `massCLM w` of an
`H¹` field is the class of `representative w`, and the mass of `testFieldH1 φ` is the class of
`φ`.

For two fields of `H¹(ℝⁿ)ⁿ` PDEAtlas has the mass pairing and the gradient pairing as integrals
of the chosen representatives. For three fields of `H¹(ℝ³)³` it has the convection form as an
integral, `convectionTrilinear_eq_integral`. When the last field is `testFieldH1 φ`, its
representatives are replaced by `φ` and by the classical partial derivatives of `φ`. This
changes the integrand on a null set only.

## Main results

* `MeasureTheory.sum_integral_mul_eq_integral_inner` (**all** measure spaces, all `n`, all `f`,
  `g` in `L²` with values in `ℝⁿ`): `∑ᵢ ∫ fᵢ gᵢ = ∫ ⟪f, g⟫`.
* `l2Class`, `l2Class_apply_ae`, `l2Class_congr` (**all** dimensions, all square integrable
  fields on `ℝⁿ`): the class of a field in `L²(ℝⁿ)ⁿ`, its components, and the fact that it
  depends on the field only up to a null set.
* `inner_l2Class`, `norm_l2Class_sq` (**all** dimensions, all square integrable fields):
  `⟪l2Class f, l2Class g⟫ = ∫ ⟪f, g⟫` and `‖l2Class f‖² = ∫ |f|²`.
* `massCLM_eq_l2Class` (**all** dimensions, all `w` in `H¹(ℝⁿ)ⁿ`): `massCLM w` is the class of
  `representative w`. `massCLM_testFieldH1` (**all** dimensions, all smooth compactly supported
  `φ`): the mass of `testFieldH1 φ` is the class of `φ`.
* `inner_gradientCLM_gradientCLM_testFieldH1` (**all** dimensions, all `w` in `H¹(ℝⁿ)ⁿ`, all
  smooth compactly supported `φ`): the inner product of the weak gradients of `w` and `φ` is
  `∫ ∑ᵢⱼ ∂ⱼwᵢ ∂ⱼφᵢ`.
* `convectionTrilinear_testFieldH1` (dimension three, **all** `u`, `v` in `H¹(ℝ³)³`, all smooth
  compactly supported `φ`): `b(u, v, φ) = ∫ ∑ₖᵢ uᵢ ∂ᵢvₖ φₖ`.
* `l2Class_eq_restrictCoordinates` (**all** dimensions, all square integrable fields):
  `l2Class f` is `MeasureTheory.Lp.restrictCoordinates univ` of the class of `f` in
  `L²(ℝⁿ; ℝⁿ)`.

## Relations

The mass pairing with a test field, `⟪massCLM w, massCLM (testFieldH1 φ)⟫ = ∫ ⟪w, φ⟫`, is
PDEAtlas's `NavierStokes.Stationary.inner_massCLM_testFieldH1`
(`PDE/Fluid/NavierStokes/Nonuniqueness/EigenAdjoint.lean`). The gradient pairing is proved from
PDEAtlas's integral formula for two fields of `H¹(ℝⁿ)ⁿ`:
`inner_gradientCLM_gradientCLM_testFieldH1` is
`NavierStokes.Selfsimilar.gradientForm_eq_integral` for the same two fields. There the form
`NavierStokes.Selfsimilar.gradientForm` is the inner product of the gradients, by its
definition. `convectionTrilinear_testFieldH1` is `convectionTrilinear_eq_integral` with a test
field in the third slot. In all three the test field is represented by `φ` and by its
classical partial derivatives: `representative_testFieldH1_ae` and
`gradientRepresentative_testFieldH1_ae`.
`NavierStokes.Selfsimilar.massPairing_eq_integral_inner` is the mass formula with the chosen
representatives of both fields.

For classes of square integrable fields the method is that of `inner_testFieldH1`: a pairing
of classes is an integral of representatives. The tools are
`SobolevSpace.GraphSpace.inner_eq_integral_mul_of_ae` for two scalar classes and
`EuclideanSpace.real_inner_eq_sum` for the inner product of `ℝⁿ`.

`integral_norm_representative_sq` is the case `f = representative w` of `norm_l2Class_sq`,
through `massCLM_eq_l2Class`. The squared norm of the gradient as an integral is
`integral_sum_gradientRepresentative_sq`. The staged `inner_massCLM_testFieldH1_eq_sum_integral`
is the pairing of any field `y` of `L²(ℝⁿ)ⁿ` with the mass of a test field, as a sum of
integrals over the components. Its case `y = massCLM w` has the left side of PDEAtlas's
`inner_massCLM_testFieldH1`.
`NavierStokes.Nonuniqueness.profileAdjointCoordinates` is defined like `l2Class`, for one field
in dimension three, and `NavierStokes.Nonuniqueness.inner_massCLM_profileAdjointCoordinates` is
its pairing with a mass.

`MeasureTheory.sum_integral_mul_eq_integral_inner` is a general lemma on `L²` fields. It is
staged here and belongs in `PDE.Analysis.MeasureTheory.Lp.L2Pairing`.

Used by the transcription of Definition 1 in `NavierStokes/Nonuniqueness/Exact/` and by the
Navier–Stokes instance of the weak-strong uniqueness theorem.

## What stays open

The statements are for one time. The integrals in time of Definition 1 are not treated here.
The convection form is defined in dimension three, and the test field is in its third slot
only. The links with `integral_norm_representative_sq`, with the staged
`inner_massCLM_testFieldH1_eq_sum_integral` and with
`NavierStokes.Nonuniqueness.profileAdjointCoordinates` are
stated in words only. The map `f ↦ l2Class f` is not stated as a linear map. Domains other than
the whole space are not covered.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation", arXiv:2509.25116v3, Definition 1, p. 2.
  <https://arxiv.org/abs/2509.25116v3>
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev ContDiff SobolevSpace.WholeSpaceHilbert

set_option linter.missingDocs true

namespace MeasureTheory

/-- **The integral of an inner product, by components.** For two fields `f`, `g` in `L²(μ)` with
values in `ℝⁿ`, `∑ᵢ ∫ fᵢ gᵢ dμ = ∫ ⟪f, g⟫ dμ`. Each product `fᵢ gᵢ` is integrable, so the finite
sum and the integral can be exchanged, and the sum under the integral is the inner product of
`ℝⁿ`. -/
theorem sum_integral_mul_eq_integral_inner {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} {f g : X → ℝ^n} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∑ i, ∫ x, f x i * g x i ∂μ = ∫ x, inner ℝ (f x) (g x) ∂μ := by
  have hint (i : Fin n) : Integrable (fun x ↦ f x i * g x i) μ :=
    MemLp.integrable_mul (p := 2) (q := 2) (hf.eval_piLp i) (hg.eval_piLp i)
  calc ∑ i, ∫ x, f x i * g x i ∂μ
      = ∫ x, ∑ i, f x i * g x i ∂μ :=
        (integral_finsetSum Finset.univ fun i _ ↦ hint i).symm
    _ = ∫ x, inner ℝ (f x) (g x) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦
          (EuclideanSpace.real_inner_eq_sum (f x) (g x)).symm)

end MeasureTheory

namespace NavierStokes.Stationary

variable {n : ℕ}

local notation "H" => PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))
local notation "M" => PiLp 2 (fun _ : Fin n ↦ DerivLp n 2 univ)

/-- The measure of the whole-space `L²` space, Lebesgue measure restricted to `univ`, has the
null sets of Lebesgue measure. -/
private theorem ae_domainMeasure_univ :
    ae (domainMeasure n univ) = ae (volume : Measure (ℝ^n)) := by
  rw [domainMeasure, Measure.restrict_univ]

/-! ### The class of a square integrable field -/

/-- The class in `L²(ℝⁿ)ⁿ` of a square integrable field `f` on `ℝⁿ`: its `i`th component is
the class in `L²(ℝⁿ)` of the function `x ↦ f x i`. -/
def l2Class (f : ℝ^n → ℝ^n) (hf : MemLp f 2 volume) : M :=
  WithLp.toLp 2 fun i ↦ MemLp.toLp (fun x ↦ f x i)
    (by simpa only [domainMeasure, Measure.restrict_univ] using hf.eval_piLp i)

/-- The `i`th component of `l2Class f` is represented by `x ↦ f x i`: the two functions agree
almost everywhere. -/
theorem l2Class_apply_ae (f : ℝ^n → ℝ^n) (hf : MemLp f 2 volume) (i : Fin n) :
    ((l2Class f hf i : DerivLp n 2 univ) : ℝ^n → ℝ) =ᵐ[volume] fun x ↦ f x i := by
  -- The pattern of `NavierStokes.Nonuniqueness.profileAdjointCoordinates_ae`.
  have h := MemLp.coeFn_toLp (μ := domainMeasure n univ) (f := fun x ↦ f x i)
    (by simpa only [domainMeasure, Measure.restrict_univ] using hf.eval_piLp i)
  simp only [domainMeasure, Measure.restrict_univ] at h
  exact h

/-- The class `l2Class f` depends on `f` only up to a null set: two square integrable fields that
agree almost everywhere have the same class. -/
theorem l2Class_congr {f g : ℝ^n → ℝ^n} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (h : f =ᵐ[volume] g) : l2Class f hf = l2Class g hg := by
  ext i : 1
  apply Lp.ext
  rw [ae_domainMeasure_univ (n := n)]
  filter_upwards [l2Class_apply_ae f hf i, l2Class_apply_ae g hg i, h] with x h1 h2 h3
  rw [h1, h2, h3]

/-- **The `L²` pairing of two fields.** For square integrable fields `f`, `g` on `ℝⁿ`, the inner
product of their classes in `L²(ℝⁿ)ⁿ` is `∫ ⟪f(x), g(x)⟫ dx`, the integral of the inner product
of `ℝⁿ`. The inner product of the classes is the sum over the components of the integrals
`∫ fᵢ gᵢ`. -/
theorem inner_l2Class (f g : ℝ^n → ℝ^n) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℝ (l2Class f hf) (l2Class g hg) = ∫ x, inner ℝ (f x) (g x) := by
  calc inner ℝ (l2Class f hf) (l2Class g hg)
      = ∑ i, inner ℝ (l2Class f hf i) (l2Class g hg i) :=
        PiLp.inner_apply (𝕜 := ℝ) (l2Class f hf) (l2Class g hg)
    _ = ∑ i, ∫ x, f x i * g x i := Finset.sum_congr rfl fun i _ ↦
        inner_eq_integral_mul_of_ae (l2Class_apply_ae f hf i) (l2Class_apply_ae g hg i)
    _ = ∫ x, inner ℝ (f x) (g x) := sum_integral_mul_eq_integral_inner hf hg

/-- The squared norm of the class of a square integrable field `f` on `ℝⁿ` is `∫ |f(x)|² dx`.
This is `inner_l2Class` for `g = f`. For `f = representative w` it is
`integral_norm_representative_sq`, through `massCLM_eq_l2Class`. -/
theorem norm_l2Class_sq (f : ℝ^n → ℝ^n) (hf : MemLp f 2 volume) :
    ‖l2Class f hf‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  calc ‖l2Class f hf‖ ^ 2
      = inner ℝ (l2Class f hf) (l2Class f hf) :=
        (real_inner_self_eq_norm_sq (l2Class f hf)).symm
    _ = ∫ x, inner ℝ (f x) (f x) := inner_l2Class f f hf hf
    _ = ∫ x, ‖f x‖ ^ 2 :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦
          real_inner_self_eq_norm_sq (f x))

/-! ### The mass of an `H¹` field and of a test field -/

/-- The mass `massCLM w` of a field `w` of `H¹(ℝⁿ)ⁿ` is the class of its representative. -/
theorem massCLM_eq_l2Class (w : H) :
    massCLM w = l2Class (representative w) (memLp_representative w) := by
  ext i : 1
  apply Lp.ext
  rw [ae_domainMeasure_univ (n := n)]
  exact (l2Class_apply_ae (representative w) (memLp_representative w) i).symm

/-- The mass of the `H¹` field of a smooth compactly supported field `φ` is the class of `φ`.
The representative of `testFieldH1 φ` is `φ` almost everywhere
(`representative_testFieldH1_ae`). -/
theorem massCLM_testFieldH1 {φ : ℝ^n → ℝ^n} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    massCLM (testFieldH1 φ hφ hc) =
      l2Class φ (hφ.continuous.memLp_of_hasCompactSupport hc) :=
  (massCLM_eq_l2Class (testFieldH1 φ hφ hc)).trans
    (l2Class_congr (memLp_representative (testFieldH1 φ hφ hc))
      (hφ.continuous.memLp_of_hasCompactSupport hc) (representative_testFieldH1_ae hφ hc))

/-! ### The gradient and convection terms of the weak form against a test field -/

/-- **The gradient pairing with a test field.** For `w` in `H¹(ℝⁿ)ⁿ` and a smooth compactly
supported field `φ`, the `L²` inner product of the weak gradients of `w` and of `testFieldH1 φ`
is `∫ ∑ᵢⱼ ∂ⱼwᵢ(x) ∂ⱼφᵢ(x) dx`, with the chosen representatives of the weak derivatives of `w`
and the classical partial derivatives of `φ`. This is PDEAtlas's
`NavierStokes.Selfsimilar.gradientForm_eq_integral` for the fields `w` and `testFieldH1 φ`. The
form `NavierStokes.Selfsimilar.gradientForm` is this inner product by its definition, and the
weak derivatives of `testFieldH1 φ` are the classical partial derivatives of `φ` almost
everywhere (`gradientRepresentative_testFieldH1_ae`). -/
theorem inner_gradientCLM_gradientCLM_testFieldH1 (w : H) {φ : ℝ^n → ℝ^n}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    inner ℝ (gradientCLM w) (gradientCLM (testFieldH1 φ hφ hc)) =
      ∫ x, ∑ i, ∑ j, gradientRepresentative w x i j *
        PDE.partialDeriv j (fun y ↦ φ y i) x := by
  have hφae : ∀ᵐ x ∂(volume : Measure (ℝ^n)), ∀ i j,
      gradientRepresentative (testFieldH1 φ hφ hc) x i j =
        PDE.partialDeriv j (fun y ↦ φ y i) x :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      gradientRepresentative_testFieldH1_ae hφ hc i j
  -- `gradientForm w v` is `inner ℝ (gradientCLM w) (gradientCLM v)` by the definition of
  -- `gradientForm`, and `gradientRepresentative w x i j` is `⇑(gradientCLM w i j) x`.
  calc inner ℝ (gradientCLM w) (gradientCLM (testFieldH1 φ hφ hc))
      = ∫ x, ∑ i, ∑ j, gradientRepresentative w x i j *
          gradientRepresentative (testFieldH1 φ hφ hc) x i j :=
        NavierStokes.Selfsimilar.gradientForm_eq_integral w (testFieldH1 φ hφ hc)
    _ = ∫ x, ∑ i, ∑ j, gradientRepresentative w x i j *
          PDE.partialDeriv j (fun y ↦ φ y i) x :=
        integral_congr_ae (hφae.mono fun x hx ↦ by simp only [hx])

/-- **The convection form with a test field in the third slot.** For `u`, `v` in `H¹(ℝ³)³` and a
smooth compactly supported field `φ`,
`b(u, v, φ) = ∫ ∑ₖ ∑ᵢ uᵢ(x) ∂ᵢvₖ(x) φₖ(x) dx`, with the chosen representatives of `u` and of the
weak gradient of `v`. This is `convectionTrilinear_eq_integral`, where the representative of
`testFieldH1 φ` is `φ` almost everywhere. -/
theorem convectionTrilinear_testFieldH1 (u v : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)))
    {φ : ℝ^3 → ℝ^3} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    convectionTrilinear u v (testFieldH1 φ hφ hc) =
      ∫ x, ∑ k : Fin 3, ∑ i : Fin 3,
        representative u x i * gradientRepresentative v x k i * φ x k := by
  rw [convectionTrilinear_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [representative_testFieldH1_ae hφ hc] with x hx
  rw [hx]

/-! ### The link with the coordinates of a class of `L²(ℝⁿ; ℝⁿ)` -/

/-- `l2Class f` is the tuple of the scalar coordinates of the class of `f` in `L²(ℝⁿ; ℝⁿ)`:
PDEAtlas's `MeasureTheory.Lp.restrictCoordinates` for the set `univ`. Both tuples have the
components of `f` as representatives. -/
theorem l2Class_eq_restrictCoordinates (f : ℝ^n → ℝ^n) (hf : MemLp f 2 volume) :
    l2Class f hf = Lp.restrictCoordinates (univ : Set (ℝ^n)) (hf.toLp f) := by
  ext i : 1
  apply Lp.ext
  filter_upwards [ae_restrict_of_ae (s := univ) (l2Class_apply_ae f hf i),
    Lp.restrictCoordinates_apply_ae (univ : Set (ℝ^n)) (hf.toLp f) i,
    ae_restrict_of_ae (s := univ) hf.coeFn_toLp] with x h1 h2 h3
  exact h1.trans ((congrArg (fun v : ℝ^n ↦ v i) h3).symm.trans h2.symm)

end NavierStokes.Stationary

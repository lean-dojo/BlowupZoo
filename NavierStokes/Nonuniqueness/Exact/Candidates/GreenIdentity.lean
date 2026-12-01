/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.ClassicalFields
public import NavierStokes.Nonuniqueness.Exact.Candidates.EigenpairRegularity
public import PDE.Fluid.NavierStokes.Selfsimilar.GraphLinearization
public import PDE.Fluid.NavierStokes.Stationary.TestFieldRepresentative
import PDE.Spaces.Sobolev.Variational.Spaces.WholeSpaceL2Pairing
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import PDE.Analysis.MeasureTheory.Function.LocalL2

/-!
# The Green identity of a field that is smooth away from the origin, against test fields

## Motivation

The dual bound (4.51) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 39) pairs the gradient of a
trial field `w` with the gradient of a field of `H¹(ℝ³)³` and replaces the pairing by
`-⟨Δw, ·⟩`. The trial is smooth away from the origin only. Is `∫ ∇w : ∇φ = -∫ Δw · φ` true for
it, with the weak gradient of its element of `H¹` on the left and the classical Laplacian on
the right?

## The idea

Yes. The weak gradient of the element of `H¹` is the classical gradient almost everywhere, so
each of the nine pairings `⟨∂ⱼvᵢ, ∂ⱼφᵢ⟩` is the integral of a product of classical derivatives.
One integration by parts in the direction `j` moves the derivative from `φᵢ` to `∂ⱼVᵢ`. It
holds across the origin: a function that is `C¹` away from a point, with locally integrable
partial derivatives, has them as weak derivatives. Away from the origin the sum over `j` of
`∂ⱼ∂ⱼVᵢ` is the component `i` of the Laplacian, and the origin is a null set.

## Main results

* `Nonuniqueness.integral_inner_laplacian_eq_sum_sum` (all fields `V` on `ℝ³` that are `C²` away
  from the origin with locally integrable diagonal second partial derivatives, all smooth
  compactly supported `φ`): `∫ ΔV·φ = ∑ᵢⱼ ∫ (∂ⱼ∂ⱼVᵢ) φᵢ`.
* `Nonuniqueness.inner_gradientCLM_testFieldH1_eq_neg_integral_laplacian` (all such `V` with
  locally integrable first partial derivatives, all `v ∈ H¹(ℝ³)³` whose weak gradient is the
  classical gradient of `V` almost everywhere, all smooth compactly supported `φ`):
  `⟨∇v, ∇φ⟩ = -∫ ΔV·φ`.
* `SpectralProfile.DecayingFieldBounds.inner_gradientCLM_velocityH1_testFieldH1` (all decaying
  fields of level 8 that are divergence free away from the origin, all smooth compactly
  supported `φ`): the identity for the element `hv.velocityH1 hdiv` of `H¹(ℝ³)³`.

The test field need not be divergence free, and `V` need not be continuous. The decaying field
is divergence free only because its element of `H¹` is built as a solenoidal element.

## Relations

Uses PDEAtlas's `integrable_and_integral_eq_inner`,
`integral_mul_partialDeriv_eq_neg_of_contDiffAt`, `laplacian_apply_of_contDiffAt`,
`Selfsimilar.gradientForm_apply` and `Stationary.testFieldH1_partial_ae`, and for the decaying
fields `DecayingFieldBounds.locallyIntegrable_partialDeriv`,
`locallyIntegrable_partialDeriv_partialDeriv` (`Candidates/ClassicalFields.lean`) and
`gradientRepresentative_velocityH1_ae` (`Candidates/EigenpairRegularity.lean`).

The steps are those of the gradient term in the proof of
`gradientForm_add_convectionForm_add_testedDrift_eq_integral`
(`Upstream/PDEAtlas/Fluid/NavierStokes/Nonuniqueness/WeakLinearizationIdentity.lean`), which
keeps them inside its proof. Its private lemma `integral_eq_sum_sum_of_ne_zero` is the double
sum that `integral_inner_laplacian_eq_sum_sum` takes here from Mathlib's `integral_finsetSum`.
PDEAtlas's `Selfsimilar.gradientForm_testFieldH1` is the companion with both derivatives on the
test field, `⟨∇h, ∇φ⟩ = -∑ᵢ ∫ hᵢ Δφᵢ`, for every `h ∈ H¹`.

Used by `November.inner_gradientCLM_auxiliaryPerpH1` (`Candidates/AuxiliaryBound.lean`), the
Green identity of the projected trial behind the bound (4.87) of `M₅^v`.

## What stays open

The first two theorems are general. They belong next to
`gradientForm_add_convectionForm_add_testedDrift_eq_integral`, whose proof can then take its
gradient term from the second one, and the private lemma there should be made public so that
the first one can use it. The statements are for `ℝ³`, because PDEAtlas has the integration by
parts across a point in dimension three.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

/-- **The pairing of the Laplacian with a test field, entry by entry**, for all fields `V` on
`ℝ³` that are `C²` away from the origin with locally integrable diagonal second partial
derivatives, and all smooth compactly supported `φ`:

`∫ ΔV·φ = ∑ᵢⱼ ∫ (∂ⱼ∂ⱼVᵢ) φᵢ`.

Away from the origin the component `i` of the Laplacian is `∑ⱼ ∂ⱼ∂ⱼVᵢ`, the origin is a null
set, and each of the nine products is integrable. -/
theorem integral_inner_laplacian_eq_sum_sum {V φ : ℝ^3 → ℝ^3}
    (hV : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 2 V x)
    (hVH : ∀ i j, LocallyIntegrable
      (PDE.partialDeriv j (PDE.partialDeriv j (fun x ↦ V x i))) volume)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ x, ⟪PDE.laplacian V x, φ x⟫ =
      ∑ i, ∑ j, ∫ x, PDE.partialDeriv j (PDE.partialDeriv j (fun y ↦ V y i)) x * φ x i := by
  have hs (i j : Fin 3) : Integrable
      (fun x ↦ PDE.partialDeriv j (PDE.partialDeriv j (fun y ↦ V y i)) x * φ x i) volume :=
    (hVH i j).integrable_mul_right_of_hasCompactSupport
      (Stationary.contDiff_component hφ i).continuous
      (Stationary.hasCompactSupport_component hφc i)
  have hrow (i : Fin 3) : Integrable (fun x ↦
      ∑ j, PDE.partialDeriv j (PDE.partialDeriv j (fun y ↦ V y i)) x * φ x i) volume :=
    integrable_finsetSum _ fun j _ ↦ hs i j
  -- The pairing at a point other than the origin.
  have hpt (x : ℝ^3) (hx : x ≠ 0) : ⟪PDE.laplacian V x, φ x⟫ =
      ∑ i, ∑ j, PDE.partialDeriv j (PDE.partialDeriv j (fun y ↦ V y i)) x * φ x i := by
    rw [EuclideanSpace.real_inner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [laplacian_apply_of_contDiffAt (hV x hx) i, Finset.sum_mul]
  have hae : (fun x ↦ ⟪PDE.laplacian V x, φ x⟫) =ᵐ[volume] fun x ↦
      ∑ i, ∑ j, PDE.partialDeriv j (PDE.partialDeriv j (fun y ↦ V y i)) x * φ x i := by
    filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx using hpt x hx
  refine (integral_congr_ae hae).trans ((integral_finsetSum _ fun i _ ↦ hrow i).trans ?_)
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hs i j

/-- **The Green identity against a test field, for a field that is smooth away from the
origin.** Let `V` be `C²` away from the origin of `ℝ³`, with locally integrable first and
diagonal second partial derivatives, and let `v ∈ H¹(ℝ³)³` have the classical partial
derivatives of `V` as weak gradient. Then for every smooth compactly supported `φ`

`∫ ∇v : ∇φ = -∫ ΔV·φ`,

where the left side is the `L²` pairing of the weak gradients of `v` and of the class of `φ`.
The field `φ` need not be divergence free and `V` need not be continuous.

Each pairing `⟨∂ⱼvᵢ, ∂ⱼφᵢ⟩` is `∫ (∂ⱼVᵢ) (∂ⱼφᵢ)`, one integration by parts gives
`-∫ (∂ⱼ∂ⱼVᵢ) φᵢ`, and the sum over `i` and `j` is `-∫ ΔV·φ`
(`integral_inner_laplacian_eq_sum_sum`). -/
theorem inner_gradientCLM_testFieldH1_eq_neg_integral_laplacian {V : ℝ^3 → ℝ^3}
    (hV : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 2 V x)
    (hVD : ∀ i j, LocallyIntegrable (PDE.partialDeriv j (fun x ↦ V x i)) volume)
    (hVH : ∀ i j, LocallyIntegrable
      (PDE.partialDeriv j (PDE.partialDeriv j (fun x ↦ V x i))) volume)
    {v : H} (hvD : ∀ i j, (fun x ↦ Stationary.gradientRepresentative v x i j) =ᵐ[volume]
      PDE.partialDeriv j (fun x ↦ V x i))
    {φ : ℝ^3 → ℝ^3} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ⟪Stationary.gradientCLM v, Stationary.gradientCLM (Stationary.testFieldH1 φ hφ hφc)⟫ =
      -∫ x, ⟪PDE.laplacian V x, φ x⟫ := by
  have hφi (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ φ y i) :=
    Stationary.contDiff_component hφ i
  have hφic (i : Fin 3) : HasCompactSupport (fun y ↦ φ y i) :=
    Stationary.hasCompactSupport_component hφc i
  have hVk (i : Fin 3) : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 2 (fun y ↦ V y i) x := fun x hx ↦
    (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).contDiff.contDiffAt.comp x (hV x hx)
  -- The weak derivative rows of `v` are the classical partial derivatives of `V`.
  have hvG (i j : Fin 3) : (wkpCoordinateCLM (singleDerivIndex 3 j) (v i) : ℝ^3 → ℝ) =ᵐ[volume]
      PDE.partialDeriv j (fun y ↦ V y i) := by
    filter_upwards [hvD i j] with x hx
    rw [← hx]
    rfl
  -- Each pairing of rows is the integral of a product of classical derivatives.
  have hg (i j : Fin 3) :
      Integrable (fun x ↦ PDE.partialDeriv j (fun y ↦ V y i) x *
          PDE.partialDeriv j (fun y ↦ φ y i) x) volume ∧
        ∫ x, PDE.partialDeriv j (fun y ↦ V y i) x * PDE.partialDeriv j (fun y ↦ φ y i) x =
          inner ℝ (wkpCoordinateCLM (singleDerivIndex 3 j) (v i))
            (wkpCoordinateCLM (singleDerivIndex 3 j) (Stationary.testFieldH1 φ hφ hφc i)) :=
    integrable_and_integral_eq_inner (hvG i j) (Stationary.testFieldH1_partial_ae hφ hφc i j)
      (Filter.Eventually.of_forall fun x ↦ by ring)
  -- One integration by parts in each direction, across the origin.
  have hibp (i j : Fin 3) :
      ∫ x, PDE.partialDeriv j (fun y ↦ V y i) x * PDE.partialDeriv j (fun y ↦ φ y i) x =
        -∫ x, PDE.partialDeriv j (PDE.partialDeriv j (fun y ↦ V y i)) x * φ x i :=
    integral_mul_partialDeriv_eq_neg_of_contDiffAt (f := PDE.partialDeriv j (fun y ↦ V y i))
      (fun x hx ↦ PDE.contDiffAt_partialDeriv 1 (by norm_num; exact hVk i x hx) j) (hVD i j) j
      (hVH i j) (hφi i) (hφic i)
  -- The pairing of the gradients is the gradient form of PDEAtlas.
  have hform : Selfsimilar.gradientForm v (Stationary.testFieldH1 φ hφ hφc) =
      ⟪Stationary.gradientCLM v, Stationary.gradientCLM (Stationary.testFieldH1 φ hφ hφc)⟫ :=
    rfl
  rw [← hform, Selfsimilar.gradientForm_apply, integral_inner_laplacian_eq_sum_sum hV hVH hφ hφc,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ ((hg i j).2).symm.trans (hibp i j)

end NavierStokes.Nonuniqueness

namespace NavierStokes.SpectralProfile

/-- **The Green identity of a decaying field against a test field**, for all decaying fields
`v` of level 8 that are divergence free away from the origin and all smooth compactly supported
`φ`:

`∫ ∇v : ∇φ = -∫ Δv·φ`,

with the weak gradient of the element `hv.velocityH1 hdiv` of `H¹(ℝ³)³` on the left and the
classical Laplacian on the right. The field `φ` need not be divergence free. A decaying field
is `C²` away from the origin, its first and second partial derivatives are locally integrable,
and the weak gradient of its element of `H¹` is the classical one, so this is
`Nonuniqueness.inner_gradientCLM_testFieldH1_eq_neg_integral_laplacian`. -/
theorem DecayingFieldBounds.inner_gradientCLM_velocityH1_testFieldH1 {v : ℝ^3 → ℝ^3}
    (hv : DecayingFieldBounds v) (hdiv : ∀ {x : ℝ^3}, x ≠ 0 → PDE.divergence v x = 0)
    {φ : ℝ^3 → ℝ^3} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ⟪Stationary.gradientCLM (hv.velocityH1 hdiv),
      Stationary.gradientCLM (Stationary.testFieldH1 φ hφ hφc)⟫ =
        -∫ x, ⟪PDE.laplacian v x, φ x⟫ :=
  Nonuniqueness.inner_gradientCLM_testFieldH1_eq_neg_integral_laplacian
    (fun _ hx ↦ hv.contDiffAt hx) hv.locallyIntegrable_partialDeriv
    hv.locallyIntegrable_partialDeriv_partialDeriv (hv.gradientRepresentative_velocityH1_ae hdiv)
    hφ hφc

end NavierStokes.SpectralProfile

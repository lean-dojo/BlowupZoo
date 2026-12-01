/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Elliptic.Frob
import PDE.Spaces.Sobolev.Foundations.VectorValued.WeakDerivatives

/-!
# Weak gradients of maps, and the identity `∫ ∇u : ∇φ = ∫ div u div φ`

## Motivation

How does the weak gradient of a map `u : ℝⁿ → ℝᵐ` (`Elliptic.HasWeakGradient`) relate to the weak
derivatives of PDEAtlas, and what does it give for the integral of `∇u : ∇φ` when `∇u` is a
symmetric matrix?

## The idea

A vector in `ℝᵐ` is known by its components, and the integral of a map commutes with taking a
component. So the weak gradient of `u` is the table of the weak derivatives `∂ᵢuʲ` of PDEAtlas
(`SobolevSpace.HasWeakDerivativeOn`). On an open set its columns `∂ᵢu` are the weak derivatives of
PDEAtlas with values in `ℝᵐ` (`SobolevSpace.VectorValued.HasWeakDerivativeOn`): the two integral
identities are the same. Those weak derivatives are unique, so the weak gradient is.

For `n = m`, integrate by parts twice against a smooth `φ` with compact support. The weak
derivative `∂ᵢuʲ` tested against `∂ⱼφⁱ`, and `∂ⱼuʲ` tested against `∂ᵢφⁱ`, both give
`-∫ uʲ ∂ᵢ∂ⱼφⁱ`, because the second derivatives of `φ` commute. Summing over `i` and `j`,
`∫ ∑ ∂ᵢuʲ ∂ⱼφⁱ = ∫ div u div φ`. No second derivative of `u` is used. When `∇u` is symmetric
the left side is `∫ ∇u : ∇φ`.

## Main results

* `Elliptic.hasWeakGradient_of_partial`, `Elliptic.hasWeakGradient_iff_partial` (all): the weak
  derivatives of the components give the weak gradient, and conversely.
* `Elliptic.hasWeakGradient_iff_vectorValued` (all open sets): the weak gradient is the table of
  the weak derivatives of `u` with values in `ℝᵐ`, column by column.
* `Elliptic.HasWeakGradient.ae_eq` (all open sets): the weak gradient is unique almost
  everywhere.
* `Elliptic.HasWeakGradient.integral_component` (all): the identity of the weak gradient,
  component by component.
* `Elliptic.HasWeakGradient.integral_frob_eq` (all): for a symmetric weak gradient `G` of
  `u : ℝⁿ → ℝⁿ`, `∫ G : ∇φ = ∫ tr G div φ` for every smooth `φ` with compact support.
* `Elliptic.integrableOn_frob_fderiv`, `Elliptic.integrableOn_mul_div` (all): the integrands of
  the weak forms are integrable.

## Relations

Uses `Elliptic.Defs`, `Elliptic.Frob` and, from PDEAtlas, `SobolevSpace.HasWeakDerivativeOn`,
`SobolevSpace.VectorValued.HasWeakDerivativeOn` with its uniqueness `ae_eq`, and
`PDE.partialDeriv_partialDeriv_comm`; from
Mathlib `ContinuousLinearMap.locallyIntegrableOn_comp`. On an open set the passage to components
of `HasWeakGradient.hasWeakDerivativeOn` is also
`SobolevSpace.VectorValued.HasWeakDerivativeOn.map`; the proof here is for every set.
`integrableOn_smul_of_tsupport_subset` is the form for sets of Mathlib's
`TestFunction.integrable_smul`. `Elliptic.Radial` uses the first theorem for the map
`x |x|^(-γ)`, and `Elliptic.DeGiorgi.Family` uses `integral_frob_eq` to reduce the weak equation
to one identity between numbers. The lemmas are general: candidates for PDEAtlas.

## What stays open

The identity is stated for a symmetric gradient, which is what the radial maps need. Without
symmetry the same proof gives `∫ ∑ ∂ᵢuʲ ∂ⱼφⁱ = ∫ div u div φ`, the step
`Elliptic.HasWeakGradient.integral_pair`.
-/

open MeasureTheory Set TopologicalSpace
open scoped ContDiff InnerProductSpace Distributions

namespace Elliptic

variable {n m : ℕ}

/-- A locally integrable map on `Ω` times a continuous function with compact support in `Ω` is
integrable on `Ω`. For a test function on an open set this is Mathlib's
`TestFunction.integrable_smul`. -/
theorem integrableOn_smul_of_tsupport_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set (ℝ^n)} {f : ℝ^n → F} (hf : LocallyIntegrableOn f Ω)
    {ψ : ℝ^n → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) :
    IntegrableOn (fun x ↦ ψ x • f x) Ω := by
  have h1 : IntegrableOn (fun x ↦ ψ x • f x) (tsupport ψ) :=
    (hf.integrableOn_compact_subset hs hc).continuousOn_smul hψ.continuousOn hc
  have h2 : Function.support (fun x ↦ ψ x • f x) ⊆ tsupport ψ :=
    (Function.support_smul_subset_left ψ f).trans (subset_tsupport ψ)
  exact ((integrableOn_iff_integrable_of_support_subset h2).mp h1).integrableOn

/-- The entry `∂ᵢuʲ` of a locally integrable gradient is locally integrable. -/
theorem locallyIntegrableOn_entry {Ω : Set (ℝ^n)} {G : ℝ^n → ℝ^n →L[ℝ] ℝ^m}
    (hG : LocallyIntegrableOn G Ω) (i : Fin n) (j : Fin m) :
    LocallyIntegrableOn (fun x ↦ G x (EuclideanSpace.single i 1) j) Ω := by
  have h :=
    (ContinuousLinearMap.apply ℝ (ℝ^m) (EuclideanSpace.single i 1)).locallyIntegrableOn_comp hG
  exact (EuclideanSpace.proj j : ℝ^m →L[ℝ] ℝ).locallyIntegrableOn_comp h

/-- The coordinate derivative of a smooth function is continuous. -/
theorem continuous_fderiv_apply_of_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ^n → F} (hφ : ContDiff ℝ ∞ φ) (v : ℝ^n) : Continuous fun x ↦ fderiv ℝ φ x v :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- A coordinate derivative of a test function times a locally integrable map is integrable on
`Ω`. -/
theorem integrableOn_fderiv_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (ℝ^n)} {u : ℝ^n → F} (hu : LocallyIntegrableOn u Ω) {ψ : ℝ^n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) (v : ℝ^n) :
    IntegrableOn (fun x ↦ fderiv ℝ ψ x v • u x) Ω :=
  integrableOn_smul_of_tsupport_subset hu (continuous_fderiv_apply_of_contDiff hψ _)
    (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs)

/-- A continuous function with compact support in `Ω` times a column of a locally integrable
gradient is integrable on `Ω`. -/
theorem integrableOn_smul_apply {Ω : Set (ℝ^n)} {G : ℝ^n → ℝ^n →L[ℝ] ℝ^m}
    (hG : LocallyIntegrableOn G Ω) {ψ : ℝ^n → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ω) (v : ℝ^n) : IntegrableOn (fun x ↦ ψ x • G x v) Ω :=
  integrableOn_smul_of_tsupport_subset
    ((ContinuousLinearMap.apply ℝ (ℝ^m) v).locallyIntegrableOn_comp hG) hψ hc hs

/-- An entry `∂ₖφˡ` of the gradient of a test map `φ` with compact support in `Ω` is continuous,
has compact support, and its support is in `Ω`. -/
theorem continuous_hasCompactSupport_fderiv_entry {Ω : Set (ℝ^n)} {φ : ℝ^n → ℝ^m}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) (k : Fin n)
    (l : Fin m) :
    Continuous (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single k 1) l) ∧
      HasCompactSupport (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single k 1) l) ∧
      tsupport (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single k 1) l) ⊆ Ω :=
  ⟨(EuclideanSpace.proj l).continuous.comp (continuous_fderiv_apply_of_contDiff hφ _),
    (hc.fderiv_apply ℝ (EuclideanSpace.single k 1)).comp_left
      (g := fun v : ℝ^m ↦ v l) (by simp),
    ((tsupport_comp_subset (g := fun v : ℝ^m ↦ v l) (by simp) _).trans
      (tsupport_fderiv_apply_subset ℝ _)).trans hs⟩

/-- An entry of a locally integrable gradient times an entry of the gradient of a test map is
integrable on `Ω`. -/
theorem integrableOn_entry_mul_fderiv_entry {Ω : Set (ℝ^n)} {G : ℝ^n → ℝ^n →L[ℝ] ℝ^m}
    (hG : LocallyIntegrableOn G Ω) {φ : ℝ^n → ℝ^m} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) (i : Fin n) (j : Fin m) (k : Fin n)
    (l : Fin m) : IntegrableOn (fun x ↦
      G x (EuclideanSpace.single i 1) j * fderiv ℝ φ x (EuclideanSpace.single k 1) l) Ω := by
  obtain ⟨hψ, hψc, hψs⟩ := continuous_hasCompactSupport_fderiv_entry hφ hc hs k l
  simpa [mul_comm] using
    integrableOn_smul_of_tsupport_subset (locallyIntegrableOn_entry hG i j) hψ hψc hψs

/-- The pairing `G : ∇φ` of a locally integrable gradient with the gradient of a test map is
integrable on `Ω`. -/
theorem integrableOn_frob_fderiv {Ω : Set (ℝ^n)} {G : ℝ^n → ℝ^n →L[ℝ] ℝ^m}
    (hG : LocallyIntegrableOn G Ω) {φ : ℝ^n → ℝ^m} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    IntegrableOn (fun x ↦ frob (G x) (fderiv ℝ φ x)) Ω := by
  simp only [frob_eq_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrableOn_entry_mul_fderiv_entry hG hφ hc hs i j i j

/-- A locally integrable function times the divergence of a test map is integrable on `Ω`. -/
theorem integrableOn_mul_div {Ω : Set (ℝ^n)} {f : ℝ^n → ℝ} (hf : LocallyIntegrableOn f Ω)
    {φ : ℝ^n → ℝ^n} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    IntegrableOn (fun x ↦ f x * frob (ContinuousLinearMap.id ℝ (ℝ^n)) (fderiv ℝ φ x)) Ω := by
  simp only [frob_id_left, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ ↦ ?_
  obtain ⟨hψ, hψc, hψs⟩ := continuous_hasCompactSupport_fderiv_entry hφ hc hs i i
  exact Integrable.congr (integrableOn_smul_of_tsupport_subset hf hψ hψc hψs)
    (ae_of_all _ fun x ↦ mul_comm _ _)

/-- The weak gradient of a map, component by component: `∫_Ω ∂ᵢψ uʲ = -∫_Ω ψ (G eᵢ)ʲ` for every
smooth `ψ` with compact support in `Ω`. -/
theorem HasWeakGradient.integral_component {Ω : Set (ℝ^n)} {u : ℝ^n → ℝ^m}
    {G : ℝ^n → ℝ^n →L[ℝ] ℝ^m} (h : HasWeakGradient Ω u G) {ψ : ℝ^n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) (i : Fin n) (j : Fin m) :
    ∫ x in Ω, fderiv ℝ ψ x (EuclideanSpace.single i 1) * u x j =
      -∫ x in Ω, ψ x * G x (EuclideanSpace.single i 1) j := by
  have h1 : IntegrableOn (fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single i 1) • u x) Ω :=
    integrableOn_fderiv_smul h.locallyIntegrable hψ hc hs _
  have h2 : IntegrableOn (fun x ↦ ψ x • G x (EuclideanSpace.single i 1)) Ω :=
    integrableOn_smul_apply h.locallyIntegrable_gradient hψ.continuous hc hs _
  have key := congrArg (EuclideanSpace.proj j) (h.integral_eq ψ hψ hc hs i)
  rw [map_neg, ← ContinuousLinearMap.integral_comp_comm _ h1,
    ← ContinuousLinearMap.integral_comp_comm _ h2] at key
  simpa using key

/-- The weak derivatives of the components give the weak gradient: if `u` and `G` are locally
integrable on `Ω` and every `(G eᵢ)ʲ` is the weak derivative `∂ᵢuʲ` in the sense of PDEAtlas,
then `G` is the weak gradient of `u`. -/
theorem hasWeakGradient_of_partial {Ω : Set (ℝ^n)} {u : ℝ^n → ℝ^m} {G : ℝ^n → ℝ^n →L[ℝ] ℝ^m}
    (hu : LocallyIntegrableOn u Ω) (hG : LocallyIntegrableOn G Ω)
    (h : ∀ i j, SobolevSpace.HasWeakDerivativeOn Ω [i] (fun x ↦ u x j)
      (fun x ↦ G x (EuclideanSpace.single i 1) j)) :
    HasWeakGradient Ω u G := by
  refine ⟨hu, hG, fun φ hφ hc hs i ↦ ?_⟩
  have h1 : IntegrableOn (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) • u x) Ω :=
    integrableOn_fderiv_smul hu hφ hc hs _
  have h2 : IntegrableOn (fun x ↦ φ x • G x (EuclideanSpace.single i 1)) Ω :=
    integrableOn_smul_apply hG hφ.continuous hc hs _
  -- two vectors of `ℝᵐ` are equal when their components are
  ext j
  have e1 := (EuclideanSpace.proj j).integral_comp_comm h1
  have e2 := (EuclideanSpace.proj j).integral_comp_comm h2
  -- the identity of PDEAtlas for the component `j`, with `φ` as a bundled test function
  have key := (h i j).integral_identity (TestFunction.mk φ hφ hc (by simp)) hs
  simp only [PDE.iteratedPartialDeriv, PDE.partialDeriv, List.length_singleton, pow_one,
    neg_one_mul] at key
  change EuclideanSpace.proj j (∫ x in Ω, fderiv ℝ φ x (EuclideanSpace.single i 1) • u x) =
    EuclideanSpace.proj j (-∫ x in Ω, φ x • G x (EuclideanSpace.single i 1))
  rw [map_neg, ← e1, ← e2]
  simpa [mul_comm] using key

/-- The converse of `hasWeakGradient_of_partial`: every entry `(G eᵢ)ʲ` of a weak gradient is the
weak derivative `∂ᵢuʲ` of the component `uʲ`, in the sense of PDEAtlas. -/
theorem HasWeakGradient.hasWeakDerivativeOn {Ω : Set (ℝ^n)} {u : ℝ^n → ℝ^m}
    {G : ℝ^n → ℝ^n →L[ℝ] ℝ^m} (h : HasWeakGradient Ω u G) (i : Fin n) (j : Fin m) :
    SobolevSpace.HasWeakDerivativeOn Ω [i] (fun x ↦ u x j)
      (fun x ↦ G x (EuclideanSpace.single i 1) j) where
  locallyIntegrable_f :=
    (EuclideanSpace.proj j : ℝ^m →L[ℝ] ℝ).locallyIntegrableOn_comp h.locallyIntegrable
  locallyIntegrable_g := locallyIntegrableOn_entry h.locallyIntegrable_gradient i j
  integral_identity φ hφ := by
    have key := h.integral_component (ψ := φ.toFun) φ.contDiff φ.hasCompactSupport hφ i j
    simp only [PDE.iteratedPartialDeriv, PDE.partialDeriv, List.length_singleton, pow_one,
      neg_one_mul]
    simpa [mul_comm] using key

/-- **The weak gradient of a map is the table of the weak derivatives of its components.** `G` is
the weak gradient of `u : ℝⁿ → ℝᵐ` on `Ω` exactly when `u` and `G` are locally integrable on `Ω`
and every `(G eᵢ)ʲ` is the weak derivative `∂ᵢuʲ` in the sense of PDEAtlas. So the notion of the
statement file and that of the library agree. -/
theorem hasWeakGradient_iff_partial {Ω : Set (ℝ^n)} {u : ℝ^n → ℝ^m} {G : ℝ^n → ℝ^n →L[ℝ] ℝ^m} :
    HasWeakGradient Ω u G ↔ LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn G Ω ∧
      ∀ i j, SobolevSpace.HasWeakDerivativeOn Ω [i] (fun x ↦ u x j)
        (fun x ↦ G x (EuclideanSpace.single i 1) j) :=
  ⟨fun h ↦ ⟨h.locallyIntegrable, h.locallyIntegrable_gradient,
      fun i j ↦ h.hasWeakDerivativeOn i j⟩,
    fun h ↦ hasWeakGradient_of_partial h.1 h.2.1 h.2.2⟩

/-- **On an open set the columns of the weak gradient are the weak derivatives of PDEAtlas.** `G`
is the weak gradient of `u : ℝⁿ → ℝᵐ` on the open set `Ω` exactly when `u` and `G` are locally
integrable on `Ω` and every column `G eᵢ` is the weak derivative `∂ᵢu` of PDEAtlas for maps with
values in a Banach space. The two integral identities are the same, written in two ways. -/
theorem hasWeakGradient_iff_vectorValued (Ω : Opens (ℝ^n)) {u : ℝ^n → ℝ^m}
    {G : ℝ^n → ℝ^n →L[ℝ] ℝ^m} :
    HasWeakGradient (Ω : Set (ℝ^n)) u G ↔
      LocallyIntegrableOn u (Ω : Set (ℝ^n)) ∧ LocallyIntegrableOn G (Ω : Set (ℝ^n)) ∧
        ∀ i : Fin n, SobolevSpace.VectorValued.HasWeakDerivativeOn Ω [i] u
          (fun x ↦ G x (EuclideanSpace.single i 1)) := by
  constructor
  · rintro ⟨hu, hG, h⟩
    refine ⟨hu, hG, fun i ↦ ⟨hu, ?_, fun φ ↦ ?_⟩⟩
    · exact (ContinuousLinearMap.apply ℝ (ℝ^m)
        (EuclideanSpace.single i 1)).locallyIntegrableOn_comp hG
    · have key := h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset i
      simpa [PDE.iteratedPartialDeriv, PDE.partialDeriv, SobolevSpace.domainMeasure] using key
  · rintro ⟨hu, hG, h⟩
    refine ⟨hu, hG, fun φ hφ hc hs i ↦ ?_⟩
    have key := (h i).integral_identity ⟨φ, hφ, hc, hs⟩
    simpa [PDE.iteratedPartialDeriv, PDE.partialDeriv, SobolevSpace.domainMeasure] using key

/-- **The weak gradient on an open set is unique almost everywhere.** If `G` and `G'` are both
weak gradients of `u` on the open set `Ω`, then `G = G'` almost everywhere on `Ω`. So a statement
that names the weak gradient, as `Elliptic.IsWeakSolution` does, names the only one. Each column
is a weak derivative of PDEAtlas, which is unique
(`SobolevSpace.VectorValued.HasWeakDerivativeOn.ae_eq`). -/
theorem HasWeakGradient.ae_eq (Ω : Opens (ℝ^n)) {u : ℝ^n → ℝ^m} {G G' : ℝ^n → ℝ^n →L[ℝ] ℝ^m}
    (h : HasWeakGradient (Ω : Set (ℝ^n)) u G) (h' : HasWeakGradient (Ω : Set (ℝ^n)) u G') :
    ∀ᵐ x ∂volume.restrict (Ω : Set (ℝ^n)), G x = G' x := by
  have hcol : ∀ i : Fin n, ∀ᵐ x ∂volume.restrict (Ω : Set (ℝ^n)),
      G x (EuclideanSpace.single i 1) = G' x (EuclideanSpace.single i 1) := fun i ↦
    (((hasWeakGradient_iff_vectorValued Ω).mp h).2.2 i).ae_eq
      (((hasWeakGradient_iff_vectorValued Ω).mp h').2.2 i)
  filter_upwards [ae_all_iff.mpr hcol] with x hx
  -- two linear maps that agree on the standard basis are equal
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun i ↦ ?_)
  simpa using hx i

/-- Two integrations by parts for one pair of indices: `∫ ∂ᵢuʲ ∂ⱼφⁱ = ∫ ∂ⱼuʲ ∂ᵢφⁱ`. Both sides
are `-∫ uʲ ∂ᵢ∂ⱼφⁱ`, since the second derivatives of the smooth `φ` commute. -/
theorem HasWeakGradient.integral_pair {Ω : Set (ℝ^n)} {u : ℝ^n → ℝ^n}
    {G : ℝ^n → ℝ^n →L[ℝ] ℝ^n} (h : HasWeakGradient Ω u G) {φ : ℝ^n → ℝ^n}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) (i j : Fin n) :
    ∫ x in Ω, G x (EuclideanSpace.single i 1) j * fderiv ℝ φ x (EuclideanSpace.single j 1) i =
      ∫ x in Ω, G x (EuclideanSpace.single j 1) j * fderiv ℝ φ x (EuclideanSpace.single i 1) i := by
  -- the component `φⁱ` and its two first derivatives, as test functions
  set f : ℝ^n → ℝ := fun x ↦ φ x i with hf
  have hfC : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (EuclideanSpace.proj i ∘ φ)
    exact (EuclideanSpace.proj i).contDiff.comp hφ
  have hfc : HasCompactSupport f :=
    hc.comp_left (g := fun v : ℝ^n ↦ v i) (by simp)
  have hfs : tsupport f ⊆ Ω :=
    (tsupport_comp_subset (g := fun v : ℝ^n ↦ v i) (by simp) φ).trans hs
  have hcomp : ∀ (k : Fin n) (x : ℝ^n),
      fderiv ℝ φ x (EuclideanSpace.single k 1) i = fderiv ℝ f x (EuclideanSpace.single k 1) :=
    fun k x ↦ PDE.partialDeriv_apply k i (hφ.differentiable (by simp) x)
  have hD : ∀ k : Fin n, ContDiff ℝ ∞ fun x ↦ fderiv ℝ f x (EuclideanSpace.single k 1) :=
    fun k ↦ (hfC.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hDc : ∀ k : Fin n, HasCompactSupport fun x ↦ fderiv ℝ f x (EuclideanSpace.single k 1) :=
    fun k ↦ hfc.fderiv_apply ℝ _
  have hDs : ∀ k : Fin n, tsupport (fun x ↦ fderiv ℝ f x (EuclideanSpace.single k 1)) ⊆ Ω :=
    fun k ↦ (tsupport_fderiv_apply_subset ℝ _).trans hfs
  -- `∂ᵢuʲ` against `∂ⱼφⁱ`, and `∂ⱼuʲ` against `∂ᵢφⁱ`
  have e1 := h.integral_component (hD j) (hDc j) (hDs j) i j
  have e2 := h.integral_component (hD i) (hDc i) (hDs i) j j
  -- the second derivatives of `φⁱ` commute
  have hcomm : ∀ x : ℝ^n,
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1) :=
    fun x ↦ PDE.partialDeriv_partialDeriv_comm i j (hfC.of_le (by simp)) x
  simp only [hcomm] at e1
  have e3 : ∫ x in Ω, fderiv ℝ f x (EuclideanSpace.single j 1) * G x (EuclideanSpace.single i 1) j =
      ∫ x in Ω, fderiv ℝ f x (EuclideanSpace.single i 1) * G x (EuclideanSpace.single j 1) j := by
    rw [← neg_inj, ← e1, ← e2]
  simpa [hcomp, mul_comm] using e3

/-- **The identity `∫ ∇u : ∇φ = ∫ div u div φ` for a symmetric gradient.** If `G` is the weak
gradient of `u : ℝⁿ → ℝⁿ` on `Ω` and every matrix `G x` is symmetric, then
`∫_Ω G : ∇φ = ∫_Ω tr G div φ` for every smooth `φ` with compact support in `Ω`. It turns the
weak form of a system into an integral against `div φ` without a second derivative of `u`.
The proof sums `HasWeakGradient.integral_pair` over the pairs of indices. -/
theorem HasWeakGradient.integral_frob_eq {Ω : Set (ℝ^n)} {u : ℝ^n → ℝ^n}
    {G : ℝ^n → ℝ^n →L[ℝ] ℝ^n} (h : HasWeakGradient Ω u G)
    (hsymm : ∀ x (i j : Fin n),
      G x (EuclideanSpace.single i 1) j = G x (EuclideanSpace.single j 1) i)
    {φ : ℝ^n → ℝ^n} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∫ x in Ω, frob (G x) (fderiv ℝ φ x) =
      ∫ x in Ω, frob (ContinuousLinearMap.id ℝ (ℝ^n)) (G x) *
        frob (ContinuousLinearMap.id ℝ (ℝ^n)) (fderiv ℝ φ x) := by
  -- every product of an entry of `G` and an entry of `∇φ` is integrable on `Ω`
  have hint := integrableOn_entry_mul_fderiv_entry h.locallyIntegrable_gradient hφ hc hs
  -- the left side is the sum of `∂ᵢuʲ ∂ⱼφⁱ`, by the symmetry of `G`
  have hL : ∀ x, frob (G x) (fderiv ℝ φ x) = ∑ i, ∑ j,
      G x (EuclideanSpace.single i 1) j * fderiv ℝ φ x (EuclideanSpace.single j 1) i := by
    intro x
    rw [frob_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm x j i]
  -- the right side is the sum of `∂ⱼuʲ ∂ᵢφⁱ`
  have hR : ∀ x, frob (ContinuousLinearMap.id ℝ (ℝ^n)) (G x) *
      frob (ContinuousLinearMap.id ℝ (ℝ^n)) (fderiv ℝ φ x) = ∑ i, ∑ j,
      G x (EuclideanSpace.single j 1) j * fderiv ℝ φ x (EuclideanSpace.single i 1) i := by
    intro x
    rw [frob_id_left, frob_id_left, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [hL, hR]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j j i,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint j j i i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j j i, integral_finsetSum _ fun j _ ↦ hint j j i i]
  exact Finset.sum_congr rfl fun j _ ↦ h.integral_pair hφ hc hs i j

end Elliptic

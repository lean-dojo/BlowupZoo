/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Uniqueness.EnergyPath
public import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
public import PDE.FDeriv.PartialDeriv
public import PDE.Fluid.NavierStokes.Nonuniqueness.EigenAdjoint
public import Upstream.PDEAtlas.Fluid.NavierStokes.Stationary.TestFieldPairings
public import Upstream.PDEAtlas.Fluid.NavierStokes.WeakStrong.ProdiSerrin

/-!
# Definition 1 in the terms of the weak-strong uniqueness theorem

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3: Definition 1 (p. 2), properties
1 (the weak form) and 2 (the energy inequality).

## Motivation

The uniqueness theorem of Prodi and Serrin is proved for weak solutions of the abstract
equation `∂ₜ (ι u) + A u + B(u, u) = 0`, as paths in `H¹(ℝ³)³`. Is a Leray–Hopf solution in the
sense of Definition 1 such a weak solution, with the same energy inequality?

## The idea

Property 1 is tested with the fields `θ(t) φ(x)`, where `θ` is smooth with compact support in
`(-∞, T')` and `φ` is smooth, compactly supported and divergence free. The three space
integrals of Definition 1 are then the mass pairing, the Dirichlet form and the convection
form of the slice with the element of `H¹` of `φ`, at almost every time. Property 2 is read
with the mass and the gradient norm of the slice. Both are stated on `(0, T')` for `T' < T`,
where the solution is in the energy class with bounds.

## Main results

* `IsLerayHopf.weakForm_tensor` (**all** Leray–Hopf solutions, all `θ` and `φ`): property 1
  for the field `θ(t) φ(x)`, with the time integrals outside.
* `isWeakSolution_energyPath` (**all** Leray–Hopf solutions, all `T' < T`): the path
  `energyPath u G` is a weak solution on `(0, T')` in the sense of
  `PDE.Analysis.Evolution.WeakStrong.IsWeakSolution`, with datum the class of `u₀` in `L²`.
* `IsLerayHopf.ae_lintegral_energy_eq`, `IsLerayHopf.lintegral_datum_eq` (**all**): the two
  sides of the energy inequality of Definition 1 as real numbers of the path and of the datum.
* `hasEnergyInequality_energyPath` (**all**): the energy inequality of the path.
* `isSolenoidalL2_l2Class` (**all** data): the class of a divergence-free datum is solenoidal.

## Relations

Uses PDEAtlas's `inner_massCLM_testFieldH1`, the staged
`inner_gradientCLM_gradientCLM_testFieldH1` and `convectionTrilinear_testFieldH1`, and
`IsEnergySlice` of this folder. `partialDeriv_eq` says that level 8's partial derivative is
PDEAtlas's, so that PDEAtlas's `PDE.partialDeriv_apply` and `PDE.partialDeriv_const_smul` apply
to the test fields of Definition 1. Used by `prodiSerrinUniqueness`.

## What stays open

The test fields of Definition 1 that are not of the form `θ(t) φ(x)` are not used: the
abstract theorem does not need them.
-/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter NavierStokes.Stationary NavierStokes.WeakStrong
  PDE.Analysis.Evolution.WeakStrong SobolevSpace SobolevSpace.GraphSpace
open NavierStokes.Selfsimilar (gradientForm gradientForm_self)
open scoped ENNReal Sobolev ContDiff Topology SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "E" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

set_option linter.missingDocs true

variable {T T' : ℝ} {u₀ : ℝ³ → ℝ³} {u : ℝ → ℝ³ → ℝ³} {G : ℝ → ℝ³ → Fin 3 → ℝ³}

/-- **Level 8's partial derivative is PDEAtlas's.** `LerayHopf.partialDeriv j f x`, which
Definition 1 of level 8 uses, is `PDE.partialDeriv j f x` on `ℝ³`: both are
`fderiv ℝ f x (EuclideanSpace.single j 1)`. So the lemmas of PDEAtlas about partial
derivatives apply to the test fields of Definition 1. -/
theorem partialDeriv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (j : Fin 3)
    (f : ℝ³ → F) (x : ℝ³) : LerayHopf.partialDeriv j f x = PDE.partialDeriv j f x := rfl

/-- **Property 1 of Definition 1 for the field `θ(t) φ(x)`.** For a Leray–Hopf solution, a
smooth `θ` with compact support in `(-∞, T)` and a smooth compactly supported divergence-free
field `φ`,

`-∫₀ᵀ θ' ⟨u, φ⟩ + ∫₀ᵀ θ ⟨∇u, ∇φ⟩ + ∫₀ᵀ θ ⟨u·∇u, φ⟩ = θ(0) ⟨u₀, φ⟩`. -/
theorem _root_.NavierStokes.Nonuniqueness.IsLerayHopf.weakForm_tensor
    (h : IsLerayHopf T u₀ u G) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθT : tsupport θ ⊆ Iio T) {φ : ℝ³ → ℝ³} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hdiv : ∀ x, PDE.divergence φ x = 0) :
    -(∫ t in Ioo 0 T, deriv θ t * ∫ x, inner ℝ (u t x) (φ x)) +
      (∫ t in Ioo 0 T, θ t * ∫ x, ∑ j, inner ℝ (G t x j) (LerayHopf.partialDeriv j φ x)) +
      (∫ t in Ioo 0 T, θ t * ∫ x, inner ℝ (∑ j, u t x j • G t x j) (φ x)) =
      θ 0 * ∫ x, inner ℝ (u₀ x) (φ x) := by
  have hv : ContDiff ℝ ∞ (uncurry fun (t : ℝ) (x : ℝ³) ↦ θ t • φ x) :=
    (hθ.comp contDiff_fst).smul (hφ.comp contDiff_snd)
  have hK : IsCompact (tsupport θ ×ˢ tsupport φ) := hθc.isCompact.prod hc.isCompact
  have hzero : ∀ z : ℝ × ℝ³, z ∉ tsupport θ ×ˢ tsupport φ →
      uncurry (fun (t : ℝ) (x : ℝ³) ↦ θ t • φ x) z = 0 := fun z hz ↦ by
    rw [mem_prod, not_and_or] at hz
    rcases hz with h1 | h2
    · simp [uncurry, image_eq_zero_of_notMem_tsupport h1]
    · simp [uncurry, image_eq_zero_of_notMem_tsupport h2]
  have hvc : HasCompactSupport (uncurry fun (t : ℝ) (x : ℝ³) ↦ θ t • φ x) :=
    HasCompactSupport.intro hK hzero
  have hsupp : Function.support (uncurry fun (t : ℝ) (x : ℝ³) ↦ θ t • φ x) ⊆
      tsupport θ ×ˢ tsupport φ := fun z hz ↦ by_contra fun hn ↦ hz (hzero z hn)
  have hvT : tsupport (uncurry fun (t : ℝ) (x : ℝ³) ↦ θ t • φ x) ⊆ Iio T ×ˢ univ :=
    (closure_minimal hsupp hK.isClosed).trans (prod_mono hθT (subset_univ _))
  have hd : ∀ (t : ℝ) (x : ℝ³), LerayHopf.divergence (fun y ↦ θ t • φ y) x = 0 := fun t x ↦ by
    have h1 : ∀ j : Fin 3, (LerayHopf.partialDeriv j (fun y ↦ θ t • φ y) x) j =
        θ t * PDE.partialDeriv j (fun y ↦ φ y j) x := fun j ↦ by
      rw [partialDeriv_eq, PDE.partialDeriv_const_smul, PiLp.smul_apply, smul_eq_mul,
        PDE.partialDeriv_apply j j (hφ.differentiable (by simp)).differentiableAt]
    rw [LerayHopf.divergence]
    simp only [h1]
    rw [← Finset.mul_sum]
    have h2 : ∑ j, PDE.partialDeriv j (fun y ↦ φ y j) x = PDE.divergence φ x := rfl
    rw [h2, hdiv x, mul_zero]
  have h0 := h.weakForm (fun t x ↦ θ t • φ x) hv hvc hvT hd
  have e1 : ∀ (t : ℝ) (x : ℝ³), inner ℝ (u t x) (deriv (fun s ↦ θ s • φ x) t) =
      deriv θ t * inner ℝ (u t x) (φ x) := fun t x ↦ by
    rw [deriv_smul_const (hθ.differentiable (by simp)).differentiableAt, real_inner_smul_right]
  have e2 : ∀ (t : ℝ) (x : ℝ³), ∑ j, inner ℝ (G t x j)
      (LerayHopf.partialDeriv j (fun y ↦ θ t • φ y) x) =
      θ t * ∑ j, inner ℝ (G t x j) (LerayHopf.partialDeriv j φ x) := fun t x ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [partialDeriv_eq, PDE.partialDeriv_const_smul, real_inner_smul_right]
  have e3 : ∀ (t : ℝ) (x : ℝ³), inner ℝ (∑ j, u t x j • G t x j) (θ t • φ x) =
      θ t * inner ℝ (∑ j, u t x j • G t x j) (φ x) := fun t x ↦ real_inner_smul_right _ _ _
  have e4 : ∀ x : ℝ³, inner ℝ (u₀ x) (θ 0 • φ x) = θ 0 * inner ℝ (u₀ x) (φ x) := fun x ↦
    real_inner_smul_right _ _ _
  simp only [e1, e2, e3, e4, integral_const_mul] at h0
  exact h0

/-- The mass pairing of a slice with a test field is the integral of Definition 1. -/
theorem IsEnergySlice.integral_inner_eq {f : ℝ³ → ℝ³} {g : ℝ³ → Fin 3 → ℝ³} {w : E}
    (hw : IsEnergySlice f g w) {φ : ℝ³ → ℝ³} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x, inner ℝ (f x) (φ x) = inner ℝ (massCLM w) (massCLM (testFieldH1 φ hφ hc)) := by
  rw [inner_massCLM_testFieldH1]
  exact integral_congr_ae (hw.2.1.mono fun x hx ↦ by simp only [hx])

/-- The Dirichlet form of a slice with a test field is the integral of Definition 1. -/
theorem IsEnergySlice.integral_gradient_eq {f : ℝ³ → ℝ³} {g : ℝ³ → Fin 3 → ℝ³} {w : E}
    (hw : IsEnergySlice f g w) {φ : ℝ³ → ℝ³} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x, ∑ j, inner ℝ (g x j) (LerayHopf.partialDeriv j φ x) =
      gradientForm w (testFieldH1 φ hφ hc) := by
  rw [gradientForm_eq_inner, inner_gradientCLM_gradientCLM_testFieldH1]
  have hall : ∀ᵐ x ∂volume, ∀ i j, gradientRepresentative w x i j = g x j i :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hw.2.2 i j
  refine integral_congr_ae (hall.mono fun x hx ↦ ?_)
  change ∑ j, inner ℝ (g x j) (LerayHopf.partialDeriv j φ x) =
    ∑ i, ∑ j, gradientRepresentative w x i j * PDE.partialDeriv j (fun y ↦ φ y i) x
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.real_inner_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hx i j, partialDeriv_eq,
      PDE.partialDeriv_apply j i (hφ.differentiable (by simp)).differentiableAt]

/-- The convection form of a slice with a test field is the integral of Definition 1. -/
theorem IsEnergySlice.integral_convection_eq {f : ℝ³ → ℝ³} {g : ℝ³ → Fin 3 → ℝ³} {w : E}
    (hw : IsEnergySlice f g w) {φ : ℝ³ → ℝ³} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x, inner ℝ (∑ j, f x j • g x j) (φ x) =
      convectionTrilinear w w (testFieldH1 φ hφ hc) := by
  rw [convectionTrilinear_testFieldH1]
  have hall : ∀ᵐ x ∂volume, ∀ i j, gradientRepresentative w x i j = g x j i :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hw.2.2 i j
  refine integral_congr_ae ?_
  filter_upwards [hall, hw.2.1] with x hx hrep
  change inner ℝ (∑ j, f x j • g x j) (φ x) =
    ∑ k, ∑ i, representative w x i * gradientRepresentative w x k i * φ x k
  rw [EuclideanSpace.real_inner_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hx k i, hrep, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]

/-- The mass of the class of a square integrable field: `‖[f]‖₂² = ∫ |f|²`. -/
theorem ofReal_norm_l2Class_sq (f : ℝ³ → ℝ³) (hf : MemLp f 2 volume) :
    ENNReal.ofReal (‖l2Class f hf‖ ^ 2) = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have hint : Integrable (fun x ↦ ‖f x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  rw [norm_l2Class_sq, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x ↦ sq_nonneg _)]
  exact lintegral_congr fun x ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The square of the `H¹` norm of the path of a Leray–Hopf solution is integrable on
`(0, T')`, for `T' < T`: it is the kinetic energy plus the dissipation density. -/
theorem _root_.NavierStokes.Nonuniqueness.IsLerayHopf.integrableOn_norm_sq_energyPath
    (h : IsLerayHopf T u₀ u G) (hT' : T' ∈ Ioo 0 T) :
    IntegrableOn (fun t ↦ ‖energyPath u G t‖ ^ 2) (Ioo 0 T') := by
  refine ⟨(h.aestronglyMeasurable_energyPath hT').norm.pow 2, ?_⟩
  have hpt : ∀ᵐ t ∂volume.restrict (Ioo 0 T'), ‖‖energyPath u G t‖ ^ 2‖ₑ ≤
      (∫⁻ x, ‖u₀ x‖ₑ ^ 2) + ∫⁻ x, ∑ j, ‖G t x j‖ₑ ^ 2 := by
    filter_upwards [h.ae_isEnergySlice hT', ae_restrict_mem measurableSet_Ioo] with t hs ht
    rw [Real.eNorm_eq_ofReal (sq_nonneg _), norm_sq_eq_mass_add_gradient,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), hs.ofReal_norm_massCLM_sq,
      hs.ofReal_norm_gradientCLM_sq]
    exact add_le_add (h.lintegral_sq_le ⟨ht.1.le, ht.2.trans hT'.2⟩) le_rfl
  calc ∫⁻ t in Ioo 0 T', ‖‖energyPath u G t‖ ^ 2‖ₑ
      ≤ ∫⁻ t in Ioo 0 T', ((∫⁻ x, ‖u₀ x‖ₑ ^ 2) + ∫⁻ x, ∑ j, ‖G t x j‖ₑ ^ 2) :=
        lintegral_mono_ae hpt
    _ = (∫⁻ x, ‖u₀ x‖ₑ ^ 2) * volume (Ioo 0 T') +
        ∫⁻ t in Ioo 0 T', ∫⁻ x, ∑ j, ‖G t x j‖ₑ ^ 2 := by
        rw [lintegral_add_left measurable_const, setLIntegral_const]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top h.lintegral_datum_lt_top (by simp),
        h.lintegral_gradient_lt_top T' hT'⟩

/-- **A Leray–Hopf solution is a weak solution of the abstract equation.** For `T' < T` the
path `energyPath u G` in `H¹(ℝ³)³` is a weak solution on `(0, T')` of
`∂ₜ (ι u) + A u + B(u, u) = 0` in the Navier–Stokes dictionary (mass, Dirichlet form,
convection form, divergence-free fields, solenoidal test fields), with datum the class of
`u₀` in `L²(ℝ³)³`. The weak form is property 1 of Definition 1 for the fields `θ(t) φ(x)`. -/
theorem isWeakSolution_energyPath (h : IsLerayHopf T u₀ u G) (hT' : T' ∈ Ioo 0 T) :
    IsWeakSolution (massCLM (n := 3)) gradientForm convectionTrilinear (solenoidal 3)
      (solenoidalTestFields 3) T' (l2Class u₀ h.memLp_datum) (energyPath u G) where
  aestronglyMeasurable := h.aestronglyMeasurable_energyPath hT'
  mem := (h.ae_isEnergySlice hT').mono fun _ ht ↦ mem_solenoidal.mpr ht.1
  bound := ⟨‖l2Class u₀ h.memLp_datum‖, by
    filter_upwards [h.ae_isEnergySlice hT', ae_restrict_mem measurableSet_Ioo] with t hs ht
    have h2 := h.lintegral_sq_le ⟨ht.1.le, ht.2.trans hT'.2⟩
    rw [← hs.ofReal_norm_massCLM_sq, ← ofReal_norm_l2Class_sq u₀ h.memLp_datum,
      ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h2
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2⟩
  integrable_sq := h.integrableOn_norm_sq_energyPath hT'
  weakForm := by
    rintro ψ ⟨φ, hφ, hc, hdiv, rfl⟩ θ hθ hθc hθT
    have h0 := h.weakForm_tensor hθ hθc (hθT.trans (Iio_subset_Iio hT'.2.le)) hφ hc hdiv
    have hsub : Ioo (0 : ℝ) T' ⊆ Ioo 0 T := Ioo_subset_Ioo_right hT'.2.le
    -- `θ` and `θ'` vanish from `T'` on
    have hzero : ∀ t, T' ≤ t → θ t = 0 ∧ deriv θ t = 0 := fun t ht ↦ by
      have hnot : t ∉ tsupport θ := fun hmem ↦ absurd (hθT hmem) (not_lt.mpr ht)
      refine ⟨image_eq_zero_of_notMem_tsupport hnot, ?_⟩
      rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq]
      exact deriv_const t 0
    have hdiff : ∀ t ∈ Ioo (0 : ℝ) T \ Ioo 0 T', T' ≤ t := fun t ht ↦
      not_lt.mp fun hlt ↦ ht.2 ⟨ht.1.1, hlt⟩
    have t1 : ∫ t in Ioo 0 T, deriv θ t * ∫ x, inner ℝ (u t x) (φ x) =
        ∫ t in Ioo 0 T', deriv θ t * ∫ x, inner ℝ (u t x) (φ x) :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub fun t ht ↦ by
        rw [(hzero t (hdiff t ht)).2, zero_mul]
    have t2 : ∫ t in Ioo 0 T, θ t * ∫ x, ∑ j, inner ℝ (G t x j) (LerayHopf.partialDeriv j φ x) =
        ∫ t in Ioo 0 T', θ t * ∫ x, ∑ j, inner ℝ (G t x j) (LerayHopf.partialDeriv j φ x) :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub fun t ht ↦ by
        rw [(hzero t (hdiff t ht)).1, zero_mul]
    have t3 : ∫ t in Ioo 0 T, θ t * ∫ x, inner ℝ (∑ j, u t x j • G t x j) (φ x) =
        ∫ t in Ioo 0 T', θ t * ∫ x, inner ℝ (∑ j, u t x j • G t x j) (φ x) :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub fun t ht ↦ by
        rw [(hzero t (hdiff t ht)).1, zero_mul]
    rw [t1, t2, t3] at h0
    -- the space integrals are the pairings of the path
    have hsl := h.ae_isEnergySlice hT'
    have c1 : ∫ t in Ioo 0 T', deriv θ t * ∫ x, inner ℝ (u t x) (φ x) =
        ∫ t in Ioo 0 T', deriv θ t *
          inner ℝ (massCLM (energyPath u G t)) (massCLM (testFieldH1 φ hφ hc)) :=
      integral_congr_ae (hsl.mono fun t ht ↦ by simp only [ht.integral_inner_eq hφ hc])
    have c2 : ∫ t in Ioo 0 T',
        θ t * ∫ x, ∑ j, inner ℝ (G t x j) (LerayHopf.partialDeriv j φ x) =
        ∫ t in Ioo 0 T', θ t * gradientForm (energyPath u G t) (testFieldH1 φ hφ hc) :=
      integral_congr_ae (hsl.mono fun t ht ↦ by simp only [ht.integral_gradient_eq hφ hc])
    have c3 : ∫ t in Ioo 0 T', θ t * ∫ x, inner ℝ (∑ j, u t x j • G t x j) (φ x) =
        ∫ t in Ioo 0 T', θ t * convectionTrilinear (energyPath u G t) (energyPath u G t)
          (testFieldH1 φ hφ hc) :=
      integral_congr_ae (hsl.mono fun t ht ↦ by simp only [ht.integral_convection_eq hφ hc])
    have c4 : ∫ x, inner ℝ (u₀ x) (φ x) =
        inner ℝ (l2Class u₀ h.memLp_datum) (massCLM (testFieldH1 φ hφ hc)) := by
      rw [massCLM_testFieldH1, inner_l2Class]
    rw [c1, c2, c3, c4] at h0
    -- the two integrals with `θ` combine
    obtain ⟨Cθ, hCθ⟩ := hθc.exists_bound_of_continuous hθ.continuous
    have hUm := h.aestronglyMeasurable_energyPath hT'
    have hU2 := h.integrableOn_norm_sq_energyPath hT'
    have hbd : IntegrableOn (fun t ↦ Cθ * ‖testFieldH1 φ hφ hc‖ * (1 + ‖energyPath u G t‖ ^ 2))
        (Ioo 0 T') := ((integrableOn_const (by simp)).add hU2).const_mul _
    have hle : ∀ t, ‖energyPath u G t‖ ≤ 1 + ‖energyPath u G t‖ ^ 2 := fun t ↦ by
      nlinarith [sq_nonneg (‖energyPath u G t‖ - 1), norm_nonneg (energyPath u G t)]
    have hC0 : 0 ≤ Cθ := (norm_nonneg (θ 0)).trans (hCθ 0)
    have i2 : IntegrableOn (fun t ↦ θ t * gradientForm (energyPath u G t)
        (testFieldH1 φ hφ hc)) (Ioo 0 T') := by
      refine hbd.mono' (hθ.continuous.aestronglyMeasurable.mul
        ((gradientForm.continuous.clm_apply continuous_const).comp_aestronglyMeasurable hUm))
        (Eventually.of_forall fun t ↦ ?_)
      have h1 : ‖gradientForm (energyPath u G t) (testFieldH1 φ hφ hc)‖ ≤
          ‖energyPath u G t‖ * ‖testFieldH1 φ hφ hc‖ := by
        rw [gradientForm_eq_inner]
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul (norm_gradientCLM_le _) (norm_gradientCLM_le _) (norm_nonneg _)
            (norm_nonneg _))
      rw [norm_mul]
      calc ‖θ t‖ * ‖gradientForm (energyPath u G t) (testFieldH1 φ hφ hc)‖
          ≤ Cθ * (‖energyPath u G t‖ * ‖testFieldH1 φ hφ hc‖) :=
            mul_le_mul (hCθ t) h1 (norm_nonneg _) hC0
        _ ≤ Cθ * ((1 + ‖energyPath u G t‖ ^ 2) * ‖testFieldH1 φ hφ hc‖) := by
            gcongr
            exact hle t
        _ = Cθ * ‖testFieldH1 φ hφ hc‖ * (1 + ‖energyPath u G t‖ ^ 2) := by ring
    have i3 : IntegrableOn (fun t ↦ θ t * convectionTrilinear (energyPath u G t)
        (energyPath u G t) (testFieldH1 φ hφ hc)) (Ioo 0 T') := by
      refine hbd.mono' (hθ.continuous.aestronglyMeasurable.mul
        (((convectionTrilinear.continuous.clm_apply continuous_id).clm_apply
          continuous_const).comp_aestronglyMeasurable hUm)) (Eventually.of_forall fun t ↦ ?_)
      have h1 := convectionTrilinear_isBoundedBy (energyPath u G t) (energyPath u G t)
        (testFieldH1 φ hφ hc)
      rw [norm_mul]
      calc ‖θ t‖ * ‖convectionTrilinear (energyPath u G t) (energyPath u G t)
            (testFieldH1 φ hφ hc)‖
          ≤ Cθ * (1 / 4 * ‖energyPath u G t‖ * ‖energyPath u G t‖ * ‖testFieldH1 φ hφ hc‖) :=
            mul_le_mul (hCθ t) h1 (norm_nonneg _) hC0
        _ ≤ Cθ * ((1 + ‖energyPath u G t‖ ^ 2) * ‖testFieldH1 φ hφ hc‖) := by
            gcongr
            nlinarith [sq_nonneg ‖energyPath u G t‖]
        _ = Cθ * ‖testFieldH1 φ hφ hc‖ * (1 + ‖energyPath u G t‖ ^ 2) := by ring
    have e : ∫ t in Ioo 0 T', θ t * (gradientForm (energyPath u G t) (testFieldH1 φ hφ hc) +
        convectionTrilinear (energyPath u G t) (energyPath u G t) (testFieldH1 φ hφ hc)) =
        (∫ t in Ioo 0 T', θ t * gradientForm (energyPath u G t) (testFieldH1 φ hφ hc)) +
          ∫ t in Ioo 0 T', θ t * convectionTrilinear (energyPath u G t) (energyPath u G t)
            (testFieldH1 φ hφ hc) := by
      rw [← integral_add i2 i3]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
    rw [e, ← add_assoc]
    exact h0

/-- **The left side of the energy inequality of Definition 1, for the path.** For `T' < T` and
almost every `t ∈ (0, T')`, the kinetic energy plus the dissipation of Definition 1 is the real
number `½ ‖u(t)‖₂² + ∫₀ᵗ ‖∇u‖₂²` of the path `energyPath u G`. -/
theorem _root_.NavierStokes.Nonuniqueness.IsLerayHopf.ae_lintegral_energy_eq
    (h : IsLerayHopf T u₀ u G) (hT' : T' ∈ Ioo 0 T) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T'),
      2⁻¹ * (∫⁻ x, ‖u t x‖ₑ ^ 2) + (∫⁻ s in Ioo 0 t, ∫⁻ x, ∑ j, ‖G s x j‖ₑ ^ 2) =
        ENNReal.ofReal (2⁻¹ * ‖massCLM (energyPath u G t)‖ ^ 2 +
          ∫ s in (0 : ℝ)..t, gradientForm (energyPath u G s) (energyPath u G s)) := by
  have hsl := h.ae_isEnergySlice hT'
  have hsl' : ∀ᵐ s ∂volume, s ∈ Ioo 0 T' → IsEnergySlice (u s) (G s) (energyPath u G s) :=
    (ae_restrict_iff' measurableSet_Ioo).mp hsl
  have hDint : IntegrableOn (fun s ↦ gradientForm (energyPath u G s) (energyPath u G s))
      (Ioo 0 T') := by
    refine (h.integrableOn_norm_sq_energyPath hT').mono'
      ((gradientForm.continuous.clm_apply continuous_id).comp_aestronglyMeasurable
        (h.aestronglyMeasurable_energyPath hT')) (Eventually.of_forall fun s ↦ ?_)
    rw [gradientForm_self, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradientCLM_le _) 2
  filter_upwards [hsl, ae_restrict_mem measurableSet_Ioo] with t hs ht
  have hsub : Ioo (0 : ℝ) t ⊆ Ioo 0 T' := Ioo_subset_Ioo_right ht.2.le
  -- the dissipation up to `t`
  have hD : ∫⁻ s in Ioo 0 t, ∫⁻ x, ∑ j, ‖G s x j‖ₑ ^ 2 = ENNReal.ofReal
      (∫ s in Ioo 0 t, gradientForm (energyPath u G s) (energyPath u G s)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hDint.mono_set hsub)
      (Eventually.of_forall fun s ↦ gradientForm_self_nonneg _)]
    refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr ?_)
    filter_upwards [hsl'] with s hs' hsm
    rw [gradientForm_self, (hs' (hsub hsm)).ofReal_norm_gradientCLM_sq]
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [← hs.ofReal_norm_massCLM_sq, hD, h2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity)
      (integral_nonneg fun s ↦ gradientForm_self_nonneg _),
    intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]

/-- The right side of the energy inequality of Definition 1 is `½ ‖u₀‖₂²` for the class of the
datum in `L²(ℝ³)³`. -/
theorem _root_.NavierStokes.Nonuniqueness.IsLerayHopf.lintegral_datum_eq
    (h : IsLerayHopf T u₀ u G) :
    2⁻¹ * ∫⁻ x, ‖u₀ x‖ₑ ^ 2 = ENNReal.ofReal (2⁻¹ * ‖l2Class u₀ h.memLp_datum‖ ^ 2) := by
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [← ofReal_norm_l2Class_sq u₀ h.memLp_datum, h2, ← ENNReal.ofReal_mul (by norm_num)]

/-- **The energy inequality of the path.** For `T' < T` the path `energyPath u G` of a
Leray–Hopf solution satisfies `½ ‖u(t)‖₂² + ∫₀ᵗ ‖∇u‖₂² ≤ ½ ‖u₀‖₂²` at almost every
`t ∈ (0, T')`: property 2 of Definition 1, read with the mass and the Dirichlet form. -/
theorem hasEnergyInequality_energyPath (h : IsLerayHopf T u₀ u G) (hT' : T' ∈ Ioo 0 T) :
    HasEnergyInequality (massCLM (n := 3)) gradientForm T' (l2Class u₀ h.memLp_datum)
      (energyPath u G) := by
  filter_upwards [h.ae_lintegral_energy_eq hT', ae_restrict_mem measurableSet_Ioo] with t ht htm
  have hE := h.energyInequality t ⟨htm.1.le, htm.2.trans hT'.2⟩
  rw [ht, h.lintegral_datum_eq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hE
  exact hE

/-- **The class of a divergence-free datum is solenoidal.** If `u₀ ∈ L²(ℝ³; ℝ³)` is divergence
free in the sense of distributions (`LerayHopf.IsDivergenceFree`, the test of Definition 1),
then its class in `L²(ℝ³)³` is solenoidal: `Σᵢ ∫ u₀ᵢ ∂ᵢψ = 0` for every test function. -/
theorem isSolenoidalL2_l2Class {f : ℝ³ → ℝ³} (hf : MemLp f 2 volume)
    (hdiv : LerayHopf.IsDivergenceFree f) : IsSolenoidalL2 (l2Class f hf) := by
  intro ψ hψ hc
  have hd : ∀ i : Fin 3, Continuous (fun x ↦ PDE.partialDeriv i ψ x) := fun i ↦
    (PDE.contDiff_top_partialDeriv (i := i) hψ).continuous
  have hcs : ∀ i : Fin 3, HasCompactSupport (fun x ↦ PDE.partialDeriv i ψ x) := fun i ↦
    hc.partialDeriv i
  have hfi : ∀ i : Fin 3, MemLp (fun x ↦ f x i) 2 volume := fun i ↦
    (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).comp_memLp' hf
  have hgi : ∀ i : Fin 3, MemLp (fun x ↦ PDE.partialDeriv i ψ x) 2 volume := fun i ↦
    (hd i).memLp_of_hasCompactSupport (hcs i)
  have hint : ∀ i : Fin 3, Integrable (fun x ↦ f x i * PDE.partialDeriv i ψ x) volume :=
    fun i ↦ (hfi i).integrable_mul (hgi i)
  have hsum : ∑ i, ∫ x, (l2Class f hf i : ℝ³ → ℝ) x * PDE.partialDeriv i ψ x =
      ∫ x, ∑ i, f x i * PDE.partialDeriv i ψ x := by
    rw [integral_finsetSum _ fun i _ ↦ hint i]
    exact Finset.sum_congr rfl fun i _ ↦
      integral_congr_ae ((l2Class_apply_ae f hf i).mono fun x hx ↦ by simp only [hx])
  rw [hsum, ← hdiv ψ hψ hc]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hbasis : f x = ∑ i, f x i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  change ∑ i, f x i * PDE.partialDeriv i ψ x = fderiv ℝ ψ x (f x)
  conv_rhs => rw [hbasis, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]; rfl

end NavierStokes.Nonuniqueness.Exact

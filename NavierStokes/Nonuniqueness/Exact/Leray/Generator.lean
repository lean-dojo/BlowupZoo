/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Leray.Spectrum
public import PDE.Analysis.Evolution.Semigroup.Uniqueness
public import PDE.Parabolic.Heat.WholeSpace.SelfsimilarForward
public import PDE.Analysis.Evolution.Semigroup.Complex.MiyaderaVoigt
public import PDE.Fluid.NavierStokes.Selfsimilar.ProfileGenerator

/-!
# `L_Ũ = L₀ + B`, with the domain of `L₀`

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, p. 17:

> We use the complex `L²_σ` realization of `L_Ũ` with domain
> `D = {f ∈ H² ∩ L²_σ : ξ·∇f ∈ L²}`, as in [1, (3.18)]. For `L₀ = Δ + ½(1 + ξ·∇)`, the weak
> eigenvalue equation and `Ũ ∈ W^{1,∞}`, `ṽ ∈ H¹_σ` give `L₀ṽ ∈ L²`. […] Write `L_Ũ = L₀ + B`.
> […] Moreover, `‖B e^{sL₀}‖_{L²→L²} ≲ s^{-1/2}`, `0 < s ≤ 1`. The Duhamel formula and the
> integrability of this bound at `s = 0` show that `e^{tL_Ũ} - e^{tL₀}` is compact for every
> `t > 0`.

## Motivation

`Exact.Leray.Spectrum` defines `L_Ũ` as the generator of the linearized evolution, with its natural
domain. Is this domain the domain of `L₀`, and is `L_Ũ` there the sum of `L₀` and the
first-order operator `B f = -Π(Ũ·∇f + f·∇Ũ)`?

## The idea

`B` is a partial operator on complex `L²` with domain the `H¹` fields. Three facts.

* **The domain of `L₀` lies in `H²`**, so in the domain of `B`: an element of it is the
  resolvent of `L₀` applied to an `L²` field, and the resolvent gains two derivatives. So
  `B z = C (z - L₀ z)` there, with the bounded operator `C = B (1 - L₀)⁻¹`, and `B` is bounded
  relative to `L₀`.
* **`L₀ + B` is contained in `L_Ũ`**: on `H¹` fields Duhamel's formula for the linearized
  evolution has a forcing that is continuous up to time zero.
* **`‖B e^{sL₀}‖ ≤ c s^{-1/2}`**: for `s > 0` the free evolution maps `L²` into `H¹` with this
  bound (the gain kernel of PDEAtlas), and `B` is bounded from `H¹` to `L²`.

The bound is integrable at `s = 0`. By the theorem of Miyadera and Voigt `L₀ + B`, on the domain
of `L₀`, generates a strongly continuous semigroup. Its generator is contained in `L_Ũ`, and a
semigroup is determined by any operator contained in its generator that is itself a generator.
So the semigroup is the linearized evolution and `L_Ũ = L₀ + B`.

## Main results

All for **all** unstable profiles `D` of PDEAtlas.

* `freeGenerator`: `L₀` on complex vector `L²`, the generator of the free evolution.
* `perturbation`: `B`, with domain the `H¹` fields (`mem_graph_perturbation_iff`).
* `perturbationResolvent`: the bounded operator `C = B (1 - L₀)⁻¹`, with
  `mem_graph_perturbation_of_mem_graph_freeGenerator`: `B z = C (z - L₀ z)` on the domain of
  `L₀`.
* `mem_graph_linearizedGenerator_of_mem_graph_freeGenerator`: if `L₀ z = w`, then `z` is in the
  domain of `L_Ũ` and `L_Ũ z = w + B z`.
* `perturbationFree`, `mem_graph_perturbation_freeSemigroup`,
  `exists_norm_perturbationFree_le`: `B e^{sL₀}` is a bounded operator on `L²` for `s > 0`, and
  `‖B e^{sL₀}‖ ≤ c s^{-1/2}` for all `s > 0`.
* `linearizedGenerator_eq_add`: `L_Ũ = L₀ + B` as partial operators.
* `domain_linearizedGenerator`, `exists_h2_of_mem_domain_linearizedGenerator`: the domain of
  `L_Ũ` is the domain of `L₀`, and it lies in `H²`.
* `mem_graph_linearizedGenerator_iff`: the graph of `L_Ũ`.
* `realOrbit_linearizedSemigroup_eq`, `realOrbit_linearizedSemigroup_eq_integral`: the Duhamel
  formula `e^{tL_Ũ} z = e^{tL₀} z + ∫₀ᵗ e^{(t-s)L_Ũ} B e^{sL₀} z ds`, on the domain of `L₀` and
  then for all `z ∈ L²`, all `t ≥ 0`.
* `exists_norm_linearizedSemigroup_sub_le`: `‖e^{tL_Ũ} - e^{tL₀}‖ ≤ C √t` for `0 ≤ t ≤ T`, for
  every `T`.

## Readings

* The realization is on all of complex vector `L²`, as in `Exact.Leray.Spectrum`.
* `B` acts on the real and on the imaginary part, as `v ↦ -Π T v` on the `H¹` field `v` of the
  part, where `T v = (Ũ·∇) v + (v·∇) Ũ` is PDEAtlas's `BoundedTransport.transport` with the
  coefficients of the profile.
* The printed bound is for `0 < s ≤ 1`; it is proved for all `s > 0`.

## Relations

Uses `NavierStokes.Selfsimilar.hasGeneratorAt_profileSemigroup0_of_hasGeneratorAt`,
`StronglyContinuousSemigroup.mem_graph_generator_complexify_iff`, `HasGeneratorAt.conj`,
`HasGeneratorAt.of_conj`, `LinearPMap.complexify` and
`IsComplexLinear.exists_generator_eq_add_of_norm_le_rpow` (all staged for PDEAtlas), and
PDEAtlas's `norm_vectorSelfsimilarHeatGainKernel_apply_le` and
`StronglyContinuousSemigroup.eq_of_generatorPMap_le`. That the unstable eigenfunction lies in
the domain of `L₀` is PDEAtlas's `hasGeneratorAt_vectorLower_of_weakEigenEquation`.

## What stays open

* The domain of `L₀` as the set `{f ∈ H² : ξ·∇f ∈ L²}`: here it is contained in `H²`. That it
  is this set, and that `L₀` acts there as `Δ + ½(1 + ξ·∇)`, is in `Exact.Leray.Domain`
  (`mem_domain_linearizedGenerator_iff`). The restriction to `L²_σ` is not made.

Compactness of `B e^{sL₀}` for each `s > 0`, and of `e^{tL_Ũ} - e^{tL₀}` for every `t > 0`, is in
`Exact.Leray.Compactness`.
-/

@[expose] public noncomputable section

open PDE.Analysis PDE.Analysis.Complexification PDE.Analysis.Evolution
open PDE.Analysis.Evolution.StronglyContinuousSemigroup HeatEquation.WholeSpace
open NavierStokes.Selfsimilar SobolevSpace SobolevSpace.GraphSpace IncompressibleFlow
open scoped NNReal Sobolev

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

variable (D : Nonuniqueness.UnstableProfile)

/-- Real vector `L²(ℝ³; ℝ³)` as a Hilbert space. -/
local notation "L2" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-! ### The operators `L₀` and `B` -/

/-- **The operator `L₀ = Δ + ½(1 + ξ·∇)` on complex vector `L²`** (p. 17): the generator of the
free evolution, with its natural domain. A partial linear map
`Complexification L2 →ₗ.[ℂ] Complexification L2`; its type is left to the generator, as for
`linearizedGenerator`. -/
def freeGenerator :=
  isComplexLinear_freeSemigroup.generator

/-- An `H¹` vector field as an element of `L²`. -/
def h1Inclusion : VectorH 3 1 →L[ℝ] L2 :=
  (vectorLpEquivZeroOrder 3).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    vectorLower 3 0

/-- The inclusion of `H¹` into `L²` forgets the derivative. -/
theorem h1Inclusion_apply (v : VectorH 3 1) :
    h1Inclusion v = (vectorLpEquivZeroOrder 3).symm (vectorLower 3 0 v) :=
  rfl

/-- An `H¹` field is determined by its `L²` field. -/
theorem h1Inclusion_injective : Function.Injective h1Inclusion := fun _ _ h ↦
  vectorLower_injective 3 0 ((vectorLpEquivZeroOrder 3).symm.injective h)

/-- **The first-order operator on `H¹` fields**: `v ↦ -Π T v` with values in `L²`, where
`T v = (Ũ·∇) v + (v·∇) Ũ` is PDEAtlas's `BoundedTransport.transport` with the coefficients of
the profile. -/
def firstOrder : VectorH 3 1 →L[ℝ] L2 :=
  -((vectorLpEquivZeroOrder 3).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (leraySobolev 3 0 ∘L
      BoundedTransport.transport D.transportCoefficients D.stretchingCoefficients))

/-- **The operator `B` on real `L²`**, with domain the `H¹` fields: `(x, y)` is in its graph
when `x` is the `L²` field of an `H¹` field `v` and `y = -Π T v`. -/
def realPerturbation : L2 →ₗ.[ℝ] L2 :=
  (LinearMap.range (h1Inclusion.toLinearMap.prod (firstOrder D).toLinearMap)).toLinearPMap

/-- The graph of the real operator `B`. -/
theorem mem_graph_realPerturbation_iff {x y : L2} :
    (x, y) ∈ (realPerturbation D).graph ↔
      ∃ v : VectorH 3 1, h1Inclusion v = x ∧ firstOrder D v = y := by
  rw [realPerturbation, Submodule.toLinearPMap_graph_eq _ ?_, LinearMap.mem_range]
  · constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, congrArg Prod.fst hv, congrArg Prod.snd hv⟩
    · rintro ⟨v, rfl, rfl⟩
      exact ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩ h
    have h' : h1Inclusion v = 0 := h
    have hv : v = 0 := h1Inclusion_injective (h'.trans (map_zero h1Inclusion).symm)
    rw [hv]
    simp

/-- **The operator `B` of `L_Ũ = L₀ + B`** (p. 17) on complex vector `L²`: the first-order
operator `B f = -Π(Ũ·∇f + f·∇Ũ)`, a partial operator with domain the `H¹` fields. It acts on the
real and on the imaginary part. -/
def perturbation : Complexification L2 →ₗ.[ℂ] Complexification L2 :=
  (realPerturbation D).complexify

/-- **The graph of `B`**: `(z, w)` is in it exactly when the real and the imaginary part of `z`
are `H¹` fields, and `w` is `-Π T` of these fields. -/
theorem mem_graph_perturbation_iff {z w : Complexification L2} :
    (z, w) ∈ (perturbation D).graph ↔
      (∃ v : VectorH 3 1, h1Inclusion v = z.re ∧ firstOrder D v = w.re) ∧
        ∃ v : VectorH 3 1, h1Inclusion v = z.im ∧ firstOrder D v = w.im := by
  rw [perturbation, LinearPMap.mem_graph_complexify_iff, mem_graph_realPerturbation_iff,
    mem_graph_realPerturbation_iff]

/-! ### `B` on the domain of `L₀` -/

/-- The operator `B (1 - L₀)⁻¹` on real `L²`: the resolvent of `L₀` at `1` maps `L²` into `H²`,
and `B` is applied to the result as an `H¹` field. -/
def realPerturbationResolvent : L2 →L[ℝ] L2 :=
  (firstOrder D ∘L vectorLower 3 1) ∘L
    (vectorSelfsimilarResolventH2 3 (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) ∘L
      (vectorLpEquivZeroOrder 3).toContinuousLinearEquiv.toContinuousLinearMap)

/-- **The bounded operator `C = B (1 - L₀)⁻¹`** on complex vector `L²`. On the domain of `L₀`,
`B z = C (z - L₀ z)` (`mem_graph_perturbation_of_mem_graph_freeGenerator`). -/
def perturbationResolvent :=
  Complexification.complexify (realPerturbationResolvent D)

/-- **The domain of the real `L₀` lies in the domain of `B`.** If `L₀ x = y` for a real field
`x`, then `x` is an `H¹` field, and `B x = B (1 - L₀)⁻¹ (x - y)`. -/
theorem mem_graph_realPerturbation_of_hasGeneratorAt {x y : L2}
    (h : ((vectorSelfsimilarHeatSemigroup 3 0).conj
      (vectorLpEquivZeroOrder 3).symm).HasGeneratorAt x y) :
    (x, realPerturbationResolvent D (x - y)) ∈ (realPerturbation D).graph := by
  have h' : (vectorSelfsimilarHeatSemigroup 3 0).HasGeneratorAt (vectorLpEquivZeroOrder 3 x)
      (vectorLpEquivZeroOrder 3 y) := h.of_conj
  refine (mem_graph_realPerturbation_iff D).mpr
    ⟨vectorLower 3 1 (vectorSelfsimilarResolventH2 3 (by norm_num)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (vectorLpEquivZeroOrder 3 (x - y))), ?_, rfl⟩
  rw [map_sub, h1Inclusion_apply,
    vectorLower_vectorSelfsimilarResolventH2_of_hasGeneratorAt (by norm_num) h',
    LinearIsometryEquiv.symm_apply_apply]

/-- **`B` on the domain of `L₀`** (p. 17). If `L₀ z = w`, then `z` is in the domain of `B`, and
`B z = C (z - w)` with the bounded operator `C = B (1 - L₀)⁻¹`. -/
theorem mem_graph_perturbation_of_mem_graph_freeGenerator {z w : Complexification L2}
    (h : (z, w) ∈ freeGenerator.graph) :
    (z, perturbationResolvent D (z - w)) ∈ (perturbation D).graph := by
  obtain ⟨hre, him⟩ := mem_graph_generator_complexify_iff.mp h
  exact LinearPMap.mem_graph_complexify_iff.mpr
    ⟨mem_graph_realPerturbation_of_hasGeneratorAt D hre,
      mem_graph_realPerturbation_of_hasGeneratorAt D him⟩

/-- **The domain of `L₀` is contained in the domain of `B`.** -/
theorem domain_freeGenerator_le_perturbation :
    freeGenerator.domain ≤ (perturbation D).domain := by
  intro z hz
  obtain ⟨w, hw⟩ := LinearPMap.mem_domain_iff.mp hz
  exact LinearPMap.mem_domain_of_mem_graph
    (mem_graph_perturbation_of_mem_graph_freeGenerator D hw)

/-- **`B` is bounded relative to `L₀`**: `‖B z‖ ≤ ‖C‖ ‖L₀ z‖ + ‖C‖ ‖z‖` on the domain of `L₀`,
with `C = B (1 - L₀)⁻¹`. -/
theorem norm_le_of_mem_graph_perturbation ⦃z y w : Complexification L2⦄
    (hy : (z, y) ∈ freeGenerator.graph) (hw : (z, w) ∈ (perturbation D).graph) :
    ‖w‖ ≤ ‖realPerturbationResolvent D‖ * ‖y‖ + ‖realPerturbationResolvent D‖ * ‖z‖ := by
  rw [(perturbation D).mem_graph_snd_inj hw
    (mem_graph_perturbation_of_mem_graph_freeGenerator D hy) rfl, ← mul_add]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [perturbationResolvent, Complexification.norm_complexify]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le z y).trans_eq (add_comm _ _)) (norm_nonneg _)

variable {D}

/-- **`L_Ũ = L₀ + B` on the domain of `L₀`** (p. 17, "Write `L_Ũ = L₀ + B`"). If `z` is in the
domain of `L₀` with `L₀ z = w`, then `z` is in the domain of `L_Ũ`, and `L_Ũ z = w + B z`, where
`B z = C (z - w)`. -/
theorem mem_graph_linearizedGenerator_of_mem_graph_freeGenerator {z w : Complexification L2}
    (h : (z, w) ∈ freeGenerator.graph) :
    (z, w + perturbationResolvent D (z - w)) ∈ (linearizedGenerator D).graph := by
  obtain ⟨hre, him⟩ := mem_graph_generator_complexify_iff.mp h
  have gre := (hasGeneratorAt_profileSemigroup0_of_hasGeneratorAt (D.profileCoefficientBounds 0)
    (D.profileCoefficientBounds (0 + 1)) hre.of_conj).conj (vectorLpEquivZeroOrder 3).symm
  have gim := (hasGeneratorAt_profileSemigroup0_of_hasGeneratorAt (D.profileCoefficientBounds 0)
    (D.profileCoefficientBounds (0 + 1)) him.of_conj).conj (vectorLpEquivZeroOrder 3).symm
  refine mem_graph_generator_complexify_iff.mpr ⟨?_, ?_⟩
  · convert gre using 1
    · simp
    · simp [perturbationResolvent, realPerturbationResolvent, firstOrder, sub_eq_add_neg]
  · convert gim using 1
    · simp
    · simp [perturbationResolvent, realPerturbationResolvent, firstOrder, sub_eq_add_neg]

/-- **The domain of `L₀` is contained in the domain of `L_Ũ`.** -/
theorem domain_freeGenerator_le : freeGenerator.domain ≤ (linearizedGenerator D).domain := by
  intro z hz
  obtain ⟨w, hw⟩ := LinearPMap.mem_domain_iff.mp hz
  exact LinearPMap.mem_domain_of_mem_graph
    (mem_graph_linearizedGenerator_of_mem_graph_freeGenerator hw)

variable (D)

/-- **`L₀ + B` is contained in `L_Ũ`**, as partial operators. -/
theorem freeGenerator_add_perturbation_le :
    freeGenerator + perturbation D ≤ linearizedGenerator D := by
  refine LinearPMap.le_of_le_graph ?_
  rintro ⟨z, y⟩ hzy
  obtain ⟨y₁, y₂, h₁, h₂, rfl⟩ := LinearPMap.mem_graph_add_iff.mp hzy
  rw [(perturbation D).mem_graph_snd_inj h₂
    (mem_graph_perturbation_of_mem_graph_freeGenerator D h₁) rfl]
  exact mem_graph_linearizedGenerator_of_mem_graph_freeGenerator h₁

/-! ### The operator `B e^{sL₀}` -/

/-- **The operator `B e^{sL₀}`** on complex vector `L²`, for `s > 0` (p. 17). The free evolution
for the time `s` maps `L²` into `H¹` (the gain kernel of PDEAtlas), and `B` is applied to the
`H¹` field. A bounded operator; for `s ≤ 0` it is zero. -/
def perturbationFree (s : ℝ) :=
  Complexification.complexify ((firstOrder D ∘L vectorSelfsimilarHeatGainKernel 3 0 s) ∘L
    (vectorLpEquivZeroOrder 3).toContinuousLinearEquiv.toContinuousLinearMap)

/-- The real part of `B e^{sL₀} z`. -/
theorem re_perturbationFree (s : ℝ) (z : Complexification L2) :
    (perturbationFree D s z).re =
      firstOrder D (vectorSelfsimilarHeatGainKernel 3 0 s (vectorLpEquivZeroOrder 3 z.re)) :=
  rfl

/-- The imaginary part of `B e^{sL₀} z`. -/
theorem im_perturbationFree (s : ℝ) (z : Complexification L2) :
    (perturbationFree D s z).im =
      firstOrder D (vectorSelfsimilarHeatGainKernel 3 0 s (vectorLpEquivZeroOrder 3 z.im)) :=
  rfl

/-- The free evolution of a real field for a time `s > 0` is an `H¹` field, the gain kernel. -/
theorem h1Inclusion_gainKernel {s : ℝ} (hs : 0 < s) (x : L2) :
    h1Inclusion (vectorSelfsimilarHeatGainKernel 3 0 s (vectorLpEquivZeroOrder 3 x)) =
      ((vectorSelfsimilarHeatSemigroup 3 0).conj (vectorLpEquivZeroOrder 3).symm).realOrbit
        x s := by
  rw [h1Inclusion_apply, vectorLower_vectorSelfsimilarHeatGainKernel hs, realOrbit, conj_apply,
    vectorSelfsimilarHeatSemigroup_apply]
  rfl

/-- **`B e^{sL₀}` is the operator `perturbationFree`.** For every `z ∈ L²` and `s > 0`,
`e^{sL₀} z` is in the domain of `B`, and `B e^{sL₀} z = perturbationFree D s z`. -/
theorem mem_graph_perturbation_freeSemigroup {s : ℝ} (hs : 0 < s) (z : Complexification L2) :
    (freeSemigroup.realOrbit z s, perturbationFree D s z) ∈ (perturbation D).graph :=
  (mem_graph_perturbation_iff D).mpr
    ⟨⟨_, (h1Inclusion_gainKernel hs z.re).trans (re_realOrbit_complexify _ z s).symm,
        (re_perturbationFree D s z).symm⟩,
      ⟨_, (h1Inclusion_gainKernel hs z.im).trans (im_realOrbit_complexify _ z s).symm,
        (im_perturbationFree D s z).symm⟩⟩

/-- **`‖B e^{sL₀}‖_{L²→L²} ≲ s^{-1/2}`** (p. 17). There is a constant `c ≥ 0` such that
`‖B e^{sL₀}‖ ≤ c s^{-1/2}` for all `s > 0`. The paper states it for `0 < s ≤ 1`. The free
evolution gains one derivative with the factor `s^{-1/2}`, and `B` is bounded from `H¹` to
`L²`. -/
theorem exists_norm_perturbationFree_le :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s : ℝ, 0 < s → ‖perturbationFree D s‖ ≤ c * s ^ (-(1 / 2 : ℝ)) := by
  have hC := singularSelfsimilarConstant_nonneg 3 0 0
  refine ⟨‖firstOrder D‖ * singularSelfsimilarConstant 3 0 0,
    mul_nonneg (firstOrder D).opNorm_nonneg hC, fun s hs ↦ ?_⟩
  have hpow : 0 ≤ s ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hs.le _
  rw [perturbationFree, Complexification.norm_complexify]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (firstOrder D).opNorm_nonneg hC) hpow) fun x ↦ ?_
  have hgain := norm_vectorSelfsimilarHeatGainKernel_apply_le (n := 3) (k := 0) (ω := 0)
    (by norm_num) hs (vectorLpEquivZeroOrder 3 x)
  rw [zero_mul, Real.exp_zero, mul_one, LinearIsometryEquiv.norm_map] at hgain
  calc ‖firstOrder D (vectorSelfsimilarHeatGainKernel 3 0 s (vectorLpEquivZeroOrder 3 x))‖
      ≤ ‖firstOrder D‖ *
          ‖vectorSelfsimilarHeatGainKernel 3 0 s (vectorLpEquivZeroOrder 3 x)‖ :=
        (firstOrder D).le_opNorm _
    _ ≤ ‖firstOrder D‖ * (singularSelfsimilarConstant 3 0 0 * ‖x‖ * s ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hgain (firstOrder D).opNorm_nonneg
    _ = ‖firstOrder D‖ * singularSelfsimilarConstant 3 0 0 * s ^ (-(1 / 2 : ℝ)) * ‖x‖ := by
        ring

/-! ### The generator of the linearized evolution -/

/-- **`L_Ũ = L₀ + B`, with the Duhamel formula** (p. 17). The sum `L₀ + B`, on the domain of
`L₀`, is the generator `L_Ũ` of the linearized evolution, and for `x` in the domain of `L₀`

`e^{tL_Ũ} x = e^{tL₀} x + ∫₀ᵗ e^{(t-s)L_Ũ} B e^{sL₀} x ds`,

stated with any `g` such that `g(s) = B e^{sL₀} x` for `0 ≤ s ≤ t`.

By the theorem of Miyadera and Voigt, with the relative bound and `‖B e^{sL₀}‖ ≤ c s^{-1/2}`,
the sum generates a semigroup with this formula. Its generator is contained in `L_Ũ`, so the
semigroup is the linearized evolution. -/
theorem linearizedGenerator_eq_add_and_duhamel :
    linearizedGenerator D = freeGenerator + perturbation D ∧
      ∀ x ∈ freeGenerator.domain, ∀ t : ℝ, 0 ≤ t → ∀ g : ℝ → Complexification L2,
        (∀ s ∈ Set.Icc (0 : ℝ) t,
          (freeSemigroup.realOrbit x s, g s) ∈ (perturbation D).graph) →
          (linearizedSemigroup D).realOrbit x t =
            freeSemigroup.realOrbit x t + (linearizedSemigroup D).duhamel g t := by
  obtain ⟨c, -, hsm⟩ := exists_norm_perturbationFree_le D
  obtain ⟨S, hS, hgen, hduh⟩ :=
    isComplexLinear_freeSemigroup.exists_generator_eq_add_of_norm_le_rpow
      (B := perturbation D) (a := ‖realPerturbationResolvent D‖)
      (b := ‖realPerturbationResolvent D‖) (c := c) (θ := 1 / 2) (s₀ := 1)
      (domain_freeGenerator_le_perturbation D)
      (norm_le_of_mem_graph_perturbation D) (by norm_num) one_pos
      (fun x _ s y hs _ hy ↦ by
        rw [(perturbation D).mem_graph_snd_inj hy
          (mem_graph_perturbation_freeSemigroup D hs x) rfl]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hsm s hs) (norm_nonneg _)))
  have hSle : S.generatorPMap ≤ (linearizedSemigroup D).generatorPMap := by
    refine LinearPMap.le_of_le_graph ?_
    rintro ⟨x, y⟩ hxy
    have h1 := hS.mem_graph_generator_iff.mpr
      ((S.hasGeneratorAt_iff_mem_generatorPMap_graph x y).2 hxy)
    rw [hgen] at h1
    exact ((linearizedSemigroup D).hasGeneratorAt_iff_mem_generatorPMap_graph x y).1
      ((isComplexLinear_linearizedSemigroup D).mem_graph_generator_iff.mp
        (LinearPMap.le_graph_of_le (freeGenerator_add_perturbation_le D) h1))
  obtain rfl : S = linearizedSemigroup D := eq_of_generatorPMap_le hSle
  exact ⟨hgen, hduh⟩

/-- **"Write `L_Ũ = L₀ + B`"** (p. 17): the generator of the linearized evolution is the sum of
`L₀` and the first-order operator `B`, as partial operators on complex vector `L²`. The domain
of the sum is the domain of `L₀`. -/
theorem linearizedGenerator_eq_add : linearizedGenerator D = freeGenerator + perturbation D :=
  (linearizedGenerator_eq_add_and_duhamel D).1

/-- **The domain of `L_Ũ` is the domain of `L₀`** (p. 17). It is the printed set
`D = {f ∈ H² : ξ·∇f ∈ L²}` (`mem_domain_linearizedGenerator_iff` in `Exact.Leray.Domain`). -/
theorem domain_linearizedGenerator : (linearizedGenerator D).domain = freeGenerator.domain := by
  rw [linearizedGenerator_eq_add, LinearPMap.add_domain]
  exact inf_eq_left.mpr (domain_freeGenerator_le_perturbation D)

/-- **The domain of `L_Ũ` lies in `H²`** (p. 17, "`D = {f ∈ H² ∩ …}`"): the real and the
imaginary part of every `z` in the domain of `L_Ũ` are the `L²` fields of `H²` vector fields.
The domain is the domain of `L₀`, and an element of it is the resolvent of `L₀` applied to an
`L²` field. -/
theorem exists_h2_of_mem_domain_linearizedGenerator {z : Complexification L2}
    (hz : z ∈ (linearizedGenerator D).domain) :
    ∃ v₁ v₂ : VectorH 3 2, h1Inclusion (vectorLower 3 1 v₁) = z.re ∧
      h1Inclusion (vectorLower 3 1 v₂) = z.im := by
  rw [domain_linearizedGenerator] at hz
  obtain ⟨w, hw⟩ := LinearPMap.mem_domain_iff.mp hz
  obtain ⟨hre, him⟩ := mem_graph_generator_complexify_iff.mp hw
  have h (x y : L2) (hxy : ((vectorSelfsimilarHeatSemigroup 3 0).conj
      (vectorLpEquivZeroOrder 3).symm).HasGeneratorAt x y) :
      h1Inclusion (vectorLower 3 1 (vectorSelfsimilarResolventH2 3 (by norm_num)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (vectorLpEquivZeroOrder 3 x - vectorLpEquivZeroOrder 3 y))) = x := by
    have h' : (vectorSelfsimilarHeatSemigroup 3 0).HasGeneratorAt (vectorLpEquivZeroOrder 3 x)
        (vectorLpEquivZeroOrder 3 y) := hxy.of_conj
    rw [h1Inclusion_apply,
      vectorLower_vectorSelfsimilarResolventH2_of_hasGeneratorAt (by norm_num) h',
      LinearIsometryEquiv.symm_apply_apply]
  exact ⟨_, _, h _ _ hre, h _ _ him⟩

/-- **The graph of `L_Ũ`**: `L_Ũ z = w` exactly when `z` is in the domain of `L₀` and
`w = L₀ z + B z`, with `B z = C (z - L₀ z)`. -/
theorem mem_graph_linearizedGenerator_iff {z w : Complexification L2} :
    (z, w) ∈ (linearizedGenerator D).graph ↔
      ∃ w₀, (z, w₀) ∈ freeGenerator.graph ∧ w = w₀ + perturbationResolvent D (z - w₀) := by
  constructor
  · intro h
    rw [linearizedGenerator_eq_add] at h
    obtain ⟨y₁, y₂, h₁, h₂, rfl⟩ := LinearPMap.mem_graph_add_iff.mp h
    exact ⟨y₁, h₁, by rw [(perturbation D).mem_graph_snd_inj h₂
      (mem_graph_perturbation_of_mem_graph_freeGenerator D h₁) rfl]⟩
  · rintro ⟨w₀, h, rfl⟩
    exact mem_graph_linearizedGenerator_of_mem_graph_freeGenerator h

/-- **The Duhamel formula on the domain of `L₀`** (p. 17). For `x` in the domain of `L₀` with
`L₀ x = y` and `t ≥ 0`,

`e^{tL_Ũ} x = e^{tL₀} x + ∫₀ᵗ e^{(t-s)L_Ũ} B e^{sL₀} x ds`,

where `B e^{sL₀} x = C e^{sL₀} (x - y)` with the bounded operator `C = B (1 - L₀)⁻¹`. -/
theorem realOrbit_linearizedSemigroup_eq {x y : Complexification L2}
    (h : (x, y) ∈ freeGenerator.graph) {t : ℝ} (ht : 0 ≤ t) :
    (linearizedSemigroup D).realOrbit x t = freeSemigroup.realOrbit x t +
      (linearizedSemigroup D).duhamel
        (fun s ↦ perturbationResolvent D (freeSemigroup.realOrbit (x - y) s)) t := by
  refine (linearizedGenerator_eq_add_and_duhamel D).2 x (LinearPMap.mem_domain_of_mem_graph h)
    t ht _ (fun s _ ↦ ?_)
  have hs := mem_graph_perturbation_of_mem_graph_freeGenerator D
    (isComplexLinear_freeSemigroup.map_mem_graph s.toNNReal h)
  rwa [← map_sub] at hs

/-! ### The Duhamel formula on all of `L²` -/

/-- `s ↦ B e^{sL₀} z` is continuous on `(0, ∞)`, for every `z ∈ L²`. -/
theorem continuousOn_perturbationFree (z : Complexification L2) :
    ContinuousOn (fun s : ℝ ↦ perturbationFree D s z) (Set.Ioi 0) := by
  have h (u : VectorH 3 0) : ContinuousOn
      (fun s : ℝ ↦ firstOrder D (vectorSelfsimilarHeatGainKernel 3 0 s u)) (Set.Ioi 0) :=
    (firstOrder D).continuous.comp_continuousOn
      ((continuousOn_vectorSelfsimilarHeatGainKernel_apply (n := 3) (k := 0)).comp
        (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, Set.mem_univ _⟩)
  have he : (fun s : ℝ ↦ perturbationFree D s z) = fun s ↦
      ofRealCLM (firstOrder D (vectorSelfsimilarHeatGainKernel 3 0 s
        (vectorLpEquivZeroOrder 3 z.re))) +
      Complex.I • ofRealCLM (firstOrder D (vectorSelfsimilarHeatGainKernel 3 0 s
        (vectorLpEquivZeroOrder 3 z.im))) :=
    funext fun s ↦ by
      rw [← re_perturbationFree, ← im_perturbationFree, ofRealCLM_apply, ofRealCLM_apply,
        ofReal_re_add_I_smul_ofReal_im]
  rw [he]
  exact (ofRealCLM.continuous.comp_continuousOn (h _)).add
    ((ofRealCLM.continuous.comp_continuousOn (h _)).const_smul Complex.I)

/-- On the domain of `L₀`, `B e^{sL₀} x = C e^{sL₀} (x - L₀ x)` for `s > 0`, with the bounded
operator `C = B (1 - L₀)⁻¹`. -/
theorem perturbationFree_of_mem_graph {x y : Complexification L2}
    (h : (x, y) ∈ freeGenerator.graph) {s : ℝ} (hs : 0 < s) :
    perturbationFree D s x = perturbationResolvent D (freeSemigroup.realOrbit (x - y) s) := by
  have h1 := mem_graph_perturbation_of_mem_graph_freeGenerator D
    (isComplexLinear_freeSemigroup.map_mem_graph s.toNNReal h)
  rw [← map_sub] at h1
  exact (perturbation D).mem_graph_snd_inj (mem_graph_perturbation_freeSemigroup D hs x) h1 rfl

/-- The integrand of the Duhamel formula is at most `K s^{-1/2} ‖z‖`, with one constant `K` for
all times `t ≤ T`. -/
theorem exists_norm_linearizedSemigroup_perturbationFree_le (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, t ≤ T → ∀ (z : Complexification L2) (s : ℝ), 0 < s → s ≤ t →
      ‖linearizedSemigroup D (t - s).toNNReal (perturbationFree D s z)‖ ≤
        K * s ^ (-(1 / 2 : ℝ)) * ‖z‖ := by
  obtain ⟨c, hc, hsm⟩ := exists_norm_perturbationFree_le D
  obtain ⟨M, hM0, hM⟩ := (linearizedSemigroup D).exists_norm_le_on_Icc (max T 0).toNNReal
  refine ⟨M * c, mul_nonneg hM0 hc, fun t htT z s hs hst ↦ ?_⟩
  have hr : (t - s).toNNReal ∈ Set.Icc (0 : ℝ≥0) (max T 0).toNNReal :=
    ⟨zero_le, Real.toNNReal_le_toNNReal ((by linarith : t - s ≤ T).trans (le_max_left _ _))⟩
  calc ‖linearizedSemigroup D (t - s).toNNReal (perturbationFree D s z)‖
      ≤ ‖linearizedSemigroup D (t - s).toNNReal‖ * ‖perturbationFree D s z‖ :=
        (linearizedSemigroup D (t - s).toNNReal).le_opNorm _
    _ ≤ M * (c * s ^ (-(1 / 2 : ℝ)) * ‖z‖) :=
        mul_le_mul (hM _ hr) ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hsm s hs) (norm_nonneg _))) (norm_nonneg _) hM0
    _ = M * c * s ^ (-(1 / 2 : ℝ)) * ‖z‖ := by ring

/-- The integrand of the Duhamel formula is integrable on `[0, t]`, for every `z ∈ L²`: it is
continuous on `(0, t]` and at most `K s^{-1/2} ‖z‖`. -/
theorem intervalIntegrable_linearizedSemigroup_perturbationFree (z : Complexification L2)
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun s : ℝ ↦ linearizedSemigroup D (t - s).toNNReal (perturbationFree D s z))
      MeasureTheory.volume 0 t := by
  obtain ⟨K, -, hle⟩ := exists_norm_linearizedSemigroup_perturbationFree_le D t
  have hpair : ContinuousOn (fun s : ℝ ↦ ((t - s).toNNReal, perturbationFree D s z))
      (Set.Ioi 0) :=
    (continuous_real_toNNReal.comp (continuous_const.sub continuous_id)).continuousOn.prodMk
      (continuousOn_perturbationFree D z)
  have hcont := (linearizedSemigroup D).continuous_apply.comp_continuousOn hpair
  have hg : IntervalIntegrable (fun s : ℝ ↦ K * s ^ (-(1 / 2 : ℝ)) * ‖z‖)
      MeasureTheory.volume 0 t :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul K).mul_const _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hg ⊢
  refine MeasureTheory.Integrable.mono' hg
    ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
  exact hle t le_rfl z s hs.1 hs.2

/-- **The Duhamel formula** (p. 17), on all of `L²`: for every `z` and `t ≥ 0`,

`e^{tL_Ũ} z = e^{tL₀} z + ∫₀ᵗ e^{(t-s)L_Ũ} B e^{sL₀} z ds`.

It holds on the domain of `L₀` (`realOrbit_linearizedSemigroup_eq`), which is dense, and both
sides are continuous in `z`: the integral is bounded by `∫₀ᵗ K s^{-1/2} ds ‖z‖`. -/
theorem realOrbit_linearizedSemigroup_eq_integral (z : Complexification L2) {t : ℝ}
    (ht : 0 ≤ t) :
    (linearizedSemigroup D).realOrbit z t = freeSemigroup.realOrbit z t +
      ∫ s in (0 : ℝ)..t, linearizedSemigroup D (t - s).toNNReal (perturbationFree D s z) := by
  obtain ⟨K, hK, hle⟩ := exists_norm_linearizedSemigroup_perturbationFree_le D t
  have hF : Continuous fun z : Complexification L2 ↦
      (linearizedSemigroup D).realOrbit z t - freeSemigroup.realOrbit z t :=
    (linearizedSemigroup D t.toNNReal).continuous.sub (freeSemigroup t.toNNReal).continuous
  have hsub (z z' : Complexification L2) :
      (∫ s in (0 : ℝ)..t, linearizedSemigroup D (t - s).toNNReal (perturbationFree D s z)) -
        ∫ s in (0 : ℝ)..t, linearizedSemigroup D (t - s).toNNReal (perturbationFree D s z') =
      ∫ s in (0 : ℝ)..t, linearizedSemigroup D (t - s).toNNReal
        (perturbationFree D s (z - z')) := by
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_linearizedSemigroup_perturbationFree D z ht)
      (intervalIntegrable_linearizedSemigroup_perturbationFree D z' ht)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [map_sub]
  have hint : IntervalIntegrable (fun s : ℝ ↦ K * s ^ (-(1 / 2 : ℝ)))
      MeasureTheory.volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul K
  have hG : Continuous fun z : Complexification L2 ↦
      ∫ s in (0 : ℝ)..t, linearizedSemigroup D (t - s).toNNReal (perturbationFree D s z) := by
    refine (LipschitzWith.of_dist_le_mul
      (K := (∫ s in (0 : ℝ)..t, K * s ^ (-(1 / 2 : ℝ))).toNNReal) fun z z' ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, hsub]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht
      (Filter.Eventually.of_forall fun s hs ↦ hle t le_rfl (z - z') s hs.1 hs.2)
      (hint.mul_const _)).trans_eq ?_
    rw [intervalIntegral.integral_mul_const, Real.coe_toNNReal _
      (intervalIntegral.integral_nonneg ht fun s hs ↦
        mul_nonneg hK (Real.rpow_nonneg hs.1 _))]
  have heq := Continuous.ext_on isComplexLinear_freeSemigroup.dense_domain_generator hF hG
    fun x hx ↦ by
      obtain ⟨y, hy⟩ := LinearPMap.mem_domain_iff.mp hx
      change (linearizedSemigroup D).realOrbit x t - freeSemigroup.realOrbit x t =
        ∫ s in (0 : ℝ)..t, linearizedSemigroup D (t - s).toNNReal (perturbationFree D s x)
      rw [sub_eq_iff_eq_add', realOrbit_linearizedSemigroup_eq D hy ht,
        StronglyContinuousSemigroup.duhamel]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [Set.uIoc_of_le ht] at hs
      rw [perturbationFree_of_mem_graph D hy hs.1]
  exact eq_add_of_sub_eq' (congrFun heq z)

/-- **`‖e^{tL_Ũ} - e^{tL₀}‖ ≤ C √t` for `0 ≤ t ≤ T`**, for every horizon `T`, with `C`
depending on `T`: the difference of the two evolutions tends to zero in operator norm as
`t ↓ 0`. This is the Duhamel formula with the bound `‖B e^{sL₀}‖ ≤ c s^{-1/2}`, "the
integrability of this bound at `s = 0`" (p. 17). -/
theorem exists_norm_linearizedSemigroup_sub_le (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, (t : ℝ) ≤ T →
      ‖linearizedSemigroup D t - freeSemigroup t‖ ≤ C * Real.sqrt t := by
  obtain ⟨K, hK, hle⟩ := exists_norm_linearizedSemigroup_perturbationFree_le D T
  refine ⟨2 * K, by positivity, fun t ht1 ↦ ?_⟩
  have ht : (0 : ℝ) ≤ t := t.coe_nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  have hform := realOrbit_linearizedSemigroup_eq_integral D z ht
  rw [realOrbit_coe, realOrbit_coe] at hform
  have hint : IntervalIntegrable (fun s : ℝ ↦ K * s ^ (-(1 / 2 : ℝ)) * ‖z‖)
      MeasureTheory.volume 0 t :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul K).mul_const _
  have h3 : ∫ s in (0 : ℝ)..t, s ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt t := by
    rw [integral_rpow (Or.inl (by norm_num)), show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num,
      Real.zero_rpow (by norm_num), sub_zero, Real.sqrt_eq_rpow]
    ring
  calc ‖(linearizedSemigroup D t - freeSemigroup t) z‖
      = ‖∫ s in (0 : ℝ)..t, linearizedSemigroup D ((t : ℝ) - s).toNNReal
          (perturbationFree D s z)‖ := by
        rw [sub_apply, hform, add_sub_cancel_left]
    _ ≤ ∫ s in (0 : ℝ)..t, K * s ^ (-(1 / 2 : ℝ)) * ‖z‖ :=
        intervalIntegral.norm_integral_le_of_norm_le ht
          (Filter.Eventually.of_forall fun s hs ↦ hle t ht1 z s hs.1 hs.2) hint
    _ = 2 * K * Real.sqrt t * ‖z‖ := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, h3]
        ring

end NavierStokes.Nonuniqueness.Exact

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Leray.Generator
public import Upstream.PDEAtlas.Analysis.Operator.ExponentialSolution
public import Upstream.PDEAtlas.Parabolic.Heat.WholeSpace.SelfsimilarDomain

/-!
# The domain of `L_Ũ` is `D = {f ∈ H² : ξ·∇f ∈ L²}`, and `L₀ = Δ + ½(1 + ξ·∇)` there

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, p. 17:

> We use the complex `L²_σ` realization of `L_Ũ` with domain
> `D = {f ∈ H² ∩ L²_σ : ξ·∇f ∈ L²}`, as in [1, (3.18)]. For `L₀ = Δ + ½(1 + ξ·∇)`, the weak
> eigenvalue equation and `Ũ ∈ W^{1,∞}`, `ṽ ∈ H¹_σ` give `L₀ṽ ∈ L²`. Local elliptic regularity
> and the `L²` maximal-domain characterization of `L₀` in [43, (4.1) and Theorem 4.1] therefore
> imply `ṽ ∈ D`.

## Motivation

`Exact.Leray.Generator` defines `L₀` as the generator of the free evolution and shows that the
domain of `L_Ũ` is the domain of `L₀` and lies in `H²`. Is this domain the printed set, and does
`L₀` act there as the printed differential operator?

## The idea

On real fields one inclusion is the staged `exists_h2_ae_eq_of_hasGeneratorAt`: an element of
the domain is a resolvent, the resolvent solves its equation in distributions, and for an `H²`
function the derivatives move back from the test function. The other inclusion is the staged
`exists_hasGeneratorAt_of_memLp_driftFun`: an `H²` field `w` with `ξ·∇w ∈ L²` differs from the
resolvent of `w - L₀w` by a solution of `(1 - L₀) d = 0`, and the energy identity gives `d = 0`.
The complex operator acts on the real and on the imaginary part.

## Main results

All for **all** unstable profiles `D` of PDEAtlas, on complex vector `L²`.

* `ae_eq_of_mem_graph_freeGenerator`: if `L₀ z = y`, then the real and the imaginary part of
  `z` are `H²` fields `w`, and `y = Δw + ½ w + ½ ξ·∇w` almost everywhere, for each part and
  each component.
* `ae_eq_of_mem_graph_linearizedGenerator`: (1.9) with the Leray projection. If `L_Ũ z = w`, then
  for the real and for the imaginary part, `w = Δw + ½ w + ½ ξ·∇w - Π(Ũ·∇w + w·∇Ũ)` almost
  everywhere.
* `exists_h2_memLp_driftFun_of_mem_domain_linearizedGenerator`: every `z` in the domain of
  `L_Ũ` has `H²` parts whose drift `ξ·∇w` is square integrable. So the domain lies in the
  printed set `D`, without the restriction to `L²_σ`.
* `mem_domain_linearizedGenerator_of_h2`, `mem_domain_linearizedGenerator_iff`: conversely,
  `H²` parts with square integrable drift give an element of the domain. So the domain of
  `L_Ũ` is the printed set `D`, without the restriction to `L²_σ`.
* `exists_unstable_eigenvector_h2`: "`ṽ ∈ D`": the unstable eigenfunction of the generator is
  an `H²` field with square integrable drift.
* `hasDerivAt_exp_smul_of_mem_graph` (all eigenvectors `z` of `L_Ũ`, all eigenvalues `μ`, all `τ`):
  (1.11) with the Leray projection. The path `e^{μτ} z` solves `∂_τ Ũ_lin = L_Ũ Ũ_lin` in complex
  `L²` and has the norm `e^{Re μ τ} ‖z‖`.

## Readings

* `ξ·∇w ∈ L²` is the statement that the function `ξ ↦ Σⱼ ξⱼ ∂ⱼwᵢ(ξ)`, with the weak first
  derivatives of the `H²` function `wᵢ`, is square integrable (`driftFun`).
* The realization is on all of complex vector `L²`; `L²_σ` is an invariant subspace
  (`Exact.Leray.Solenoidal`).

## Relations

Uses the staged `HeatEquation.WholeSpace.exists_h2_ae_eq_of_hasGeneratorAt`,
`memLp_driftFun_of_hasGeneratorAt` and `exists_hasGeneratorAt_of_memLp_driftFun`,
`domain_linearizedGenerator` and `exists_unstable_eigenvector`. `hasDerivAt_exp_smul_of_mem_graph`
is the staged `LinearPMap.hasDerivAt_exp_smul_of_mem_graph_smul` for `L_Ũ`.
`exists_h2_of_mem_domain_linearizedGenerator` of `Exact.Leray.Generator` is the part without the
drift.

## What stays open

Nothing in this file. The characterization is on all of complex vector `L²`. The printed `D`
also asks `f ∈ L²_σ`: the restriction of the operator to `L²_σ`, with exactly the printed
domain, is `solenoidalGenerator` in `Exact.Leray.Solenoidal`. The paper cites the characterization
from [43, Theorem 4.1]; here it is proved (filled in).
-/

@[expose] public noncomputable section

open MeasureTheory PDE.Analysis PDE.Analysis.Complexification PDE.Analysis.Evolution
open PDE.Analysis.Evolution.StronglyContinuousSemigroup HeatEquation.WholeSpace
open SobolevSpace SobolevSpace.GraphSpace
open scoped NNReal Sobolev

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

variable (D : Nonuniqueness.UnstableProfile)

/-- Real vector `L²(ℝ³; ℝ³)` as a Hilbert space. -/
local notation "L2" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-- The `L²` field of an `H²` field, as an element of the Hilbert space `L²(ℝ³; ℝ³)`, from the
two lowerings of PDEAtlas. -/
theorem h1Inclusion_vectorLower_eq {w : VectorH 3 2} {x : L2}
    (h : vectorLower 3 0 (vectorLower 3 1 w) = vectorLpEquivZeroOrder 3 x) :
    h1Inclusion (vectorLower 3 1 w) = x := by
  rw [h1Inclusion_apply, h, LinearIsometryEquiv.symm_apply_apply]

/-- **`L₀ = Δ + ½(1 + ξ·∇)` on its domain** (p. 17). If `L₀ z = y` on complex vector `L²`, then
the real and the imaginary part of `z` are the `L²` fields of `H²` fields `w₁`, `w₂`, and for
each of them and every component `i`, almost everywhere,

`yᵢ = Δwᵢ + ½ wᵢ + ½ ξ·∇wᵢ`. -/
theorem ae_eq_of_mem_graph_freeGenerator {z y : Complexification L2}
    (h : (z, y) ∈ freeGenerator.graph) :
    ∃ w₁ w₂ : VectorH 3 2, h1Inclusion (vectorLower 3 1 w₁) = z.re ∧
      h1Inclusion (vectorLower 3 1 w₂) = z.im ∧
      (∀ i, (wkpBaseCoordinateCLM (vectorLpEquivZeroOrder 3 y.re i) : ℝ^3 → ℝ) =ᵐ[volume]
        fun ξ ↦ (laplacianL2 (w₁ i) : ℝ^3 → ℝ) ξ +
          1 / 2 * (wkpBaseCoordinateCLM (w₁ i) : ℝ^3 → ℝ) ξ + 1 / 2 * driftFun (w₁ i) ξ) ∧
      ∀ i, (wkpBaseCoordinateCLM (vectorLpEquivZeroOrder 3 y.im i) : ℝ^3 → ℝ) =ᵐ[volume]
        fun ξ ↦ (laplacianL2 (w₂ i) : ℝ^3 → ℝ) ξ +
          1 / 2 * (wkpBaseCoordinateCLM (w₂ i) : ℝ^3 → ℝ) ξ + 1 / 2 * driftFun (w₂ i) ξ := by
  obtain ⟨hre, him⟩ := mem_graph_generator_complexify_iff.mp h
  obtain ⟨w₁, hw₁, h₁⟩ := exists_h2_ae_eq_of_hasGeneratorAt (by norm_num) hre.of_conj
  obtain ⟨w₂, hw₂, h₂⟩ := exists_h2_ae_eq_of_hasGeneratorAt (by norm_num) him.of_conj
  exact ⟨w₁, w₂, h1Inclusion_vectorLower_eq hw₁, h1Inclusion_vectorLower_eq hw₂, h₁, h₂⟩

/-- **(1.9) with the Leray projection, on the domain** (p. 3 and p. 17). If `L_Ũ z = w`, then
the real and the imaginary part of `z` are the `L²` fields of `H²` fields `w₁`, `w₂`, and for
each part

`w = Δw₁ + ½ w₁ + ½ ξ·∇w₁ - Π(Ũ·∇w₁ + w₁·∇Ũ)`:

the difference `w - B w₁`, with `B w₁ = -Π(Ũ·∇w₁ + w₁·∇Ũ)` (`firstOrder`), is
`Δw₁ + ½ w₁ + ½ ξ·∇w₁` almost everywhere, component by component. So the generator of the
linearized evolution acts as the operator `L_Ũ` that the paper prints in (1.9). -/
theorem ae_eq_of_mem_graph_linearizedGenerator {z w : Complexification L2}
    (h : (z, w) ∈ (linearizedGenerator D).graph) :
    ∃ w₁ w₂ : VectorH 3 2, h1Inclusion (vectorLower 3 1 w₁) = z.re ∧
      h1Inclusion (vectorLower 3 1 w₂) = z.im ∧
      (∀ i, (wkpBaseCoordinateCLM (vectorLpEquivZeroOrder 3
          (w.re - firstOrder D (vectorLower 3 1 w₁)) i) : ℝ^3 → ℝ) =ᵐ[volume]
        fun ξ ↦ (laplacianL2 (w₁ i) : ℝ^3 → ℝ) ξ +
          1 / 2 * (wkpBaseCoordinateCLM (w₁ i) : ℝ^3 → ℝ) ξ + 1 / 2 * driftFun (w₁ i) ξ) ∧
      ∀ i, (wkpBaseCoordinateCLM (vectorLpEquivZeroOrder 3
          (w.im - firstOrder D (vectorLower 3 1 w₂)) i) : ℝ^3 → ℝ) =ᵐ[volume]
        fun ξ ↦ (laplacianL2 (w₂ i) : ℝ^3 → ℝ) ξ +
          1 / 2 * (wkpBaseCoordinateCLM (w₂ i) : ℝ^3 → ℝ) ξ + 1 / 2 * driftFun (w₂ i) ξ := by
  obtain ⟨w₀, h₀, rfl⟩ := (mem_graph_linearizedGenerator_iff D).mp h
  obtain ⟨w₁, w₂, hw₁, hw₂, h₁, h₂⟩ := ae_eq_of_mem_graph_freeGenerator h₀
  obtain ⟨⟨v₁, hv₁, hB₁⟩, v₂, hv₂, hB₂⟩ := (mem_graph_perturbation_iff D).mp
    (mem_graph_perturbation_of_mem_graph_freeGenerator D h₀)
  have e₁ : v₁ = vectorLower 3 1 w₁ := h1Inclusion_injective (hv₁.trans hw₁.symm)
  have e₂ : v₂ = vectorLower 3 1 w₂ := h1Inclusion_injective (hv₂.trans hw₂.symm)
  refine ⟨w₁, w₂, hw₁, hw₂, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Complexification.re_add, ← e₁, hB₁, add_sub_cancel_right]
    exact h₁ i
  · rw [Complexification.im_add, ← e₂, hB₂, add_sub_cancel_right]
    exact h₂ i

/-- **The domain of `L_Ũ` lies in `D = {f ∈ H² : ξ·∇f ∈ L²}`** (p. 17): the real and the
imaginary part of every `z` in the domain of `L_Ũ` are the `L²` fields of `H²` vector fields
whose drift `ξ·∇w` is square integrable, component by component. The domain is the domain of
`L₀`, where `½ ξ·∇w = L₀ w - Δw - ½ w` is a difference of square integrable functions. -/
theorem exists_h2_memLp_driftFun_of_mem_domain_linearizedGenerator {z : Complexification L2}
    (hz : z ∈ (linearizedGenerator D).domain) :
    ∃ w₁ w₂ : VectorH 3 2, h1Inclusion (vectorLower 3 1 w₁) = z.re ∧
      h1Inclusion (vectorLower 3 1 w₂) = z.im ∧
      (∀ i, MemLp (driftFun (w₁ i)) 2 volume) ∧ ∀ i, MemLp (driftFun (w₂ i)) 2 volume := by
  rw [domain_linearizedGenerator] at hz
  obtain ⟨y, hy⟩ := LinearPMap.mem_domain_iff.mp hz
  obtain ⟨hre, him⟩ := mem_graph_generator_complexify_iff.mp hy
  obtain ⟨w₁, hw₁, h₁⟩ := memLp_driftFun_of_hasGeneratorAt (by norm_num) hre.of_conj
  obtain ⟨w₂, hw₂, h₂⟩ := memLp_driftFun_of_hasGeneratorAt (by norm_num) him.of_conj
  exact ⟨w₁, w₂, h1Inclusion_vectorLower_eq hw₁, h1Inclusion_vectorLower_eq hw₂, h₁, h₂⟩

/-- **The printed set lies in the domain of `L_Ũ`** (p. 17). If the real and the imaginary
part of `z` are the `L²` fields of `H²` vector fields whose drift `ξ·∇w` is square integrable,
component by component, then `z` is in the domain of `L_Ũ`. This is the converse of
`exists_h2_memLp_driftFun_of_mem_domain_linearizedGenerator`. -/
theorem mem_domain_linearizedGenerator_of_h2 {z : Complexification L2} {w₁ w₂ : VectorH 3 2}
    (h₁ : h1Inclusion (vectorLower 3 1 w₁) = z.re) (h₂ : h1Inclusion (vectorLower 3 1 w₂) = z.im)
    (hd₁ : ∀ i, MemLp (driftFun (w₁ i)) 2 volume) (hd₂ : ∀ i, MemLp (driftFun (w₂ i)) 2 volume) :
    z ∈ (linearizedGenerator D).domain := by
  rw [domain_linearizedGenerator]
  obtain ⟨y₁, hg₁, -⟩ := exists_hasGeneratorAt_of_memLp_driftFun (by norm_num) w₁ hd₁
  obtain ⟨y₂, hg₂, -⟩ := exists_hasGeneratorAt_of_memLp_driftFun (by norm_num) w₂ hd₂
  have e₁ := hg₁.conj (vectorLpEquivZeroOrder 3).symm
  have e₂ := hg₂.conj (vectorLpEquivZeroOrder 3).symm
  rw [← h1Inclusion_apply, h₁] at e₁
  rw [← h1Inclusion_apply, h₂] at e₂
  have hgraph : (z, Complexification.mk ((vectorLpEquivZeroOrder 3).symm y₁)
      ((vectorLpEquivZeroOrder 3).symm y₂)) ∈ freeGenerator.graph :=
    mem_graph_generator_complexify_iff.mpr ⟨e₁, e₂⟩
  exact LinearPMap.mem_domain_of_mem_graph hgraph

/-- **The domain of `L_Ũ` is `D = {f ∈ H² : ξ·∇f ∈ L²}`** (p. 17, the realization "with domain
`D`"): `z` is in the domain of `L_Ũ` if and only if its real and its imaginary part are the
`L²` fields of `H²` vector fields whose drift `ξ·∇w` is square integrable, component by
component. The paper cites this from the maximal-domain characterization of `L₀`; here both
inclusions are proved. -/
theorem mem_domain_linearizedGenerator_iff {z : Complexification L2} :
    z ∈ (linearizedGenerator D).domain ↔
      ∃ w₁ w₂ : VectorH 3 2, h1Inclusion (vectorLower 3 1 w₁) = z.re ∧
        h1Inclusion (vectorLower 3 1 w₂) = z.im ∧
        (∀ i, MemLp (driftFun (w₁ i)) 2 volume) ∧ ∀ i, MemLp (driftFun (w₂ i)) 2 volume :=
  ⟨exists_h2_memLp_driftFun_of_mem_domain_linearizedGenerator D,
    fun ⟨_, _, h₁, h₂, hd₁, hd₂⟩ ↦ mem_domain_linearizedGenerator_of_h2 D h₁ h₂ hd₁ hd₂⟩

/-- **"`ṽ ∈ D`"** (p. 17): the unstable eigenfunction of the generator `L_Ũ`, with its real
eigenvalue `μ > 0`, has real and imaginary parts that are `H²` fields with square integrable
drift `ξ·∇w`. It is in the domain of `L_Ũ`, and that domain lies in the printed set. -/
theorem exists_unstable_eigenvector_h2 :
    ∃ μ : ℝ, 0 < μ ∧ ∃ x : Complexification L2, x ≠ 0 ∧
      (x, (μ : ℂ) • x) ∈ (linearizedGenerator D).graph ∧
      ∃ w₁ w₂ : VectorH 3 2, h1Inclusion (vectorLower 3 1 w₁) = x.re ∧
        h1Inclusion (vectorLower 3 1 w₂) = x.im ∧
        (∀ i, MemLp (driftFun (w₁ i)) 2 volume) ∧ ∀ i, MemLp (driftFun (w₂ i)) 2 volume := by
  obtain ⟨μ, hμ, x, hx, hgraph⟩ := exists_unstable_eigenvector D
  exact ⟨μ, hμ, x, hx, hgraph, exists_h2_memLp_driftFun_of_mem_domain_linearizedGenerator D
    (LinearPMap.mem_domain_of_mem_graph hgraph)⟩

/-- **(1.11) with the Leray projection** (p. 4): "`Ũ_lin` solves the linearized equation
`∂_τ Ũ_lin = L_Ũ Ũ_lin` and decays at the rate `O(e^{aτ})`". For an eigenvector `z` of the
generator `L_Ũ` of p. 17 with eigenvalue `μ`, the path `Ũ_lin(τ) = e^{μτ} z` in complex `L²`
lies in the domain of `L_Ũ` with `L_Ũ Ũ_lin(τ) = e^{μτ} μ z`, this is its derivative in `τ`,
and its norm is `e^{Re μ τ} ‖z‖`. By `ae_eq_of_mem_graph_linearizedGenerator` the generator acts as
the operator (1.9) with the Leray projection, and an eigenvector with a real eigenvalue `μ > 0`
exists (`exists_unstable_eigenvector`). `deriv_exp_smul_eq_linearizedOperator` of
`Exact.SelfSimilar.Perturbation` is the pointwise statement for the differential expression without
the projection. -/
theorem hasDerivAt_exp_smul_of_mem_graph {z : Complexification L2} {μ : ℂ}
    (h : (z, μ • z) ∈ (linearizedGenerator D).graph) (τ : ℝ) :
    (Complex.exp (μ * τ) • z, Complex.exp (μ * τ) • μ • z) ∈ (linearizedGenerator D).graph ∧
      HasDerivAt (fun σ : ℝ ↦ Complex.exp (μ * σ) • z) (Complex.exp (μ * τ) • μ • z) τ ∧
      ‖Complex.exp (μ * τ) • z‖ = Real.exp (μ.re * τ) * ‖z‖ :=
  LinearPMap.hasDerivAt_exp_smul_of_mem_graph_smul h τ

end NavierStokes.Nonuniqueness.Exact

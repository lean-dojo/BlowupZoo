/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Stationary.SolenoidalDensity
import PDE.Spaces.Sobolev.Variational.Spaces.WholeSpaceL2Pairing

/-!
# Divergence-free `H¹` fields are dense in the solenoidal fields of `L²`

## Motivation

The datum of a Leray–Hopf solution (Definition 1 of Hou, Wang and Yang, arXiv:2509.25116v3,
p. 2) is a divergence-free field of `L²(ℝ³)³` and nothing more. Is every such field a limit in
`L²` of divergence-free fields of `H¹`? The weak-strong uniqueness argument needs this to see
that a weak solution takes its datum strongly.

## The idea

A field `y` of `L²(ℝⁿ)ⁿ` is called solenoidal when `∑ᵢ ∫ yᵢ ∂ᵢψ = 0` for every smooth compactly
supported `ψ` (`IsSolenoidalL2`). Each of these conditions says that `y` is orthogonal to one
fixed field, the class of `∇ψ`, so the solenoidal fields form a closed subspace. Let `N` be the
closure of the masses of the divergence-free fields of `H¹`. For a solenoidal `y` the remainder
`r = y - P_N y` is solenoidal and orthogonal to `N`. In particular `r` is orthogonal to the mass
of `curl curl (χ eₖ) = ∇∂ₖχ - Δχ eₖ` for every smooth compactly supported `χ`. The gradient part
drops out because `r` is solenoidal, and `∫ rₖ Δχ = 0` remains. With `Δχ - χ` in place of `χ`
this is `∫ rₖ (Δ² - Δ)χ = 0`, and the Fourier uniqueness theorem for `Δ² - Δ` gives `rₖ = 0`.
So `y = P_N y` lies in `N`. No mollification and no Leray projection are used.

## Main results

* `isSolenoidalL2_massCLM` (**all** `n`, all `w` in `H¹(ℝⁿ)ⁿ` with zero weak divergence): the
  mass of `w` is solenoidal.
* `inner_eq_sum_integral_mul_of_ae`, `inner_massCLM_testFieldH1_eq_sum_integral` (**all** `n`,
  all `y` in
  `L²(ℝⁿ)ⁿ`): the `L²` pairing with a field given almost everywhere by functions, and with the
  mass of a test field, is a sum of integrals.
* `isClosed_setOf_isSolenoidalL2` (**all** `n`): the solenoidal fields are a closed set of
  `L²(ℝⁿ)ⁿ`.
* `ae_eq_zero_of_integral_mul_laplacian_eq_zero_of_pos` (**all** `n ≥ 1`, all `u` in `L²(ℝⁿ)`):
  if `∫ u Δχ = 0` for every smooth compactly supported `χ`, then `u = 0` almost everywhere.
* `eq_zero_of_inner_massCLM_solenoidalTestFields` (**all** `n ≥ 1`): a solenoidal field that is
  orthogonal to the mass of every solenoidal test field is zero.
* `mem_closure_massCLM_image_of_isSolenoidalL2` (**all** `n ≥ 1`, all solenoidal `y`): `y` is in
  the `L²` closure of the masses of the divergence-free fields of `H¹`.
* `mem_closure_massCLM_image_span_solenoidalTestFields` (**all** `n ≥ 1`, all solenoidal `y`):
  `y` is in the `L²` closure of the masses of the finite sums of solenoidal test fields.

## Relations

`mem_topologicalClosure_span_solenoidalTestFields` is the density statement in `H¹`. This module
is its `L²` twin. It uses `testFieldH1`, `solenoidalTestFields` and `curlCurlField` from the
module of that statement, with `divergenceCLM_testFieldH1` and
`sum_integral_base_mul_partialDeriv_eq_zero`. Pairings are read as integrals by
`SobolevSpace.GraphSpace.inner_eq_integral_mul_of_ae`. The uniqueness step is
`HeatEquation.WholeSpace.ae_eq_zero_of_integral_mul_biharmonic_sub_laplacian`. For `n ≥ 2` the
statement of `ae_eq_zero_of_integral_mul_laplacian_eq_zero_of_pos` is
`LaplacianEquation.ae_eq_zero_of_integral_mul_laplacian_eq_zero`, which is proved by another
route. The last density theorem combines the `L²` statement with the `H¹` statement. Used by
`NavierStokes.WeakStrong.mem_closure_massCLM_image_solenoidal`, for the weak-strong uniqueness
theorem.

## What stays open

`IncompressibleFlow.l2Solenoidal` is the same space for classes of fields with values in `ℝⁿ`.
The link between it and `IsSolenoidalL2` is not proved here. On a domain with a boundary the
closure of the divergence-free fields with zero boundary values is smaller than the space of
fields with zero distributional divergence, because the normal component has to vanish at the
boundary. That case is not covered.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace Laplacian
open scoped ENNReal NNReal Sobolev ContDiff SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Stationary

set_option linter.missingDocs true

variable {n : ℕ}

local notation "H" => PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))
local notation "M" => PiLp 2 (fun _ : Fin n ↦ DerivLp n 2 univ)

/-- A field `y` of `L²(ℝⁿ)ⁿ` is divergence free in distributions: `∑ᵢ ∫ yᵢ ∂ᵢψ = 0` for every
smooth compactly supported function `ψ`. -/
def IsSolenoidalL2 (y : M) : Prop :=
  ∀ ψ : ℝ^n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∑ i, ∫ x, (y i : ℝ^n → ℝ) x * PDE.partialDeriv i ψ x = 0

/-- The mass of a divergence-free field of `H¹(ℝⁿ)ⁿ` is solenoidal in `L²`: if the weak
divergence of `w` is zero, then `∑ᵢ ∫ wᵢ ∂ᵢψ = 0` for every smooth compactly supported `ψ`.
This is `sum_integral_base_mul_partialDeriv_eq_zero`, read on the mass coordinates. -/
theorem isSolenoidalL2_massCLM {w : H} (hw : divergenceCLM w = 0) :
    IsSolenoidalL2 (massCLM w) := by
  intro ψ hψ hc
  exact sum_integral_base_mul_partialDeriv_eq_zero w hw hψ hc

/-- **The `L²` pairing of two fields as a sum of integrals.** If the components of a field `G`
of `L²(ℝⁿ)ⁿ` are given almost everywhere by functions `g i`, then `⟪y, G⟫ = ∑ᵢ ∫ yᵢ gᵢ` for
every `y` in `L²(ℝⁿ)ⁿ`. -/
theorem inner_eq_sum_integral_mul_of_ae (y G : M) {g : Fin n → ℝ^n → ℝ}
    (hG : ∀ i, (G i : ℝ^n → ℝ) =ᵐ[volume] g i) :
    inner ℝ y G = ∑ i, ∫ x, (y i : ℝ^n → ℝ) x * g i x := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦
    inner_eq_integral_mul_of_ae Filter.EventuallyEq.rfl (hG i)

/-- The `L²` pairing with the mass of a smooth compactly supported field `φ` is
`∑ᵢ ∫ yᵢ φᵢ`, for every `y` in `L²(ℝⁿ)ⁿ`. -/
theorem inner_massCLM_testFieldH1_eq_sum_integral (y : M) {φ : ℝ^n → ℝ^n}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    inner ℝ y (massCLM (testFieldH1 φ hφ hc)) = ∑ i, ∫ x, (y i : ℝ^n → ℝ) x * φ x i := by
  have hbase : ∀ i, (massCLM (testFieldH1 φ hφ hc) i : ℝ^n → ℝ) =ᵐ[volume] fun x ↦ φ x i :=
    fun i ↦ testFieldH1_base_ae hφ hc i
  exact inner_eq_sum_integral_mul_of_ae y _ hbase

/-- **The gradient pairing is an inner product.** For a smooth compactly supported `ψ` there is
a field `G` of `L²(ℝⁿ)ⁿ`, the class of `∇ψ`, with `⟪y, G⟫ = ∑ᵢ ∫ yᵢ ∂ᵢψ` for every `y` in
`L²(ℝⁿ)ⁿ`. So each condition in `IsSolenoidalL2` is the vanishing of a continuous linear
functional. -/
theorem exists_inner_eq_sum_integral_mul_partialDeriv {ψ : ℝ^n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    ∃ G : M, ∀ y : M,
      inner ℝ y G = ∑ i, ∫ x, (y i : ℝ^n → ℝ) x * PDE.partialDeriv i ψ x := by
  have hcont : ∀ i : Fin n, Continuous (fun x ↦ PDE.partialDeriv i ψ x) := fun i ↦
    (PDE.contDiff_top_partialDeriv (i := i) hψ).continuous
  have hsupp : ∀ i : Fin n, HasCompactSupport (fun x ↦ PDE.partialDeriv i ψ x) := fun i ↦
    hc.partialDeriv i
  refine ⟨WithLp.toLp 2 fun i ↦ toLpOfContCompact (n := n) (p := 2) (Ω := univ)
    (fun x ↦ PDE.partialDeriv i ψ x) (hcont i) (hsupp i), fun y ↦ ?_⟩
  refine inner_eq_sum_integral_mul_of_ae y _ (g := fun i x ↦ PDE.partialDeriv i ψ x)
    fun i ↦ ?_
  have hG := toLpOfContCompact_coeFn (n := n) (p := 2) (Ω := univ) (hcont i) (hsupp i)
  simp only [domainMeasure, Measure.restrict_univ] at hG
  exact hG

/-- The difference of two solenoidal fields of `L²(ℝⁿ)ⁿ` is solenoidal. -/
theorem IsSolenoidalL2.sub {y z : M} (hy : IsSolenoidalL2 y) (hz : IsSolenoidalL2 z) :
    IsSolenoidalL2 (y - z) := by
  intro ψ hψ hc
  obtain ⟨G, hG⟩ := exists_inner_eq_sum_integral_mul_partialDeriv hψ hc
  rw [← hG (y - z), inner_sub_left, hG y, hG z, hy ψ hψ hc, hz ψ hψ hc, sub_zero]

/-- **The solenoidal fields are closed in `L²`.** The set of all `y` in `L²(ℝⁿ)ⁿ` with
`∑ᵢ ∫ yᵢ ∂ᵢψ = 0` for every smooth compactly supported `ψ` is closed, because each condition is
the vanishing of the inner product with a fixed field
(`exists_inner_eq_sum_integral_mul_partialDeriv`). -/
theorem isClosed_setOf_isSolenoidalL2 : IsClosed {y : M | IsSolenoidalL2 y} := by
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  change IsSolenoidalL2 y
  intro ψ hψ hc
  obtain ⟨G, hG⟩ := exists_inner_eq_sum_integral_mul_partialDeriv hψ hc
  have hclosed : IsClosed {z : M | inner ℝ z G = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : {z : M | IsSolenoidalL2 z} ⊆ {z : M | inner ℝ z G = 0} :=
    fun z (hz : IsSolenoidalL2 z) ↦ (hG z).trans (hz ψ hψ hc)
  have hyG : inner ℝ y G = 0 := closure_minimal hsub hclosed hy
  exact (hG y).symm.trans hyG

/-- **A solenoidal `L²` field against `curl curl (χ eₖ)`.** For a solenoidal `y` in `L²(ℝⁿ)ⁿ`
and a smooth compactly supported `χ`, the pairing of `y` with the mass of the test field
`curl curl (χ eₖ) = ∇∂ₖχ - Δχ eₖ` is `-∫ yₖ Δχ`. The gradient part gives no contribution. -/
theorem inner_massCLM_testFieldH1_curlCurlField {y : M} (hy : IsSolenoidalL2 y)
    {χ : ℝ^n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (k : Fin n) :
    inner ℝ y (massCLM (testFieldH1 (curlCurlField χ k) (contDiff_curlCurlField hχ k)
      (hasCompactSupport_curlCurlField hc k))) =
      -∫ x, (y k : ℝ^n → ℝ) x * PDE.laplacian χ x := by
  rw [inner_massCLM_testFieldH1_eq_sum_integral]
  have hkχ : ContDiff ℝ ∞ (fun z ↦ PDE.partialDeriv k χ z) := PDE.contDiff_top_partialDeriv hχ
  have hkc : HasCompactSupport (fun z ↦ PDE.partialDeriv k χ z) := hc.partialDeriv k
  -- an `L²` function times a continuous compactly supported function is integrable
  have hint : ∀ (i : Fin n) (g : ℝ^n → ℝ), Continuous g → HasCompactSupport g →
      Integrable (fun x ↦ (y i : ℝ^n → ℝ) x * g x) volume := by
    intro i g hg hgc
    have h1 : MemLp (y i : ℝ^n → ℝ) 2 volume := by
      simpa [domainMeasure] using Lp.memLp (y i)
    exact h1.integrable_mul (q := 2) (hg.memLp_of_hasCompactSupport hgc)
  have hint1 : ∀ i : Fin n, Integrable (fun x ↦ (y i : ℝ^n → ℝ) x *
      PDE.partialDeriv i (fun z ↦ PDE.partialDeriv k χ z) x) volume := fun i ↦
    hint i _ (PDE.contDiff_top_partialDeriv (i := i) hkχ).continuous (hkc.partialDeriv i)
  have hint2 : ∀ i : Fin n, Integrable (fun x ↦ (y i : ℝ^n → ℝ) x *
      (if i = k then PDE.laplacian χ x else 0)) volume := by
    intro i
    split_ifs
    · exact hint i _ (PDE.contDiff_laplacian_coord hχ).continuous
        (hasCompactSupport_laplacian_coord hc)
    · simp
  simp only [curlCurlField_apply, mul_sub]
  rw [Finset.sum_congr rfl fun i _ ↦ integral_sub (hint1 i) (hint2 i), Finset.sum_sub_distrib,
    hy _ hkχ hkc, zero_sub]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik]) (by simp)]
  simp only [ite_true]

/-- A solenoidal `y` in `L²(ℝⁿ)ⁿ` that is orthogonal to the mass of every solenoidal test field
satisfies `∫ yₖ Δχ = 0` for every component `k` and every smooth compactly supported `χ`. Here
`Δ` is the coordinate Laplacian `PDE.laplacian`. -/
theorem integral_mul_laplacian_eq_zero_of_inner_massCLM {y : M} (hy : IsSolenoidalL2 y)
    (horth : ∀ v ∈ solenoidalTestFields n, inner ℝ y (massCLM v) = 0) (k : Fin n)
    {χ : ℝ^n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∫ x, (y k : ℝ^n → ℝ) x * PDE.laplacian χ x = 0 := by
  have h := horth _ ⟨curlCurlField χ k, contDiff_curlCurlField hχ k,
    hasCompactSupport_curlCurlField hc k, divergence_curlCurlField hχ k, rfl⟩
  rw [inner_massCLM_testFieldH1_curlCurlField hy hχ hc k] at h
  exact neg_eq_zero.mp h

/-- **Square-integrable weakly harmonic functions vanish, in every dimension `n ≥ 1`.** If `u`
is in `L²(ℝⁿ)` and `∫ u Δχ = 0` for every smooth compactly supported `χ`, with the coordinate
Laplacian `PDE.laplacian`, then `u = 0` almost everywhere. The hypothesis is used for the test
function `Δχ - χ`, which gives `∫ u (Δ² - Δ)χ = 0`, and the conclusion is
`HeatEquation.WholeSpace.ae_eq_zero_of_integral_mul_biharmonic_sub_laplacian`. For `n ≥ 2`
this statement is `LaplacianEquation.ae_eq_zero_of_integral_mul_laplacian_eq_zero`. -/
theorem ae_eq_zero_of_integral_mul_laplacian_eq_zero_of_pos (hn : 0 < n) {u : ℝ^n → ℝ}
    (hu : MemLp u 2 volume)
    (h : ∀ χ : ℝ^n → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ x, u x * PDE.laplacian χ x = 0) :
    u =ᵐ[volume] 0 := by
  refine HeatEquation.WholeSpace.ae_eq_zero_of_integral_mul_biharmonic_sub_laplacian hn hu
    fun χ hχ hc ↦ ?_
  have hΔχ : ContDiff ℝ ∞ (fun z ↦ PDE.laplacian χ z) := PDE.contDiff_laplacian_coord hχ
  have hχ' : ContDiff ℝ ∞ (fun z ↦ PDE.laplacian χ z - χ z) := hΔχ.sub hχ
  have hc' : HasCompactSupport (fun z ↦ PDE.laplacian χ z - χ z) :=
    (hasCompactSupport_laplacian_coord hc).sub hc
  have h0 := h _ hχ' hc'
  rw [← h0]
  apply integral_congr_ae
  filter_upwards with x
  have hΔ : (fun z ↦ PDE.laplacian χ z) = Δ χ := by
    funext z
    exact (hχ.contDiffAt.of_le (by simp)).coordinate_laplacian_eq_laplacian
  have hΔΔ : PDE.laplacian (Δ χ) x = Δ (Δ χ) x :=
    ((hχ.laplacian (by simp) : ContDiff ℝ ∞ (Δ χ)).contDiffAt.of_le
      (by simp)).coordinate_laplacian_eq_laplacian
  rw [laplacian_sub_coord hΔχ hχ x, hΔ, hΔΔ,
    show PDE.laplacian χ x = Δ χ x from congrFun hΔ x]

/-- **A solenoidal `L²` field orthogonal to the masses of all solenoidal test fields is zero.**
Let `n ≥ 1`, let `y` in `L²(ℝⁿ)ⁿ` be solenoidal and let `⟪y, massCLM v⟫ = 0` for every smooth
compactly supported divergence-free field `v`. Then `y = 0`. Each component of `y` is weakly
harmonic (`integral_mul_laplacian_eq_zero_of_inner_massCLM`) and square integrable. -/
theorem eq_zero_of_inner_massCLM_solenoidalTestFields (hn : 0 < n) (y : M)
    (hy : IsSolenoidalL2 y)
    (horth : ∀ v ∈ solenoidalTestFields n, inner ℝ y (massCLM v) = 0) : y = 0 := by
  ext k : 1
  rw [PiLp.zero_apply]
  have hu : MemLp (y k : ℝ^n → ℝ) 2 volume := by
    simpa [domainMeasure] using Lp.memLp (y k)
  have hzero := ae_eq_zero_of_integral_mul_laplacian_eq_zero_of_pos hn hu fun _ hχ hc ↦
    integral_mul_laplacian_eq_zero_of_inner_massCLM hy horth k hχ hc
  apply Lp.ext
  have h0 := Lp.coeFn_zero ℝ 2 (domainMeasure n univ)
  simp only [domainMeasure, Measure.restrict_univ] at h0 ⊢
  filter_upwards [hzero, h0] with x h1 h2
  exact h1.trans h2.symm

/-- **Divergence-free `H¹` fields are dense in the solenoidal fields of `L²`.** Let `n ≥ 1` and
let `y` in `L²(ℝⁿ)ⁿ` satisfy `∑ᵢ ∫ yᵢ ∂ᵢψ = 0` for every smooth compactly supported `ψ`. Then
`y` is in the closure, in `L²(ℝⁿ)ⁿ`, of the masses `massCLM w` of the fields `w` of `H¹(ℝⁿ)ⁿ`
with zero weak divergence. This is what makes a divergence-free datum in `L²` reachable by
divergence-free fields of the energy space.

Proof: the closure `N` of these masses is a closed subspace of solenoidal fields. The remainder
`y - P_N y` is solenoidal and orthogonal to `N`, so it is zero by
`eq_zero_of_inner_massCLM_solenoidalTestFields`. -/
theorem mem_closure_massCLM_image_of_isSolenoidalL2 (hn : 0 < n) {y : M}
    (hy : IsSolenoidalL2 y) :
    y ∈ closure (massCLM '' {w : H | divergenceCLM w = 0}) := by
  -- `N` is the closure of the masses of the divergence-free `H¹` fields, as a subspace
  set N : Submodule ℝ M := ((LinearMap.ker (divergenceCLM (n := n)).toLinearMap).map
    (massCLM (n := n)).toLinearMap).topologicalClosure with hN
  have hNsol : ∀ z ∈ N, IsSolenoidalL2 z := by
    have hsub : (N : Set M) ⊆ {z : M | IsSolenoidalL2 z} := by
      rw [hN, Submodule.topologicalClosure_coe]
      refine closure_minimal ?_ isClosed_setOf_isSolenoidalL2
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
      exact isSolenoidalL2_massCLM (w := w) (LinearMap.mem_ker.mp hw)
    exact fun z hz ↦ hsub hz
  have : CompleteSpace N := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hrorth : y - N.starProjection y ∈ Nᗮ := N.sub_starProjection_mem_orthogonal y
  have hrsol : IsSolenoidalL2 (y - N.starProjection y) :=
    hy.sub (hNsol _ (N.starProjection_apply_mem y))
  have hr0 : y - N.starProjection y = 0 := by
    refine eq_zero_of_inner_massCLM_solenoidalTestFields hn _ hrsol fun v hv ↦ ?_
    obtain ⟨φ, hφ, hc, hdiv, rfl⟩ := hv
    have hker : testFieldH1 φ hφ hc ∈ LinearMap.ker (divergenceCLM (n := n)).toLinearMap :=
      LinearMap.mem_ker.mpr (divergenceCLM_testFieldH1 hφ hc hdiv)
    have hvN : massCLM (testFieldH1 φ hφ hc) ∈ N :=
      Submodule.le_topologicalClosure _
        (Submodule.mem_map_of_mem (f := (massCLM (n := n)).toLinearMap) hker)
    exact (Submodule.mem_orthogonal' N _).mp hrorth _ hvN
  have hyN : y ∈ N := by
    rw [sub_eq_zero.mp hr0]
    exact N.starProjection_apply_mem y
  have hNcl : (N : Set M) ⊆ closure (massCLM '' {w : H | divergenceCLM w = 0}) := by
    rw [hN, Submodule.topologicalClosure_coe]
    refine closure_mono ?_
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
    exact ⟨w, LinearMap.mem_ker.mp hw, rfl⟩
  exact hNcl hyN

/-- **Solenoidal test fields are dense in the solenoidal fields of `L²`.** Let `n ≥ 1` and let
`y` in `L²(ℝⁿ)ⁿ` be solenoidal. Then `y` is in the closure, in `L²(ℝⁿ)ⁿ`, of the masses of the
finite linear combinations of smooth compactly supported divergence-free fields.

Proof: `mem_closure_massCLM_image_of_isSolenoidalL2` gives divergence-free fields of `H¹` close
to `y` in `L²`, and `mem_topologicalClosure_span_solenoidalTestFields` approximates each of them
in `H¹`. The mass map is continuous from `H¹` to `L²`. -/
theorem mem_closure_massCLM_image_span_solenoidalTestFields (hn : 0 < n) {y : M}
    (hy : IsSolenoidalL2 y) :
    y ∈ closure (massCLM '' (Submodule.span ℝ (solenoidalTestFields n) : Set H)) := by
  have hsub : massCLM '' {w : H | divergenceCLM w = 0} ⊆
      closure (massCLM '' (Submodule.span ℝ (solenoidalTestFields n) : Set H)) := by
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w ∈ closure (Submodule.span ℝ (solenoidalTestFields n) : Set H) := by
      rw [← Submodule.topologicalClosure_coe]
      exact mem_topologicalClosure_span_solenoidalTestFields hn w hw
    exact image_closure_subset_closure_image (massCLM (n := n)).continuous ⟨w, hw', rfl⟩
  exact closure_minimal hsub isClosed_closure
    (mem_closure_massCLM_image_of_isSolenoidalL2 hn hy)

end NavierStokes.Stationary

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Leray.Domain
public import NavierStokes.Nonuniqueness.Exact.Leray.Generator
public import NavierStokes.Nonuniqueness.Exact.Leray.RieszSplitting
public import PDE.Fluid.Incompressible.LerayProjection.Heat
public import PDE.Analysis.Evolution.Semigroup.Complex.PointSpectrum
public import PDE.Analysis.Evolution.Semigroup.Intertwining

/-!
# The unstable subspaces lie in `L²_σ`

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, p. 17:

> We use the complex `L²_σ` realization of `L_Ũ` […] We proceed as in the proof of Theorem 4.1
> in [32] to decompose into stable and unstable subspaces `L²_σ = X_s ⊕_j X_j` via the Riesz
> projection `P_{λ_j} : L²_σ → X_j`.

## Motivation

`Exact.Leray.Spectrum` and `Exact.Leray.RieszSplitting` realize `L_Ũ` on all of complex vector `L²`,
not on the divergence-free fields `L²_σ`. Do the unstable subspaces `X_j` of that realization
consist of divergence-free fields, so that the decomposition restricts to `L²_σ`?

## The idea

Let `Π` be the Leray projection and `Q = 1 - Π`. The perturbation `B = -Π(…)` has values in the
range of `Π`, and `Π` commutes with the free evolution. So `Q` maps the graph of
`L_Ũ = L₀ + B` into the graph of `L₀`: `Q L_Ũ z = L₀ Q z`. If `z` is a generalized eigenvector
of `L_Ũ` for `μ`, then `Q z` is a generalized eigenvector of `L₀` for `μ`. But `L₀` has no
eigenvalue with real part above `-1/4`, because `‖e^{tL₀}‖ ≤ e^{-t/4}`. So `Q z = 0` by
induction on the order.

## Main results

All for **all** unstable profiles `D` of PDEAtlas.

* `lerayProjection`: `Π` on complex vector `L²`, a projection that commutes with the free
  evolution.
* `eq_zero_of_mem_graph_freeGenerator_smul`: `L₀` has no eigenvalue `μ` with `Re μ > -1/4`.
* `mem_graph_freeGenerator_of_mem_graph_linearizedGenerator`: `Q L_Ũ z = L₀ Q z`.
* `lerayProjection_of_mem_genEigenspace` (all `μ` with `Re μ > -1/4`, all orders):
  generalized eigenvectors of `L_Ũ` are in the range of `Π`.
* `lerayProjection_unstableProjection` (all eigenvalues `λ_j` with positive real part):
  `X_j ⊆ L²_σ`.
* `lerayProjection_of_mem_graph_linearizedGenerator`, `solenoidalGenerator`,
  `mem_domain_solenoidalGenerator_iff`, `lerayProjection_solenoidalGenerator`: the realization
  of `L_Ũ` on `L²_σ`. Its domain is the printed `D = {f ∈ H² ∩ L²_σ : ξ·∇f ∈ L²}`, and it maps
  into `L²_σ`.
* `lerayProjection_stableProjection`: `P_s` maps `L²_σ` into itself. With
  `eq_stableProjection_add_sum` this gives `L²_σ = (X_s ∩ L²_σ) ⊕ ⊕_j X_j`.
* `one_sub_lerayProjection_stableProjection`: `Q P_s g = Q g`, so `P_s g` is not divergence
  free when `g` is not.
* `one_sub_lerayProjection_linearizedSemigroup`: `Q e^{tL_Ũ} = e^{tL₀} Q` for all `t ≥ 0`.
* `lerayProjection_linearizedSemigroup`: the evolution `e^{tL_Ũ}` maps `L²_σ` into itself.

## Readings

* `L²_σ` is the range of the Leray projection on complex vector `L²`: the fields `z` with
  `Π z = z`. The Leray projection is PDEAtlas's `leraySobolev 3 0` on the real and on the
  imaginary part.

## Relations

Uses `mem_graph_linearizedGenerator_iff` (`L_Ũ = L₀ + B`), `range_unstableProjection`,
`IsComplexLinear.map_mem_graph_of_commute`, `IsComplexLinear.apply_eq_exp_smul_of_mem_graph_smul`,
`StronglyContinuousSemigroup.apply_eq_of_map_hasGeneratorAt` (staged for PDEAtlas) and
PDEAtlas's `leraySobolev_vectorSelfsimilarHeat`, `leraySobolev_idempotent`.

## What stays open

The spectrum of the part of `L_Ũ` in `L²_σ` (`solenoidalGenerator`), and that this part
generates the restriction of the evolution to `L²_σ`. The paper's `X_s` is
`X_s ∩ L²_σ`. By `one_sub_lerayProjection_stableProjection`, `P_s g` is divergence free only
if `g` is; that some `g ∈ L²` is not divergence free, so that `X_s` is larger than
`X_s ∩ L²_σ`, is not proved here.
-/

@[expose] public noncomputable section

open MeasureTheory PDE.Analysis PDE.Analysis.Complexification PDE.Analysis.Evolution
open PDE.Analysis.Evolution.StronglyContinuousSemigroup HeatEquation.WholeSpace
open NavierStokes.Selfsimilar SobolevSpace SobolevSpace.GraphSpace IncompressibleFlow
open scoped NNReal Sobolev

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

variable (D : Nonuniqueness.UnstableProfile)

/-- Real vector `L²(ℝ³; ℝ³)` as a Hilbert space. -/
local notation "L2" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-! ### The Leray projection on complex `L²` -/

/-- The Leray projection on real vector `L²`: PDEAtlas's `leraySobolev 3 0`, moved to `L²`. -/
def realLeray : L2 →L[ℝ] L2 :=
  ((vectorLpEquivZeroOrder 3).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    leraySobolev 3 0) ∘L (vectorLpEquivZeroOrder 3).toContinuousLinearEquiv.toContinuousLinearMap

/-- The real Leray projection, applied. -/
theorem realLeray_apply (x : L2) :
    realLeray x = (vectorLpEquivZeroOrder 3).symm (leraySobolev 3 0 (vectorLpEquivZeroOrder 3 x)) :=
  rfl

/-- **The Leray projection `Π` on complex vector `L²`.** It acts on the real and on the
imaginary part. Its range is `L²_σ`. -/
def lerayProjection :=
  Complexification.complexify realLeray

/-- `Π` is a projection. -/
theorem isIdempotentElem_lerayProjection : IsIdempotentElem lerayProjection := by
  have h : realLeray * realLeray = realLeray := ContinuousLinearMap.ext fun x ↦ by
    change realLeray (realLeray x) = realLeray x
    rw [realLeray_apply, realLeray_apply, LinearIsometryEquiv.apply_symm_apply,
      leraySobolev_idempotent]
  rw [IsIdempotentElem, lerayProjection, ← complexify_mul, h]

/-- `Π` commutes with the free evolution. -/
theorem commute_lerayProjection_freeSemigroup (t : ℝ≥0) :
    Commute lerayProjection (isComplexLinear_freeSemigroup.clm t) := by
  have h : isComplexLinear_freeSemigroup.clm t = Complexification.complexify
      (((vectorSelfsimilarHeatSemigroup 3 0).conj (vectorLpEquivZeroOrder 3).symm) t) := rfl
  rw [h, lerayProjection, commute_complexify_iff]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change realLeray (((vectorSelfsimilarHeatSemigroup 3 0).conj (vectorLpEquivZeroOrder 3).symm)
    t x) = ((vectorSelfsimilarHeatSemigroup 3 0).conj (vectorLpEquivZeroOrder 3).symm) t
      (realLeray x)
  rw [realLeray_apply, realLeray_apply, conj_apply, conj_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.apply_symm_apply, vectorSelfsimilarHeatSemigroup_apply,
    vectorSelfsimilarHeatSemigroup_apply, leraySobolev_vectorSelfsimilarHeat]

/-- The first-order operator `B` has values in the range of the Leray projection. -/
theorem realLeray_firstOrder (v : VectorH 3 1) : realLeray (firstOrder D v) = firstOrder D v := by
  simp [realLeray_apply, firstOrder, leraySobolev_idempotent]

/-- **`Π B (1 - L₀)⁻¹ = B (1 - L₀)⁻¹`**: the values of `B` are in `L²_σ`. -/
theorem lerayProjection_perturbationResolvent (z : Complexification L2) :
    lerayProjection (perturbationResolvent D z) = perturbationResolvent D z :=
  Complexification.ext (realLeray_firstOrder D _) (realLeray_firstOrder D _)

/-! ### `L₀` has no eigenvalue with real part above `-1/4` -/

/-- **`L₀` has no eigenvalue `μ` with `Re μ > -1/4`.** If `L₀ z = μ z`, then
`e^{tL₀} z = e^{μt} z`, and `‖e^{tL₀}‖ ≤ e^{-t/4}`. -/
theorem eq_zero_of_mem_graph_freeGenerator_smul {z : Complexification L2} {μ : ℂ}
    (h : (z, μ • z) ∈ freeGenerator.graph) (hμ : -(1 / 4 : ℝ) < μ.re) : z = 0 := by
  by_contra hz
  have h1 := isComplexLinear_freeSemigroup.apply_eq_exp_smul_of_mem_graph_smul h 1
  have h2 : ‖freeSemigroup 1 z‖ ≤ Real.exp (-(1 / 4)) * ‖z‖ := by
    refine ((freeSemigroup 1).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    simpa using norm_freeSemigroup_le 1
  rw [h1, norm_smul, Complex.norm_exp] at h2
  have h3 := Real.exp_le_exp.mp (le_of_mul_le_mul_right h2 (norm_pos_iff.mpr hz))
  have h4 : (μ * (((1 : ℝ≥0) : ℝ) : ℂ)).re = μ.re := by simp
  rw [h4] at h3
  linarith

/-! ### Generalized eigenvectors are divergence free -/

/-- **`Q L_Ũ z = L₀ Q z` with `Q = 1 - Π`.** If `L_Ũ z = y`, then `Q z` is in the domain of
`L₀` and `L₀ Q z = Q y`: `Q` commutes with `L₀` and annihilates the values of `B`. -/
theorem mem_graph_freeGenerator_of_mem_graph_linearizedGenerator {z y : Complexification L2}
    (h : (z, y) ∈ (linearizedGenerator D).graph) :
    ((1 - lerayProjection) z, (1 - lerayProjection) y) ∈ freeGenerator.graph := by
  obtain ⟨w₀, h₀, rfl⟩ := (mem_graph_linearizedGenerator_iff D).mp h
  have hQ : ∀ t, Commute (1 - lerayProjection) (isComplexLinear_freeSemigroup.clm t) :=
    fun t ↦ (Commute.one_left _).sub_left (commute_lerayProjection_freeSemigroup t)
  have h1 := isComplexLinear_freeSemigroup.map_mem_graph_of_commute hQ h₀
  have h2 : (1 - lerayProjection) (w₀ + perturbationResolvent D (z - w₀)) =
      (1 - lerayProjection) w₀ := by
    change (w₀ + perturbationResolvent D (z - w₀)) -
      lerayProjection (w₀ + perturbationResolvent D (z - w₀)) = w₀ - lerayProjection w₀
    rw [_root_.map_add, lerayProjection_perturbationResolvent]
    abel
  rw [h2]
  exact h1

/-- **Generalized eigenvectors of `L_Ũ` for `Re μ > -1/4` are divergence free.** If
`(L_Ũ - μ)^k z = 0` with `Re μ > -1/4`, then `Π z = z`. By induction on `k`: `Q z` is a
generalized eigenvector of `L₀` of the same order, and `L₀` has no eigenvalue there. -/
theorem lerayProjection_of_mem_genEigenspace {μ : ℂ} (hμ : -(1 / 4 : ℝ) < μ.re) (k : ℕ)
    {z : Complexification L2} (hz : z ∈ (linearizedGenerator D).genEigenspace μ k) :
    lerayProjection z = z := by
  induction k generalizing z with
  | zero =>
    rw [LinearPMap.genEigenspace_zero, Submodule.mem_bot] at hz
    rw [hz, _root_.map_zero]
  | succ k ih =>
    obtain ⟨y, hzy, hy⟩ := LinearPMap.mem_genEigenspace_succ.mp hz
    have h1 := mem_graph_freeGenerator_of_mem_graph_linearizedGenerator D hzy
    have h4 : (1 - lerayProjection) (y - μ • z) = 0 := by
      change (y - μ • z) - lerayProjection (y - μ • z) = 0
      rw [ih hy, sub_self]
    rw [_root_.map_sub, _root_.map_smul, sub_eq_zero] at h4
    rw [h4] at h1
    have h5 : z - lerayProjection z = 0 := eq_zero_of_mem_graph_freeGenerator_smul h1 hμ
    exact (sub_eq_zero.mp h5).symm

/-- **Eigenfunctions of `L_Ũ` with `Re μ > -1/4` are divergence free**: they lie in `L²_σ`. -/
theorem lerayProjection_of_mem_graph_smul {z : Complexification L2} {μ : ℂ}
    (h : (z, μ • z) ∈ (linearizedGenerator D).graph) (hμ : -(1 / 4 : ℝ) < μ.re) :
    lerayProjection z = z :=
  lerayProjection_of_mem_genEigenspace D hμ 1 (LinearPMap.mem_genEigenspace_one.mpr h)

/-! ### The decomposition of `L²_σ` -/

/-- **`X_j ⊆ L²_σ`** (p. 17, "`P_{λ_j} : L²_σ → X_j`"). For every eigenvalue `λ_j` with positive
real part, the range of the Riesz projection consists of divergence-free fields. -/
theorem lerayProjection_unstableProjection {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D)
    (f : Complexification L2) :
    lerayProjection (unstableProjection D μ f) = unstableProjection D μ f := by
  have hre := (mem_unstableEigenvalues.mp hμ).2
  have hmem : unstableProjection D μ f ∈
      LinearMap.range (unstableProjection D μ).toLinearMap := ⟨f, rfl⟩
  rw [range_unstableProjection hμ] at hmem
  exact lerayProjection_of_mem_genEigenspace D (by linarith) _ hmem

/-- **`P_s` maps `L²_σ` into itself** (p. 17, "`L²_σ = X_s ⊕_j X_j`"). With
`eq_stableProjection_add_sum`, a divergence-free `f` is the sum of its divergence-free
components `P_s f ∈ X_s` and `P_{λ_j} f ∈ X_j`. -/
theorem lerayProjection_stableProjection {f : Complexification L2}
    (hf : lerayProjection f = f) :
    lerayProjection (stableProjection D f) = stableProjection D f := by
  have hs : stableProjection D f =
      f - ∑ μ ∈ unstableEigenvalues D, unstableProjection D μ f :=
    eq_sub_of_add_eq (eq_stableProjection_add_sum D f).symm
  rw [hs, _root_.map_sub, map_sum, hf]
  congr 1
  exact Finset.sum_congr rfl fun μ hμ ↦ lerayProjection_unstableProjection D hμ f

/-- **`Q P_s = Q` with `Q = 1 - Π`**: the stable projection does not change the part of a field
outside `L²_σ`, because every `X_j` lies in `L²_σ`. So `P_s g` is divergence free only if `g`
is: if some `g` has `Π g ≠ g`, the stable subspace of the realization on all of `L²` is larger
than the paper's. That such a `g` exists (a gradient field) is not proved here. -/
theorem one_sub_lerayProjection_stableProjection (g : Complexification L2) :
    (1 - lerayProjection) (stableProjection D g) = (1 - lerayProjection) g := by
  have hs : stableProjection D g =
      g - ∑ μ ∈ unstableEigenvalues D, unstableProjection D μ g :=
    eq_sub_of_add_eq (eq_stableProjection_add_sum D g).symm
  have hsum : (1 - lerayProjection) (∑ μ ∈ unstableEigenvalues D, unstableProjection D μ g) =
      0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    change unstableProjection D μ g - lerayProjection (unstableProjection D μ g) = 0
    rw [lerayProjection_unstableProjection D hμ g, sub_self]
  rw [hs, _root_.map_sub, hsum, sub_zero]

/-! ### The evolution on `L²_σ` -/

/-- **`Q e^{tL_Ũ} = e^{tL₀} Q` with `Q = 1 - Π`**, for all `t ≥ 0`. The part of the linearized
evolution outside `L²_σ` is the free evolution: `Q` maps the graph of `L_Ũ` into the graph of
`L₀`, and such an operator intertwines the semigroups. -/
theorem one_sub_lerayProjection_linearizedSemigroup (t : ℝ≥0) (z : Complexification L2) :
    (1 - lerayProjection) (linearizedSemigroup D t z) =
      freeSemigroup t ((1 - lerayProjection) z) :=
  apply_eq_of_map_hasGeneratorAt ((1 - lerayProjection).restrictScalars ℝ)
    (fun _ _ h ↦ isComplexLinear_freeSemigroup.mem_graph_generator_iff.mp
      (mem_graph_freeGenerator_of_mem_graph_linearizedGenerator D
        ((isComplexLinear_linearizedSemigroup D).mem_graph_generator_iff.mpr h))) t z

/-- **The evolution `e^{tL_Ũ}` maps `L²_σ` into itself** (p. 17, "the complex `L²_σ`
realization of `L_Ũ`"): if `Π z = z`, then `Π e^{tL_Ũ} z = e^{tL_Ũ} z` for all `t ≥ 0`. -/
theorem lerayProjection_linearizedSemigroup (t : ℝ≥0) {z : Complexification L2}
    (hz : lerayProjection z = z) :
    lerayProjection (linearizedSemigroup D t z) = linearizedSemigroup D t z := by
  have h := one_sub_lerayProjection_linearizedSemigroup D t z
  have hz' : (1 - lerayProjection) z = 0 := by
    change z - lerayProjection z = 0
    rw [hz, sub_self]
  rw [hz', _root_.map_zero] at h
  have h' : linearizedSemigroup D t z - lerayProjection (linearizedSemigroup D t z) = 0 := h
  exact (sub_eq_zero.mp h').symm

/-! ### The realization on `L²_σ` -/

/-- **`L_Ũ` maps `L²_σ` into `L²_σ`**: if `L_Ũ z = y` and `Π z = z`, then `Π y = y`. The
difference quotients `(e^{hL_Ũ} z - z) / h` are divergence free, and so is their limit. -/
theorem lerayProjection_of_mem_graph_linearizedGenerator {z y : Complexification L2}
    (h : (z, y) ∈ (linearizedGenerator D).graph) (hz : lerayProjection z = z) :
    lerayProjection y = y := by
  have hgen : (linearizedSemigroup D).HasGeneratorAt z y :=
    (isComplexLinear_linearizedSemigroup D).mem_graph_generator_iff.mp h
  have hP := (lerayProjection.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hgen
  have heq : HasDerivWithinAt ((linearizedSemigroup D).realOrbit z) (lerayProjection y)
      (Set.Ici 0) 0 :=
    hP.congr (fun s _ ↦ (lerayProjection_linearizedSemigroup D s.toNNReal hz).symm)
      (lerayProjection_linearizedSemigroup D (0 : ℝ).toNNReal hz).symm
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ heq hgen

/-- **The realization of `L_Ũ` on `L²_σ`** (p. 17, "the complex `L²_σ` realization of `L_Ũ`
with domain `D`"): the restriction of `L_Ũ` to the divergence-free fields of its domain. Its
domain is the printed set `D` (`mem_domain_solenoidalGenerator_iff`), and it maps into `L²_σ`
(`lerayProjection_solenoidalGenerator`). -/
def solenoidalGenerator : Complexification L2 →ₗ.[ℂ] Complexification L2 :=
  (linearizedGenerator D).domRestrict (LinearMap.ker (1 - lerayProjection).toLinearMap)

/-- **The domain of the `L²_σ` realization is the printed `D = {f ∈ H² ∩ L²_σ : ξ·∇f ∈ L²}`**
(p. 17): `z` is in the domain if and only if `Π z = z` and the real and the imaginary part of
`z` are the `L²` fields of `H²` vector fields with square integrable drift `ξ·∇w`, component
by component. -/
theorem mem_domain_solenoidalGenerator_iff {z : Complexification L2} :
    z ∈ (solenoidalGenerator D).domain ↔ lerayProjection z = z ∧
      ∃ w₁ w₂ : VectorH 3 2, h1Inclusion (vectorLower 3 1 w₁) = z.re ∧
        h1Inclusion (vectorLower 3 1 w₂) = z.im ∧
        (∀ i, MemLp (driftFun (w₁ i)) 2 volume) ∧ ∀ i, MemLp (driftFun (w₂ i)) 2 volume := by
  have hker : z ∈ LinearMap.ker (1 - lerayProjection).toLinearMap ↔ lerayProjection z = z := by
    rw [LinearMap.mem_ker]
    change z - lerayProjection z = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
  rw [solenoidalGenerator, LinearPMap.domRestrict_domain, Submodule.mem_inf, hker,
    mem_domain_linearizedGenerator_iff]

/-- **The `L²_σ` realization maps into `L²_σ`**: `Π (L_Ũ z) = L_Ũ z` for every `z` of its
domain `D`. -/
theorem lerayProjection_solenoidalGenerator (z : (solenoidalGenerator D).domain) :
    lerayProjection (solenoidalGenerator D z) = solenoidalGenerator D z := by
  have hz : (z : Complexification L2) ∈ LinearMap.ker (1 - lerayProjection).toLinearMap ⊓
      (linearizedGenerator D).domain := z.2
  rw [Submodule.mem_inf] at hz
  have hP : lerayProjection (z : Complexification L2) = z := by
    have h := hz.1
    rw [LinearMap.mem_ker] at h
    change (z : Complexification L2) - lerayProjection (z : Complexification L2) = 0 at h
    exact (sub_eq_zero.mp h).symm
  have hval : solenoidalGenerator D z = linearizedGenerator D ⟨z, hz.2⟩ :=
    LinearPMap.domRestrict_apply rfl
  rw [hval]
  exact lerayProjection_of_mem_graph_linearizedGenerator D
    ((linearizedGenerator D).mem_graph ⟨z, hz.2⟩) hP

end NavierStokes.Nonuniqueness.Exact

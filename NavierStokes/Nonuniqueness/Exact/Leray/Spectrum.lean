/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.ProfileCoefficients
public import PDE.Fluid.NavierStokes.Selfsimilar.ProfileEigen
public import PDE.Analysis.Evolution.Semigroup.Complex.Complexify
public import PDE.Analysis.Evolution.Semigroup.Complex.EssentialGrowth

/-!
# The spectrum of the linearized operator above `-1/4`: `ω_ess(L_Ũ) ≤ -1/4`

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, "Decomposition via
Riesz projection", pp. 17-18:

> We use the complex `L²_σ` realization of `L_Ũ` […]. Write `L_Ũ = L₀ + B`. […] The Duhamel
> formula and the integrability of this bound at `s = 0` show that `e^{tL_Ũ} - e^{tL₀}` is
> compact for every `t > 0`. Since `‖e^{tL₀}‖_{L²→L²} ≤ e^{-t/4}`, the essential semigroup
> growth bound satisfies `ω_ess(L_Ũ) ≤ -1/4`. […] Lemma 4.2 of [1] then yields the
> finite-dimensional unstable decomposition and the stable semigroup estimate (2.29). […]
> For every eigenvalue `λ_j` with a positive real part, we define
> `P_{λ_j} = (2πi)⁻¹ ∮_{Γ_j} (λ - L_Ũ)⁻¹ dλ` […]. Here, each `X_j` is finite dimensional […].
> We remark that by Theorem 2, we have at least one unstable eigenmode with eigenvalue `λ_j`.

## Motivation

Why does the linearization at the profile have only finitely many unstable modes, and why is
there at least one? The fixed point of Section 2.2 treats each unstable mode by hand and needs
decay on everything else, so both facts are used.

## The idea

The free evolution `e^{tL₀}`, `L₀ = Δ + ½(1 + ξ·∇)`, decays on `L²` like `e^{-t/4}` with
constant one: the dilation gains `e^{-3t/4}`, the prefactor loses `e^{t/2}`, and the heat flow
is a contraction. The evolution `e^{tL_Ũ}` differs from it at time one by a compact operator,
because the coefficients `Ũ` and `∇Ũ` of `B` vanish at infinity. So `e^{L_Ũ}` is within
`e^{-1/4}` of a compact operator, which says that the essential growth bound is at most `-1/4`.
Above the essential growth bound the spectrum of a generator consists of finitely many
eigenvalues with finite-rank Riesz projections, and the evolution decays on the complement of
their ranges. The eigenvalue `μ = -λ̃ > 0` of Theorem 2 is one of them: its eigenfunction is an
eigenvector of the evolution, hence of the generator.

## Main results

* `linearizedSemigroup`, `freeSemigroup`: `e^{tL_Ũ}` and `e^{tL₀}` on complex vector `L²`.
* `norm_freeSemigroup_le` (**all** `t ≥ 0`): `‖e^{tL₀}‖ ≤ e^{-t/4}`, with constant one.
* `isCompactOperator_clm_one_sub` (**all** unstable profiles): `e^{L_Ũ} - e^{L₀}` is compact.
* `essGrowthBound_le` (**all**): `ω_ess(L_Ũ) ≤ -1/4`.
* `essGrowthBound_neg` (**all**): the form `ω_ess(L_Ũ) < 0` that the spectral theory takes.
* `exists_unstable_eigenvector` (**all**): "at least one unstable eigenmode".

## Readings

* The realization is on the complexification of all of vector `L²(ℝ³)`, where PDEAtlas's
  profile evolution acts after the identification of the Sobolev space of order zero with
  `L²`. `L²_σ`, the range of the Leray projection, is an invariant subspace of it that contains
  the unstable subspaces (`Exact.Leray.Solenoidal`).
* Compactness of `e^{tL_Ũ} - e^{tL₀}` is used at `t = 1` only, which is enough for the essential
  growth bound: `‖e^{L_Ũ}‖_ess ≤ ‖e^{L₀}‖ ≤ e^{-1/4}`.
* The profile is PDEAtlas's `UnstableProfile`. Its field `A_axisymmetric` is not used.

## Relations

Uses `StronglyContinuousSemigroup.complexify` and the essential growth bound (staged for
PDEAtlas), PDEAtlas's
`UnstableProfile.isCompactOperator_profileSemigroup_sub` and
`UnstableProfile.exists_profileSemigroup_eigenvector`, and the constant-one bound
`norm_vectorSelfsimilarHeatSemigroup_le`. `Exact.Leray.RieszSplitting` uses `essGrowthBound_neg` and
`exists_unstable_eigenvector` for the decomposition `X_s ⊕ ⊕_j X_j` and the bounds (2.29). The
existing proof of this level splits the same evolution with one real spectral projection of the
time-one map (`UnstableProfile.dichotomy`).

## What stays open

The generator is `L₀ + B` with the domain of `L₀` (`Exact.Leray.Generator`); that this domain is
`{f ∈ H² : ξ·∇f ∈ L²}` is `mem_domain_linearizedGenerator_iff` (`Exact/Leray/Domain.lean`).
Compactness of `B e^{sL₀}` and of the difference at every
`t > 0`, by the paper's argument, is in `Exact.Leray.Compactness`.
-/

@[expose] public noncomputable section

open PDE.Analysis PDE.Analysis.Complexification PDE.Analysis.Evolution PDE.Analysis.Spectral
open PDE.Analysis.Evolution.StronglyContinuousSemigroup HeatEquation.WholeSpace
open NavierStokes.Selfsimilar SobolevSpace SobolevSpace.GraphSpace
open scoped NNReal Sobolev

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

variable (D : Nonuniqueness.UnstableProfile)

/-- Real vector `L²(ℝ³; ℝ³)` as a Hilbert space. -/
local notation "L2" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-- **The linearized evolution `e^{tL_Ũ}` on complex `L²`**: PDEAtlas's profile evolution on
vector `L²(ℝ³)`, with the coefficients `Ũ` and `∇Ũ` of the profile, moved to the Hilbert space
`L²(ℝ³; ℝ³)` and complexified. -/
def linearizedSemigroup : StronglyContinuousSemigroup (Complexification L2) :=
  ((profileSemigroup0 D.transportCoefficients D.stretchingCoefficients
    (D.profileCoefficientBounds 0)).conj (vectorLpEquivZeroOrder 3).symm).complexify

/-- **The free evolution `e^{tL₀}` on complex `L²`**, `L₀ = Δ + ½(1 + ξ·∇)`. -/
def freeSemigroup : StronglyContinuousSemigroup (Complexification L2) :=
  ((vectorSelfsimilarHeatSemigroup 3 0).conj (vectorLpEquivZeroOrder 3).symm).complexify

/-- The linearized evolution is complex linear. -/
theorem isComplexLinear_linearizedSemigroup : (linearizedSemigroup D).IsComplexLinear :=
  isComplexLinear_complexify _

/-- The free evolution is complex linear. -/
theorem isComplexLinear_freeSemigroup : freeSemigroup.IsComplexLinear :=
  isComplexLinear_complexify _

/-- **The operator `L_Ũ` of the complex realization** (p. 17): the generator of the linearized
evolution, a closed operator on complex `L²` with its natural domain. It is a partial linear
map `Complexification L2 →ₗ.[ℂ] Complexification L2`.

The type is left to the generator: written out here, it would name the module structure of
complex `L²` by another instance path than the general spectral theory does, and the unifier
is slow to identify the two under norms and applications. -/
def linearizedGenerator :=
  (isComplexLinear_linearizedSemigroup D).generator

/-- **"`‖e^{tL₀}‖_{L²→L²} ≤ e^{-t/4}`"** (p. 17), with constant one. -/
theorem norm_freeSemigroup_le (t : ℝ≥0) : ‖freeSemigroup t‖ ≤ Real.exp (-(t / 4)) := by
  rw [freeSemigroup, norm_complexify_apply, norm_conj_apply]
  refine (norm_vectorSelfsimilarHeatSemigroup_le t).trans_eq ?_
  congr 1
  push_cast
  ring

/-- **`e^{L_Ũ} - e^{L₀}` is compact** (p. 17, at time one): the complexification of PDEAtlas's
compactness of the profile evolution against the free one. -/
theorem isCompactOperator_clm_one_sub :
    IsCompactOperator ((isComplexLinear_linearizedSemigroup D).clm 1 -
      isComplexLinear_freeSemigroup.clm 1) := by
  have h : (isComplexLinear_linearizedSemigroup D).clm 1 - isComplexLinear_freeSemigroup.clm 1 =
      Complexification.complexify
        ((vectorLpEquivZeroOrder 3).symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
          (profileSemigroup0 D.transportCoefficients D.stretchingCoefficients
            (D.profileCoefficientBounds 0) 1 - vectorSelfsimilarHeatSemigroup 3 0 1)) := by
    rw [map_sub, complexify_sub]
    rfl
  rw [h]
  exact isCompactOperator_complexify
    ((D.isCompactOperator_profileSemigroup_sub
      (D.profileCoefficientBounds 0)).conjContinuousAlgEquiv _)

/-- **"The essential semigroup growth bound satisfies `ω_ess(L_Ũ) ≤ -1/4`"** (p. 17). At time
one the evolution is a compact perturbation of the free one, whose norm is at most `e^{-1/4}`.
So `‖e^{L_Ũ}‖_ess ≤ e^{-1/4} < e^ω` for every `ω > -1/4`. -/
theorem essGrowthBound_le :
    (isComplexLinear_linearizedSemigroup D).essGrowthBound ≤ ((-(1 / 4) : ℝ) : EReal) := by
  by_contra hlt
  obtain ⟨ω, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp hlt)
  have hω : -(1 / 4) < ω := EReal.coe_lt_coe_iff.mp h1
  refine lt_irrefl _ (h2.trans ((isComplexLinear_linearizedSemigroup D).essGrowthBound_lt_iff.mpr
    ⟨1, one_pos, ?_⟩))
  calc essNorm ((isComplexLinear_linearizedSemigroup D).clm 1)
      = essNorm (isComplexLinear_freeSemigroup.clm 1) :=
        essNorm_eq_of_isCompactOperator_sub (isCompactOperator_clm_one_sub D)
    _ ≤ ‖isComplexLinear_freeSemigroup.clm 1‖ := essNorm_le_norm _
    _ = ‖freeSemigroup 1‖ := isComplexLinear_freeSemigroup.norm_clm 1
    _ ≤ Real.exp (-(((1 : ℝ≥0) : ℝ) / 4)) := norm_freeSemigroup_le 1
    _ < Real.exp (ω * ((1 : ℝ≥0) : ℝ)) := Real.exp_lt_exp.mpr (by
        rw [NNReal.coe_one]
        linarith)

/-- The essential growth bound of `L_Ũ` is negative, the hypothesis of the unstable
decomposition. -/
theorem essGrowthBound_neg : (isComplexLinear_linearizedSemigroup D).essGrowthBound < 0 :=
  (essGrowthBound_le D).trans_lt (by exact_mod_cast (by norm_num : (-(1 / 4) : ℝ) < 0))

/-- **"By Theorem 2, we have at least one unstable eigenmode"** (p. 18). The weak eigenfunction
of the profile gives an eigenvector of the generator of `e^{tL_Ũ}` with a real eigenvalue
`μ > 0`, the `-λ̃` of (1.12). -/
theorem exists_unstable_eigenvector :
    ∃ μ : ℝ, 0 < μ ∧ ∃ x : Complexification L2, x ≠ 0 ∧
      (x, (μ : ℂ) • x) ∈ (linearizedGenerator D).graph := by
  obtain ⟨μ, hμ, u, hu, -, h⟩ :=
    D.exists_profileSemigroup_eigenvector (D.profileCoefficientBounds 0)
  refine ⟨μ, hμ, ofReal ((vectorLpEquivZeroOrder 3).symm u), fun h0 ↦ hu ?_,
    mem_graph_generator_complexify (conj_apply_eq_exp_smul _ h)⟩
  exact (vectorLpEquivZeroOrder 3).symm.injective
    ((ofReal_injective (h0.trans ofReal_zero.symm)).trans (_root_.map_zero _).symm)

end NavierStokes.Nonuniqueness.Exact

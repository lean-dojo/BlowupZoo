/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Leray.Spectrum
public import PDE.Analysis.Evolution.Semigroup.Complex.SpectralGroup
public import PDE.Analysis.Spectral.RieszProjection.Conjugation

/-!
# The splitting `X_s ⊕ ⊕_j X_j` by Riesz projections, and the bounds (2.29)

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, "Decomposition via
Riesz projection", pp. 17-18:

> We proceed as in the proof of Theorem 4.1 in [32] to decompose into stable and unstable
> subspaces `L²_σ = X_s ⊕_j X_j` via the Riesz projection `P_{λ_j} : L²_σ → X_j`. For every
> eigenvalue `λ_j` with a positive real part, we define
> `P_{λ_j} = (2πi)⁻¹ ∮_{Γ_j} (λ - L_Ũ)⁻¹ dλ`, where `Γ_j` is a suitable contour containing `λ_j`
> but no other spectral values. Here, each `X_j` is finite dimensional, and we define
> `P_s = I - ∑_j P_{λ_j}`. Finally, we denote `A_j = L_Ũ|X_j` and `A_s = L_Ũ|X_s`. Using Jordan
> block computation, we have the following estimates for any `δ > 0` by [24]:
>
> `e^{Re(λ_j)τ - δ|τ|} ‖f‖ ≲ ‖e^{τA_j} f‖ ≲ e^{Re(λ_j)τ + δ|τ|} ‖f‖` for `f ∈ X_j` and all `τ`,
> `‖e^{τA_s} f‖ ≲ e^{δτ} ‖f‖` for `f ∈ X_s`, `τ > 0`. (2.29)
>
> […] Every finite-dimensional unstable eigenspace `X_j` is the kernel of `(A_j - λ_j)^{k_j}`
> for some finite `k_j`. […] We recall `p = 4` and fix
> `δ = ½ min{(p-3)/(2p), min_j Re(λ_j)} > 0`.

## Motivation

The fixed point of Section 2.2 prescribes one datum for each unstable mode and integrates the
stable part from `-∞`. Which objects are the modes, the projections and the flows on them, and
which bounds do the flows satisfy? The existing proof of this level answers with one real
spectral projection of the time-one map. Here are the objects of the paper.

## The idea

The essential growth bound of `L_Ũ` is negative (`essGrowthBound_neg`). The unstable
decomposition of a semigroup with negative essential growth bound
(`IsComplexLinear.exists_unstable_decomposition`) then gives everything at once: the spectrum
in `Re z > 0` is a finite set of eigenvalues, small circles around them surround no other
spectral value, the Riesz projections on these circles have finite rank, and the semigroup
grows at most like `e^{δt}` off their ranges. On the range of one projection the semigroup is
the group `e^{μτ} exp(τN) P` with `N` nilpotent, which is a polynomial in `τ` times `e^{μτ}`:
that is the Jordan block computation, and it gives both bounds of the first line of (2.29).

`L_Ũ` is the complexification of a real operator, so its spectrum is symmetric about the real
axis and conjugation carries `P_λ` to `P_{conj λ}`. The stable projection is therefore real.

## Main results

All for **all** unstable profiles `D` of PDEAtlas.

* `IsUnstableContour`, `exists_isUnstableContour`: what the paper asks of the `λ_j` and the
  contours `Γ_j`, and that such a system exists.
* `unstableEigenvalues`, `contourRadius`, `unstableProjection`, `stableProjection`,
  `unstableFlow`: the `λ_j`, the radius of the circles `Γ_j`, `P_{λ_j}`, `P_s`, and
  `e^{τA_j} P_{λ_j}` for every real `τ`.
* `mem_unstableEigenvalues`: the `λ_j` are the spectral values with positive real part.
  `exists_eigenvector`: each is an eigenvalue. `exists_real_mem_unstableEigenvalues`,
  `exists_real_eigenvector_mem`: one of them is real ("at least one unstable eigenmode"), with
  an eigenvector in its `X_j`.
* `rieszProjection_eq_unstableProjection`: every circle around `λ_j` that surrounds no other
  spectral value gives the same projection.
* `isIdempotentElem_unstableProjection`, `unstableProjection_mul_of_ne`,
  `isIdempotentElem_stableProjection`, `stableProjection_mul_unstableProjection`,
  `unstableProjection_mul_stableProjection`, `eq_stableProjection_add_sum`,
  `eq_of_eq_add_sum`: the direct sum `X_s ⊕ ⊕_j X_j`, existence and uniqueness of the
  components.
* `finiteDimensional_range_unstableProjection`, `range_unstableProjection`: `X_j` is finite
  dimensional and equals `ker (L_Ũ - λ_j)^{k_j}` with `k_j = dim X_j`.
* `clm_mul_unstableProjection`, `unstableFlow_add`: `e^{tL_Ũ} P_{λ_j} = e^{tA_j} P_{λ_j}` for
  `t ≥ 0`, and the group law.
* `exists_norm_unstableFlow_bounds`, `exists_norm_stable_le`: (2.29), both lines, for every `δ > 0`.
* `conj_mem_unstableEigenvalues`, `conjOp_unstableProjection`, `conjOp_stableProjection`: the
  conjugation symmetry.
* `contractionRate`, `contractionRate_pos`, `contractionRate_le`, `contractionRate_lt_re`: the
  `δ` of the contraction mapping.

## Readings

* The space is complex vector `L²(ℝ³)`, as in `Exact.Leray.Spectrum`; `L²_σ` is an invariant
  subspace, the projections map it into itself, and each `X_j` lies in it
  (`Exact.Leray.Solenoidal`).
* `Γ_j` is the circle of radius `contourRadius D` around `λ_j`, one radius for all `j`.
* `e^{τA_s} f` for `f ∈ X_s` is `e^{τL_Ũ} f`. The bound holds for `τ ≥ 0`.
* "The Riesz projections are bounded by their resolvent-contour definitions": they are bounded
  operators by their type.
* Eigenvalues on the imaginary axis, if any, are in the stable part. That is why the stable
  bound is for every `δ > 0` and not for `δ = 0`.

## Relations

Instantiates `IsComplexLinear.exists_unstable_decomposition`,
`LinearPMap.exists_norm_rieszGroup_le`, `LinearPMap.exists_le_norm_rieszGroup_apply`,
`IsComplexLinear.clm_mul_rieszProjection`,
`LinearPMap.range_rieszProjection_resolvent_eq_genEigenspace` and
`Complexification.conjOp_rieszProjection_resolvent` (all staged for PDEAtlas) at
`linearizedGenerator D`.

## What stays open

(2.31) and `X_j ⊂ H^σ` for every `σ ≥ 0` are in `Exact.Leray.Smoothing`, with a `C^∞` representative
of the elements of `X_j` (`exists_contDiff_ae_eq_of_unstableProjection_eq`). The link
to the real projection of the existing proof (`UnstableProfile.dichotomy`), which PDEAtlas builds
as the spectral projection of the time-one map outside a circle of radius `e^η`: its
complexification should be the sum of the `P_{λ_j}` with `Re λ_j > η`, on `H³`. Neither this nor
that these are all the `λ_j` is proved.
-/

@[expose] public noncomputable section

open Metric PDE.Analysis PDE.Analysis.Complexification PDE.Analysis.Evolution
open PDE.Analysis.Spectral PDE.Analysis.Evolution.StronglyContinuousSemigroup
open SobolevSpace SobolevSpace.GraphSpace
open scoped NNReal Sobolev ComplexConjugate

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

variable (D : Nonuniqueness.UnstableProfile)

/-- Real vector `L²(ℝ³; ℝ³)` as a Hilbert space. -/
local notation "L2" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-! ### The eigenvalues, the contours and the projections -/

/-- **The unstable eigenvalues and their contours.** `Λ` is the set of spectral values of `L_Ũ`
with positive real part, and the circles of radius `r` around its points are contours as the
paper asks: each surrounds one eigenvalue and no other spectral value, the discs are disjoint,
the Riesz projections have finite rank, and the evolution grows at most like `e^{δt}` off their
ranges, for every `δ > 0`. -/
structure IsUnstableContour (Λ : Finset ℂ) (r : ℝ) : Prop where
  /-- The radius is positive. -/
  radius_pos : 0 < r
  /-- `Λ` is the spectrum in the open right half-plane. -/
  mem_iff : ∀ z : ℂ, z ∈ Λ ↔ z ∈ (linearizedGenerator D).spectrum ∧ 0 < z.re
  /-- The closed disc around a point of `Λ` contains no other spectral value. -/
  isolated : ∀ μ ∈ Λ, closedBall μ r \ {μ} ⊆ (linearizedGenerator D).boundedResolventSet
  /-- The closed discs are disjoint. -/
  disjoint : ∀ μ ∈ Λ, ∀ ν ∈ Λ, μ ≠ ν → Disjoint (closedBall μ r) (closedBall ν r)
  /-- Every point of `Λ` is an eigenvalue. -/
  eigenvector : ∀ μ ∈ Λ, ∃ x, x ≠ 0 ∧ (x, μ • x) ∈ (linearizedGenerator D).graph
  /-- The Riesz projections have finite rank. -/
  finiteDimensional : ∀ μ ∈ Λ, FiniteDimensional ℂ (LinearMap.range
    (rieszProjection (linearizedGenerator D).resolvent μ r).toLinearMap)
  /-- Off the ranges of the projections the evolution grows at most like `e^{δt}`. -/
  stable : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ t : ℝ≥0,
    ‖(isComplexLinear_linearizedSemigroup D).clm t *
      (1 - ∑ μ ∈ Λ, rieszProjection (linearizedGenerator D).resolvent μ r)‖ ≤
      C * Real.exp (δ * t)

/-- **The unstable decomposition of `L_Ũ` exists** (p. 17, "Lemma 4.2 of [1] then yields the
finite-dimensional unstable decomposition"): the general theorem for a semigroup with negative
essential growth bound, at `ω_ess(L_Ũ) ≤ -1/4`. -/
theorem exists_isUnstableContour : ∃ (Λ : Finset ℂ) (r : ℝ), IsUnstableContour D Λ r := by
  obtain ⟨Λ, r, h1, h2, h3, h4, h5, h6, h7⟩ :=
    (isComplexLinear_linearizedSemigroup D).exists_unstable_decomposition (essGrowthBound_neg D)
  exact ⟨Λ, r, h1, h2, h3, h4, h5, h6, h7⟩

/-- **The eigenvalues `λ_j` with positive real part**, as a finite set. -/
def unstableEigenvalues : Finset ℂ :=
  (exists_isUnstableContour D).choose

/-- The radius of the circles `Γ_j` around the `λ_j`. -/
def contourRadius : ℝ :=
  (exists_isUnstableContour D).choose_spec.choose

/-- The `λ_j` and the circles `Γ_j` have the properties of the unstable decomposition. -/
theorem isUnstableContour : IsUnstableContour D (unstableEigenvalues D) (contourRadius D) :=
  (exists_isUnstableContour D).choose_spec.choose_spec

/-! The three operators below are bounded complex-linear operators on complex `L²`,
`Complexification L2 →L[ℂ] Complexification L2`. Their types are left to the general
definitions, for the reason given at `linearizedGenerator`. -/

/-- **The Riesz projection `P_{λ_j} = (2πi)⁻¹ ∮_{Γ_j} (λ - L_Ũ)⁻¹ dλ`**, a bounded operator on
complex `L²`. -/
def unstableProjection (μ : ℂ) :=
  rieszProjection (linearizedGenerator D).resolvent μ (contourRadius D)

/-- **The stable projection `P_s = I - ∑_j P_{λ_j}`**, a bounded operator on complex `L²`. -/
def stableProjection :=
  1 - ∑ μ ∈ unstableEigenvalues D, unstableProjection D μ

/-- **The flow `e^{τA_j} P_{λ_j}` on `X_j`, for every real `τ`**: the bounded operator
`e^{λ_j τ} exp(τN) P_{λ_j}` on complex `L²`, with `N = (L_Ũ - λ_j) P_{λ_j}`. -/
def unstableFlow (μ : ℂ) (τ : ℝ) :=
  (linearizedGenerator D).rieszGroup μ (contourRadius D) τ

/-! To pass between these names and the general objects, rewrite with the three equations
below. Unfolding a definition instead brings in its own copy of the proof that `2 ≥ 2` in the
exponent of `L²`, and the unifier is slow to see through that under a norm. -/

/-- `P_{λ_j}` is the Riesz projection of `L_Ũ` on the circle `Γ_j`. -/
theorem unstableProjection_eq (μ : ℂ) : unstableProjection D μ =
    rieszProjection (linearizedGenerator D).resolvent μ (contourRadius D) :=
  rfl

/-- `P_s = I - ∑_j P_{λ_j}`. -/
theorem stableProjection_eq : stableProjection D =
    1 - ∑ μ ∈ unstableEigenvalues D, unstableProjection D μ :=
  rfl

/-- The flow on `X_j` is the group of the Riesz projection. -/
theorem unstableFlow_eq (μ : ℂ) (τ : ℝ) : unstableFlow D μ τ =
    (linearizedGenerator D).rieszGroup μ (contourRadius D) τ :=
  rfl

/-- The radius of the contours is positive. -/
theorem contourRadius_pos : 0 < contourRadius D :=
  (isUnstableContour D).radius_pos

variable {D} in
/-- **The `λ_j` are the spectral values of `L_Ũ` with positive real part.** -/
theorem mem_unstableEigenvalues {z : ℂ} :
    z ∈ unstableEigenvalues D ↔ z ∈ (linearizedGenerator D).spectrum ∧ 0 < z.re :=
  (isUnstableContour D).mem_iff z

variable {D}

/-- "`Γ_j` is a suitable contour containing `λ_j` but no other spectral values": the closed
disc inside `Γ_j` meets the spectrum only in `λ_j`. -/
theorem closedBall_diff_subset_resolventSet {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) :
    closedBall μ (contourRadius D) \ {μ} ⊆ (linearizedGenerator D).boundedResolventSet :=
  (isUnstableContour D).isolated μ hμ

/-- The contour `Γ_j` lies in the resolvent set. -/
theorem sphere_subset_resolventSet {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) :
    sphere μ (contourRadius D) ⊆ (linearizedGenerator D).boundedResolventSet := fun _ hz ↦
  closedBall_diff_subset_resolventSet hμ
    ⟨sphere_subset_closedBall hz, ne_of_mem_sphere hz (contourRadius_pos D).ne'⟩

/-- The discs inside the contours of two different eigenvalues are disjoint. -/
theorem disjoint_closedBall {μ ν : ℂ} (hμ : μ ∈ unstableEigenvalues D)
    (hν : ν ∈ unstableEigenvalues D) (h : μ ≠ ν) :
    Disjoint (closedBall μ (contourRadius D)) (closedBall ν (contourRadius D)) :=
  (isUnstableContour D).disjoint μ hμ ν hν h

/-- Every `λ_j` is an eigenvalue of `L_Ũ`. -/
theorem exists_eigenvector {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) :
    ∃ x, x ≠ 0 ∧ (x, μ • x) ∈ (linearizedGenerator D).graph :=
  (isUnstableContour D).eigenvector μ hμ

/-- **Every `X_j` is nonzero**: for every eigenvalue `λ_j` with positive real part there is a
nonzero eigenvector `x` with `P_{λ_j} x = x`. So the bounds (2.29) on `X_j` are not empty. -/
theorem exists_eigenvector_mem {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) :
    ∃ x : Complexification L2, x ≠ 0 ∧ unstableProjection D μ x = x ∧
      (x, μ • x) ∈ (linearizedGenerator D).graph := by
  obtain ⟨x, hx, hgraph⟩ := exists_eigenvector hμ
  refine ⟨x, hx, ?_, hgraph⟩
  rw [unstableProjection_eq]
  exact LinearPMap.rieszProjection_resolvent_apply_eq_self_of_mem_graph_smul
    (contourRadius_pos D).le (sphere_subset_resolventSet hμ)
    (mem_ball_self (contourRadius_pos D)) hgraph

/-- **"Each `X_j` is finite dimensional"** (p. 18). -/
theorem finiteDimensional_range_unstableProjection {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) :
    FiniteDimensional ℂ (LinearMap.range (unstableProjection D μ).toLinearMap) :=
  (isUnstableContour D).finiteDimensional μ hμ

variable (D)

/-- The stable part of the evolution grows at most like `e^{δt}`, in operator norm. -/
theorem exists_norm_clm_mul_stableProjection_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ t : ℝ≥0, ‖(isComplexLinear_linearizedSemigroup D).clm t * stableProjection D‖ ≤
      C * Real.exp (δ * t) :=
  (isUnstableContour D).stable δ hδ

/-- **"By Theorem 2, we have at least one unstable eigenmode with eigenvalue `λ_j`"** (p. 18):
one of the `λ_j` is real, the `-λ̃` of (1.12). -/
theorem exists_real_mem_unstableEigenvalues :
    ∃ μ : ℝ, 0 < μ ∧ (μ : ℂ) ∈ unstableEigenvalues D := by
  obtain ⟨μ, hμ, x, hx, hgraph⟩ := exists_unstable_eigenvector D
  exact ⟨μ, hμ, mem_unstableEigenvalues.mpr
    ⟨LinearPMap.mem_spectrum_of_mem_graph_smul hgraph hx, by simpa using hμ⟩⟩

/-- **The unstable eigenfunction of Theorem 2 lies in its `X_j`**: for the real eigenvalue
`μ = -λ̃ > 0` there is a nonzero eigenvector `x` with `P_μ x = x`. This is the eigenspace from
which the existing proof takes its data. -/
theorem exists_real_eigenvector_mem :
    ∃ μ : ℝ, 0 < μ ∧ (μ : ℂ) ∈ unstableEigenvalues D ∧ ∃ x : Complexification L2, x ≠ 0 ∧
      unstableProjection D μ x = x ∧ (x, (μ : ℂ) • x) ∈ (linearizedGenerator D).graph := by
  obtain ⟨μ, hμ, x, hx, hgraph⟩ := exists_unstable_eigenvector D
  have hmem : (μ : ℂ) ∈ unstableEigenvalues D := mem_unstableEigenvalues.mpr
    ⟨LinearPMap.mem_spectrum_of_mem_graph_smul hgraph hx, by simpa using hμ⟩
  refine ⟨μ, hμ, hmem, x, hx, ?_, hgraph⟩
  rw [unstableProjection_eq]
  exact LinearPMap.rieszProjection_resolvent_apply_eq_self_of_mem_graph_smul
    (contourRadius_pos D).le (sphere_subset_resolventSet hmem)
    (mem_ball_self (contourRadius_pos D)) hgraph

/-- There is at least one unstable eigenvalue. -/
theorem unstableEigenvalues_nonempty : (unstableEigenvalues D).Nonempty :=
  let ⟨μ, _, h⟩ := exists_real_mem_unstableEigenvalues D
  ⟨μ, h⟩

variable {D}

/-- **The projection does not depend on the contour**: every circle around `λ_j` whose closed
disc contains no other spectral value gives `P_{λ_j}`. -/
theorem rieszProjection_eq_unstableProjection {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) {r : ℝ}
    (hr : 0 < r) (hiso : closedBall μ r \ {μ} ⊆ (linearizedGenerator D).boundedResolventSet) :
    rieszProjection (linearizedGenerator D).resolvent μ r = unstableProjection D μ := by
  have hne : ∀ {ρ : ℝ} {z : ℂ}, 0 < ρ → z ∉ ball μ ρ → z ≠ μ := fun hρ hz h ↦
    hz (h ▸ mem_ball_self hρ)
  rcases le_total r (contourRadius D) with hle | hle
  · exact (rieszProjection_eq_of_annulus LinearPMap.isPseudoResolventOn_resolvent
      LinearPMap.isOpen_resolventSet hr hle fun z hz ↦
        closedBall_diff_subset_resolventSet hμ ⟨hz.1, hne hr hz.2⟩).symm
  · exact rieszProjection_eq_of_annulus LinearPMap.isPseudoResolventOn_resolvent
      LinearPMap.isOpen_resolventSet (contourRadius_pos D) hle fun z hz ↦
        hiso ⟨hz.1, hne (contourRadius_pos D) hz.2⟩

/-! ### The direct sum -/

/-- `P_{λ_j}` is a projection. -/
theorem isIdempotentElem_unstableProjection {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) :
    IsIdempotentElem (unstableProjection D μ) :=
  LinearPMap.isIdempotentElem_rieszProjection_resolvent (contourRadius_pos D)
    (sphere_subset_resolventSet hμ)

/-- The projections of two different eigenvalues annihilate each other. -/
theorem unstableProjection_mul_of_ne {μ ν : ℂ} (hμ : μ ∈ unstableEigenvalues D)
    (hν : ν ∈ unstableEigenvalues D) (h : μ ≠ ν) :
    unstableProjection D μ * unstableProjection D ν = 0 :=
  LinearPMap.rieszProjection_resolvent_mul_of_disjoint (contourRadius_pos D).le
    (contourRadius_pos D).le (sphere_subset_resolventSet hμ) (sphere_subset_resolventSet hν)
    (disjoint_closedBall hμ hν h)

/-- `(∑_j P_{λ_j}) P_{λ_k} = P_{λ_k}`. -/
theorem sum_unstableProjection_mul {ν : ℂ} (hν : ν ∈ unstableEigenvalues D) :
    (∑ μ ∈ unstableEigenvalues D, unstableProjection D μ) * unstableProjection D ν =
      unstableProjection D ν := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem ν hν fun μ hμ hne ↦
    unstableProjection_mul_of_ne hμ hν hne]
  exact (isIdempotentElem_unstableProjection hν).eq

/-- `P_{λ_k} (∑_j P_{λ_j}) = P_{λ_k}`. -/
theorem unstableProjection_mul_sum {ν : ℂ} (hν : ν ∈ unstableEigenvalues D) :
    unstableProjection D ν * ∑ μ ∈ unstableEigenvalues D, unstableProjection D μ =
      unstableProjection D ν := by
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem ν hν fun μ hμ hne ↦
    unstableProjection_mul_of_ne hν hμ hne.symm]
  exact (isIdempotentElem_unstableProjection hν).eq

/-- `P_s P_{λ_j} = 0`. -/
theorem stableProjection_mul_unstableProjection {ν : ℂ} (hν : ν ∈ unstableEigenvalues D) :
    stableProjection D * unstableProjection D ν = 0 := by
  rw [stableProjection, sub_mul, one_mul, sum_unstableProjection_mul hν, sub_self]

/-- `P_{λ_j} P_s = 0`. -/
theorem unstableProjection_mul_stableProjection {ν : ℂ} (hν : ν ∈ unstableEigenvalues D) :
    unstableProjection D ν * stableProjection D = 0 := by
  rw [stableProjection, mul_sub, mul_one, unstableProjection_mul_sum hν, sub_self]

variable (D)

/-- `P_s` is a projection. -/
theorem isIdempotentElem_stableProjection : IsIdempotentElem (stableProjection D) := by
  have h : stableProjection D * ∑ μ ∈ unstableEigenvalues D, unstableProjection D μ = 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun μ hμ ↦ stableProjection_mul_unstableProjection hμ
  calc stableProjection D * stableProjection D
      = stableProjection D * 1 -
          stableProjection D * ∑ μ ∈ unstableEigenvalues D, unstableProjection D μ :=
        mul_sub _ _ _
    _ = stableProjection D := by rw [h, sub_zero, mul_one]

/-- `P_s + ∑_j P_{λ_j} = I`. -/
theorem stableProjection_add_sum :
    stableProjection D + ∑ μ ∈ unstableEigenvalues D, unstableProjection D μ = 1 :=
  sub_add_cancel _ _

/-- **`X_s ⊕ ⊕_j X_j`, existence**: every `f` is the sum of its components `P_s f ∈ X_s` and
`P_{λ_j} f ∈ X_j`. -/
theorem eq_stableProjection_add_sum (f : Complexification L2) :
    f = stableProjection D f + ∑ μ ∈ unstableEigenvalues D, unstableProjection D μ f := by
  simpa using (DFunLike.congr_fun (stableProjection_add_sum D) f).symm

variable {D}

/-- **`X_s ⊕ ⊕_j X_j`, uniqueness**: if `f = g + ∑_j h_j` with `g ∈ X_s` and `h_j ∈ X_j`, then
`g = P_s f` and `h_j = P_{λ_j} f`. -/
theorem eq_of_eq_add_sum {f g : Complexification L2} {h : ℂ → Complexification L2}
    (hg : stableProjection D g = g)
    (hh : ∀ μ ∈ unstableEigenvalues D, unstableProjection D μ (h μ) = h μ)
    (hf : f = g + ∑ μ ∈ unstableEigenvalues D, h μ) :
    stableProjection D f = g ∧ ∀ μ ∈ unstableEigenvalues D, unstableProjection D μ f = h μ := by
  have hsh : ∀ μ ∈ unstableEigenvalues D, stableProjection D (h μ) = 0 := fun μ hμ ↦ by
    rw [← hh μ hμ, ← mul_apply_eq_comp, stableProjection_mul_unstableProjection hμ,
      _root_.zero_apply]
  refine ⟨?_, fun ν hν ↦ ?_⟩
  · rw [hf, _root_.map_add, hg, map_sum, Finset.sum_eq_zero hsh, add_zero]
  · have hνg : unstableProjection D ν g = 0 := by
      rw [← hg, ← mul_apply_eq_comp, unstableProjection_mul_stableProjection hν,
        _root_.zero_apply]
    have hνh : ∀ μ ∈ unstableEigenvalues D, μ ≠ ν → unstableProjection D ν (h μ) = 0 :=
      fun μ hμ hne ↦ by
        rw [← hh μ hμ, ← mul_apply_eq_comp, unstableProjection_mul_of_ne hν hμ hne.symm,
          _root_.zero_apply]
    rw [hf, _root_.map_add, hνg, map_sum, Finset.sum_eq_single_of_mem ν hν hνh, zero_add, hh ν hν]

/-- **"Every finite-dimensional unstable eigenspace `X_j` is the kernel of `(A_j - λ_j)^{k_j}`
for some finite `k_j`"** (p. 18), with `k_j` the dimension of `X_j`. -/
theorem range_unstableProjection {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) :
    LinearMap.range (unstableProjection D μ).toLinearMap =
      (linearizedGenerator D).genEigenspace μ
        (Module.finrank ℂ (LinearMap.range (unstableProjection D μ).toLinearMap)) :=
  have : FiniteDimensional ℂ (LinearMap.range (rieszProjection
      (linearizedGenerator D).resolvent μ (contourRadius D)).toLinearMap) :=
    finiteDimensional_range_unstableProjection hμ
  LinearPMap.range_rieszProjection_resolvent_eq_genEigenspace (contourRadius_pos D)
    (closedBall_diff_subset_resolventSet hμ)

/-! ### The flows and (2.29) -/

/-- The evolution commutes with `P_{λ_j}`. -/
theorem commute_clm_unstableProjection {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) (t : ℝ≥0) :
    Commute ((isComplexLinear_linearizedSemigroup D).clm t) (unstableProjection D μ) :=
  LinearPMap.commute_rieszProjection_resolvent (contourRadius_pos D).le
    (sphere_subset_resolventSet hμ)
    fun _ _ h ↦ (isComplexLinear_linearizedSemigroup D).map_mem_graph t h

variable (D) in
/-- The evolution commutes with `P_s`. -/
theorem commute_clm_stableProjection (t : ℝ≥0) :
    Commute ((isComplexLinear_linearizedSemigroup D).clm t) (stableProjection D) :=
  (Commute.one_right _).sub_right
    (Commute.sum_right _ _ _ fun _ hμ ↦ commute_clm_unstableProjection hμ t)

/-- **`e^{tL_Ũ} P_{λ_j} = e^{tA_j} P_{λ_j}` for `t ≥ 0`**: on `X_j` the evolution is the group
generated by the bounded operator `A_j = L_Ũ|X_j`. -/
theorem clm_mul_unstableProjection {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) (t : ℝ≥0) :
    (isComplexLinear_linearizedSemigroup D).clm t * unstableProjection D μ =
      unstableFlow D μ t :=
  (isComplexLinear_linearizedSemigroup D).clm_mul_rieszProjection (contourRadius_pos D)
    (sphere_subset_resolventSet hμ) t

variable (D) in
/-- At `τ = 0` the flow on `X_j` is `P_{λ_j}`. -/
@[simp]
theorem unstableFlow_zero (μ : ℂ) : unstableFlow D μ 0 = unstableProjection D μ :=
  LinearPMap.rieszGroup_zero _ _ _

/-- The group law of the flow on `X_j`, for all real times. -/
theorem unstableFlow_add {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) (τ σ : ℝ) :
    unstableFlow D μ (τ + σ) = unstableFlow D μ τ * unstableFlow D μ σ :=
  LinearPMap.rieszGroup_add (contourRadius_pos D) (sphere_subset_resolventSet hμ) τ σ

/-- **(2.29), first line.** For every `δ > 0` there is `C > 0` such that for `f ∈ X_j` and all
real `τ`,
`e^{Re(λ_j)τ - δ|τ|} ‖f‖ ≤ C ‖e^{τA_j} f‖` and `‖e^{τA_j} f‖ ≤ C e^{Re(λ_j)τ + δ|τ|} ‖f‖`.
The flow on `X_j` is `e^{λ_j τ}` times a polynomial in `τ`, by the Jordan block computation. -/
theorem exists_norm_unstableFlow_bounds {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ : ℝ) (f : Complexification L2), unstableProjection D μ f = f →
      Real.exp (μ.re * τ - δ * |τ|) * ‖f‖ ≤ C * ‖unstableFlow D μ τ f‖ ∧
      ‖unstableFlow D μ τ f‖ ≤ C * (Real.exp (μ.re * τ + δ * |τ|) * ‖f‖) := by
  have : FiniteDimensional ℂ (LinearMap.range (rieszProjection
      (linearizedGenerator D).resolvent μ (contourRadius D)).toLinearMap) :=
    finiteDimensional_range_unstableProjection hμ
  obtain ⟨C₁, hC₁, h₁⟩ := LinearPMap.exists_le_norm_rieszGroup_apply (contourRadius_pos D)
    (closedBall_diff_subset_resolventSet hμ) hδ
  obtain ⟨C₂, h₂⟩ := LinearPMap.exists_norm_rieszGroup_le (contourRadius_pos D)
    (closedBall_diff_subset_resolventSet hμ) hδ
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun τ f hf ↦ ?_⟩
  rw [unstableProjection_eq] at hf
  rw [unstableFlow_eq]
  refine ⟨(h₁ τ f hf).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)), ?_⟩
  calc ‖(linearizedGenerator D).rieszGroup μ (contourRadius D) τ f‖
      ≤ ‖(linearizedGenerator D).rieszGroup μ (contourRadius D) τ‖ * ‖f‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C₂ * Real.exp (μ.re * τ + δ * |τ|) * ‖f‖ :=
        mul_le_mul_of_nonneg_right (h₂ τ) (norm_nonneg _)
    _ ≤ max C₁ C₂ * Real.exp (μ.re * τ + δ * |τ|) * ‖f‖ := by
        gcongr
        exact le_max_right _ _
    _ = max C₁ C₂ * (Real.exp (μ.re * τ + δ * |τ|) * ‖f‖) := mul_assoc _ _ _

variable (D)

/-- **(2.29), second line.** For every `δ > 0` there is `C` such that
`‖e^{tL_Ũ} f‖ ≤ C e^{δt} ‖f‖` for `f ∈ X_s` and `t ≥ 0`. -/
theorem exists_norm_stable_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ (t : ℝ≥0) (f : Complexification L2), stableProjection D f = f →
      ‖linearizedSemigroup D t f‖ ≤ C * (Real.exp (δ * t) * ‖f‖) := by
  obtain ⟨C, hC⟩ := exists_norm_clm_mul_stableProjection_le D hδ
  refine ⟨C, fun t f hf ↦ ?_⟩
  calc ‖linearizedSemigroup D t f‖
      = ‖((isComplexLinear_linearizedSemigroup D).clm t * stableProjection D) f‖ := by
        rw [mul_apply_eq_comp, hf, IsComplexLinear.clm_apply]
    _ ≤ ‖(isComplexLinear_linearizedSemigroup D).clm t * stableProjection D‖ * ‖f‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * Real.exp (δ * t) * ‖f‖ := mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
    _ = C * (Real.exp (δ * t) * ‖f‖) := mul_assoc _ _ _

/-! ### Conjugation -/

/-- The linearized evolution is real: it commutes with the conjugation of complex `L²`. -/
theorem conjLIE_linearizedSemigroup (t : ℝ≥0) (x : Complexification L2) :
    conjLIE (linearizedSemigroup D t x) = linearizedSemigroup D t (conjLIE x) :=
  (Complexification.complexify_conjLIE _ x).symm

variable {D} in
/-- `L_Ũ` is a real operator: its graph is invariant under conjugation. -/
theorem conj_mem_graph_linearizedGenerator {x y : Complexification L2}
    (h : (x, y) ∈ (linearizedGenerator D).graph) :
    (conjLIE x, conjLIE y) ∈ (linearizedGenerator D).graph :=
  conj_mem_graph_generator (isComplexLinear_linearizedSemigroup D)
    (conjLIE_linearizedSemigroup D) h

variable {D} in
/-- **The unstable eigenvalues come in conjugate pairs.** -/
theorem conj_mem_unstableEigenvalues {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) :
    conj μ ∈ unstableEigenvalues D := by
  rw [mem_unstableEigenvalues] at hμ ⊢
  exact ⟨(conj_mem_spectrum_iff fun _ _ h ↦ conj_mem_graph_linearizedGenerator h).mpr hμ.1,
    by simpa using hμ.2⟩

/-- **The projection at the conjugate eigenvalue**: `C P_λ C = P_{conj λ}` for the conjugation
`C` of complex `L²`. -/
theorem conjOp_unstableProjection (μ : ℂ) :
    conjOp (unstableProjection D μ) = unstableProjection D (conj μ) :=
  conjOp_rieszProjection_resolvent (fun _ _ h ↦ conj_mem_graph_linearizedGenerator h) μ _

/-- **The stable projection is real**: `C P_s C = P_s`. -/
theorem conjOp_stableProjection : conjOp (stableProjection D) = stableProjection D := by
  rw [stableProjection, map_sub, map_one, map_sum]
  congr 1
  exact Finset.sum_nbij' (starRingEnd ℂ) (starRingEnd ℂ)
    (fun _ hμ ↦ conj_mem_unstableEigenvalues hμ) (fun _ hμ ↦ conj_mem_unstableEigenvalues hμ)
    (fun μ _ ↦ Complex.conj_conj μ) (fun μ _ ↦ Complex.conj_conj μ)
    fun μ _ ↦ conjOp_unstableProjection D μ

/-- The stable projection commutes with conjugation, so it maps real fields to real fields. -/
theorem stableProjection_conjLIE (z : Complexification L2) :
    stableProjection D (conjLIE z) = conjLIE (stableProjection D z) :=
  conjOp_eq_self_iff.mp (conjOp_stableProjection D) z

/-! ### The rate `δ` of the contraction mapping -/

/-- `min_j Re(λ_j)`, the smallest real part of an unstable eigenvalue. -/
def unstableRate : ℝ :=
  (unstableEigenvalues D).inf' (unstableEigenvalues_nonempty D) Complex.re

/-- `min_j Re(λ_j) > 0`. -/
theorem unstableRate_pos : 0 < unstableRate D :=
  (Finset.lt_inf'_iff _).mpr fun _ hμ ↦ (mem_unstableEigenvalues.mp hμ).2

variable {D} in
/-- `min_j Re(λ_j) ≤ Re(λ_j)`. -/
theorem unstableRate_le {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) : unstableRate D ≤ μ.re :=
  Finset.inf'_le _ hμ

/-- **"We recall `p = 4` and fix `δ = ½ min{(p-3)/(2p), min_j Re(λ_j)} > 0`"** (p. 18):
`(p-3)/(2p) = 1/8`. -/
def contractionRate : ℝ :=
  1 / 2 * min (1 / 8) (unstableRate D)

/-- `δ > 0`. -/
theorem contractionRate_pos : 0 < contractionRate D :=
  mul_pos (by norm_num) (lt_min (by norm_num) (unstableRate_pos D))

/-- `δ ≤ ½ (p-3)/(2p) = 1/16`. -/
theorem contractionRate_le : contractionRate D ≤ 1 / 16 := by
  have h := min_le_left (1 / 8 : ℝ) (unstableRate D)
  rw [contractionRate]
  linarith

variable {D} in
/-- `δ < Re(λ_j)` for every unstable eigenvalue: `δ` is at most half of the smallest one. -/
theorem contractionRate_lt_re {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) :
    contractionRate D < μ.re := by
  have h1 := min_le_right (1 / 8 : ℝ) (unstableRate D)
  have h2 := unstableRate_le hμ
  have h3 := unstableRate_pos D
  rw [contractionRate]
  linarith

end NavierStokes.Nonuniqueness.Exact

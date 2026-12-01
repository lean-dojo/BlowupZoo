/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Leray.Solenoidal
public import Upstream.PDEAtlas.Fluid.NavierStokes.Selfsimilar.ProfileDichotomy

/-!
# The dichotomy of all unstable modes, with the weight `δ` of the paper

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, pp. 17-18:

> We proceed as in the proof of Theorem 4.1 in [32] to decompose into stable and unstable
> subspaces `L²_σ = X_s ⊕_j X_j` via the Riesz projection `P_{λ_j} : L²_σ → X_j`. For every
> eigenvalue `λ_j` with a positive real part, we define `P_{λ_j}` […] and we define
> `P_s = I - ∑_j P_{λ_j}`. […] We recall `p = 4` and fix
> `δ = ½ min{(p-3)/(2p), min_j Re(λ_j)} > 0`.

## Motivation

The fixed point of Section 2.2 treats the stable part forward in time and every unstable mode
backward in time. PDEAtlas has the machinery for one real projection (`ProfileDichotomy`), and
its chosen dichotomy is not known to hold all modes with positive real part. Is there a
dichotomy whose unstable part is exactly `⊕_j X_j`, all eigenvalues with positive real part,
and whose weight is the `δ` of the paper?

## The idea

The sum `P_u = ∑_j P_{λ_j}` is a projection on complex `L²` that commutes with the complex
conjugation, because the conjugate of `P_λ` is the projection of the conjugate eigenvalue. So it
is the complexification of a real projection `P₀`. On its range the evolution is invertible:
the flows `e^{τA_j} P_{λ_j}` add up to a group `G(τ)`, `τ ∈ ℝ`, with `G(t) = e^{tL_Ũ} P_u` for
`t ≥ 0`, and `G(-1)` is the complexification of a real operator `W₀` with `e^{L_Ũ} W₀ = P₀`.
The two lines of (2.29) give `‖e^{nL_Ũ} (1 - P_u)‖ ≤ C e^{δ' n}` for every `δ' > 0` and
`‖G(-n)‖ ≤ C e^{-κ n}` for every `κ < min_j Re λ_j`. Since `δ < min_j Re λ_j` and `δ ≤ 1/16`,
this is an unstable splitting of the time-one map with the rates that PDEAtlas lifts to a
dichotomy between `H²` and `H³` with weight `δ`
(`exists_profileDichotomy_of_splitting`, staged).

## Main results

All for **all** unstable profiles `D` of PDEAtlas.

* `unstableSum`, `unstableSumFlow`: `P_u = ∑_j P_{λ_j}` and the group `G(τ) = ∑_j e^{τA_j}
  P_{λ_j}` on complex `L²`, with `unstableSumFlow_add`, `clm_mul_unstableSum`,
  `conjOp_unstableSum`, `conjOp_unstableSumFlow` (both are real operators) and
  `exists_norm_unstableSumFlow_neg_le` (the backward decay).
* `realUnstableProjection`, `realUnstableFlow`: the real operators on vector `L²`, with
  `complexOp_realUnstableProjection`, `complexOp_realUnstableFlow`.
* `exists_rieszDichotomy`, `rieszDichotomy`: a dichotomy `d` of the linearized evolution from
  `H²` to `H³` with weight `d.η = δ` (`rieszDichotomy_η`), whose projection is `P_u` on `H³`
  fields (`complexField_rieszDichotomy_P`).
* `rieszDichotomy_P_eq_iff`: `x ∈ H³` is in the unstable subspace of `d` exactly when its field
  is fixed by `P_u`, that is, lies in `⊕_j X_j`.
* `complexField_rieszDichotomy_Ku`: the unstable kernel of `d` is `Ku(r) = G(-r) Π` for every
  real `r`, so `P_{λ_j} Ku(r) = e^{-rA_j} P_{λ_j} Π` (`unstableProjection_mul_unstableSumFlow`):
  the kernel of the line of (2.30) for one eigenvalue.
* `unstableLift`, `l2Field_unstableLift`, `rieszDichotomy_P_unstableLift`: every real field
  of `⊕_j X_j` is an `H³` field in the unstable subspace of `d`, and the lift is a bounded
  operator. So the data `U_j⁰ ∈ X_j` of the paper, taken together as a real field, are the data
  of `d`.

## Readings

* The fixed point of the paper has one component for each `P_{λ_j}` and one for `P_s`. Here the
  unstable components are taken together: the real projection is `P_u`, and a real datum in
  `⊕_j X_j` stands for the family `(U_j⁰)_j` with `U_j⁰ = P_{λ_j} U⁰` (conjugate eigenvalues have
  conjugate components). The map `T` is the same: `T(U)_s + ∑_j T(U)_j`.
* The stable and unstable rates of the dichotomy are any `ω' < δ < κ < min_j Re λ_j`; the paper
  uses (2.29) with an unnamed small `δ`.

## Relations

Uses `unstableProjection`, `unstableFlow`, `eq_2_29` (through
`exists_norm_clm_mul_stableProjection_le` and `LinearPMap.exists_norm_rieszGroup_le`),
`conjOp_unstableProjection`, `lerayProjection_unstableProjection`, PDEAtlas's
`Complexification.complexify_realOp` and `finiteDimensional_range_of_complexify`, and the staged
`exists_profileDichotomy_of_splitting`. The fixed point for this dichotomy is in
`Exact.Leray.FixedPoint` and `Exact.Leray.UnstableData`, which hold for every dichotomy.

## What stays open

Nothing in this file. The Navier–Stokes solutions of the fixed points of this dichotomy are in
`Exact.Leray.Family` (`IsLocalization.exists_lerayHopfFamily_of_field`,
`exists_lerayHopfFamily_of_field_bogovskii`).
-/

@[expose] public noncomputable section

open Metric PDE.Analysis PDE.Analysis.Complexification PDE.Analysis.Evolution
open PDE.Analysis.Spectral PDE.Analysis.Evolution.StronglyContinuousSemigroup
open NavierStokes.Selfsimilar SobolevSpace SobolevSpace.GraphSpace IncompressibleFlow
open scoped NNReal Sobolev ComplexConjugate

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

variable (D : Nonuniqueness.UnstableProfile)

/-- Real vector `L²(ℝ³; ℝ³)` as a Hilbert space. -/
local notation "L2" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-! ### The projection onto all unstable modes and its group -/

/-- **`P_u = ∑_j P_{λ_j}`**: the projection of complex `L²` onto `⊕_j X_j`, the sum of the Riesz
projections of all eigenvalues with positive real part. `P_s = I - P_u`. -/
def unstableSum :=
  ∑ μ ∈ unstableEigenvalues D, unstableProjection D μ

/-- **The flow on `⊕_j X_j`, for every real `τ`**: `G(τ) = ∑_j e^{τA_j} P_{λ_j}`. For `t ≥ 0`
it is `e^{tL_Ũ} P_u` (`clm_mul_unstableSum`), and `G(-t)` inverts it on the range of `P_u`. -/
def unstableSumFlow (τ : ℝ) :=
  ∑ μ ∈ unstableEigenvalues D, unstableFlow D μ τ

/-- `P_s = I - P_u`. -/
theorem stableProjection_eq_one_sub : stableProjection D = 1 - unstableSum D :=
  rfl

variable {D}

/-- `e^{τA_j} P_{λ_j}` is not changed by `P_{λ_j}` on the right. -/
theorem unstableFlow_mul_unstableProjection {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) (τ : ℝ) :
    unstableFlow D μ τ * unstableProjection D μ = unstableFlow D μ τ := by
  rw [← unstableFlow_zero, ← unstableFlow_add hμ, add_zero]

/-- `e^{τA_j} P_{λ_j}` is not changed by `P_{λ_j}` on the left. -/
theorem unstableProjection_mul_unstableFlow {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) (τ : ℝ) :
    unstableProjection D μ * unstableFlow D μ τ = unstableFlow D μ τ := by
  rw [← unstableFlow_zero, ← unstableFlow_add hμ, zero_add]

/-- The flows of two different eigenvalues annihilate each other. -/
theorem unstableFlow_mul_of_ne {μ ν : ℂ} (hμ : μ ∈ unstableEigenvalues D)
    (hν : ν ∈ unstableEigenvalues D) (h : μ ≠ ν) (τ σ : ℝ) :
    unstableFlow D μ τ * unstableFlow D ν σ = 0 := by
  calc unstableFlow D μ τ * unstableFlow D ν σ
      = unstableFlow D μ τ * (unstableProjection D μ * unstableProjection D ν) *
          unstableFlow D ν σ := by
        rw [← mul_assoc, unstableFlow_mul_unstableProjection hμ, mul_assoc,
          unstableProjection_mul_unstableFlow hν]
    _ = 0 := by rw [unstableProjection_mul_of_ne hμ hν h, mul_zero, zero_mul]

/-- **`P_{λ_j} G(τ) = e^{τA_j} P_{λ_j}`**: the Riesz projection of one eigenvalue picks its
flow out of the group on `⊕_j X_j`. -/
theorem unstableProjection_mul_unstableSumFlow {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D)
    (τ : ℝ) : unstableProjection D μ * unstableSumFlow D τ = unstableFlow D μ τ := by
  have h0 : ∀ ν ∈ unstableEigenvalues D, ν ≠ μ →
      unstableProjection D μ * unstableFlow D ν τ = 0 := fun ν hν hne ↦ by
    rw [← unstableFlow_zero, unstableFlow_mul_of_ne hμ hν hne.symm]
  rw [unstableSumFlow, Finset.mul_sum, Finset.sum_eq_single_of_mem μ hμ h0,
    unstableProjection_mul_unstableFlow hμ]

variable (D)

/-- **The group law** `G(τ + σ) = G(τ) G(σ)` on `⊕_j X_j`. -/
theorem unstableSumFlow_add (τ σ : ℝ) :
    unstableSumFlow D (τ + σ) = unstableSumFlow D τ * unstableSumFlow D σ := by
  rw [unstableSumFlow, unstableSumFlow, unstableSumFlow, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [Finset.sum_eq_single_of_mem μ hμ fun ν hν hne ↦ unstableFlow_mul_of_ne hμ hν hne.symm τ σ]
  exact unstableFlow_add hμ τ σ

/-- `G(0) = P_u`. -/
theorem unstableSumFlow_zero : unstableSumFlow D 0 = unstableSum D :=
  Finset.sum_congr rfl fun μ _ ↦ unstableFlow_zero D μ

/-- `P_u` is a projection. -/
theorem isIdempotentElem_unstableSum : IsIdempotentElem (unstableSum D) := by
  rw [IsIdempotentElem, ← unstableSumFlow_zero, ← unstableSumFlow_add, add_zero]

/-- `P_u G(τ) = G(τ)`. -/
theorem unstableSum_mul_unstableSumFlow (τ : ℝ) :
    unstableSum D * unstableSumFlow D τ = unstableSumFlow D τ := by
  rw [← unstableSumFlow_zero, ← unstableSumFlow_add, zero_add]

/-- `G(τ) P_u = G(τ)`. -/
theorem unstableSumFlow_mul_unstableSum (τ : ℝ) :
    unstableSumFlow D τ * unstableSum D = unstableSumFlow D τ := by
  rw [← unstableSumFlow_zero, ← unstableSumFlow_add, add_zero]

/-- **`e^{tL_Ũ} P_u = G(t)` for `t ≥ 0`**: on `⊕_j X_j` the group continues the evolution. -/
theorem clm_mul_unstableSum (t : ℝ≥0) :
    (isComplexLinear_linearizedSemigroup D).clm t * unstableSum D = unstableSumFlow D t := by
  rw [unstableSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ hμ ↦ clm_mul_unstableProjection hμ t

/-- The evolution commutes with `P_u`. -/
theorem commute_clm_unstableSum (t : ℝ≥0) :
    Commute ((isComplexLinear_linearizedSemigroup D).clm t) (unstableSum D) :=
  Commute.sum_right _ _ _ fun _ hμ ↦ commute_clm_unstableProjection hμ t

/-- `P_u e^{tL_Ũ} = G(t)` for `t ≥ 0`. -/
theorem unstableSum_mul_clm (t : ℝ≥0) :
    unstableSum D * (isComplexLinear_linearizedSemigroup D).clm t = unstableSumFlow D t := by
  rw [← (commute_clm_unstableSum D t).eq, clm_mul_unstableSum]

/-- **The group inverts the evolution on `⊕_j X_j`**: `e^{tL_Ũ} G(-t) = P_u`. -/
theorem clm_mul_unstableSumFlow_neg (t : ℝ≥0) :
    (isComplexLinear_linearizedSemigroup D).clm t * unstableSumFlow D (-(t : ℝ)) =
      unstableSum D := by
  rw [← unstableSum_mul_unstableSumFlow D (-(t : ℝ)), ← mul_assoc, clm_mul_unstableSum,
    ← unstableSumFlow_add, add_neg_cancel, unstableSumFlow_zero]

/-- `G(-t) e^{tL_Ũ} = P_u`. -/
theorem unstableSumFlow_neg_mul_clm (t : ℝ≥0) :
    unstableSumFlow D (-(t : ℝ)) * (isComplexLinear_linearizedSemigroup D).clm t =
      unstableSum D := by
  rw [← unstableSumFlow_mul_unstableSum D (-(t : ℝ)), mul_assoc, unstableSum_mul_clm,
    ← unstableSumFlow_add, neg_add_cancel, unstableSumFlow_zero]

/-- The evolution commutes with the group. -/
theorem commute_clm_unstableSumFlow (t : ℝ≥0) (τ : ℝ) :
    Commute ((isComplexLinear_linearizedSemigroup D).clm t) (unstableSumFlow D τ) := by
  rw [Commute, SemiconjBy]
  calc (isComplexLinear_linearizedSemigroup D).clm t * unstableSumFlow D τ
      = (isComplexLinear_linearizedSemigroup D).clm t *
          (unstableSum D * unstableSumFlow D τ) := by rw [unstableSum_mul_unstableSumFlow]
    _ = unstableSumFlow D t * unstableSumFlow D τ := by rw [← mul_assoc, clm_mul_unstableSum]
    _ = unstableSumFlow D τ * unstableSumFlow D t := by
        rw [← unstableSumFlow_add, ← unstableSumFlow_add, add_comm]
    _ = unstableSumFlow D τ * unstableSum D * (isComplexLinear_linearizedSemigroup D).clm t := by
        rw [mul_assoc, unstableSum_mul_clm]
    _ = unstableSumFlow D τ * (isComplexLinear_linearizedSemigroup D).clm t := by
        rw [unstableSumFlow_mul_unstableSum]

/-- The powers of `G(-1)` on the range of `P_u`: `G(-1)ⁿ P_u = G(-n)`. -/
theorem unstableSumFlow_neg_one_pow_mul (n : ℕ) :
    unstableSumFlow D (-1) ^ n * unstableSum D = unstableSumFlow D (-(n : ℝ)) := by
  induction n with
  | zero => rw [pow_zero, one_mul, Nat.cast_zero, neg_zero, unstableSumFlow_zero]
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← unstableSumFlow_add]
    congr 1
    push_cast
    ring

/-! ### Both are real operators -/

/-- **`P_u` commutes with the complex conjugation**: conjugation maps `P_λ` to the projection of
the conjugate eigenvalue, and the set of unstable eigenvalues is closed under conjugation. -/
theorem conjOp_unstableSum : conjOp (unstableSum D) = unstableSum D := by
  have h := conjOp_stableProjection D
  rw [stableProjection_eq_one_sub, map_sub, map_one] at h
  exact sub_right_injective h

/-- The evolution commutes with the complex conjugation. -/
theorem conjOp_clm (t : ℝ≥0) :
    conjOp ((isComplexLinear_linearizedSemigroup D).clm t) =
      (isComplexLinear_linearizedSemigroup D).clm t :=
  conjOp_eq_self_iff.mpr fun z ↦ (conjLIE_linearizedSemigroup D t z).symm

/-- **The group on `⊕_j X_j` commutes with the complex conjugation.** For `τ ≥ 0` it is
`e^{τL_Ũ} P_u`. For `τ < 0` its conjugate `X` satisfies `e^{-τL_Ũ} X = P_u` and `P_u X = X`,
as `G(τ)` does, and these two equations have one solution. -/
theorem conjOp_unstableSumFlow (τ : ℝ) :
    conjOp (unstableSumFlow D τ) = unstableSumFlow D τ := by
  rcases le_total 0 τ with hτ | hτ
  · lift τ to ℝ≥0 using hτ
    rw [← clm_mul_unstableSum, map_mul, conjOp_clm, conjOp_unstableSum]
  · obtain ⟨t, rfl⟩ : ∃ t : ℝ≥0, τ = -(t : ℝ) := ⟨(-τ).toNNReal, by
      rw [Real.coe_toNNReal _ (by linarith), neg_neg]⟩
    have h1 : (isComplexLinear_linearizedSemigroup D).clm t *
        conjOp (unstableSumFlow D (-(t : ℝ))) = unstableSum D := by
      rw [← conjOp_clm D t, ← map_mul, clm_mul_unstableSumFlow_neg, conjOp_unstableSum]
    have h2 : unstableSum D * conjOp (unstableSumFlow D (-(t : ℝ))) =
        conjOp (unstableSumFlow D (-(t : ℝ))) := by
      rw [← conjOp_unstableSum D, ← map_mul, unstableSum_mul_unstableSumFlow]
    rw [← h2, ← unstableSumFlow_neg_mul_clm D t, mul_assoc, h1, unstableSumFlow_mul_unstableSum]

/-! ### The backward decay on `⊕_j X_j` -/

/-- **The group decays backward in time at every rate below `min_j Re λ_j`**: for
`κ < min_j Re λ_j` there is `M` with `‖G(-t)‖ ≤ M e^{-κt}` for all `t ≥ 0`. This is the first
line of (2.29) at negative times, with `δ = min_j Re λ_j - κ`, summed over `j`. -/
theorem exists_norm_unstableSumFlow_neg_le {κ : ℝ} (hκ : κ < unstableRate D) :
    ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖unstableSumFlow D (-t)‖ ≤ M * Real.exp (-(κ * t)) := by
  have hδ : 0 < unstableRate D - κ := sub_pos.mpr hκ
  have h : ∀ μ : unstableEigenvalues D, ∃ C : ℝ, ∀ τ : ℝ, ‖unstableFlow D μ τ‖ ≤
      C * Real.exp ((μ : ℂ).re * τ + (unstableRate D - κ) * |τ|) := fun μ ↦ by
    have : FiniteDimensional ℂ (LinearMap.range (rieszProjection
        (linearizedGenerator D).resolvent μ (contourRadius D)).toLinearMap) :=
      finiteDimensional_range_unstableProjection μ.2
    exact LinearPMap.exists_norm_rieszGroup_le (contourRadius_pos D)
      (closedBall_diff_subset_resolventSet μ.2) hδ
  choose C hC using h
  have hC0 : ∀ μ, 0 ≤ C μ := fun μ ↦ by
    have h0 := hC μ 0
    rw [mul_zero, abs_zero, mul_zero, add_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  refine ⟨∑ μ, C μ, fun t ht ↦ ?_⟩
  rw [unstableSumFlow, ← Finset.sum_coe_sort, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ (hC μ (-t)).trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hC0 μ)
  have hμ := unstableRate_le μ.2
  rw [abs_neg, abs_of_nonneg ht]
  nlinarith

/-! ### The real operators on vector `L²` -/

/-- **A real operator on vector `L²` fields, read on complex `L²`**: PDEAtlas's fields
`VectorH 3 0` are moved to the Hilbert space `L²(ℝ³; ℝ³)` and the operator is complexified.
A ring homomorphism; the linearized evolution is the image of PDEAtlas's profile evolution
(`complexOp_profileSemigroup0`). -/
def complexOp :=
  (complexifyRingHom (H := L2)).comp (RingHomClass.toRingHom
    (vectorLpEquivZeroOrder 3).symm.toContinuousLinearEquiv.conjContinuousAlgEquiv)

/-- `complexOp A` is the complexification of `A`, moved to `L²(ℝ³; ℝ³)`. -/
theorem complexOp_apply (A : VectorH 3 0 →L[ℝ] VectorH 3 0) : complexOp A =
    Complexification.complexify
      ((vectorLpEquivZeroOrder 3).symm.toContinuousLinearEquiv.conjContinuousAlgEquiv A) :=
  rfl

/-- `complexOp` is injective. -/
theorem complexOp_injective : Function.Injective complexOp := fun _ _ h ↦
  (vectorLpEquivZeroOrder 3).symm.toContinuousLinearEquiv.conjContinuousAlgEquiv.injective
    (complexify_injective h)

/-- `complexOp` preserves the operator norm. -/
theorem norm_complexOp (A : VectorH 3 0 →L[ℝ] VectorH 3 0) : ‖complexOp A‖ = ‖A‖ := by
  rw [complexOp_apply, norm_complexify, norm_conjContinuousAlgEquiv]

/-- On a real field, `complexOp A` acts as `A`. -/
theorem complexOp_ofReal (A : VectorH 3 0 →L[ℝ] VectorH 3 0) (u : VectorH 3 0) :
    complexOp A (ofReal ((vectorLpEquivZeroOrder 3).symm u)) =
      ofReal ((vectorLpEquivZeroOrder 3).symm (A u)) := by
  rw [complexOp_apply, complexify_ofReal,
    ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
  simp

/-- The linearized evolution on complex `L²` is PDEAtlas's profile evolution on vector `L²`. -/
theorem complexOp_profileSemigroup0 (t : ℝ≥0) :
    complexOp (profileSemigroup0 D.transportCoefficients D.stretchingCoefficients
      (D.profileCoefficientBounds 0) t) = (isComplexLinear_linearizedSemigroup D).clm t :=
  rfl

/-- The Leray projection on complex `L²` is PDEAtlas's Leray projection on vector `L²`. -/
theorem complexOp_leraySobolev : complexOp (leraySobolev 3 0) = lerayProjection :=
  rfl

/-- **The real form of a complex operator that commutes with the conjugation**, as an operator
on PDEAtlas's vector `L²` fields. -/
def realForm (A : Complexification L2 →L[ℂ] Complexification L2) :
    VectorH 3 0 →L[ℝ] VectorH 3 0 :=
  (vectorLpEquivZeroOrder 3).symm.toContinuousLinearEquiv.conjContinuousAlgEquiv.symm (realOp A)

/-- A complex operator that commutes with the conjugation is `complexOp` of its real form. -/
theorem complexOp_realForm {A : Complexification L2 →L[ℂ] Complexification L2}
    (h : conjOp A = A) : complexOp (realForm A) = A := by
  rw [complexOp_apply, realForm, ContinuousAlgEquiv.apply_symm_apply, complexify_realOp h]

/-- **The real projection onto all unstable modes**, on vector `L²`: the real form of
`P_u = ∑_j P_{λ_j}`. -/
def realUnstableProjection : VectorH 3 0 →L[ℝ] VectorH 3 0 :=
  realForm (unstableSum D)

/-- **The real flow on the unstable modes**, on vector `L²`, for every real `τ`: the real form
of `G(τ) = ∑_j e^{τA_j} P_{λ_j}`. -/
def realUnstableFlow (τ : ℝ) : VectorH 3 0 →L[ℝ] VectorH 3 0 :=
  realForm (unstableSumFlow D τ)

/-- The complexification of the real projection is `P_u`. -/
theorem complexOp_realUnstableProjection :
    complexOp (realUnstableProjection D) = unstableSum D :=
  complexOp_realForm (conjOp_unstableSum D)

/-- The complexification of the real flow is `G(τ)`. -/
theorem complexOp_realUnstableFlow (τ : ℝ) :
    complexOp (realUnstableFlow D τ) = unstableSumFlow D τ :=
  complexOp_realForm (conjOp_unstableSumFlow D τ)

/-- The real projection onto the unstable modes is a projection. -/
theorem isIdempotentElem_realUnstableProjection :
    IsIdempotentElem (realUnstableProjection D) :=
  complexOp_injective (by
    rw [complexOp.map_mul, complexOp_realUnstableProjection]
    exact (isIdempotentElem_unstableSum D).eq)

/-- **The real projection has finite rank**: each `X_j` has finite dimension. -/
theorem finiteDimensional_range_realUnstableProjection :
    FiniteDimensional ℝ (LinearMap.range (realUnstableProjection D).toLinearMap) := by
  -- the range of `P_u` lies in the span of the `X_j`
  have hc : FiniteDimensional ℂ (LinearMap.range (unstableSum D).toLinearMap) := by
    have hle : LinearMap.range (unstableSum D).toLinearMap ≤
        ⨆ μ ∈ unstableEigenvalues D, LinearMap.range (unstableProjection D μ).toLinearMap := by
      rintro _ ⟨z, rfl⟩
      change unstableSum D z ∈ _
      rw [unstableSum, _root_.sum_apply]
      exact Submodule.sum_mem _ fun μ hμ ↦
        Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ ⟨z, rfl⟩)
    have : ∀ μ : unstableEigenvalues D,
        FiniteDimensional ℂ (LinearMap.range (unstableProjection D μ).toLinearMap) :=
      fun μ ↦ finiteDimensional_range_unstableProjection μ.2
    have hsup : FiniteDimensional ℂ ↥(⨆ μ ∈ unstableEigenvalues D,
        LinearMap.range (unstableProjection D μ).toLinearMap) := by
      rw [iSup_subtype']
      infer_instance
    exact Submodule.finiteDimensional_of_le hle
  -- so the real form on `L²(ℝ³; ℝ³)` has finite rank, and so has its conjugate on `VectorH 3 0`
  rw [← complexify_realOp (conjOp_unstableSum D)] at hc
  have hr := finiteDimensional_range_of_complexify hc
  have hle : LinearMap.range (realUnstableProjection D).toLinearMap ≤
      (LinearMap.range (realOp (unstableSum D)).toLinearMap).map
        (vectorLpEquivZeroOrder 3).toLinearEquiv.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact ⟨realOp (unstableSum D) ((vectorLpEquivZeroOrder 3).symm x), ⟨_, rfl⟩, rfl⟩
  exact Submodule.finiteDimensional_of_le hle

/-- The profile evolution on vector `L²` commutes with the real flow. -/
theorem commute_profileSemigroup0_realUnstableFlow (t : ℝ≥0) (τ : ℝ) :
    Commute (profileSemigroup0 D.transportCoefficients D.stretchingCoefficients
      (D.profileCoefficientBounds 0) t) (realUnstableFlow D τ) :=
  complexOp_injective (by
    rw [complexOp.map_mul, complexOp.map_mul, complexOp_profileSemigroup0,
      complexOp_realUnstableFlow]
    exact (commute_clm_unstableSumFlow D t τ).eq)

/-- The real flow at time zero is the real projection. -/
theorem realUnstableFlow_zero : realUnstableFlow D 0 = realUnstableProjection D := by
  rw [realUnstableFlow, unstableSumFlow_zero, realUnstableProjection]

/-- **The range of the real projection consists of divergence-free fields.** -/
theorem leraySobolev_realUnstableProjection (y : VectorH 3 0) :
    leraySobolev 3 0 (realUnstableProjection D y) = realUnstableProjection D y := by
  have h : leraySobolev 3 0 * realUnstableProjection D = realUnstableProjection D :=
    complexOp_injective (by
      rw [complexOp.map_mul, complexOp_realUnstableProjection, complexOp_leraySobolev]
      refine ContinuousLinearMap.ext fun z ↦ ?_
      change lerayProjection (unstableSum D z) = unstableSum D z
      rw [unstableSum, _root_.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun μ hμ ↦ lerayProjection_unstableProjection D hμ z)
  exact DFunLike.congr_fun h y

/-! ### The dichotomy -/

/-- The profile evolution on `L²` in the two forms of PDEAtlas. -/
private theorem profileSemigroup_zero_eq :
    profileSemigroup 0 D.transportCoefficients D.stretchingCoefficients
      (D.profileCoefficientBounds 0) =
    profileSemigroup0 D.transportCoefficients D.stretchingCoefficients
      (D.profileCoefficientBounds 0) :=
  profileSemigroup_zero _

/-- The `L²` field of an `Hᵏ` vector field, as an element of the Hilbert space
`L²(ℝ³; ℝ³)`. -/
def l2Field {k : ℕ} : VectorH 3 k →L[ℝ] L2 :=
  (vectorLpEquivZeroOrder 3).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    vectorLowerOrderCLM (m := 3) (Ω := Set.univ) (Nat.zero_le k)

/-- The `L²` field of an `Hᵏ` field, applied. -/
theorem l2Field_apply {k : ℕ} (x : VectorH 3 k) : l2Field x =
    (vectorLpEquivZeroOrder 3).symm (vectorLowerOrderCLM (m := 3) (Ω := Set.univ)
      (Nat.zero_le k) x) :=
  rfl

/-- An `Hᵏ` field is determined by its `L²` field. -/
theorem l2Field_injective {k : ℕ} : Function.Injective (l2Field (k := k)) := fun _ _ h ↦
  vectorLowerOrderCLM_injective _ isOpen_univ ((vectorLpEquivZeroOrder 3).symm.injective h)

/-- The `L²` field does not see a forgotten order. -/
theorem l2Field_vectorLower {k : ℕ} (x : VectorH 3 (k + 1)) :
    l2Field (vectorLower 3 k x) = l2Field x := by
  rw [l2Field_apply, l2Field_apply, vectorLower,
    vectorLowerOrderCLM_trans_apply (Nat.zero_le k) (Nat.le_succ k)]

/-- **The field of an `Hᵏ` vector field in complex `L²`**: a real element. -/
def complexField {k : ℕ} (x : VectorH 3 k) : Complexification L2 :=
  ofReal (l2Field x)

/-- An `Hᵏ` field is determined by its field in complex `L²`. -/
theorem complexField_injective {k : ℕ} : Function.Injective (complexField (k := k)) :=
  fun _ _ h ↦ l2Field_injective (ofReal_injective h)

/-- The field in complex `L²` does not see a forgotten order. -/
theorem complexField_vectorLower {k : ℕ} (x : VectorH 3 (k + 1)) :
    complexField (vectorLower 3 k x) = complexField x :=
  congrArg ofReal (l2Field_vectorLower x)

/-- **The Leray projection of the field of an `Hᵏ` vector field** is the field of PDEAtlas's
Leray projection on `Hᵏ`. -/
theorem complexField_leraySobolev {k : ℕ} (x : VectorH 3 k) :
    complexField (leraySobolev 3 k x) = lerayProjection (complexField x) := by
  have h := complexOp_ofReal (leraySobolev 3 0)
    (vectorLowerOrderCLM (m := 3) (Ω := Set.univ) (Nat.zero_le k) x)
  rw [complexOp_leraySobolev, ← vectorLowerOrderCLM_leraySobolev] at h
  exact h.symm

/-- **The evolution on `H³`, read in complex `L²`**, is the linearized evolution `e^{tL_Ũ}`. -/
theorem complexField_profileSemigroup (t : ℝ≥0) (x : VectorH 3 3) :
    complexField (profileSemigroup 3 D.transportCoefficients D.stretchingCoefficients
      (D.profileCoefficientBounds 3) t x) =
      (isComplexLinear_linearizedSemigroup D).clm t (complexField x) := by
  have h := complexOp_ofReal
    (profileSemigroup0 D.transportCoefficients D.stretchingCoefficients
      (D.profileCoefficientBounds 0) t)
    (vectorLowerOrderCLM (m := 3) (Ω := Set.univ) (Nat.zero_le 3) x)
  have hlow : vectorLowerOrderCLM (m := 3) (Ω := Set.univ) (Nat.zero_le 3)
      (profileSemigroup 3 D.transportCoefficients D.stretchingCoefficients
        (D.profileCoefficientBounds 3) t x) =
      profileSemigroup 0 D.transportCoefficients D.stretchingCoefficients
        (D.profileCoefficientBounds 0) t
        (vectorLowerOrderCLM (m := 3) (Ω := Set.univ) (Nat.zero_le 3) x) :=
    vectorLowerOrderCLM_profileSemigroup 0 3 (D.profileCoefficientBounds 3)
      (D.profileCoefficientBounds 0) t x
  rw [complexOp_profileSemigroup0, ← profileSemigroup_zero_eq, ← hlow] at h
  exact h.symm

/-- **The gain from `H²` to `H³`, read in complex `L²`**: for `r > 0` the field of `S(r) y`,
`y ∈ H²`, is `e^{rL_Ũ}` applied to the field of `y`. -/
theorem complexField_profileGain {r : ℝ} (hr : 0 < r) (y : VectorH 3 2) :
    complexField (profileGain 2 D.transportCoefficients D.stretchingCoefficients
      (D.profileCoefficientBounds 2) r y) =
      (isComplexLinear_linearizedSemigroup D).clm r.toNNReal (complexField y) := by
  have h := complexOp_ofReal
    (profileSemigroup0 D.transportCoefficients D.stretchingCoefficients
      (D.profileCoefficientBounds 0) r.toNNReal)
    (vectorLowerOrderCLM (m := 3) (Ω := Set.univ) (Nat.zero_le 2) y)
  rw [complexOp_profileSemigroup0, ← profileSemigroup_zero_eq,
    ← vectorLowerOrderCLM_profileGain (D.profileCoefficientBounds 0)
      (D.profileCoefficientBounds 2) hr y] at h
  exact h.symm

/-- **The unstable eigenfunction of Theorem 2 is a real field of `⊕_j X_j`.** There are a real
eigenvalue `μ > 0` among the `λ_j` and a nonzero real field `u` with `e^{tL_Ũ} u = e^{μt} u`
whose field in complex `L²` is fixed by `P_u = ∑_j P_{λ_j}`. -/
theorem exists_eigenvector_unstableSum :
    ∃ (μ : ℝ) (u : VectorH 3 0), (μ : ℂ) ∈ unstableEigenvalues D ∧ u ≠ 0 ∧
      (∀ t : ℝ≥0, profileSemigroup0 D.transportCoefficients D.stretchingCoefficients
        (D.profileCoefficientBounds 0) t u = Real.exp (μ * t) • u) ∧
      unstableSum D (ofReal ((vectorLpEquivZeroOrder 3).symm u)) =
        ofReal ((vectorLpEquivZeroOrder 3).symm u) := by
  obtain ⟨μ, hμ, u, hu0, -, hSu⟩ :=
    D.exists_profileSemigroup_eigenvector (D.profileCoefficientBounds 0)
  have hgraph : (ofReal ((vectorLpEquivZeroOrder 3).symm u), (μ : ℂ) •
      ofReal ((vectorLpEquivZeroOrder 3).symm u)) ∈ (linearizedGenerator D).graph :=
    mem_graph_generator_complexify (conj_apply_eq_exp_smul _ hSu)
  have hx0 : ofReal ((vectorLpEquivZeroOrder 3).symm u) ≠ (0 : Complexification L2) := fun h0 ↦
    hu0 ((vectorLpEquivZeroOrder 3).symm.injective
      ((ofReal_injective (h0.trans ofReal_zero.symm)).trans (_root_.map_zero _).symm))
  have hμmem : (μ : ℂ) ∈ unstableEigenvalues D := mem_unstableEigenvalues.mpr
    ⟨LinearPMap.mem_spectrum_of_mem_graph_smul hgraph hx0, by simpa using hμ⟩
  refine ⟨μ, u, hμmem, hu0, hSu, ?_⟩
  have h1 : unstableProjection D μ (ofReal ((vectorLpEquivZeroOrder 3).symm u)) =
      ofReal ((vectorLpEquivZeroOrder 3).symm u) := by
    rw [unstableProjection_eq]
    exact LinearPMap.rieszProjection_resolvent_apply_eq_self_of_mem_graph_smul
      (contourRadius_pos D).le (sphere_subset_resolventSet hμmem)
      (mem_ball_self (contourRadius_pos D)) hgraph
  rw [← h1]
  exact DFunLike.congr_fun (sum_unstableProjection_mul hμmem) _

/-- **`⊕_j X_j` has real fields other than zero**, of every small norm: for every `ε > 0` there
is a real `L²` field `y ≠ 0` with `‖y‖ ≤ ε` that is fixed by `P_u = ∑_j P_{λ_j}`, a multiple of
the unstable eigenfunction. -/
theorem exists_ne_zero_unstableSum_eq {ε : ℝ} (hε : 0 < ε) :
    ∃ y : L2, y ≠ 0 ∧ ‖y‖ ≤ ε ∧ unstableSum D (ofReal y) = ofReal y := by
  obtain ⟨-, u, -, hu0, -, hPu⟩ := exists_eigenvector_unstableSum D
  have hn : 0 < ‖(vectorLpEquivZeroOrder 3).symm u‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact norm_pos_iff.mpr hu0
  refine ⟨(ε / ‖(vectorLpEquivZeroOrder 3).symm u‖) • (vectorLpEquivZeroOrder 3).symm u,
    smul_ne_zero (div_pos hε hn).ne' (norm_pos_iff.mp hn), ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (div_pos hε hn).le, div_mul_cancel₀ _ hn.ne']
  · rw [ofReal_smul, ← Complex.coe_smul, map_smul, hPu]

/-- **A dichotomy of all unstable modes with the weight `δ` of the paper exists** (pp. 17-18).
There is an exponential dichotomy `d` of the linearized evolution from `H²` to `H³`, in the form
of PDEAtlas, such that

* its weight is `δ = ½ min{1/8, min_j Re λ_j}`,
* its projection is `P_u = ∑_j P_{λ_j}` on `H³` fields,
* a bounded operator `J` from `L²` to `H³` maps every real field `y` of `⊕_j X_j` to an `H³`
  field in its unstable subspace with the `L²` field `y`.

The unstable splitting of the time-one map on `L²` is `(P₀, W₀)` with `P₀` the real form of
`P_u` and `W₀` the real form of `G(-1)`; its rates are `δ/2 < δ < (δ + min_j Re λ_j)/2`. -/
theorem exists_rieszDichotomy :
    ∃ d : D.Dichotomy, d.η = contractionRate D ∧
      (∀ x : VectorH 3 3, complexField (d.P x) = unstableSum D (complexField x)) ∧
      ∃ J : L2 →L[ℝ] VectorH 3 3, ∀ y : L2, unstableSum D (ofReal y) = ofReal y →
        d.P (J y) = J y ∧ l2Field (J y) = y := by
  have hη := contractionRate_pos D
  -- the real unstable eigenvalue and its eigenvector
  obtain ⟨μ, u, hμmem, hu0, hSu, hPx⟩ := exists_eigenvector_unstableSum D
  have hPu : realUnstableProjection D u = u := by
    have h := complexOp_ofReal (realUnstableProjection D) u
    rw [complexOp_realUnstableProjection, hPx] at h
    exact ((vectorLpEquivZeroOrder 3).symm.injective (ofReal_injective h)).symm
  -- the stable bound, with the rate `δ/2`
  obtain ⟨M, hM⟩ := exists_norm_clm_mul_stableProjection_le D (half_pos hη)
  have hM0 : 0 ≤ M := by
    have h := (norm_nonneg _).trans (hM 0)
    rwa [NNReal.coe_zero, mul_zero, Real.exp_zero, mul_one] at h
  have hst : ∀ n : ℕ, ‖profileSemigroup 0 D.transportCoefficients D.stretchingCoefficients
      (D.profileCoefficientBounds 0) 1 ^ n * (1 - realUnstableProjection D)‖ ≤
        M * Real.exp (contractionRate D / 2 * n) := fun n ↦ by
    rw [profileSemigroup_zero_eq, ← StronglyContinuousSemigroup.natCast_eq_pow,
      ← norm_complexOp, complexOp.map_mul, complexOp.map_sub, complexOp.map_one,
      complexOp_realUnstableProjection, complexOp_profileSemigroup0,
      ← stableProjection_eq_one_sub]
    exact_mod_cast hM n
  -- the unstable bound, with the rate `κ = (δ + min_j Re λ_j)/2`
  have hrate : contractionRate D < unstableRate D := by
    have h1 := min_le_right (1 / 8 : ℝ) (unstableRate D)
    have h2 := unstableRate_pos D
    rw [contractionRate]
    linarith
  obtain ⟨M', hM'⟩ := exists_norm_unstableSumFlow_neg_le D
    (show (contractionRate D + unstableRate D) / 2 < unstableRate D by linarith)
  have hun : ∀ n : ℕ, ‖realUnstableFlow D (-1) ^ n * realUnstableProjection D‖ ≤
      M' * Real.exp (-((contractionRate D + unstableRate D) / 2 * n)) := fun n ↦ by
    rw [← norm_complexOp, complexOp.map_mul, complexOp.map_pow,
      complexOp_realUnstableProjection, complexOp_realUnstableFlow,
      unstableSumFlow_neg_one_pow_mul]
    exact hM' n n.cast_nonneg
  -- the algebra of the splitting
  have hTW : profileSemigroup 0 D.transportCoefficients D.stretchingCoefficients
      (D.profileCoefficientBounds 0) 1 * realUnstableFlow D (-1) = realUnstableProjection D :=
    complexOp_injective (by
      rw [profileSemigroup_zero_eq, complexOp.map_mul, complexOp_profileSemigroup0,
        complexOp_realUnstableFlow, complexOp_realUnstableProjection]
      have h := clm_mul_unstableSumFlow_neg D 1
      rwa [NNReal.coe_one] at h)
  have hPW : realUnstableProjection D * realUnstableFlow D (-1) = realUnstableFlow D (-1) :=
    complexOp_injective (by
      rw [complexOp.map_mul, complexOp_realUnstableFlow, complexOp_realUnstableProjection]
      exact unstableSum_mul_unstableSumFlow D (-1))
  obtain ⟨d, hdη, -, -, hdP, J, hJ⟩ := exists_profileDichotomy_of_splitting
    (D.profileCoefficientBounds 0) (D.profileCoefficientBounds 2) (D.profileCoefficientBounds 3)
    (contractionRate_le D) (contractionRate_lt_re hμmem) hu0
    (fun t ↦ by rw [profileSemigroup_zero_eq]; exact hSu t) hPu
    (isIdempotentElem_realUnstableProjection D) (finiteDimensional_range_realUnstableProjection D)
    (fun t ↦ by
      rw [profileSemigroup_zero_eq, ← realUnstableFlow_zero]
      exact commute_profileSemigroup0_realUnstableFlow D t 0)
    (fun t ↦ by
      rw [profileSemigroup_zero_eq]
      exact commute_profileSemigroup0_realUnstableFlow D t (-1))
    hTW hPW (leraySobolev_realUnstableProjection D) hM0 (half_pos hη).le (half_lt_self hη) hst
    (show contractionRate D < (contractionRate D + unstableRate D) / 2 by linarith) hun
  refine ⟨d, hdη, fun x ↦ ?_,
    J ∘L (vectorLpEquivZeroOrder 3).toContinuousLinearEquiv.toContinuousLinearMap,
    fun y hy ↦ ?_⟩
  · rw [complexField, l2Field_apply, hdP, ← complexOp_ofReal,
      complexOp_realUnstableProjection]
    rfl
  · have hy' : realUnstableProjection D (vectorLpEquivZeroOrder 3 y) =
        vectorLpEquivZeroOrder 3 y := by
      have h := complexOp_ofReal (realUnstableProjection D) (vectorLpEquivZeroOrder 3 y)
      rw [complexOp_realUnstableProjection, LinearIsometryEquiv.symm_apply_apply, hy] at h
      exact (vectorLpEquivZeroOrder 3).symm.injective (ofReal_injective h).symm
    obtain ⟨hx, hxy⟩ := hJ _ hy'
    exact ⟨hx, by
      rw [l2Field_apply]
      exact (congrArg (vectorLpEquivZeroOrder 3).symm hxy).trans
        (LinearIsometryEquiv.symm_apply_apply _ y)⟩

/-- **The dichotomy of all unstable modes**, with the weight `δ` of the paper: a chosen
dichotomy with the properties of `exists_rieszDichotomy`. -/
def rieszDichotomy : D.Dichotomy :=
  (exists_rieszDichotomy D).choose

/-- **The weight of the dichotomy is the `δ` of the paper**:
`δ = ½ min{(p-3)/(2p), min_j Re λ_j}` with `p = 4`. -/
theorem rieszDichotomy_η : (rieszDichotomy D).η = contractionRate D :=
  (exists_rieszDichotomy D).choose_spec.1

/-- **The projection of the dichotomy is `P_u = ∑_j P_{λ_j}`**, on `H³` fields. -/
theorem complexField_rieszDichotomy_P (x : VectorH 3 3) :
    complexField ((rieszDichotomy D).P x) = unstableSum D (complexField x) :=
  (exists_rieszDichotomy D).choose_spec.2.1 x

/-- **The unstable subspace of the dichotomy is `⊕_j X_j`**: an `H³` field `x` is fixed by the
projection of the dichotomy exactly when its field in complex `L²` is fixed by
`P_u = ∑_j P_{λ_j}`. -/
theorem rieszDichotomy_P_eq_iff (x : VectorH 3 3) :
    (rieszDichotomy D).P x = x ↔ unstableSum D (complexField x) = complexField x := by
  rw [← complexField_rieszDichotomy_P]
  exact ⟨fun h ↦ congrArg complexField h, fun h ↦ complexField_injective h⟩

/-- **The unstable kernel of the dichotomy of all modes is `e^{-rA} P_u Π`**, for every real
`r`: the field in complex `L²` of `Ku(r) v`, `v ∈ H²`, is `G(-r) Π v`, with the group
`G(τ) = ∑_j e^{τA_j} P_{λ_j}` on `⊕_j X_j` and the Leray projection `Π`.

Proof: `Ku(r) v` lies in the unstable subspace, and for `t > r` the evolution `e^{tL_Ũ}` maps it
to `P_u e^{(t-r)L_Ũ} Π v` (`ProfileDichotomy.semigroup_Ku_of_lt`). Apply `G(-t)`, which inverts
`e^{tL_Ũ}` on `⊕_j X_j`. -/
theorem complexField_rieszDichotomy_Ku (r : ℝ) (v : VectorH 3 2) :
    complexField ((rieszDichotomy D).Ku r v) =
      unstableSumFlow D (-r) (lerayProjection (complexField v)) := by
  obtain ⟨t, hrt⟩ : ∃ t : ℝ≥0, r < t :=
    ⟨⟨|r| + 1, by positivity⟩, (le_abs_self r).trans_lt (lt_add_one _)⟩
  have hs : 0 < (t : ℝ) - r := sub_pos.mpr hrt
  -- the evolution of `Ku(r) v`, read in complex `L²`
  have h1 : (isComplexLinear_linearizedSemigroup D).clm t
      (complexField ((rieszDichotomy D).Ku r v)) =
      unstableSum D ((isComplexLinear_linearizedSemigroup D).clm ((t : ℝ) - r).toNNReal
        (lerayProjection (complexField v))) := by
    rw [← complexField_profileSemigroup, (rieszDichotomy D).semigroup_Ku_of_lt hrt,
      complexField_rieszDichotomy_P, complexField_profileGain D hs, complexField_leraySobolev]
  -- `Ku(r) v` is in `⊕_j X_j`
  have h2 : unstableSum D (complexField ((rieszDichotomy D).Ku r v)) =
      complexField ((rieszDichotomy D).Ku r v) := by
    rw [← complexField_rieszDichotomy_P, (rieszDichotomy D).P_Ku]
  -- the algebra of the group `G` and the evolution
  have hinv : ∀ (s : ℝ≥0) (z : Complexification L2), unstableSumFlow D (-(s : ℝ))
      ((isComplexLinear_linearizedSemigroup D).clm s z) = unstableSum D z :=
    fun s z ↦ DFunLike.congr_fun (unstableSumFlow_neg_mul_clm D s) z
  have hGP : ∀ (τ : ℝ) (z : Complexification L2),
      unstableSumFlow D τ (unstableSum D z) = unstableSumFlow D τ z :=
    fun τ z ↦ DFunLike.congr_fun (unstableSumFlow_mul_unstableSum D τ) z
  have hadd : ∀ z : Complexification L2, unstableSumFlow D (-(t : ℝ)) z =
      unstableSumFlow D (-r) (unstableSumFlow D (-((((t : ℝ) - r).toNNReal : ℝ≥0) : ℝ)) z) :=
    fun z ↦ by
      have h := DFunLike.congr_fun
        (unstableSumFlow_add D (-r) (-((((t : ℝ) - r).toNNReal : ℝ≥0) : ℝ))) z
      rw [Real.coe_toNNReal _ hs.le, show -r + -((t : ℝ) - r) = -(t : ℝ) by ring] at h
      rw [Real.coe_toNNReal _ hs.le]
      exact h
  calc complexField ((rieszDichotomy D).Ku r v)
      = unstableSumFlow D (-(t : ℝ)) ((isComplexLinear_linearizedSemigroup D).clm t
          (complexField ((rieszDichotomy D).Ku r v))) := by rw [hinv, h2]
    _ = unstableSumFlow D (-(t : ℝ))
          ((isComplexLinear_linearizedSemigroup D).clm ((t : ℝ) - r).toNNReal
            (lerayProjection (complexField v))) := by rw [h1, hGP]
    _ = unstableSumFlow D (-r) (lerayProjection (complexField v)) := by
        rw [hadd, hinv, hGP]

/-- **The lift of the unstable modes to `H³`**: a bounded operator from real `L²` to `H³` that
maps every real field of `⊕_j X_j` to the `H³` field with this `L²` field
(`l2Field_unstableLift`). On other fields its values have no meaning. -/
def unstableLift : L2 →L[ℝ] VectorH 3 3 :=
  (exists_rieszDichotomy D).choose_spec.2.2.choose

variable {D}

/-- **Every real field of `⊕_j X_j` is an `H³` field** (p. 18, "`U_j⁰ ∈ X_j` are smooth"): for a
real `L²` field `y` fixed by `P_u = ∑_j P_{λ_j}`, the `H³` field `unstableLift D y` has the
`L²` field `y`. -/
theorem l2Field_unstableLift {y : L2} (hy : unstableSum D (ofReal y) = ofReal y) :
    l2Field (unstableLift D y) = y :=
  ((exists_rieszDichotomy D).choose_spec.2.2.choose_spec y hy).2

/-- **Every real field of `⊕_j X_j` is a datum of the dichotomy**: its `H³` field is in the
unstable subspace of the dichotomy. -/
theorem rieszDichotomy_P_unstableLift {y : L2} (hy : unstableSum D (ofReal y) = ofReal y) :
    (rieszDichotomy D).P (unstableLift D y) = unstableLift D y :=
  ((exists_rieszDichotomy D).choose_spec.2.2.choose_spec y hy).1

/-- The field in complex `L²` of the lift of `y ∈ ⊕_j X_j` is `y`. -/
theorem complexField_unstableLift {y : L2} (hy : unstableSum D (ofReal y) = ofReal y) :
    complexField (unstableLift D y) = ofReal y := by
  rw [complexField, l2Field_unstableLift hy]

/-- **A datum of a dichotomy is divergence free**: the field in complex `L²` of an `H³` field
in the unstable subspace of a dichotomy is fixed by the Leray projection. -/
theorem lerayProjection_complexField_of_datum {d : D.Dichotomy} {x : VectorH 3 3}
    (hx : d.P x = x) : lerayProjection (complexField x) = complexField x := by
  rw [← complexField_leraySobolev, ← hx, d.leraySobolev_P]

end NavierStokes.Nonuniqueness.Exact

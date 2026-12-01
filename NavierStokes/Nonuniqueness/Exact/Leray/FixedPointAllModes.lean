/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Leray.FixedPointLocalization
public import NavierStokes.Nonuniqueness.Exact.Leray.RieszDichotomy

/-!
# The fixed point for every admissible choice of the unstable data `U_j⁰`

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, pp. 18-19:

> […] we need to show the existence of fixed points `T(U)_s = P_s U`, `T(U)_j = P_j U`, for
> appropriately chosen `U_j⁰ = P_j U(·, 0) ∈ X_j`. […] Hence, by the Banach fixed-point theorem,
> `T` has a fixed point for each sufficiently small admissible choice of `U_j⁰`. Each fixed
> point solves (2.27), and varying `U_j⁰` yields infinitely many distinct solutions,
> distinguished by their projections at `τ = 0`, i.e., `t = 1`.

## Motivation

Does the map `T` of (2.30) have a fixed point in the unit ball of `X` for every small choice of
data in **all** unstable subspaces `X_j`, with the weight `δ` of the paper, and for the cutoff
of p. 16?

## The idea

`Exact.Leray.RieszDichotomy` has a dichotomy whose projection is `P_u = ∑_j P_{λ_j}` and whose
weight is `δ`, and `Exact.Leray.FixedPointLocalization` has the fixed point for every dichotomy and
every localization. A family `(U_j⁰)_j` of the paper is one real field `y = ∑_j U_j⁰` of `⊕_j X_j`;
its `H³` field `J y` is a datum of the dichotomy, with `‖J y‖_{H³} ≤ ‖J‖ ‖y‖_{L²}`. So for every
large `R` there is `ε > 0` such that every real `y ∈ ⊕_j X_j` with `‖y‖_{L²} ≤ ε` has exactly one
fixed point in the unit ball of `X`. At `τ = 0` the projection of the dichotomy returns `J y`, and
so `P_{λ_j} U(0) = P_{λ_j} y` for every `j`.

## Main results

All for **all** unstable profiles `D` of PDEAtlas and **all** localizations `h` of any datum
(the cutoff with a Bogovskii operator is one).

* `IsLocalization.existsUnique_fixedPoint_of_field` (`R ≥ 1` with `Γ K R^{-1/8} ≤ 1/6`, all real
  fields `y` with `R^{1/8} M_u ‖J‖ ‖y‖ ≤ 1/4`): exactly one fixed point of `T` in the unit ball
  of `X`, with the weight `e^{-δτ}` of the paper.
* `exists_pos_forall_field_small` (all `R ≥ 1`): the smallness condition holds for every real
  field of small `L²` norm.
* `IsLocalization.exists_fixedPoint_of_field`: "for each sufficiently small admissible choice of
  `U_j⁰`": for every large `R` there is `ε > 0` such that every real `y ∈ ⊕_j X_j` with
  `‖y‖ ≤ ε` has exactly one fixed point; `exists_ne_zero_unstableSum_eq` gives such `y ≠ 0`.
* `unstableSum_terminal_of_field`, `unstableProjection_terminal_of_field`: "`U_j⁰ = P_j
  U(·, 0)`": `P_u U(0) = y` and `P_{λ_j} U(0) = P_{λ_j} y` for every `j`.
* `field_injective`: "distinguished by their projections at `τ = 0`": fixed points with the same
  value at `τ = 0` have the same `y`.
* `unstableProjection_ancientLift_fixedPoint`, `unstableProjection_eq_duhamel` (all eigenvalues
  `λ_j` with positive real part, all `τ ≤ 0`, all data in the unstable subspace; the first for any
  forcing path, the second for the cutoff of PDEAtlas): the line of (2.30) for one `j`,
  `P_{λ_j} U(τ) = e^{τA_j} U_j⁰ - ∫_τ^0 e^{(τ-s)A_j} P_{λ_j} Π g(s) ds`.
* `exists_fixedPoint_of_field_bogovskii`: the same for the cutoff of the paper, built with a
  Bogovskii operator of the shells from the far field of the profile.

## Readings

* The data are real: `y` is a real field of `⊕_j X_j`, and `U_j⁰ = P_{λ_j} y`. Conjugate
  eigenvalues have conjugate components.
* The smallness is `‖y‖_{L²} ≤ ε` with `ε` depending on `R`, in place of
  `∑_j R^{α/2} ‖U_j⁰‖_{H³} ≤ η`; on the finite-dimensional space `⊕_j X_j` the two norms are
  equivalent.
* The fixed-point equation is `U = b_y + G(F + L_far U - (U·∇)U)` with the mixed Green operator
  `G` of the dichotomy: the stable integral of (2.30) with `P_s = I - P_u`, and the sum over `j`
  of the unstable integrals.

## Relations

Instances of `IsLocalization.existsUnique_fixedPoint_of_datum`, `terminal_fixedPoint_of_datum`
and `datum_injective` at `rieszDichotomy D` and the data `unstableLift D y`. The line of (2.30)
for one `j` is the second line of `fixedPoint_eq_duhamel` (all modes together) after `P_{λ_j}`, with
`complexField_rieszDichotomy_Ku`.

## What stays open

Nothing in this file. The Navier–Stokes solutions of these fixed points, with the bootstrap,
the conclusion of the proof and Theorem 1 for all modes and every localization, are in
`Exact.Leray.Family`.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace HeatEquation.WholeSpace
open PDE.Analysis.Evolution PDE.Analysis.Complexification PDE.Common
open NavierStokes.SobolevConvection NavierStokes.Selfsimilar
open scoped Sobolev BoundedContinuousFunction ENNReal

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

variable {D : Nonuniqueness.UnstableProfile}

/-- Real vector `L²(ℝ³; ℝ³)` as a Hilbert space. -/
local notation "L2" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-- The `H²` norm of the lift of a real field is at most `‖J‖ ‖y‖_{L²}`. -/
theorem norm_vectorLower_unstableLift_le (y : L2) :
    ‖vectorLower 3 2 (unstableLift D y)‖ ≤ ‖unstableLift D‖ * ‖y‖ :=
  (norm_vectorLower_le _).trans ((unstableLift D).le_opNorm y)

/-- **"Choose `η > 0` small enough"** (p. 19), for the real fields of the unstable modes: for
`R ≥ 1` there is `ε > 0` such that every real `L²` field `y` with `‖y‖ ≤ ε` satisfies the
smallness condition `R^{1/8} M_u ‖J‖ ‖y‖ ≤ 1/4` of the fixed point. -/
theorem exists_pos_forall_field_small (D : Nonuniqueness.UnstableProfile) {R : ℝ} (hR : 1 ≤ R) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : L2, ‖y‖ ≤ ε →
      cutoffWeight R * ((rieszDichotomy D).Mu * (‖unstableLift D‖ * ‖y‖)) ≤ 1 / 4 := by
  have hρ : 0 < cutoffWeight R := zero_lt_one.trans_le (one_le_cutoffWeight hR)
  set K := (rieszDichotomy D).Mu * ‖unstableLift D‖ with hK
  have hK0 : 0 ≤ K :=
    mul_nonneg (rieszDichotomy D).Mu_nonneg (ContinuousLinearMap.opNorm_nonneg _)
  refine ⟨(4 * cutoffWeight R * (K + 1))⁻¹, by positivity, fun y hy ↦ ?_⟩
  calc cutoffWeight R * ((rieszDichotomy D).Mu * (‖unstableLift D‖ * ‖y‖))
      = cutoffWeight R * K * ‖y‖ := by
        rw [hK]
        ring
    _ ≤ cutoffWeight R * K * (4 * cutoffWeight R * (K + 1))⁻¹ :=
        mul_le_mul_of_nonneg_left hy (mul_nonneg hρ.le hK0)
    _ ≤ 1 / 4 := by
        rw [mul_inv_le_iff₀ (by positivity)]
        nlinarith

namespace IsLocalization

variable {uin : ℝ^3 → ℝ^3} {uloc w : ℝ → ℝ^3 → ℝ^3} (h : IsLocalization uin uloc w)

/-- **The fixed point of `T` for a real field of the unstable modes** (pp. 18-19), with the
weight `δ` of the paper and for every localization. Let `R ≥ 1` be so large that
`Γ K R^{-1/8} ≤ 1/6`, and let the real `L²` field `y` satisfy `R^{1/8} M_u ‖J‖ ‖y‖ ≤ 1/4`. Then
exactly one path `u` with `‖U‖_X ≤ 1` solves `u = b_y + G(f + L u - B(u, u))`, where `b_y` is
the free path of the `H³` field of `y`, `G` is the Green operator of the dichotomy of all
unstable modes, and `L`, `f` are the paths of `L_far` and `F` of the localization. For
`y ∈ ⊕_j X_j` the unstable part of `U(0)` is `y` (`unstableSum_terminal_of_field`). -/
theorem existsUnique_fixedPoint_of_field {R : ℝ} (hR : 1 ≤ R)
    (hRlarge : (rieszDichotomy D).greenConstant * h.coefficientBound D * (cutoffWeight R)⁻¹ ≤
      1 / 6) {y : L2}
    (hsmall : cutoffWeight R * ((rieszDichotomy D).Mu * (‖unstableLift D‖ * ‖y‖)) ≤ 1 / 4) :
    ∃! u : Iic (0 : ℝ) →ᵇ VectorH 3 3, Contraction.xNorm (cutoffWeight R) u ≤ 1 ∧
      u = unstablePath (rieszDichotomy D) (unstableLift D y) +
        (rieszDichotomy D).green (fullPathForcing
          (h.coefficientPath (rieszDichotomy D) (zero_lt_one.trans_le hR)) (-convection)
          (h.forcingPath (rieszDichotomy D) hR) u) :=
  h.existsUnique_fixedPoint_of_datum (rieszDichotomy D) hR hRlarge
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_vectorLower_unstableLift_le y)
      (rieszDichotomy D).Mu_nonneg) (zero_le_one.trans (one_le_cutoffWeight hR))).trans hsmall)

/-- **"`T` has a fixed point for each sufficiently small admissible choice of `U_j⁰`"**
(p. 19), for all unstable modes and every localization. There is `R₀ ≥ 1` such that for every
`R ≥ R₀` there is `ε > 0` with: every real `L²` field `y` with `‖y‖ ≤ ε` has exactly one fixed
point of `T` in the unit ball of `X`. The data of the paper are the `y ∈ ⊕_j X_j`, and some of
them are not zero (`exists_ne_zero_unstableSum_eq`). -/
theorem exists_fixedPoint_of_field :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (R : ℝ) (hR : 1 ≤ R), R₀ ≤ R → ∃ ε : ℝ, 0 < ε ∧ ∀ y : L2, ‖y‖ ≤ ε →
      ∃! u : Iic (0 : ℝ) →ᵇ VectorH 3 3, Contraction.xNorm (cutoffWeight R) u ≤ 1 ∧
        u = unstablePath (rieszDichotomy D) (unstableLift D y) +
          (rieszDichotomy D).green (fullPathForcing
            (h.coefficientPath (rieszDichotomy D) (zero_lt_one.trans_le hR)) (-convection)
            (h.forcingPath (rieszDichotomy D) hR) u) := by
  obtain ⟨R₀, h1, hR₀⟩ := h.exists_radius (rieszDichotomy D)
  refine ⟨R₀, h1, fun R hR hRR ↦ ?_⟩
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_forall_field_small D hR
  exact ⟨ε, hε, fun y hy ↦ h.existsUnique_fixedPoint_of_field hR (hR₀ R hRR) (hsmall y hy)⟩

end IsLocalization

/-- **"`U_j⁰ = P_j U(·, 0)`", all modes together** (p. 18): the fixed point of a real field
`y ∈ ⊕_j X_j` has `P_u U(0) = y`, with `P_u = ∑_j P_{λ_j}`. For any coefficient path `L` and
forcing path `f`. -/
theorem unstableSum_terminal_of_field {L : Iic (0 : ℝ) →ᵇ (VectorH 3 3 →L[ℝ] VectorH 3 2)}
    {f : Iic (0 : ℝ) →ᵇ VectorH 3 2} {y : L2} (hy : unstableSum D (ofReal y) = ofReal y)
    {u : Iic (0 : ℝ) →ᵇ VectorH 3 3}
    (hu : u = unstablePath (rieszDichotomy D) (unstableLift D y) +
      (rieszDichotomy D).green (fullPathForcing L (-convection) f u)) :
    unstableSum D (complexField (u ⟨0, self_mem_Iic⟩)) = ofReal y := by
  rw [← complexField_rieszDichotomy_P,
    terminal_fixedPoint_of_datum (rieszDichotomy_P_unstableLift hy) hu,
    complexField_unstableLift hy]

/-- **"`U_j⁰ = P_j U(·, 0)`"** (p. 18), for each unstable eigenvalue `λ_j`: the fixed point of a
real field `y ∈ ⊕_j X_j` has `P_{λ_j} U(0) = P_{λ_j} y`, the component `U_j⁰` of `y` in
`X_j`. -/
theorem unstableProjection_terminal_of_field
    {L : Iic (0 : ℝ) →ᵇ (VectorH 3 3 →L[ℝ] VectorH 3 2)} {f : Iic (0 : ℝ) →ᵇ VectorH 3 2}
    {y : L2} (hy : unstableSum D (ofReal y) = ofReal y) {u : Iic (0 : ℝ) →ᵇ VectorH 3 3}
    (hu : u = unstablePath (rieszDichotomy D) (unstableLift D y) +
      (rieszDichotomy D).green (fullPathForcing L (-convection) f u))
    {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) :
    unstableProjection D μ (complexField (u ⟨0, self_mem_Iic⟩)) =
      unstableProjection D μ (ofReal y) := by
  rw [← unstableSum_terminal_of_field hy hu]
  exact (DFunLike.congr_fun (unstableProjection_mul_sum hμ) _).symm

/-- **"Varying `U_j⁰` yields infinitely many distinct solutions, distinguished by their
projections at `τ = 0`"** (p. 19), for all unstable modes: fixed points of two real fields of
`⊕_j X_j` with the same value at `τ = 0` have the same field. -/
theorem field_injective {L : Iic (0 : ℝ) →ᵇ (VectorH 3 3 →L[ℝ] VectorH 3 2)}
    {f : Iic (0 : ℝ) →ᵇ VectorH 3 2} {y y' : L2} (hy : unstableSum D (ofReal y) = ofReal y)
    (hy' : unstableSum D (ofReal y') = ofReal y') {u u' : Iic (0 : ℝ) →ᵇ VectorH 3 3}
    (hu : u = unstablePath (rieszDichotomy D) (unstableLift D y) +
      (rieszDichotomy D).green (fullPathForcing L (-convection) f u))
    (hu' : u' = unstablePath (rieszDichotomy D) (unstableLift D y') +
      (rieszDichotomy D).green (fullPathForcing L (-convection) f u'))
    (h : u ⟨0, self_mem_Iic⟩ = u' ⟨0, self_mem_Iic⟩) : y = y' :=
  ofReal_injective (by
    rw [← unstableSum_terminal_of_field hy hu, ← unstableSum_terminal_of_field hy' hu', h])

/-- **(2.30), the line of one unstable eigenvalue** (p. 18), for any forcing path `g`. Let
`u = b_x + G g` be a fixed point for the dichotomy of all unstable modes, with a datum `x` in
its unstable subspace. Then for every eigenvalue `λ_j` with positive real part and every
`τ ≤ 0`, in complex `L²`,

`P_{λ_j} U(τ) = e^{τA_j} P_{λ_j} x - ∫_τ^0 e^{(τ-s)A_j} P_{λ_j} Π g(s) ds`,

where `U` and `g` are the decoded paths and `unstableFlow D μ τ` is `e^{τA_j} P_{λ_j}`. This is
the printed line `T(U)_j(τ) = e^{τA_j} U_j⁰ - ∫_τ^0 e^{(τ-s)A_j} P_{λ_j}(…)(s) ds` with
`U_j⁰ = P_{λ_j} x`. For the datum `x = unstableLift D y` of a real field `y ∈ ⊕_j X_j` the first
term is `e^{τA_j} P_{λ_j} y` (`complexField_unstableLift`).

Proof: the unstable component of the fixed point is
`P U(τ) = Ku(-τ) x - ∫_τ^0 Ku(s - τ) g(s) ds`
(`ProfileDichotomy.projection_ancientLift_fixedPoint`). In complex `L²` the kernel is
`Ku(r) = G(-r) Π` (`complexField_rieszDichotomy_Ku`). The projection `P_{λ_j}` commutes with the
integral and picks `e^{-rA_j} P_{λ_j}` out of `G(-r)`. -/
theorem unstableProjection_ancientLift_fixedPoint {g : Iic (0 : ℝ) →ᵇ VectorH 3 2}
    {x : VectorH 3 3} (hx : (rieszDichotomy D).P x = x) {u : Iic (0 : ℝ) →ᵇ VectorH 3 3}
    (hu : u = unstablePath (rieszDichotomy D) x + (rieszDichotomy D).green g)
    {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) {τ : ℝ} (hτ : τ ≤ 0) :
    unstableProjection D μ (complexField (ancientLift (rieszDichotomy D).η u τ)) =
      unstableFlow D μ τ (complexField x) -
        ∫ s in τ..0, unstableFlow D μ (τ - s) (lerayProjection
          (complexField (ancientLift (2 * (rieszDichotomy D).η) g s))) := by
  -- the unstable component, in `H³`
  have h := (rieszDichotomy D).projection_ancientLift_fixedPoint hu hτ
  rw [ancientLift_unstablePath (d := rieszDichotomy D) x hτ, (rieszDichotomy D).P_Ku,
    backwardDuhamel] at h
  -- `P_{λ_j}` after the field in complex `L²`: a bounded real-linear operator on `H³`
  obtain ⟨A, hA⟩ : ∃ A : VectorH 3 3 →L[ℝ] PDE.Analysis.Complexification L2,
      ∀ y, A y = unstableProjection D μ (complexField y) :=
    ⟨((unstableProjection D μ).restrictScalars ℝ).comp (ofRealCLM.comp l2Field), fun _ ↦ rfl⟩
  have hKu : ∀ (r : ℝ) (v : VectorH 3 2), A ((rieszDichotomy D).Ku r v) =
      unstableFlow D μ (-r) (lerayProjection (complexField v)) := fun r v ↦ by
    rw [hA, complexField_rieszDichotomy_Ku]
    exact DFunLike.congr_fun (unstableProjection_mul_unstableSumFlow hμ (-r)) _
  have hint : IntervalIntegrable (fun s ↦ (rieszDichotomy D).Ku (s - τ)
      (ancientLift (2 * (rieszDichotomy D).η) g s)) volume τ 0 :=
    (continuous_backwardIntegrand (rieszDichotomy D).continuous_Ku
      (ancientLift (2 * (rieszDichotomy D).η) g).continuous τ).intervalIntegrable _ _
  have hP : A ((rieszDichotomy D).P (ancientLift (rieszDichotomy D).η u τ)) =
      A (ancientLift (rieszDichotomy D).η u τ) := by
    rw [hA, hA, complexField_rieszDichotomy_P]
    exact DFunLike.congr_fun (unstableProjection_mul_sum hμ) _
  rw [← hA, ← hP, h, map_sub, hKu, neg_neg, complexField_vectorLower,
    lerayProjection_complexField_of_datum hx, ← A.intervalIntegral_comp_comm hint]
  refine congrArg (fun z ↦ unstableFlow D μ τ (complexField x) - z) ?_
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change A ((rieszDichotomy D).Ku (s - τ) (ancientLift (2 * (rieszDichotomy D).η) g s)) = _
  rw [hKu, neg_sub]

/-- **(2.30), the line of `T(U)_j`** (p. 18), for the cutoff of PDEAtlas: a fixed point
`U = T(U)` for the dichotomy of all unstable modes, with a datum `x` in its unstable subspace,
satisfies for every eigenvalue `λ_j` with positive real part and every `τ ≤ 0`

`P_{λ_j} U(τ) = e^{τA_j} U_j⁰ - ∫_τ^0 e^{(τ-s)A_j} P_{λ_j} Π (F + L_far U - (U·∇)U)(s) ds`,

in complex `L²`, with `U_j⁰ = P_{λ_j} x`. The forcing is `L_far U + F + N(U, U)` of (2.30)
before the Leray projection `Π`. The line of `T(U)_s` is the first part of
`fixedPoint_eq_duhamel`. -/
theorem unstableProjection_eq_duhamel {R : ℝ} {x : VectorH 3 3} (hx : (rieszDichotomy D).P x = x)
    {u : Iic (0 : ℝ) →ᵇ VectorH 3 3}
    (hu : u = unstablePath (rieszDichotomy D) x +
      (rieszDichotomy D).green (cutoffPathForcing D R (rieszDichotomy D).η u))
    {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D) {τ : ℝ} (hτ : τ ≤ 0) :
    unstableProjection D μ (complexField (ancientLift (rieszDichotomy D).η u τ)) =
      unstableFlow D μ τ (complexField x) -
        ∫ s in τ..0, unstableFlow D μ (τ - s) (lerayProjection (complexField
          (correctionForcing D R (ancientLift (rieszDichotomy D).η u) s))) := by
  rw [unstableProjection_ancientLift_fixedPoint hx hu hμ hτ]
  refine congrArg (fun z ↦ unstableFlow D μ τ (complexField x) - z) ?_
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hτ] at hs
  rw [ancientLift_cutoffPathForcing D R (rieszDichotomy D).η_le u hs.2]

variable (D) in
/-- **The fixed point for the cutoff of the paper and all unstable modes** (pp. 16-19). For the
far field `u_in(x) = |x|⁻¹ A(x/|x|)` of an unstable profile there is a Bogovskii operator `B` of
the shells such that `u_loc = χ u_in - B(∇χ·u_in)`, `w = (1 - χ) u_in + B(∇χ·u_in)` is a
localization, and for every large `R` there is `ε > 0` such that every real `L²` field `y` with
`‖y‖ ≤ ε` has exactly one fixed point of `T` in the unit ball of `X`, with the weight `δ` of the
paper. For `y ∈ ⊕_j X_j` its unstable part at `τ = 0` is `y`. -/
theorem exists_fixedPoint_of_field_bogovskii :
    ∃ (B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3)
      (h : IsLocalization (fun x ↦ ‖x‖⁻¹ • D.A x) (bogovskiiDatum B fun x ↦ ‖x‖⁻¹ • D.A x)
        (bogovskiiRemainder B fun x ↦ ‖x‖⁻¹ • D.A x)),
      IsBogovskiiShell B ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (R : ℝ) (hR : 1 ≤ R), R₀ ≤ R →
        ∃ ε : ℝ, 0 < ε ∧ ∀ y : L2, ‖y‖ ≤ ε →
          ∃! u : Iic (0 : ℝ) →ᵇ VectorH 3 3, Contraction.xNorm (cutoffWeight R) u ≤ 1 ∧
            u = unstablePath (rieszDichotomy D) (unstableLift D y) +
              (rieszDichotomy D).green (fullPathForcing
                (h.coefficientPath (rieszDichotomy D) (zero_lt_one.trans_le hR)) (-convection)
                (h.forcingPath (rieszDichotomy D) hR) u) := by
  obtain ⟨B, hB, h⟩ := isLocalization_bogovskii (fun x _ hc ↦ D.farField_smul x hc)
    (fun _ hx ↦ D.contDiffAt_farField hx) D.datum_divergenceFree
  exact ⟨B, h, hB, h.exists_fixedPoint_of_field⟩

end NavierStokes.Nonuniqueness.Exact

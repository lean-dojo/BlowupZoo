/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.CorrectionRegularity
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.CutoffField
public import Upstream.PDEAtlas.Fluid.NavierStokes.Selfsimilar.AncientMildRegularity

/-!
# A correction of the localized problem, and its regularity at every order

## Motivation

Hou, Wang and Yang (arXiv:2509.25116v3, p. 20) write: "The smoothing estimates and (2.30)
bootstrap the correction to all spatial Sobolev orders on each positive-time interval". PDEAtlas
proves this for one path, the fixed point of its chosen dichotomy with a datum on one
eigenvector, and for its explicit cutoff. Which properties of the path do the bootstrap and
the construction of the solution use?

## The idea

A path `U_cor` in vector `H³` is called a correction (`IsCorrection`) when it is continuous, and
on `τ ≤ 0` it is bounded and divergence free and solves (2.27) in free forward mild form,

`U_cor(τ) = S₀(τ - σ) U_cor(σ) + ∫_σ^τ Π S₀(τ - r) (F(r) + A(r) U_cor(r)) dr`, `σ ≤ τ ≤ 0`,

with the cutoff forcing `F` and the operator `A(r)` frozen at `U_cor(r)`. The path need not come
from a fixed point, and no rate of decay as `τ → -∞` is asked.

The bootstrap is an induction over the order. If the path is continuous in vector `Hᵐ⁺¹` and
solves the equation there, parabolic smoothing on the half line `τ ≤ 0`
(`ancientMild_memSobolev_succ`) gives a continuous path in vector `Hᵐ⁺²` with the same equation
one order higher, whose lowering is the given path.

## Main results

All for **all** localizations `L` of the far field of an unstable profile.

* `IsCorrection` (definition): a correction of the localized problem.
* `IsCorrectionLift` (definition): a path in vector `Hᵐ⁺¹` that lowers to `U_cor` and solves the
  equation of order `m`.
* `IsCorrectionLift.succ` (all orders `m` with `3 < 2m`, all paths `U_cor`, all lifts): one step
  of the bootstrap.
* `exists_correctionLift` (all corrections, all `m` with `3 < 2m`): a correction is a continuous
  path in vector `Hᵐ⁺¹` on `τ ≤ 0` and solves the equation there.
* `correctionForcing`, `correctionForcing_sub_transport`: the right side of (2.27) along a path
  in vector `H³`, and the integrand of the free form at order two.

## Relations

The definitions and proofs are those of PDEAtlas's `CorrectionRegularity`, and
`correctionForcing` and `continuous_correctionForcing` those of its `AncientFamilyEquation` and
`ForwardMild`, with its remainder replaced by the remainder of `L` and its path replaced by
`U_cor`. `IsCorrection` is new. PDEAtlas's
`IsCorrectionLift D R s m hm V` is `IsCorrectionLift` for the explicit localization and the
path `ancientLift η (ancientCorrection D R s)`, by `Iff.rfl`. The step of the induction is a
case of the staged `ancientMild_memSobolev_succ`, like `IsForwardLift.succ`. Uses
`vectorLower_mixedConvection`. Used by the modules of this folder after it.

## What stays open

Nothing in this file. That a fixed point of (2.30) is a correction is
`NavierStokes.Nonuniqueness.Exact.IsLocalization.isCorrection_of_fixedPoint`
(`Exact/Leray/Family.lean`), and for PDEAtlas's fixed point `isCorrection_ancientCorrection`
(`AncientFamily`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Analysis.Evolution
open NavierStokes.SobolevConvection NavierStokes.Selfsimilar
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true


variable {D : UnstableProfile} (L : D.Localization)

/-! ### Lowering the cutoff coefficient and forcing -/

/-- Forgetting the top order of the cutoff field of order `k + 1` gives the cutoff field of
order `k`. -/
theorem lowerOrderCLM_cutoffSobolev (k : ℕ) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 4 ≤ r) (τ : ℝ)
    (i : Fin 3) :
    lowerOrderCLM (Nat.le_succ k) (cutoffSobolev L (k + 1) hr τ i) =
      cutoffSobolev L k hr τ i := by
  apply wkpBaseCoordinateCLM_injective isOpen_univ
  rw [wkpBaseCoordinateCLM_lowerOrderCLM]
  refine Lp.ext ?_
  have h := (baseRepresentative_cutoffSobolev L (k + 1) hr τ i).trans
    (baseRepresentative_cutoffSobolev L k hr τ i).symm
  simpa only [domainMeasure, Measure.restrict_univ, baseRepresentative,
    wkpBaseCoordinateCLM_apply] using h

/-- Forgetting the top order of the cutoff coefficient of order `k + 1` gives the cutoff
coefficient of order `k`. -/
theorem vectorLower_cutoffCoefficient (k : ℕ) (τ : ℝ) (v : VectorH 3 (k + 2)) :
    vectorLower 3 k (cutoffCoefficient L (k + 1) τ v) =
      cutoffCoefficient L k τ (vectorLower 3 (k + 1) v) := by
  have h := vectorLowerOrderCLM_profileTransport (Nat.le_succ k)
    (cutoffSobolev L (k + 2) le_top τ) v
  simp only [lowerOrderCLM_cutoffSobolev] at h
  exact h

/-- Forgetting the top order of the unprojected cutoff forcing of order `k + 1` gives the
unprojected cutoff forcing of order `k`. -/
theorem vectorLower_cutoffConvection (k : ℕ) (τ : ℝ) :
    vectorLower 3 k (cutoffConvection L (k + 1) τ) = cutoffConvection L k τ := by
  refine PiLp.ext fun j ↦ WkpSpaceOn.ext_of_base_ae isOpen_univ _ _ ?_
  simp only [domainMeasure, Measure.restrict_univ]
  have h := (cutoffConvection_base_ae L (k + 1) τ j).trans
    (cutoffConvection_base_ae L k τ j).symm
  rw [← baseRepresentative_lowerOrderCLM (Nat.le_succ k)] at h
  exact h

/-- Forgetting the top order of the cutoff forcing of order `k + 1` gives the cutoff forcing of
order `k`. -/
theorem vectorLower_cutoffForcing (k : ℕ) (τ : ℝ) :
    vectorLower 3 k (cutoffForcing L (k + 1) τ) = cutoffForcing L k τ := by
  rw [cutoffForcing, cutoffForcing, map_neg, vectorLower_leraySobolev,
    vectorLower_cutoffConvection]

/-! ### The operator family of the correction equation -/

/-- The linear part of the correction equation at order `m`, with the convection coefficient
frozen at `w ∈ Hᵐ`: `v ↦ L_far(τ) v - B v - (w·∇) v` from vector `Hᵐ⁺¹` to vector `Hᵐ`, with the
cutoff coefficient `L_far`, the transport `B` of the linearization at the profile and the
unprojected convection. -/
def correctionOperator (m : ℕ) (hm : (3 : ℝ) < 2 * m) (τ : ℝ) (w : VectorH 3 m) :
    VectorH 3 (m + 1) →L[ℝ] VectorH 3 m :=
  cutoffCoefficient L m τ - (D.profileCoefficientBounds m).transport - mixedConvection m hm w

/-- Forgetting the top order of the operator of order `m + 1` gives the operator of order `m`
frozen at the lowered coefficient. -/
theorem vectorLower_correctionOperator {m : ℕ} (hm : (3 : ℝ) < 2 * m)
    (hm' : (3 : ℝ) < 2 * (m + 1 : ℕ)) (τ : ℝ) (w : VectorH 3 (m + 1)) (v : VectorH 3 (m + 2)) :
    vectorLower 3 m (correctionOperator L (m + 1) hm' τ w v) =
      correctionOperator L m hm τ (vectorLower 3 m w) (vectorLower 3 (m + 1) v) := by
  simp only [correctionOperator, sub_apply, map_sub]
  rw [vectorLower_cutoffCoefficient, ProfileCoefficientBounds.vectorLower_transport
    (D.profileCoefficientBounds (m + 1)) (D.profileCoefficientBounds m),
    vectorLower_mixedConvection hm hm']

/-- A coefficient path continuous on a set gives an operator family continuous on it in the
operator norm. -/
theorem continuousOn_correctionOperator {m : ℕ} (hm : (3 : ℝ) < 2 * m) {w : ℝ → VectorH 3 m}
    {S : Set ℝ} (hw : ContinuousOn w S) :
    ContinuousOn (fun τ ↦ correctionOperator L m hm τ (w τ)) S :=
  (((continuous_cutoffCoefficient L m).continuousOn).sub continuousOn_const).sub
    ((mixedConvection m hm).continuous.comp_continuousOn hw)

/-- The right side `F(σ) + L_far(σ) v(σ) - (v(σ)·∇)v(σ)` of (2.27) along a path `v` in vector
`H³`, without the linearization at the profile: the cutoff forcing and the cutoff coefficient at
order two, which carry the Leray projection, and the convection, which does not. The kernel of
the mild equation applies the projection. -/
def correctionForcing (v : ℝ → VectorH 3 3) (σ : ℝ) : VectorH 3 2 :=
  cutoffForcing L 2 σ + cutoffCoefficient L 2 σ (v σ) - convection (v σ) (v σ)

/-- The right side of (2.27) along a continuous path in vector `H³` is continuous. -/
theorem continuous_correctionForcing {v : ℝ → VectorH 3 3} (hv : Continuous v) :
    Continuous (correctionForcing L v) :=
  ((continuous_cutoffForcing L 2).add ((continuous_cutoffCoefficient L 2).clm_apply hv)).sub
    ((convection.continuous.comp hv).clm_apply hv)

/-- At order two the integrand of the free forward mild equation is the cutoff forcing plus the
operator frozen at the path. -/
theorem correctionForcing_sub_transport (hm : (3 : ℝ) < 2 * (2 : ℕ)) (v : ℝ → VectorH 3 3)
    (r : ℝ) :
    correctionForcing L v r - (D.profileCoefficientBounds 2).transport (v r) =
      cutoffForcing L 2 r + correctionOperator L 2 hm r (vectorLower 3 2 (v r)) (v r) := by
  simp only [correctionForcing, correctionOperator, sub_apply,
    ← convection_eq_mixedConvection hm]
  abel

/-! ### The induction over the order -/

/-- The integrand `F(r) + A_m(r) V(r)` of the forward mild equation of a path `V` in vector
`Hᵐ⁺¹`: the cutoff forcing plus the operator family frozen at `V` in vector `Hᵐ`. -/
def liftForcing (m : ℕ) (hm : (3 : ℝ) < 2 * m) (V : ℝ → VectorH 3 (m + 1)) (r : ℝ) :
    VectorH 3 m :=
  cutoffForcing L m r + correctionOperator L m hm r (vectorLower 3 m (V r)) (V r)

/-- A path continuous on a set has an integrand continuous on it. -/
theorem continuousOn_liftForcing {m : ℕ} (hm : (3 : ℝ) < 2 * m) {V : ℝ → VectorH 3 (m + 1)}
    {S : Set ℝ} (hV : ContinuousOn V S) : ContinuousOn (liftForcing L m hm V) S :=
  (continuous_cutoffForcing L m).continuousOn.add
    ((continuousOn_correctionOperator L hm
      ((vectorLower 3 m).continuous.comp_continuousOn hV)).clm_apply hV)

variable (Uc : ℝ → VectorH 3 3)

/-- `V` is the path `U_cor` in vector `Hᵐ⁺¹` on `τ ≤ 0`: a continuous path there whose lowering
to vector `H³` is `U_cor`, solving for `σ ≤ τ ≤ 0`

`V(τ) = S₀(τ - σ) V(σ) + ∫_σ^τ Π S₀(τ - r) (F(r) + A_m(r) V(r)) dr`

with the cutoff forcing `F` and the operator family `A_m` frozen at `V` in vector `Hᵐ`
(`liftForcing`). -/
def IsCorrectionLift (m : ℕ) (hm : (3 : ℝ) < 2 * m) (V : ℝ → VectorH 3 (m + 1)) : Prop :=
  ContinuousOn V (Iic 0) ∧
    (∀ τ ≤ 0, vectorLowerOrderCLM (three_le_succ_of_three_lt_two_mul hm) (V τ) = Uc τ) ∧
    ∀ σ τ, σ ≤ τ → τ ≤ 0 → V τ = vectorSelfsimilarHeat 3 (m + 1) (τ - σ).toNNReal (V σ) +
      ∫ r in σ..τ, projectedSelfsimilarHeatGainKernel 3 m (τ - r) (liftForcing L m hm V r)

/-- **A correction of the localized problem**: a continuous path `U_cor` in vector `H³` that on
`τ ≤ 0` is bounded and divergence free, and solves the correction equation (2.27) of Hou, Wang
and Yang in free forward mild form: for `σ ≤ τ ≤ 0`,

`U_cor(τ) = S₀(τ - σ) U_cor(σ) + ∫_σ^τ Π S₀(τ - r) (F(r) + A(r) U_cor(r)) dr`,

with the free self-similar evolution `S₀`, the cutoff forcing `F`, and
`A(r) v = L_far(r) v - B v - (U_cor(r)·∇) v`, where `B` is the transport of the linearization at
the profile. These are the properties of the path that the construction of the solution uses.
No rate of decay as `τ → -∞` is asked. -/
structure IsCorrection : Prop where
  /-- The path is continuous. Only its values at `τ ≤ 0` enter the other clauses; a path that is
  continuous on `τ ≤ 0` can be continued by its value at `τ = 0`. -/
  continuous : Continuous Uc
  /-- The path solves (2.27) in free forward mild form. -/
  eq_forward : ∀ σ τ, σ ≤ τ → τ ≤ 0 → Uc τ = vectorSelfsimilarHeat 3 3 (τ - σ).toNNReal (Uc σ) +
    ∫ r in σ..τ, projectedSelfsimilarHeatGainKernel 3 2 (τ - r)
      (liftForcing L 2 (by norm_num) Uc r)
  /-- On `τ ≤ 0` the path is divergence free: the Leray projection of vector `H³` fixes it. -/
  leraySobolev_eq : ∀ τ ≤ 0, leraySobolev 3 3 (Uc τ) = Uc τ
  /-- On `τ ≤ 0` the path is bounded in vector `H³`. -/
  bounded : ∃ M, ∀ τ ≤ 0, ‖Uc τ‖ ≤ M

variable {L Uc}

/-- A correction is continuous on `τ ≤ 0`. -/
theorem IsCorrection.continuousOn (hUc : L.IsCorrection Uc) : ContinuousOn Uc (Iic 0) :=
  hUc.continuous.continuousOn

/-- A correction is its own lift of order three. -/
theorem isCorrectionLift_two (hUc : L.IsCorrection Uc) (hm : (3 : ℝ) < 2 * (2 : ℕ)) :
    IsCorrectionLift L Uc 2 hm Uc :=
  ⟨hUc.continuousOn, fun _ _ ↦ vectorLowerOrderCLM_refl_apply _, hUc.eq_forward⟩

/-- One step of the induction: a lift of order `m + 1` gives a lift of order `m + 2`. This is
parabolic smoothing on the half line (`ancientMild_memSobolev_succ`) for the operator family of
the correction equation. -/
theorem IsCorrectionLift.succ {m : ℕ} {hm : (3 : ℝ) < 2 * m} {V : ℝ → VectorH 3 (m + 1)}
    (hV : IsCorrectionLift L Uc m hm V) :
    ∃ W : ℝ → VectorH 3 (m + 2), IsCorrectionLift L Uc (m + 1) (three_lt_two_mul_succ hm) W := by
  obtain ⟨hVc, hVlow, hVeq⟩ := hV
  have hm' := three_lt_two_mul_succ hm
  obtain ⟨W, hWc, hWlow, hWeq⟩ := ancientMild_memSobolev_succ
    (A₀ := correctionOperator L m hm) (A := correctionOperator L (m + 1) hm')
    (f := cutoffForcing L (m + 1)) (fun r _ ↦ vectorLower_correctionOperator L hm hm' r)
    (continuous_cutoffForcing L (m + 1)).continuousOn hVc
    (continuousOn_correctionOperator L hm ((vectorLower 3 m).continuous.comp_continuousOn hVc))
    (continuousOn_correctionOperator L hm' hVc)
    (fun σ τ hστ hτ ↦ by
      simp only [vectorLower_cutoffForcing]
      exact hVeq σ τ hστ hτ)
  exact ⟨W, hWc, fun τ hτ ↦ by
    rw [← hVlow τ hτ, ← hWlow τ hτ, vectorLower, vectorLowerOrderCLM_trans_apply], hWeq⟩

/-- **Regularity of a correction at every order** (Hou, Wang and Yang, p. 20: "bootstrap the
correction to all spatial Sobolev orders"). For every order `m ≥ 2` a correction is a continuous
path in vector `Hᵐ⁺¹` on `τ ≤ 0`, solving the free forward mild equation in vector `Hᵐ⁺¹`. -/
theorem exists_correctionLift (hUc : L.IsCorrection Uc) :
    ∀ (m : ℕ) (hm : (3 : ℝ) < 2 * m), ∃ V : ℝ → VectorH 3 (m + 1),
      IsCorrectionLift L Uc m hm V := by
  have key : ∀ k : ℕ, ∃ V : ℝ → VectorH 3 (k + 2 + 1),
      IsCorrectionLift L Uc (k + 2) (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
        V := by
    intro k
    induction k with
    | zero => exact ⟨_, isCorrectionLift_two hUc _⟩
    | succ k ih =>
      obtain ⟨V, hV⟩ := ih
      exact hV.succ
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by
    have h := three_le_succ_of_three_lt_two_mul hm
    omega⟩
  exact key k

/-- At every `τ ≤ 0` a correction lies in vector `Hᵐ` for every `m ≥ 3`. -/
theorem exists_vectorLowerOrderCLM_eq (hUc : L.IsCorrection Uc) {m : ℕ} (hm : 3 ≤ m) {τ : ℝ}
    (hτ : τ ≤ 0) : ∃ v : VectorH 3 m, vectorLowerOrderCLM hm v = Uc τ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : (3 : ℝ) < 2 * k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    linarith
  obtain ⟨V, -, hVlow, -⟩ := exists_correctionLift hUc k hk
  exact ⟨V τ, hVlow τ hτ⟩

/-- PDEAtlas's lift of its ancient correction is a lift for its explicit localization and the
path `ancientLift η (ancientCorrection D R s)`. -/
theorem isCorrectionLift_explicitLocalization (D : UnstableProfile) {R : ℝ} (hR : 0 < R) (s : ℝ)
    {m : ℕ} {hm : (3 : ℝ) < 2 * m} {V : ℝ → VectorH 3 (m + 1)} :
    IsCorrectionLift (D.explicitLocalization R hR)
      (ancientLift D.dichotomy.η (ancientCorrection D R s)) m hm V ↔
        Nonuniqueness.IsCorrectionLift D R s m hm V :=
  Iff.rfl

end NavierStokes.Nonuniqueness.UnstableProfile.Localization

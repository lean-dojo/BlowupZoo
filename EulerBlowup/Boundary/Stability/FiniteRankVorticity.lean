/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.Rate
public import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
public import BoussinesqBlowup.Boundary.Analysis.HolderGap
public import BoussinesqBlowup.Boundary.FiniteRank.Regularity

/-!
# The finite-rank vorticity of a bootstrap history of 3D Euler

## Motivation

The 3D velocity estimates of the Euler proof need the vorticity in a weighted class. The
vorticity `ω̂₂` of the finite-rank part `Ŵ₂` is a time integral of the vorticities of the modes
against coefficients that depend on the solution. Which facts about the modes, and which bounds
of the coefficients, put `ω̂₂` in the weighted class uniformly in time? (step 4 of the Euler
outline; the facts about the modes are the hypothesis `ModeVorticityCertificates` of the Euler
theorems; questions `bb-steps`, `bb-euler` and `bb-assumed`)

## The idea

The rate estimate behind Part I (6.111) and the far-field bounds of Proposition 6.15 use the
vorticity `ω̂₂` of the finite-rank part `Ŵ₂ = ∑_m ∫₀ᵗ b_m(s) F̂_m(t - s) ds` of the Euler split in
the weighted class `‖w₂ ω̂₂‖_{X₁} ≤ C_V`, `|ω̂₂(y)| ≤ C_V |y|`, `w₂ = |x|²/(1 + |x|²)`
(`FiniteRankVorticityBound`), a consequence of (6.92). This module derives it from
time-integrated budgets of the vorticity of the modes (a structure of hypotheses of the same
kind as `SpaceTimeCertificates`) and from bounds of the modified coefficients (6.89)-(6.91) of
the split under the bootstrap assumption.

The mechanism is the Duhamel step: a norm of a time integral is at most the time integral of
the norms, so `|b_m| ≤ A_m` on `[0, t]` gives `‖w₂ ω̂₂(t)‖_{X₁} ≤ ∑_m A_m b_m` with the budgets
`b_m` of `∫₀^∞ ‖w₂ ω̂_m(τ)‖_{X₁} dτ`. The weight `w₂` is needed because the nonlinear modes have
the quadratic jet `x y` at the origin, whose unweighted `X₁` norm is infinite. The coefficients
are bounded under the bootstrap assumption: the strain mode by the weighted strain bound of
`ω₁ = ω - ω̂₂`, the modes of the velocity approximation by Part I (4.65) and the `X₁` bound of
the main source `Ω(ω₁)`, the nonlinear modes by (6.91).

## Main results

* `ModeVorticityCertificates D b` (a structure of three hypotheses): the budgets `b_m ≥ 0` of
  `∫₀^∞ ‖w₂ ω̂_m(τ)‖_{X₁} dτ` and of `∫₀^∞ |ω̂_m(τ, y)| dτ / |y|`. No instance is proved here.
* `finiteRankVorticityBound_of_certificates`: the weighted bound of `ω̂₂`. There are
  `C_V = ∑_m A_m b_m` and a threshold `ν₁' ≥ ν₁` with `FiniteRankVorticityBound P D χ ν₂ C_V ν₁'`
  (all profiles with `P.Spec`, all data and budgets with the bundle and the vorticity budgets of
  the modes, all supported histories).
* `FiniteRankData.SeparatedSolution.duhamelSum_omega_le`: the Duhamel step,
  `‖w₂ ω̂₂(t)‖_{X₁} ≤ ∑_m A_m b_m` and `|ω̂₂(t, y)| ≤ (∑_m A_m b_m) |y|` for coefficients with
  `|a_m| ≤ A_m` on `[0, t]` (all separated representations and continuous coefficients);
  `FiniteRankData.SeparatedSolution.continuous_duhamelSum_omega` and
  `FiniteRankData.isTangentiallyOdd_duhamelSum_omega`: continuity and oddness of `ω̂₂(t)`.
* `SplitHistory.IsSupportedHistory.remainder_omega_mem_weighted`: `ω₁ = ω - ω̂₂` in the weighted
  class at a time with `E_{4,m} ≤ E_*`, with its even extension as a supported rescaled stream
  (all supported histories, with `P.Spec` and the bundle).
* `exists_abs_coefficient_le`: bounds `A_m` of the coefficients of the Euler split under the
  bootstrap assumption, chosen before `ν` (the same scope);
  `SplitHistory.IsSupportedHistory.abs_nonlinearCoefficient_le`: (6.91) at the endpoint of an
  interval, by continuity.
* `weightedNorm_axisWeight_le_weightedHolder`: for `f` odd in `x₀` and continuous on the closed
  upper half-plane the axis term `‖f φ₄‖`, `φ₄ = ψ₁ |x₀|^{-1/2}`, is at most `[f ψ₁]_{g₁}`;
  `energy₃_vorticity_le_sourceNorm`: `E₃(f, 0, 0) ≤ ‖f‖_{X₁}` for such `f`;
  `VelocityCertificates.abs_functional_le_of_sourceNorm`: `|aᵢ(f)| ≤ max(cᵢ, 0) ‖f‖_{X₁}` (all
  such functions).

## Relations

`FiniteRankVorticityBound` is defined in `Rate.lean`. The Duhamel bounds are those of
`BoussinesqBlowup/Boundary/FiniteRank/Bounds.lean` (`FiniteRankData.ofReal_abs_duhamelSum_le`)
with the separated representation of the bundle (`FiniteRankData.Spec.separated`). The strain
and the main source are bounded by `exists_abs_rescaledStrain_le` and
`exists_sourceNorm_mainSource_sub_le` of the folder `Velocity`.

`ModeVorticityCertificates` is the field `modeVorticity` of `CylinderCertificates`
(`NonlinearStability.lean`), one of the two hypotheses that the Euler theorems add to the
Boussinesq ones. `finiteRankVorticityBound_of_certificates` and
`SplitHistory.IsSupportedHistory.remainder_omega_mem_weighted` are used by most comparisons of
this folder that involve the 3D velocity of the perturbation, among them `exists_rateEstimate`
(`Rate.lean`, through `NonlinearStability.lean`), `exists_velocityGrowth`
(`SublinearVelocity.lean`), the comparisons of `InnerComparisons.lean` and the modules
`FiniteRank*` and `FarXi*`.

## What stays open

`ModeVorticityCertificates D b` is a hypothesis: the time integrals of the norms of the mode
vorticities are not computed, and the paper prints no value for them. They are properties of the
approximate space-time solutions of the modes, of the same kind as the budgets of
`SpaceTimeCertificates`. The constants `A_m` and `C_V` are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (4.65), (5.25), (6.89)-(6.92).
-/

@[expose] public noncomputable section

open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Filter MeasureTheory Boussinesq Boussinesq.BoundaryBlowup
open HalfPlane (lifeSpan)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

local notation "𝐑" => PDE.Common.coordinateReflection

/-! ### The axis term from the Hölder seminorm -/

/-- The gap weight on the horizontal direction: `g₁(h, 0) = h^{-1/2}` for `h > 0`. -/
theorem holderGap_zero_smul_single_zero {h : ℝ} (hh : 0 < h) :
    holderGap 0 (h • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = h ^ (-(1 / 2 : ℝ)) := by
  rw [holderGap, anisotropicWeight_smul hh,
    anisotropicWeight_single_zero (fun j ↦ holderGapCoeff_pos 0 j) (by norm_num), mul_one]

/-- **The axis term is controlled by the Hölder seminorm** for functions odd in `x₀` and
continuous on the closed upper half-plane: `‖f φ₄‖ ≤ [f ψ₁]_{g₁}` with `φ₄ = ψ₁ |x₀|^{-1/2}`.
At `x` in the quadrant, compare with the points `(ε, x₁)` and let `ε → 0`: `f` vanishes at
`(0, x₁)` and `g₁(x₀ - ε, 0) = (x₀ - ε)^{-1/2}`. -/
theorem weightedNorm_axisWeight_le_weightedHolder {f : ℝ^2 → ℝ}
    (hc : ContinuousOn f {y | 0 ≤ y 1}) (hodd : IsTangentiallyOdd f) :
    weightedNorm f axisWeight ≤ weightedHolder 0 f := by
  refine weightedNorm_le_iff.2 fun x hx ↦ ?_
  by_cases htop : weightedHolder 0 f = ⊤
  · rw [htop]; exact le_top
  set H := (weightedHolder 0 f).toReal with hH
  have hx0 : 0 < x 0 := hx.1
  have hx1 : 0 < x 1 := hx.2
  set e : ℝ^2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ) with he
  set z : ℝ → ℝ^2 := fun ε ↦ x - (x 0 - ε) • e with hz
  have hz0 : ∀ ε, z ε 0 = ε := fun ε ↦ by simp [hz, he]
  have hz1 : ∀ ε, z ε 1 = x 1 := fun ε ↦ by simp [hz, he]
  set F : ℝ^2 → ℝ := fun y ↦ f y * holderWeight 0 y with hF
  -- the bound at the points `(ε, x₁)`
  have hbound : ∀ ε ∈ Ioo 0 (x 0), |F x - F (z ε)| * (x 0 - ε) ^ (-(1 / 2 : ℝ)) ≤ H := by
    intro ε hε
    have hzq : z ε ∈ quadrant := ⟨by rw [hz0]; exact hε.1, by rw [hz1]; exact hx1⟩
    have hdiff : x - z ε = (x 0 - ε) • e := by simp [hz]
    have h := HolderSpace.edist_mul_le_weightedSeminorm (g := holderGap 0) (f := F) hx hzq
    rw [hdiff, holderGap_zero_smul_single_zero (by linarith [hε.2]), edist_dist,
      Real.dist_eq, ← ENNReal.ofReal_mul (abs_nonneg _)] at h
    have h' : ENNReal.ofReal (|F x - F (z ε)| * (x 0 - ε) ^ (-(1 / 2 : ℝ))) ≤
        ENNReal.ofReal H := by
      rw [hH, ENNReal.ofReal_toReal htop]; exact h
    exact (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg)).1 h'
  -- the limit `ε → 0`
  have hz0' : z 0 ∈ {y : ℝ^2 | 0 ≤ y 1} := by
    change 0 ≤ z 0 1
    rw [hz1]; exact hx1.le
  have hfoot : f (z 0) = 0 :=
    eq_zero_of_apply_zero_eq_zero hodd hz0' (by rw [hz0])
  have hzc : Continuous z := by
    simp only [hz]; fun_prop
  have hzne : z 0 ≠ 0 := fun h ↦ by
    have := hz1 0
    rw [h] at this
    simp at this
    linarith
  have hlim : Tendsto (fun ε ↦ |F x - F (z ε)| * (x 0 - ε) ^ (-(1 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 (|F x - F (z 0)| * (x 0 - 0) ^ (-(1 / 2 : ℝ)))) := by
    have hfz : Tendsto (fun ε ↦ f (z ε)) (𝓝[>] 0) (𝓝 (f (z 0))) := by
      have hzw : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝[{y : ℝ^2 | 0 ≤ y 1}] (z 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z
          ((hzc.tendsto 0).mono_left nhdsWithin_le_nhds)
          (Eventually.of_forall fun ε ↦ by change 0 ≤ z ε 1; rw [hz1]; exact hx1.le)
      exact (hc (z 0) hz0').tendsto.comp hzw
    have hψ : Tendsto (fun ε ↦ holderWeight 0 (z ε)) (𝓝[>] 0) (𝓝 (holderWeight 0 (z 0))) :=
      ((differentiableAt_holderWeight 0 hzne).continuousAt.tendsto.comp
        (hzc.tendsto 0)).mono_left nhdsWithin_le_nhds
    have hr : Tendsto (fun ε : ℝ ↦ (x 0 - ε) ^ (-(1 / 2 : ℝ))) (𝓝[>] 0)
        (𝓝 ((x 0 - 0) ^ (-(1 / 2 : ℝ)))) := by
      refine (Tendsto.rpow_const ?_ (Or.inl (by linarith))).mono_left nhdsWithin_le_nhds
      exact (tendsto_const_nhds.sub tendsto_id)
    exact ((tendsto_const_nhds.sub (hfz.mul hψ)).abs).mul hr
  have hle := le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT hx0] with ε hε using hbound ε hε)
  rw [hF] at hle
  simp only [hfoot, zero_mul, sub_zero] at hle
  rw [Real.eNorm_eq_ofReal_abs, axisWeight, ← mul_assoc, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (abs_pos.2 hx0.ne') _), abs_of_pos hx0]
  calc ENNReal.ofReal (|f x * holderWeight 0 x| * x 0 ^ (-(1 / 2) : ℝ))
      ≤ ENNReal.ofReal H := ENNReal.ofReal_le_ofReal hle
    _ = weightedHolder 0 f := by rw [hH, ENNReal.ofReal_toReal htop]

/-- **The vorticity part of `E₃` is controlled by the `X₁` norm** for a vorticity odd in `x₀`
and continuous on the closed upper half-plane: `E₃(f, 0, 0) ≤ ‖f‖_{X₁}`. The weights `φ₁`,
`φ_{g,1}` and the seminorm `[f ψ₁]_{g₁}` are those of `X₁`, the couplings are at most one, and
the axis term `√2 ‖f φ₄‖ / τ₁` is at most `(√2/5) [f ψ₁]_{g₁}`. -/
theorem energy₃_vorticity_le_sourceNorm {f : ℝ^2 → ℝ} (hc : ContinuousOn f {y | 0 ≤ y 1})
    (hodd : IsTangentiallyOdd f) : energy₃ ⟨f, 0, 0⟩ ≤ sourceNorm f := by
  have h1 := weightedNorm_decayWeight_le_sourceNorm f
  have h2 := weightedNorm_growWeight_le_sourceNorm f
  have h3 := weightedHolder_le_sourceNorm f
  have h4 := (weightedNorm_axisWeight_le_weightedHolder hc hodd).trans h3
  have hsmall : ∀ r : ℝ, r ≤ 1 → ∀ a : ℝ≥0∞, ENNReal.ofReal r * a ≤ a := fun r hr a ↦
    mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 hr)
  have hτ : ENNReal.ofReal (1 / holderCoupling) *
      max (weightedHolder 0 f) (ENNReal.ofReal √2 * weightedNorm f axisWeight) ≤ sourceNorm f := by
    have hs2 : (1 : ℝ) ≤ √2 := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hmax : max (weightedHolder 0 f) (ENNReal.ofReal √2 * weightedNorm f axisWeight) ≤
        ENNReal.ofReal √2 * sourceNorm f := by
      refine max_le ?_ (mul_le_mul' le_rfl h4)
      calc weightedHolder 0 f ≤ sourceNorm f := h3
        _ = 1 * sourceNorm f := (one_mul _).symm
        _ ≤ ENNReal.ofReal √2 * sourceNorm f :=
            mul_le_mul' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs2) le_rfl
    calc ENNReal.ofReal (1 / holderCoupling) *
          max (weightedHolder 0 f) (ENNReal.ofReal √2 * weightedNorm f axisWeight)
        ≤ ENNReal.ofReal (1 / holderCoupling) * (ENNReal.ofReal √2 * sourceNorm f) :=
          mul_le_mul' le_rfl hmax
      _ = ENNReal.ofReal (1 / holderCoupling * √2) * sourceNorm f := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num [holderCoupling])]
      _ ≤ sourceNorm f := by
          refine hsmall _ ?_ _
          have : √2 < 2 := by
            rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          norm_num [holderCoupling]
          linarith
  unfold energy₃ energy₂ energy₁
  refine max_le (max_le (max_le (iSup_le fun i ↦ ?_) ?_) (iSup_le fun i ↦ ?_))
    (iSup_le fun i ↦ ?_)
  · fin_cases i
    · exact h1
    · simp [PerturbationState.component, weightedNorm_zero]
    · simp [PerturbationState.component, weightedNorm_zero]
  · exact hτ
  · fin_cases i
    · exact (hsmall _ (by norm_num [holderScale]) _).trans h3
    · simp [PerturbationState.component, weightedHolder_zero]
    · simp [PerturbationState.component, weightedHolder_zero]
  · fin_cases i
    · exact (hsmall _ (by norm_num [growScale]) _).trans h2
    · simp [PerturbationState.component, weightedNorm_zero]
    · simp [PerturbationState.component, weightedNorm_zero]

/-- **The functionals of the velocity approximation from the `X₁` norm**: for `f` odd in `x₀`,
continuous on the closed upper half-plane with `‖f‖_{X₁} ≤ M`, `|aᵢ(f)| ≤ max(cᵢ, 0) M`, by
Part I (4.65) and `E₃(f, 0, 0) ≤ ‖f‖_{X₁}`. -/
theorem _root_.Boussinesq.BoundaryBlowup.VelocityCertificates.abs_functional_le_of_sourceNorm
    {A : VelocityApproximation}
    {b : VelocityBudget A} (h : VelocityCertificates A b) {f : ℝ^2 → ℝ}
    (hc : ContinuousOn f {y | 0 ≤ y 1}) (hodd : IsTangentiallyOdd f) {M : ℝ} (hM : 0 ≤ M)
    (hf : sourceNorm f ≤ ENNReal.ofReal M) (i : Fin A.rank) :
    |A.functional i f| ≤ max (b.functional i) 0 * M := by
  have hE := (energy₃_vorticity_le_sourceNorm hc hodd).trans hf
  have h1 := (h.functional_le i f hodd (hE.trans_lt ENNReal.ofReal_lt_top)).trans
    (mul_le_mul' le_rfl hE)
  rw [← ENNReal.ofReal_mul' hM] at h1
  have hb : b.functional i * M ≤ max (b.functional i) 0 * M :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hM
  rcases ENNReal.ofReal_le_ofReal_iff'.1 h1 with h2 | h2
  · exact h2.trans hb
  · exact h2.trans (mul_nonneg (le_max_right _ _) hM)

/-! ### The vorticity budgets of the modes and the Duhamel step -/

/-- **The vorticity budgets of the modes** used by 3D Euler, Part I (6.92): the time integrals
over `(0, ∞)` of the weighted `X₁` norm `‖w₂ ω̂_m(τ)‖_{X₁}`, `w₂ = |x|²/(1 + |x|²)`, and of the
pointwise values `|ω̂_m(τ, y)| / |y|` of the vorticity of each approximate space-time solution
`F̂_m` are at most `b_m`. The weight `w₂` is needed: the nonlinear modes have the quadratic jet
`x y` at the origin, whose unweighted `X₁` norm is infinite. These are finite numbers of the same
kind as the budgets of `SpaceTimeCertificates`; Boussinesq does not use them. The structure is a
hypothesis of the Euler theorems (the field `modeVorticity` of `CylinderCertificates`); the
paper prints no value for the budgets, and no instance is proved here. -/
structure ModeVorticityCertificates (D : FiniteRankData) (b : D.Mode → ℝ) : Prop where
  /-- **The budgets are nonnegative**: `0 ≤ b_m` for every mode `m`. -/
  nonneg : ∀ m, 0 ≤ b m
  /-- **The time-integrated weighted norm of the vorticity of each mode is at most its budget**:
  `∫₀^∞ ‖w₂ ω̂_m(τ)‖_{X₁} dτ ≤ b_m` for every mode `m`. Here `ω̂_m(τ)` is the vorticity of the
  approximate space-time solution `F̂_m(τ)` of the mode, `w₂(x) = |x|²/(1 + |x|²)`, and
  `‖f‖_{X₁}` (`sourceNorm`) is the largest of the weighted sup norms `‖f φ₁‖`, `‖f φ_{g,1}‖` and
  the weighted Hölder seminorm `[f ψ₁]_{g₁}`. With coefficients bounded by `A_m` it gives
  `‖w₂ ω̂₂(t)‖_{X₁} ≤ ∑_m A_m b_m` for the finite-rank part, the bound that Part I takes from
  (6.92). The paper prints no value for this integral. -/
  sourceNorm_le : ∀ m, ∫⁻ τ in Ioi 0,
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (D.solution m τ).omega x) ≤
    ENNReal.ofReal (b m)
  /-- **The time-integrated values of the vorticity of each mode grow at most linearly**:
  `∫₀^∞ |ω̂_m(τ, y)| dτ ≤ b_m |y|` for every mode `m` and every point `y` of the open upper
  half-plane. With coefficients bounded by `A_m` it gives `|ω̂₂(t, y)| ≤ (∑_m A_m b_m) |y|` for
  the finite-rank part, the pointwise part of the weighted class that Part I takes from (6.92).
  The paper prints no value for this integral. -/
  abs_le : ∀ m (y : ℝ^2), 0 < y 1 →
    ∫⁻ τ in Ioi 0, ENNReal.ofReal |(D.solution m τ).omega y| ≤ ENNReal.ofReal (b m * ‖y‖)

/-- The `X₁` norm is the largest of the three mode norms of index `0`. -/
theorem sourceNorm_eq_modeNorm (f : ℝ^2 → ℝ) :
    sourceNorm f = max (max (modeNorm 0 0 f) (modeNorm 1 0 f)) (modeNorm 2 0 f) := rfl

/-- **The finite-rank vorticity in the weighted class**, Part I (6.92): for a separated
representation of the modes, coefficient functions `a` continuous on `[0, t]` with
`|a_m| ≤ A_m` there, and the vorticity budgets `b_m`, the vorticity of
`Ŵ₂(t) = ∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds` obeys `‖w₂ ω̂₂(t)‖_{X₁} ≤ ∑_m A_m b_m` and
`|ω̂₂(t, y)| ≤ (∑_m A_m b_m) |y|` on the open upper half-plane. This is the Duhamel step of
`finiteRankVorticityBound_of_certificates`. Proof: each of the three norms of `X₁` of a time
integral is at most the time integral of the norms, and the pointwise bound is the Duhamel
bound of order zero. -/
theorem _root_.Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution.duhamelSum_omega_le
    {D : FiniteRankData}
    (R : D.SeparatedSolution) {b : D.Mode → ℝ} (hb : ModeVorticityCertificates D b)
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) {A : D.Mode → ℝ}
    (hA : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ A m) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) :
    sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (D.duhamelSum a t).omega x) ≤
        ENNReal.ofReal (∑ m, A m * b m) ∧
      ∀ y : ℝ^2, 0 < y 1 → |(D.duhamelSum a t).omega y| ≤ (∑ m, A m * b m) * ‖y‖ := by
  have hA0 : ∀ m, 0 ≤ A m := fun m ↦ (abs_nonneg _).trans (hA m 0 ⟨le_rfl, ht⟩)
  have hsum0 : 0 ≤ ∑ m, A m * b m :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (hA0 m) (hb.nonneg m)
  set w : ℝ^2 → ℝ := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) with hw
  set F : D.Mode → ℝ → ℝ^2 → ℝ := fun m τ x ↦ w x * (D.solution m τ).omega x with hF
  have hduh : ∀ m x, (duhamel (a m) (D.solution m) t).omega x =
      ∫ s in 0..t, a m s * (D.solution m (t - s)).omega x := fun m x ↦ rfl
  have heq : (fun x ↦ w x * (D.duhamelSum a t).omega x) =
      ∑ m, fun x ↦ ∫ s in 0..t, a m s * F m (t - s) x := by
    funext x
    rw [FiniteRankData.duhamelSum, PerturbationState.sum_omega, Finset.sum_apply,
      Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hduh, ← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    simp only [hF]
    ring
  have hint : ∀ m x, IntervalIntegrable (fun s ↦ a m s * F m (t - s) x) volume 0 t := by
    intro m x
    have hk : ∀ k, IntervalIntegrable (fun s ↦ a m s * R.coeff m k (t - s) *
        (w x * (R.field m k).omega x)) volume 0 t := fun k ↦
      (FiniteRankData.intervalIntegrable_mul_kernel ht (R.aestronglyMeasurable_coeff m k t)
        (R.bounded_coeff m k t) (hc m)).mul_const _
    have hsumk := IntervalIntegrable.sum (Finset.univ : Finset (Fin (R.size m))) fun k _ ↦ hk k
    refine hsumk.congr fun s _ ↦ ?_
    simp only [Finset.sum_apply, hF]
    rw [R.solution_eq m (t - s), PerturbationState.sum_omega, Finset.sum_apply, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [PerturbationState.smul_omega, Pi.smul_apply, smul_eq_mul]
    ring
  have hmode : ∀ n : Fin 3, n.val ≤ 2 →
      modeNorm n 0 (fun x ↦ w x * (D.duhamelSum a t).omega x) ≤
        ENNReal.ofReal (∑ m, A m * b m) := by
    intro n _
    rw [heq]
    refine (modeNorm_sum_le _ _ n 0).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ mul_nonneg (hA0 m) (hb.nonneg m)]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    refine (modeNorm_integral_mul_le ht (hA m) (hint m) n 0).trans ?_
    rw [ENNReal.ofReal_mul (hA0 m)]
    refine mul_le_mul' le_rfl ((lintegral_mono fun τ ↦ ?_).trans (hb.sourceNorm_le m))
    rw [sourceNorm_eq_modeNorm]
    fin_cases n
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact le_max_right _ _
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [sourceNorm_eq_modeNorm]
    exact max_le (max_le (hmode 0 (by norm_num)) (hmode 1 (by norm_num))) (hmode 2 (by norm_num))
  · have h := FiniteRankData.ofReal_abs_duhamelSum_le ht hA 0 y
    simp only [PerturbationState.component_zero] at h
    have h2 : ∑ m, ENNReal.ofReal (A m) *
        ∫⁻ τ in Ioi 0, ENNReal.ofReal |(D.solution m τ).omega y| ≤
          ENNReal.ofReal ((∑ m, A m * b m) * ‖y‖) := by
      rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun m _ ↦
        mul_nonneg (mul_nonneg (hA0 m) (hb.nonneg m)) (norm_nonneg _)]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [mul_assoc, ENNReal.ofReal_mul (hA0 m)]
      exact mul_le_mul' le_rfl (hb.abs_le m y hy)
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hsum0 (norm_nonneg _))).1 (h.trans h2)

/-- For a separated representation and coefficient functions continuous on `[0, t]`, the
vorticity of the Duhamel sum is continuous: it is a finite combination of the spatial fields. -/
theorem
    _root_.Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution.continuous_duhamelSum_omega
    {D : FiniteRankData}
    (R : D.SeparatedSolution) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) : Continuous (D.duhamelSum a t).omega := by
  have heq : (D.duhamelSum a t).omega = fun x ↦ ∑ m, ∑ k,
      (∫ r in 0..t, a m r * R.coeff m k (t - r)) * (R.field m k).omega x := by
    funext x
    rw [FiniteRankData.duhamelSum, PerturbationState.sum_omega, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [R.duhamel_eq ht (hc m) m, PerturbationState.sum_omega, Finset.sum_apply]
    rfl
  rw [heq]
  exact continuous_finsetSum _ fun m _ ↦ continuous_finsetSum _ fun k _ ↦
    continuous_const.mul (R.differentiable_field m k 0).continuous

/-- If the vorticity of every mode is odd in `x₀` at nonnegative times, so is the vorticity of
the Duhamel sum at `t ≥ 0`. -/
theorem _root_.Boussinesq.BoundaryBlowup.FiniteRankData.isTangentiallyOdd_duhamelSum_omega
    {D : FiniteRankData}
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hodd : ∀ m τ, 0 ≤ τ → IsTangentiallyOdd (D.solution m τ).omega) :
    IsTangentiallyOdd (D.duhamelSum a t).omega := by
  intro x hx
  rw [FiniteRankData.duhamelSum, PerturbationState.sum_omega, Finset.sum_apply,
    Finset.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change (∫ s in 0..t, a m s * (D.solution m (t - s)).omega (𝐑 0 x)) =
    -∫ s in 0..t, a m s * (D.solution m (t - s)).omega x
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  simp only [hodd m (t - s) (by linarith [hs.2]) x hx]
  ring

/-! ### The coefficients of the Euler split -/

/-- **`ω₁ = ω - ω̂₂` in the weighted class**: at a time `s` of the horizon of a supported history
with `E_{4,m}(s) ≤ E_*`, `ω₁(s)` is continuous on the closed upper half-plane and odd in `x₀`, its
even extension `ω₁'` across the wall has the rescaled stream `φ₁(s)` with the support radius
`S' = 2 S(s) + 2 L + 1` (`L` the box of the modes), `C_l (1 + S') < 2 (1 + L) δ`, and
`‖ω₁'‖_{X₁} ≤ M₀`, `‖w₂ ω₁'‖_{X₁} ≤ M`, `|ω₁'(y)| ≤ (5/3) E_* |y|` with
`M₀ = E_* K + (5/3) E_*`, `M = 28 E_* K + (5/3) E_*`, `K = 1 + μ_{g,1}⁻¹ + μ_{h,1}⁻¹`. -/
theorem SplitHistory.IsSupportedHistory.remainder_omega_mem_weighted {P : FrozenProfile}
    {D : FiniteRankData} {B : Budgets D} (hP : P.Spec) (C : Certificates P D B) {χ : ℝ → ℝ}
    {ν ν₂ δ : ℝ} {S : SplitHistory} (hS : S.IsSupportedHistory P D χ ν ν₂ δ) (hν0 : 0 < ν)
    {s : ℝ} (hs : s ∈ Icc 0 S.horizon)
    (hEs : S.energy P χ ν s ≤ ENNReal.ofReal energyThreshold) :
    ContinuousOn (S.remainder s).omega {y | 0 ≤ y 1} ∧ IsTangentiallyOdd (S.remainder s).omega ∧
      IsSupportedRescaledStream (S.scale s) (2 * S.support s + 2 * max B.spaceTime.support 0 + 1)
        (PDE.Analysis.evenReflection (S.remainder s).omega) (S.remainderStream s) ∧
      S.scale s * (1 + (2 * S.support s + 2 * max B.spaceTime.support 0 + 1)) <
        2 * (1 + max B.spaceTime.support 0) * δ ∧
      sourceNorm (PDE.Analysis.evenReflection (S.remainder s).omega) ≤
        ENNReal.ofReal (energyThreshold * (1 + (EnergyComponent.grow 0).scale⁻¹ +
          (EnergyComponent.holder 0).scale⁻¹) + 5 / 3 * energyThreshold) ∧
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) *
          PDE.Analysis.evenReflection (S.remainder s).omega x) ≤
        ENNReal.ofReal (28 * (energyThreshold * (1 + (EnergyComponent.grow 0).scale⁻¹ +
          (EnergyComponent.holder 0).scale⁻¹)) + 5 / 3 * energyThreshold) ∧
      ∀ y : ℝ^2, 0 < y 1 →
        |PDE.Analysis.evenReflection (S.remainder s).omega y| ≤
          5 / 3 * energyThreshold * ‖y‖ := by
  obtain ⟨R, -, -, -, -⟩ := C.separated.exists_separated
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  set K₁ := 1 + (EnergyComponent.grow 0).scale⁻¹ + (EnergyComponent.holder 0).scale⁻¹ with hK₁
  have hK₁0 : 0 ≤ K₁ := by
    have := inv_pos.2 (EnergyComponent.grow 0).scale_pos
    have := inv_pos.2 (EnergyComponent.holder 0).scale_pos
    rw [hK₁]; linarith
  set L := max B.spaceTime.support 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := hS.admissible
  have hs' := Icc_subset_lifeSpan hT₀ hs
  have hsol := hA.solution
  set c := S.scale s with hcdef
  have hc : 0 < c := hsol.scale_pos s hs'
  have hS1 : 1 ≤ S.support s := one_le_supportSize _ _ _ _
  have hcS : c * (1 + S.support s) < δ := (hS.support s hs).trans_le (min_le_left _ _)
  have hcS' : c * (1 + (2 * S.support s + 2 * L + 1)) < 2 * (1 + L) * δ := by
    have hcδ : c < δ := lt_of_le_of_lt (le_mul_of_one_le_right hc.le (by linarith)) hcS
    have h1 : c * (1 + (2 * S.support s + 2 * L + 1)) =
        2 * (c * (1 + S.support s)) + 2 * L * c := by ring
    have h2 : 2 * L * c ≤ 2 * L * δ :=
      mul_le_mul_of_nonneg_left hcδ.le (by positivity : (0 : ℝ) ≤ 2 * L)
    nlinarith
  -- the vorticities
  have hcoef : ∀ m, ContinuousOn (S.coefficient P D χ ν m) (Icc 0 s) :=
    fun m ↦ (hS.split.continuousOn_coefficient m).mono (Icc_subset_Icc_right hs.2)
  set ω := (S.perturbation P χ ν s).omega with hωdef
  set ω₂ := (S.finiteRankPart P D χ ν s).omega with hω₂def
  set ω₁ := (S.remainder s).omega with hω₁def
  have hdec : ω₁ = fun y ↦ ω y - ω₂ y := by
    funext y
    have h := congrFun (congrArg PerturbationState.omega (hS.split.eq_sub s hs)) y
    simpa only [PerturbationState.sub_omega, Pi.sub_apply] using h
  have hω₂c : Continuous ω₂ := R.continuous_duhamelSum_omega hs.1 hcoef
  have hω₂odd : IsTangentiallyOdd ω₂ :=
    FiniteRankData.isTangentiallyOdd_duhamelSum_omega hs.1 fun m τ hτ ↦ (C.spaceTime.odd m τ hτ).1
  have hωc : ContinuousOn ω {y | 0 ≤ y 1} :=
    ((hA.slices s hs').1.1.continuous.continuousOn).sub
      (continuousOn_truncatedProfile_fst hP hA.cutoff ν)
  have hωodd : IsTangentiallyOdd ω :=
    isTangentiallyOdd_sub (hA.symmetric s hs').1
      (isTangentiallyOdd_truncatedProfile_fst (χ := χ) (ν := ν) hP)
  have hω₁c : ContinuousOn ω₁ {y | 0 ≤ y 1} := by
    rw [hdec]; exact hωc.sub hω₂c.continuousOn
  have hω₁odd : IsTangentiallyOdd ω₁ := by
    rw [hdec]; exact isTangentiallyOdd_sub hωodd hω₂odd
  have hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → 2 * S.support s + 2 * L + 1 ≤ ‖x‖ → ω₁ x = 0 := by
    intro x hx hxS
    have hω0 : ω x = 0 := hS.perturbation_omega_eq_zero hν0 hs hx (by linarith)
    have hω₂0 : ω₂ x = 0 :=
      FiniteRankData.duhamelSum_component_eq_zero (j := 0)
        (fun m τ j z hτ hz hzL ↦ C.spaceTime.support.2 m τ j z hτ hz hzL) hs.1 hx
        (lt_abs_or_lt_of_two_mul_lt_norm hx (by
          have := le_max_left B.spaceTime.support 0
          linarith))
    rw [hdec]
    simp only [hω0, hω₂0, sub_zero]
  -- the energy
  obtain ⟨hω₁X, hω₁L⟩ := sourceNorm_omega_le_of_modifiedEnergy₄ hE0 hEs
  -- the continuous extension of `ω₁`
  set ω₁' := PDE.Analysis.evenReflection ω₁ with hω₁'def
  have hω₁' : ∀ y : ℝ^2, 0 ≤ y 1 → ω₁ y = ω₁' y := fun y hy ↦
    (PDE.Analysis.evenReflection_of_nonneg hy).symm
  have hq : EqOn ω₁ ω₁' quadrant := fun y hy ↦ hω₁' y hy.2.le
  refine ⟨hω₁c, hω₁odd, ?_, hcS', ?_, ?_, fun y hy ↦ ?_⟩
  · exact { scale_pos := hc
            one_le := by linarith
            stream := (hS.split.remainderStream s hs).congr_vorticity fun x hx ↦
              (hω₁' x hx.2.1.le).symm
            continuous := PDE.Analysis.continuous_evenReflection hω₁c
            odd := isTangentiallyOdd_evenReflection hω₁odd
            support := fun x hx hxS ↦ by rw [← hω₁' x hx]; exact hsupp x hx hxS }
  · rw [← sourceNorm_congr hq]
    exact hω₁X.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  · rw [← sourceNorm_congr (f := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω₁ x)
      fun y hy ↦ by simp only [hq hy]]
    exact (sourceNorm_weight_mul_le (by positivity) hω₁X).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith))
  · rw [← hω₁' y hy.le]
    exact abs_le_mul_norm_of_isTangentiallyOdd (mul_nonneg (by norm_num) hE0) hω₁odd
      (fun z hz ↦ hω₁L z hz) hy

/-- **The coefficients of the Euler split under the bootstrap assumption**: from `P.Spec` and the
certificate bundle there are bounds `A_m ≥ 0` of the modified coefficients (6.89)-(6.91), fixed
before `ν`, and `ν₁' ≥ ν₁` such that for `ν ≥ ν₁'`, `δ ≤ ν₁'⁻¹`, every supported history and every
time `s` of the horizon with `E_{4,m}(s) ≤ E_*` and the non-strict form of (6.91) at `s`, every
coefficient obeys `|b_m(s)| ≤ A_m`. The strain mode `u_x(φ₁)(0)` is bounded by the weighted strain
bound applied to `ω₁ = ω - ω̂₂` (`IsSupportedHistory.remainder_omega_mem_weighted`), the modes of
the velocity approximation `aᵢ(Ω(ω₁))` by Part I (4.65) and `‖Ω(ω₁)‖_{X₁} ≲ ‖ω₁‖_{X₁}`, and the
nonlinear modes by (6.91). -/
theorem exists_abs_coefficient_le {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (hP : P.Spec) (C : Certificates P D B) {χ : ℝ → ℝ} {ν₂ ν₁ : ℝ} (hν₁ : 1 ≤ ν₁) :
    ∃ (A : D.Mode → ℝ) (ν₁' : ℝ), (∀ m, 0 ≤ A m) ∧ ν₁ ≤ ν₁' ∧
      ∀ ν, ν₁' ≤ ν → ∀ δ, δ ≤ ν₁'⁻¹ → ∀ S : SplitHistory, S.IsSupportedHistory P D χ ν ν₂ δ →
        ∀ s ∈ Icc 0 S.horizon, S.energy P χ ν s ≤ ENNReal.ofReal energyThreshold →
          (∀ k, |S.nonlinearCoefficient P χ ν k s| ≤ nonlinearModeBound k) →
          ∀ m, |S.coefficient P D χ ν m s| ≤ A m := by
  obtain ⟨νF, CF, hνF, -, hCF, hF⟩ := exists_abs_rescaledStrain_le
  obtain ⟨νM, CM, hνM, -, hCM, hMS⟩ := exists_sourceNorm_mainSource_sub_le
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  set K₁ := 1 + (EnergyComponent.grow 0).scale⁻¹ + (EnergyComponent.holder 0).scale⁻¹ with hK₁
  have hK₁0 : 0 ≤ K₁ := by
    have := inv_pos.2 (EnergyComponent.grow 0).scale_pos
    have := inv_pos.2 (EnergyComponent.holder 0).scale_pos
    rw [hK₁]; linarith
  set M₀ := E * K₁ + 5 / 3 * E with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  set M := 28 * (E * K₁) + 5 / 3 * E with hM
  have hM0 : 0 ≤ M := by positivity
  set L := max B.spaceTime.support 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  set νm := min νF νM with hνm
  have hνm0 : 0 < νm := lt_min hνF hνM
  set A : D.Mode → ℝ := fun m ↦ Sum.elim (fun o ↦ Option.elim o (CF * M)
    fun i ↦ max (B.velocity.functional i) 0 * (CM * M₀)) (fun k ↦ nonlinearModeBound k) m
    with hAdef
  have hA0 : ∀ m, 0 ≤ A m := by
    rintro ((_ | i) | k)
    · exact mul_nonneg hCF hM0
    · exact mul_nonneg (le_max_right _ _) (mul_nonneg hCM hM₀0)
    · exact (nonlinearModeBound_pos k).le
  have hν₁pos : 0 < ν₁ := lt_of_lt_of_le one_pos hν₁
  refine ⟨A, max ν₁ (2 * (1 + L) / νm), hA0, le_max_left _ _,
    fun ν hν δ hδ S hS s hs hEs hmodes m ↦ ?_⟩
  have hν0 : 0 < ν := hν₁pos.trans_le ((le_max_left _ _).trans hν)
  have hδm : 2 * (1 + L) * δ ≤ νm := by
    have h := hδ.trans (inv_anti₀ (by positivity) (le_max_right _ _))
    rw [inv_div, le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨-, -, hIS, hcS', hsn, hsnw, hlin⟩ := hS.remainder_omega_mem_weighted hP C hν0 hs hEs
  set c := S.scale s with hcdef
  set ω₁ := (S.remainder s).omega with hω₁def
  set ω₁' := PDE.Analysis.evenReflection ω₁ with hω₁'def
  have hω₁' : ∀ y : ℝ^2, 0 ≤ y 1 → ω₁ y = ω₁' y := fun y hy ↦
    (PDE.Analysis.evenReflection_of_nonneg hy).symm
  have hlinK : ∀ (K : ℝ), 5 / 3 * E ≤ K → ∀ y : ℝ^2, 0 < y 1 → |ω₁' y| ≤ K * ‖y‖ :=
    fun K hK y hy ↦ (hlin y hy).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  rcases m with (_ | i) | k
  · -- the strain mode
    exact (hF hIS ((hcS'.trans_le hδm).trans_le (min_le_left _ _)) hsnw
      (hlinK M (by rw [hM]; nlinarith))).1
  · -- the modes of the velocity approximation
    have hMSb := (hMS hIS ((hcS'.trans_le hδm).trans_le (min_le_right _ _)) hsn
      (hlinK M₀ (by rw [hM₀]; nlinarith))).2
    set f := mainSource c ω₁ (S.remainderStream s) with hfdef
    have hfeq : ∀ x : ℝ^2, 0 ≤ x 1 → f x = mainSource c ω₁' (S.remainderStream s) x := by
      intro x hx
      simp only [hfdef, mainSource, weightedVorticity, hω₁' x hx]
    have hfc : ContinuousOn f {y | 0 ≤ y 1} :=
      (continuous_mainSource hIS).continuousOn.congr fun x hx ↦ hfeq x hx
    have hfodd : IsTangentiallyOdd f := fun x hx ↦ by
      have hRx : 0 ≤ (𝐑 0 x) 1 := by rw [coordinateReflection_zero_apply_one]; exact hx
      rw [hfeq _ hRx, hfeq x hx, mainSource_coordinateReflection hIS hx]
    have hfsn : sourceNorm f ≤ ENNReal.ofReal (CM * M₀) := by
      rw [sourceNorm_congr fun x hx ↦ hfeq x hx.2.le]
      exact hMSb
    exact C.velocity.abs_functional_le_of_sourceNorm hfc hfodd (mul_nonneg hCM hM₀0) hfsn i
  · -- the nonlinear modes
    exact hmodes k

/-- **(6.91) at the endpoint**: on the horizon of a supported history, the strict bounds of the
nonlinear coefficients on `[0, t)`, `t > 0`, give the non-strict bounds on `[0, t]`, by the
continuity of the coefficients (`SplitHistory.IsSplit.continuousOn_coefficient`). -/
theorem SplitHistory.IsSupportedHistory.abs_nonlinearCoefficient_le {P : FrozenProfile}
    {D : FiniteRankData} {χ : ℝ → ℝ} {ν ν₂ δ : ℝ} {S : SplitHistory}
    (hS : S.IsSupportedHistory P D χ ν ν₂ δ) {t : ℝ} (ht : t ∈ Icc 0 S.horizon) (htpos : 0 < t)
    (hmode : ∀ s ∈ Ico 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < nonlinearModeBound k) :
    ∀ s ∈ Icc 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| ≤ nonlinearModeBound k := by
  intro s hs k
  rcases hs.2.lt_or_eq with hst | hst
  · exact (hmode s ⟨hs.1, hst⟩ k).le
  subst hst
  have hcl : s ∈ closure (Ico 0 s) := by
    rw [closure_Ico htpos.ne]
    exact ⟨hs.1, le_rfl⟩
  have hck : ContinuousWithinAt (fun r ↦ |S.nonlinearCoefficient P χ ν k r|) (Ico 0 s) s :=
    ((((hS.split.continuousOn_coefficient (.inr k)).mono (Icc_subset_Icc_right ht.2)) s
      ⟨hs.1, le_rfl⟩).mono Ico_subset_Icc_self).abs
  exact hck.closure_le hcl continuousWithinAt_const fun r hr ↦ (hmode r hr k).le

/-! ### The weighted bound of the finite-rank vorticity -/

/-- **The weighted bound of the vorticity of `Ŵ₂`**, Part I (6.92), from `P.Spec`, the
certificate bundle and the vorticity budgets of the modes: there are `C_V = ∑_m A_m b_m` and
`ν₁' ≥ ν₁` with `FiniteRankVorticityBound P D χ ν₂ C_V ν₁'`. Under the bootstrap assumption the
coefficients of the Euler split obey `|b_m(s)| ≤ A_m` on `[0, t]` (`exists_abs_coefficient_le`;
the nonlinear modes obey (6.91) on `[0, t)`, and at `t` by continuity), and the Duhamel sum of the
modes with these coefficients is in the weighted class (`SeparatedSolution.duhamelSum_omega_le`).
The rate estimate, the far-field bounds and the comparisons of the 3D velocity of the
perturbation all start from this bound. -/
theorem finiteRankVorticityBound_of_certificates {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (hP : P.Spec) (C : Certificates P D B) {b : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D b) {χ : ℝ → ℝ} {ν₂ ν₁ : ℝ} (hν₁ : 1 ≤ ν₁) :
    ∃ CV ν₁', ν₁ ≤ ν₁' ∧ FiniteRankVorticityBound P D χ ν₂ CV ν₁' := by
  obtain ⟨R, -, -, -, -⟩ := C.separated.exists_separated
  obtain ⟨A, ν₁', hA0, hν₁', hA⟩ := exists_abs_coefficient_le hP C (χ := χ) (ν₂ := ν₂) hν₁
  refine ⟨∑ m, A m * b m, ν₁', hν₁', fun ν hν δ hδ S hS t ht hrun hmode ↦ ?_⟩
  have hc : ∀ m, ContinuousOn (S.coefficient P D χ ν m) (Icc 0 t) :=
    fun m ↦ (hS.split.continuousOn_coefficient m).mono (Icc_subset_Icc_right ht.2)
  rcases ht.1.eq_or_lt with h0 | htpos
  · -- at `t = 0` the finite-rank part vanishes
    subst h0
    have hz : S.finiteRankPart P D χ ν 0 = 0 := D.duhamelSum_zero _
    have hCV : 0 ≤ ∑ m, A m * b m :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (hA0 m) (hV.nonneg m)
    rw [hz]
    refine ⟨?_, fun y _ ↦ ?_⟩
    · have : (fun x : ℝ^2 ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (0 : PerturbationState).omega x) =
          fun _ ↦ 0 := by
        funext x; simp [PerturbationState.zero_omega]
      have h0 : sourceNorm (fun _ : ℝ^2 ↦ (0 : ℝ)) = 0 := by
        unfold sourceNorm weightedNorm supNormOn weightedHolder HolderSpace.weightedSeminorm
        simp
      rw [this, h0]
      exact zero_le
    · simpa [PerturbationState.zero_omega] using mul_nonneg hCV (norm_nonneg y)
  -- the nonlinear modes at `t` by continuity
  have hmodes := hS.abs_nonlinearCoefficient_le ht htpos hmode
  have hb : ∀ m, ∀ s ∈ Icc 0 t, |S.coefficient P D χ ν m s| ≤ A m := fun m s hs ↦
    hA ν hν δ hδ S hS s ⟨hs.1, hs.2.trans ht.2⟩
      ((le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) s hs).trans hrun.le)
      (hmodes s hs) m
  exact R.duhamelSum_omega_le hV ht.1 hb hc

end Euler.BoundaryBlowup

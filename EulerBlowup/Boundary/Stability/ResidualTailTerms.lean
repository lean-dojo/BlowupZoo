/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ComponentBounds
public import EulerBlowup.Boundary.Stability.ProfileBounds
public import EulerBlowup.Boundary.Velocity.HessianExpansion
public import BoussinesqBlowup.Boundary.FiniteRank.Regularity
public import PDE.Fluid.Incompressible.HalfPlane.DecayingHessian
public import PDE.FDeriv.PointBounds
public import PDE.Spaces.Holder.ProductDifference
public import BoussinesqBlowup.Boundary.Stability.VelocityFunctionals
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The terms of the truncation tail of the residual of 3D Euler

## Motivation

The truncation changes the profile only beyond the radius `ν`. How large are the differences
`Δ₁`, `Δ₂` between the truncated profile and the profile, with their derivatives, and how
large is the planar velocity of the profile that transports them? (step 3 and step 4 of the
Euler outline, the truncation of Part I (6.64) and the tail of (6.81)-(6.82); question
`bb-euler`)

## The idea

The residual `F̄` of the truncated profile `(ω̄₀, θ̄₀) = (χ_ν ω̄, χ_ν (m_ν + θ̄))` with the planar
velocity `ū` of the Boussinesq profile differs from the Boussinesq residual `F̄_2D` by the tail
`T = F̄_M - F̄_2D` of Part I, (6.81)-(6.82): with `Δ₁ = (χ_ν - 1) ω̄` and
`Δ₂ = (χ_ν - 1)(m_ν + θ̄)`,

`T_ω = -(c̄_l x + ū)·∇Δ₁ + ∂ₓΔ₂ + c̄_ω Δ₁`,  `(T_η, T_ξ) = ∇(-(c̄_l x + ū)·∇Δ₂ + c̄_θ Δ₂)`,

which vanishes on `|x| < ν`. This file collects the bounds of its factors and the point bounds of
its vorticity component; `ResidualTail.lean` proves `‖T‖_{Xᵢ} ≲ ν^{-1/6}` (Part I (6.82)).

The tails are products of `χ_ν - 1` with the profile, so their derivatives are bounded by the
Leibniz rule: a derivative of order `i` of the cutoff is `O(⟨x⟩^{-i})` uniformly in `ν`, and
the profile decays. The planar velocity of the profile is bounded through the decay of its
stream function in the weighted class.

## Main results

* `vorticityTail`, `temperatureTail`, `temperatureResidualTail`, `residualTail` (definitions):
  `Δ₁`, `Δ₂`, the temperature part of the tail and the tail `T`.
* `exists_norm_iteratedFDeriv_truncationCutoff_sub_one_le`: `|∇ᵏ(χ_ν - 1)| ≲ ⟨x⟩^{-k}`, `k ≤ 3`,
  uniformly in `ν ≥ 1`, and the derivatives vanish on `|x| < ν` (all truncation cutoffs).
* `exists_truncationLevel_le`: `m_ν ≲ ν^{1/3}` (for `ᾱ₁ < -1/2` the growth bound `ν^{1 + 2ᾱ₁}` of
  the temperature is not available for the maximum, which does not decrease) (all profiles with
  `P.Spec`).
* `exists_norm_iteratedFDeriv_vorticityTail_le`, `exists_norm_iteratedFDeriv_temperatureTail_le`:
  `|∇ᵏΔ₁| ≲ ⟨x⟩^{ᾱ₁ - k}` and `|∇ᵏΔ₂| ≲ ⟨x⟩^{1/3 - k}`, `1 ≤ k ≤ 3`, on the open half-plane (all
  profiles with `P.Spec`, all truncation cutoffs, `ν ≥ 1`); `exists_hasPointBounds_tails`: the
  same as point bounds.
* `exists_hasPointBounds_residualTail_omega`: `|T_ω| ≤ K ⟨x⟩^s` and `|DT_ω| ≤ K ⟨x⟩^{s-1}` with
  `s = max(ᾱ₁, -2/3)`; `residualTail_omega_axis`, `residualTail_omega_eventuallyEq_zero`: `T_ω`
  vanishes on the vertical axis and near the points of `|x| < ν` (the same scope).
* `FrozenProfile.Spec.exists_streamFunction_decay`, `exists_hasPointBounds_velocity`,
  `FrozenProfile.Spec.exists_streamFunction_hessian_holder`: `|ū₀| ≲ x₀`, `|ū₁| ≲ x₁`,
  `|∇ū| ≲ 1`, the point bounds `|ūᵢ| ≤ C ⟨x⟩`, and the `1/2`-Hölder bound of the Hessian of the
  profile stream (Part I (6.60), (6.61a)) (all profiles with `P.Spec`).
* `FrozenProfile.Spec.exists_sourceNorm_weight_vorticity_le`,
  `FrozenProfile.Spec.exists_vorticity_holder`, `FrozenProfile.Spec.isDecayingVorticity`,
  `FrozenProfile.Spec.streamFunction_eqOn`, `FrozenProfile.Spec.exists_abs_temperature_le`: the
  profile vorticity in the weighted class, its Hölder bound, and `|θ̄| ≲ ⟨x⟩^{1/3}`.
* `hasPointBounds_of_contDiffAt`, `hasPointBounds_partialDeriv`,
  `hasPointBounds_partialDeriv_partialDeriv`, `hasPointBounds_coord`,
  `abs_sub_le_of_norm_fderiv_le_of_upper`, `contDiffAt_tails`: point bounds from iterated
  derivatives and regularity.

## Relations

The cutoff `truncationCutoff` and the class of the truncated vorticity are in
`ProfileBounds.lean`, the truncation level `truncationLevel` in `TruncatedProfile.lean`. The
decay of the profile comes from `P.Spec`. The estimates of the planar velocity of a decaying
vorticity are those of PDEAtlas and of `Velocity/HessianExpansion.lean`.

`ResidualTail.lean` uses the bounds for `‖T‖_{Xᵢ} ≲ ν^{-1/6}`. The tails `vorticityTail` and
`temperatureTail` are used in eight modules, among them `CouplingTail.lean`,
`CouplingIdentity.lean`, `FiniteRankNonlocal.lean` and `ResidualComparison.lean`.
`ResidualFarTerms.lean` uses the point bounds from iterated derivatives.

## What stays open

Nothing in this module beyond the hypothesis `P.Spec`. The constants are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.64), (6.81), (6.82).
-/

@[expose] public noncomputable section

open PDE (advectiveDerivative_eq_sum_mul_partialDeriv norm_fderiv_le_sum_norm_partialDeriv
  norm_partialDeriv_le_norm_fderiv partialDeriv_const)

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open PDE (advectiveDerivative)
open scoped Topology ContDiff

set_option linter.missingDocs true

variable {χ : ℝ → ℝ} {ν : ℝ}

/-! ### The cutoff -/

/-- The cutoff at the scale `ν > 0` is the cutoff at the scale `1` after the dilation `x ↦ x/ν`. -/
theorem truncationCutoff_eq_comp (hν : 0 < ν) :
    truncationCutoff χ ν = truncationCutoff χ 1 ∘ (ν⁻¹ • ContinuousLinearMap.id ℝ (ℝ^2)) := by
  funext x
  simp only [truncationCutoff, Function.comp_apply, div_one]
  congr 2
  simp [norm_smul, abs_of_pos hν, div_eq_inv_mul]

/-- **The derivatives of the cutoff**: there is `L ≥ 1` such that for `ν ≥ 1` and `k ≤ 3`,
`|∇ᵏ(χ_ν - 1)(x)| ≤ L ⟨x⟩^{-k}`, and for `k ≥ 1` these derivatives vanish on `|x| < ν`. -/
theorem exists_norm_iteratedFDeriv_truncationCutoff_sub_one_le (hχ : IsTruncationCutoff χ) :
    ∃ L, 1 ≤ L ∧ ∀ ν, 1 ≤ ν → ∀ k : ℕ, k ≤ 3 → ∀ x : ℝ^2,
      ‖iteratedFDeriv ℝ k (fun y ↦ truncationCutoff χ ν y - 1) x‖ ≤
          L * (1 + ‖x‖) ^ (-(k : ℝ)) ∧
        (1 ≤ k → ‖x‖ < ν → iteratedFDeriv ℝ k (fun y ↦ truncationCutoff χ ν y - 1) x = 0) := by
  have hs : ContDiff ℝ ∞ (truncationCutoff χ 1) := hχ.contDiff_truncation one_pos
  have hcs : HasCompactSupport (truncationCutoff χ 1) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) 2) fun x hx ↦ ?_
    have : 2 ≤ ‖x‖ := by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le
    exact truncationCutoff_eq_zero hχ one_pos (by linarith)
  obtain ⟨B, hB0, hB⟩ := hcs.exists_bound_iteratedFDeriv hs 3
  refine ⟨1 + 27 * B, by linarith, fun ν hν k hk x ↦ ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν
  set L := ν⁻¹ • ContinuousLinearMap.id ℝ (ℝ^2) with hL
  have hLn : ‖L‖ ≤ ν⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp [hL, norm_smul, abs_of_pos hν0]
  -- the derivatives of order `k ≥ 1` are those of the cutoff
  have hsub : ∀ k : ℕ, 1 ≤ k → iteratedFDeriv ℝ k (fun y ↦ truncationCutoff χ ν y - 1) x =
      iteratedFDeriv ℝ k (truncationCutoff χ ν) x := by
    intro k hk
    have hc : ContDiff ℝ ∞ (truncationCutoff χ ν) := hχ.contDiff_truncation hν0
    rw [show (fun y ↦ truncationCutoff χ ν y - 1) =
        fun y ↦ truncationCutoff χ ν y + (fun _ ↦ (-1 : ℝ)) y by funext y; ring]
    rw [fun_iteratedFDeriv_add_apply (hc.contDiffAt.of_le (by exact_mod_cast le_top))
      contDiffAt_const, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero]
  -- local constancy on `|x| < ν` and on `|x| > 2ν`
  have hloc : ∀ c : ℝ, (truncationCutoff χ ν =ᶠ[𝓝 x] fun _ ↦ c) → ∀ k : ℕ, 1 ≤ k →
      iteratedFDeriv ℝ k (truncationCutoff χ ν) x = 0 := by
    intro c hev k hk
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_of_ne (by omega)]
    rfl
  refine ⟨?_, fun hk1 hx ↦ ?_⟩
  swap
  · rw [hsub k hk1]
    refine hloc 1 ?_ k hk1
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact truncationCutoff_eq_one hχ hν0 hy.le
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [norm_iteratedFDeriv_zero]
    have h := truncationCutoff_mem_Icc hχ ν x
    have : |truncationCutoff χ ν x - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [h.1, h.2]
    simp only [CharP.cast_eq_zero, neg_zero, Real.rpow_zero, mul_one]
    rw [Real.norm_eq_abs]
    nlinarith [hB0]
  rw [hsub k hk1]
  by_cases hin : ‖x‖ < ν
  · rw [hloc 1 (by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hin] with y hy
      exact truncationCutoff_eq_one hχ hν0 hy.le) k hk1, norm_zero]
    positivity
  by_cases hout : 2 * ν < ‖x‖
  · rw [hloc 0 (by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hout] with y hy
      exact truncationCutoff_eq_zero hχ hν0 hy.le) k hk1, norm_zero]
    positivity
  push Not at hin hout
  rw [truncationCutoff_eq_comp hν0, L.iteratedFDeriv_comp_right
    (hs.of_le (by exact_mod_cast le_top)) x le_rfl]
  have hnorm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k (truncationCutoff χ 1) (L x)) (fun _ : Fin k ↦ L)
  have hprod : ∏ _i : Fin k, ‖L‖ ≤ (ν⁻¹) ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hLn k
  have h1 : 0 < 1 + ‖x‖ := by positivity
  have hνx : (ν⁻¹) ^ k ≤ 27 * (1 + ‖x‖) ^ (-(k : ℝ)) := by
    have h3 : (1 + ‖x‖) ≤ 3 * ν := by linarith
    have hk3 : (3 : ℝ) ^ k ≤ 27 := by
      calc (3 : ℝ) ^ k ≤ 3 ^ 3 := pow_le_pow_right₀ (by norm_num) hk
        _ = 27 := by norm_num
    rw [Real.rpow_neg h1.le, Real.rpow_natCast, inv_pow]
    have hp : 0 < (1 + ‖x‖) ^ k := by positivity
    rw [le_mul_inv_iff₀ hp]
    calc ((ν ^ k)⁻¹) * (1 + ‖x‖) ^ k ≤ (ν ^ k)⁻¹ * (3 * ν) ^ k := by gcongr
      _ = 3 ^ k := by rw [mul_pow]; field_simp
      _ ≤ 27 := hk3
  calc ‖(iteratedFDeriv ℝ k (truncationCutoff χ 1) (L x)).compContinuousLinearMap
        (fun _ ↦ L)‖ ≤ ‖iteratedFDeriv ℝ k (truncationCutoff χ 1) (L x)‖ * ∏ _i : Fin k, ‖L‖ :=
        hnorm
    _ ≤ B * (ν⁻¹) ^ k := mul_le_mul (hB k hk _) hprod (by positivity) hB0
    _ ≤ B * (27 * (1 + ‖x‖) ^ (-(k : ℝ))) := mul_le_mul_of_nonneg_left hνx hB0
    _ ≤ (1 + 27 * B) * (1 + ‖x‖) ^ (-(k : ℝ)) := by
        have : 0 ≤ (1 + ‖x‖) ^ (-(k : ℝ)) := by positivity
        nlinarith

/-! ### The truncation level -/

variable {P : FrozenProfile}

/-- `|θ̄| ≲ ⟨x⟩^{1/3}` on the closed upper half-plane (Part I (Decay), `1 + 2ᾱ₁ < 1/3`). -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.exists_abs_temperature_le
    (hP : P.Spec) :
    ∃ C, 0 ≤ C ∧ ∀ x : ℝ^2, 0 ≤ x 1 → |P.temperature x| ≤ C * (1 + ‖x‖) ^ (1 / 3 : ℝ) := by
  obtain ⟨C, hC⟩ := hP.temperature_decay
  have hα := hP.farFieldExponent_mem
  refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hcont : ContinuousOn (fun y ↦ |P.temperature y|) {y | 0 ≤ y 1} :=
    hP.temperature_regular.contDiffOn.continuousOn.abs
  have hG : ContinuousAt (fun y : ℝ^2 ↦ max C 0 * (1 + ‖y‖) ^ (1 / 3 : ℝ)) x :=
    (continuous_const.mul ((continuous_const.add continuous_norm).rpow_const
      fun _ ↦ Or.inr (by norm_num))).continuousAt
  refine le_of_forall_upper hcont hx hG fun w hw ↦ ?_
  have h := hC 0 (by norm_num) w hw
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at h
  have h1 : 1 ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
  have h2 : (1 + ‖w‖) ^ (1 + 2 * P.farFieldExponent) ≤ (1 + ‖w‖) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hα.2])
  have h3 : 0 ≤ (1 + ‖w‖) ^ (1 + 2 * P.farFieldExponent) := by positivity
  calc |P.temperature w| ≤ C * (1 + ‖w‖) ^ (1 + 2 * P.farFieldExponent) := h
    _ ≤ max C 0 * (1 + ‖w‖) ^ (1 + 2 * P.farFieldExponent) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h3
    _ ≤ max C 0 * (1 + ‖w‖) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)

/-- The truncation level `m_ν` is nonnegative. -/
theorem truncationLevel_nonneg (P : FrozenProfile) (ν : ℝ) : 0 ≤ truncationLevel P ν :=
  mul_nonneg zero_le_two (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)

/-- **The growth of the truncation level**: `m_ν ≤ M ν^{1/3}` for `ν ≥ 1`. The exponent `1/3`
replaces `1 + 2ᾱ₁`: for `ᾱ₁ < -1/2` the maximum defining `m_ν` does not decrease, while
`ν^{1 + 2ᾱ₁}` does. -/
theorem exists_truncationLevel_le (hP : P.Spec) :
    ∃ M, 0 ≤ M ∧ ∀ ν, 1 ≤ ν → truncationLevel P ν ≤ M * ν ^ (1 / 3 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := hP.exists_abs_temperature_le
  refine ⟨4 * C, by positivity, fun ν hν ↦ ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν
  have h3 : (3 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
    rw [show (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) by
      rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have hb : C * (1 + 2 * ν) ^ (1 / 3 : ℝ) ≤ 2 * C * ν ^ (1 / 3 : ℝ) := by
    calc C * (1 + 2 * ν) ^ (1 / 3 : ℝ) ≤ C * (3 * ν) ^ (1 / 3 : ℝ) := by
          gcongr; linarith
      _ = C * ((3 : ℝ) ^ (1 / 3 : ℝ) * ν ^ (1 / 3 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hν0.le]
      _ ≤ C * (2 * ν ^ (1 / 3 : ℝ)) := by gcongr
      _ = 2 * C * ν ^ (1 / 3 : ℝ) := by ring
  have hnn : 0 ≤ 2 * C * ν ^ (1 / 3 : ℝ) := by positivity
  have hsup : (⨆ x ∈ Metric.closedBall (0 : ℝ^2) (2 * ν) ∩ {x | 0 ≤ x 1},
      |P.temperature x|) ≤ 2 * C * ν ^ (1 / 3 : ℝ) := by
    refine Real.iSup_le (fun x ↦ Real.iSup_le (fun hx ↦ ?_) hnn) hnn
    have hxn : ‖x‖ ≤ 2 * ν := by simpa using hx.1
    calc |P.temperature x| ≤ C * (1 + ‖x‖) ^ (1 / 3 : ℝ) := hC x hx.2
      _ ≤ C * (1 + 2 * ν) ^ (1 / 3 : ℝ) := by gcongr
      _ ≤ _ := hb
  unfold truncationLevel
  linarith

/-! ### The tails -/

/-- The vorticity tail `Δ₁ = (χ_ν - 1) ω̄ = ω̄₀ - ω̄`. -/
def vorticityTail (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) (x : ℝ^2) : ℝ :=
  (truncationCutoff χ ν x - 1) * P.vorticity x

/-- The temperature tail `Δ₂ = (χ_ν - 1)(m_ν + θ̄) = θ̄₀ - (m_ν + θ̄)`. -/
def temperatureTail (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) (x : ℝ^2) : ℝ :=
  (truncationCutoff χ ν x - 1) * (truncationLevel P ν + P.temperature x)

/-- The tails vanish near every point of `|x| < ν`. -/
theorem vorticityTail_eventuallyEq_zero (hχ : IsTruncationCutoff χ) (hν : 0 < ν) {x : ℝ^2}
    (hx : ‖x‖ < ν) :
    vorticityTail P χ ν =ᶠ[𝓝 x] (fun _ ↦ 0) ∧ temperatureTail P χ ν =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  have hev : ∀ᶠ y in 𝓝 x, truncationCutoff χ ν y = 1 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact truncationCutoff_eq_one hχ hν hy.le
  exact ⟨hev.mono fun y hy ↦ by simp [vorticityTail, hy],
    hev.mono fun y hy ↦ by simp [temperatureTail, hy]⟩

/-- The smooth factor `χ_ν - 1` is `C^∞`. -/
theorem contDiff_truncationCutoff_sub_one (hχ : IsTruncationCutoff χ) (hν : 0 < ν) :
    ContDiff ℝ ∞ (fun y ↦ truncationCutoff χ ν y - 1) := by
  have hc : ContDiff ℝ ∞ (truncationCutoff χ ν) := hχ.contDiff_truncation hν
  exact hc.sub contDiff_const

/-- The Leibniz bound on the open upper half-plane for two factors that are `C³` there. -/
private theorem norm_iteratedFDeriv_mul_le_of_upper {f g : ℝ^2 → ℝ}
    (hf : ContDiffOn ℝ 3 f upperHalfPlane) (hg : ContDiffOn ℝ 3 g upperHalfPlane) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) {k : ℕ} (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun y ↦ f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (k - i) g x‖ := by
  have hU := isOpen_upperHalfPlane
  have h := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hx (n := k) (mod_cast hk)
  rw [iteratedFDerivWithin_of_isOpen k hU hx] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen (k - i) hU hx]

/-- **The derivatives of the vorticity tail**: for `ν ≥ 1`, `k ≤ 3` and `x` in the open upper
half-plane, `|∇ᵏΔ₁(x)| ≤ C ⟨x⟩^{ᾱ₁ - k}`. -/
theorem exists_norm_iteratedFDeriv_vorticityTail_le (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ C, 0 ≤ C ∧ ∀ ν, 1 ≤ ν → ∀ k : ℕ, k ≤ 3 → ∀ x ∈ upperHalfPlane,
      ‖iteratedFDeriv ℝ k (vorticityTail P χ ν) x‖ ≤
        C * (1 + ‖x‖) ^ (P.farFieldExponent - k) := by
  -- the derivatives of the cutoff, `O(⟨x⟩^{-i})`, and the decay of the derivatives of `ω̄`
  obtain ⟨L, hL1, hL⟩ := exists_norm_iteratedFDeriv_truncationCutoff_sub_one_le hχ
  obtain ⟨Cω, hCω⟩ := hP.vorticity_decay
  set C' := max Cω 0
  refine ⟨8 * L * C', by positivity, fun ν hν k hk x hx ↦ ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν
  have hf : ContDiffOn ℝ 3 (fun y ↦ truncationCutoff χ ν y - 1) upperHalfPlane :=
    ((contDiff_truncationCutoff_sub_one hχ hν0).of_le (by simp)).contDiffOn
  have hg : ContDiffOn ℝ 3 P.vorticity upperHalfPlane :=
    (hP.vorticity_regular.contDiffOn.of_le (by norm_num)).mono fun y (hy : 0 < y 1) ↦ hy.le
  have h1 : 0 < 1 + ‖x‖ := by positivity
  -- each term of the Leibniz rule: `⟨x⟩^{-i} ⟨x⟩^{ᾱ₁ - (k - i)} = ⟨x⟩^{ᾱ₁ - k}`
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ truncationCutoff χ ν y - 1) x‖ *
          ‖iteratedFDeriv ℝ (k - i) P.vorticity x‖ ≤
        (k.choose i : ℝ) * (L * C' * (1 + ‖x‖) ^ (P.farFieldExponent - k)) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have ha := (hL ν hν i (hik.trans hk) x).1
    have hb : ‖iteratedFDeriv ℝ (k - i) P.vorticity x‖ ≤
        C' * (1 + ‖x‖) ^ (P.farFieldExponent - ((k - i : ℕ) : ℝ)) :=
      (hCω (k - i) (by omega) x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have he : (1 + ‖x‖) ^ (-(i : ℝ)) * (1 + ‖x‖) ^ (P.farFieldExponent - ((k - i : ℕ) : ℝ)) =
        (1 + ‖x‖) ^ (P.farFieldExponent - k) := by
      rw [← Real.rpow_add h1]; congr 1; push_cast [Nat.cast_sub hik]; ring
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ truncationCutoff χ ν y - 1) x‖ *
          ‖iteratedFDeriv ℝ (k - i) P.vorticity x‖ ≤
          (k.choose i : ℝ) * (L * (1 + ‖x‖) ^ (-(i : ℝ))) *
            (C' * (1 + ‖x‖) ^ (P.farFieldExponent - ((k - i : ℕ) : ℝ))) := by
          gcongr
      _ = (k.choose i : ℝ) * (L * C' * ((1 + ‖x‖) ^ (-(i : ℝ)) *
            (1 + ‖x‖) ^ (P.farFieldExponent - ((k - i : ℕ) : ℝ)))) := by ring
      _ = _ := by rw [he]
  -- the Leibniz rule, and the binomial coefficients add up to `2ᵏ ≤ 8`
  have hsum := (norm_iteratedFDeriv_mul_le_of_upper hf hg hx hk).trans
    (Finset.sum_le_sum hterm)
  rw [← Finset.sum_mul] at hsum
  have hch : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) ≤ 8 := by
    have := Nat.sum_range_choose k
    have h2 : (2 : ℝ) ^ k ≤ 8 := by
      calc (2 : ℝ) ^ k ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hk
        _ = 8 := by norm_num
    exact_mod_cast (show ((∑ i ∈ Finset.range (k + 1), k.choose i : ℕ) : ℝ) ≤ 8 by
      rw [this]; exact_mod_cast h2)
  have hp : 0 ≤ L * C' * (1 + ‖x‖) ^ (P.farFieldExponent - k) := by positivity
  calc ‖iteratedFDeriv ℝ k (vorticityTail P χ ν) x‖ ≤ _ := hsum
    _ ≤ 8 * (L * C' * (1 + ‖x‖) ^ (P.farFieldExponent - k)) := mul_le_mul_of_nonneg_right hch hp
    _ = 8 * L * C' * (1 + ‖x‖) ^ (P.farFieldExponent - k) := by ring

/-- **The derivatives of the temperature tail**: for `ν ≥ 1`, `1 ≤ k ≤ 3` and `x` in the open
upper half-plane, `|∇ᵏΔ₂(x)| ≤ C ⟨x⟩^{1/3 - k}`: the truncation level `m_ν ≲ ν^{1/3}` enters only
with a derivative of the cutoff, on `|x| ≥ ν`. -/
theorem exists_norm_iteratedFDeriv_temperatureTail_le (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) :
    ∃ C, 0 ≤ C ∧ ∀ ν, 1 ≤ ν → ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ x ∈ upperHalfPlane,
      ‖iteratedFDeriv ℝ k (temperatureTail P χ ν) x‖ ≤ C * (1 + ‖x‖) ^ ((1 / 3 : ℝ) - k) := by
  obtain ⟨L, hL1, hL⟩ := exists_norm_iteratedFDeriv_truncationCutoff_sub_one_le hχ
  obtain ⟨Cθ, hCθ⟩ := hP.temperature_decay
  obtain ⟨M, hM0, hM⟩ := exists_truncationLevel_le hP
  obtain ⟨Ct, hCt0, hCt⟩ := hP.exists_abs_temperature_le
  have hα := hP.farFieldExponent_mem
  set C' := max Cθ 0 + M + Ct
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨8 * L * C', by positivity, fun ν hν k hk1 hk x hx ↦ ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν
  have hf : ContDiffOn ℝ 3 (fun y ↦ truncationCutoff χ ν y - 1) upperHalfPlane :=
    ((contDiff_truncationCutoff_sub_one hχ hν0).of_le (by simp)).contDiffOn
  have hθ : ContDiffOn ℝ 3 P.temperature upperHalfPlane :=
    (hP.temperature_regular.contDiffOn.of_le (by norm_num)).mono fun y (hy : 0 < y 1) ↦ hy.le
  have hg : ContDiffOn ℝ 3 (fun y ↦ truncationLevel P ν + P.temperature y) upperHalfPlane :=
    contDiffOn_const.add hθ
  have h1 : 0 < 1 + ‖x‖ := by positivity
  have h1' : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  -- the derivatives of `m_ν + θ̄` of positive order are those of `θ̄`
  have hθx : ContDiffAt ℝ 3 P.temperature x := hθ.contDiffAt (isOpen_upperHalfPlane.mem_nhds hx)
  have hgθ : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      iteratedFDeriv ℝ j (fun y ↦ truncationLevel P ν + P.temperature y) x =
        iteratedFDeriv ℝ j P.temperature x := by
    intro j hj hj3
    rw [fun_iteratedFDeriv_add_apply contDiffAt_const (hθx.of_le (by exact_mod_cast hj3)),
      iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_add]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ truncationCutoff χ ν y - 1) x‖ *
          ‖iteratedFDeriv ℝ (k - i) (fun y ↦ truncationLevel P ν + P.temperature y) x‖ ≤
        (k.choose i : ℝ) * (L * C' * (1 + ‖x‖) ^ ((1 / 3 : ℝ) - k)) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hch : (0 : ℝ) ≤ k.choose i := by positivity
    have ha := (hL ν hν i (hik.trans hk) x).1
    rcases lt_or_eq_of_le hik with hlt | rfl
    · have hb : ‖iteratedFDeriv ℝ (k - i) (fun y ↦ truncationLevel P ν + P.temperature y) x‖ ≤
          C' * (1 + ‖x‖) ^ ((1 / 3 : ℝ) - ((k - i : ℕ) : ℝ)) := by
        rw [hgθ (k - i) (by omega) (by omega)]
        refine (hCθ (k - i) (by omega) x hx).trans ?_
        have e1 : (1 + ‖x‖) ^ (1 + 2 * P.farFieldExponent - ((k - i : ℕ) : ℝ)) ≤
            (1 + ‖x‖) ^ ((1 / 3 : ℝ) - ((k - i : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h1' (by linarith [hα.2])
        have e2 : Cθ ≤ C' := (le_max_left _ _).trans (by
          have : 0 ≤ M + Ct := by positivity
          linarith)
        exact mul_le_mul e2 e1 (by positivity) hC'0
      have he : (1 + ‖x‖) ^ (-(i : ℝ)) * (1 + ‖x‖) ^ ((1 / 3 : ℝ) - ((k - i : ℕ) : ℝ)) =
          (1 + ‖x‖) ^ ((1 / 3 : ℝ) - k) := by
        rw [← Real.rpow_add h1]; congr 1; push_cast [Nat.cast_sub hik]; ring
      calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ truncationCutoff χ ν y - 1) x‖ *
            ‖iteratedFDeriv ℝ (k - i) (fun y ↦ truncationLevel P ν + P.temperature y) x‖ ≤
            (k.choose i : ℝ) * (L * (1 + ‖x‖) ^ (-(i : ℝ))) *
              (C' * (1 + ‖x‖) ^ ((1 / 3 : ℝ) - ((k - i : ℕ) : ℝ))) := by gcongr
        _ = (k.choose i : ℝ) * (L * C' * ((1 + ‖x‖) ^ (-(i : ℝ)) *
              (1 + ‖x‖) ^ ((1 / 3 : ℝ) - ((k - i : ℕ) : ℝ)))) := by ring
        _ = _ := by rw [he]
    · rw [Nat.sub_self, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      by_cases hin : ‖x‖ < ν
      · rw [(hL ν hν i hk x).2 hk1 hin, norm_zero, mul_zero, zero_mul]
        positivity
      push Not at hin
      have hm := hM ν hν
      have hmν : ν ^ (1 / 3 : ℝ) ≤ (1 + ‖x‖) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hν0.le (by linarith) (by norm_num)
      have hmθ : |truncationLevel P ν + P.temperature x| ≤ C' * (1 + ‖x‖) ^ (1 / 3 : ℝ) := by
        have hθa := hCt x hx.le
        have hm0 := truncationLevel_nonneg P ν
        have hp : 0 ≤ (1 + ‖x‖) ^ (1 / 3 : ℝ) := by positivity
        calc |truncationLevel P ν + P.temperature x| ≤
              truncationLevel P ν + |P.temperature x| := by
              rw [← abs_of_nonneg hm0]; exact (abs_add_le _ _).trans (by rw [abs_abs])
          _ ≤ M * (1 + ‖x‖) ^ (1 / 3 : ℝ) + Ct * (1 + ‖x‖) ^ (1 / 3 : ℝ) := by
              have := mul_le_mul_of_nonneg_left hmν hM0
              linarith
          _ ≤ C' * (1 + ‖x‖) ^ (1 / 3 : ℝ) := by
              rw [← add_mul]; gcongr
              have : 0 ≤ max Cθ 0 := le_max_right _ _
              linarith
      have he : (1 + ‖x‖) ^ (-(i : ℝ)) * (1 + ‖x‖) ^ (1 / 3 : ℝ) =
          (1 + ‖x‖) ^ ((1 / 3 : ℝ) - i) := by
        rw [← Real.rpow_add h1]; congr 1; ring
      calc (i.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ truncationCutoff χ ν y - 1) x‖ *
            |truncationLevel P ν + P.temperature x| ≤
            (i.choose i : ℝ) * (L * (1 + ‖x‖) ^ (-(i : ℝ))) *
              (C' * (1 + ‖x‖) ^ (1 / 3 : ℝ)) := by gcongr
        _ = (i.choose i : ℝ) * (L * C' * ((1 + ‖x‖) ^ (-(i : ℝ)) * (1 + ‖x‖) ^ (1 / 3 : ℝ))) := by
            ring
        _ = _ := by rw [he]
  have hsum := (norm_iteratedFDeriv_mul_le_of_upper hf hg hx hk).trans
    (Finset.sum_le_sum hterm)
  rw [← Finset.sum_mul] at hsum
  have hch : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) ≤ 8 := by
    have := Nat.sum_range_choose k
    have h2 : (2 : ℝ) ^ k ≤ 8 := by
      calc (2 : ℝ) ^ k ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hk
        _ = 8 := by norm_num
    exact_mod_cast (show ((∑ i ∈ Finset.range (k + 1), k.choose i : ℕ) : ℝ) ≤ 8 by
      rw [this]; exact_mod_cast h2)
  have hp : 0 ≤ L * C' * (1 + ‖x‖) ^ ((1 / 3 : ℝ) - k) := by positivity
  calc ‖iteratedFDeriv ℝ k (temperatureTail P χ ν) x‖ ≤ _ := hsum
    _ ≤ 8 * (L * C' * (1 + ‖x‖) ^ ((1 / 3 : ℝ) - k)) := mul_le_mul_of_nonneg_right hch hp
    _ = 8 * L * C' * (1 + ‖x‖) ^ ((1 / 3 : ℝ) - k) := by ring

/-! ### The planar velocity of the profile -/

/-- The profile vorticity is a decaying vorticity (`C²`, odd, `|ω̄| ≲ ⟨x⟩^{ᾱ₁}`). -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.isDecayingVorticity (hP : P.Spec) :
    IncompressibleFlow.IsDecayingVorticity P.vorticity := by
  obtain ⟨C, hC⟩ := hP.vorticity_decay
  refine isDecayingVorticity_of_decay (hP.vorticity_regular.contDiffOn.of_le (by norm_num))
    hP.symmetric.vorticity_odd (C := C) (β := -P.farFieldExponent)
    (by linarith [hP.farFieldExponent_mem.2]) fun y hy ↦ ?_
  have h := hC 0 (by norm_num) y hy
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  simpa using h

/-- The exact stream function of the profile is the grouped quadrant potential of `ω̄` on the
closed upper half-plane. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.streamFunction_eqOn (hP : P.Spec) :
    EqOn P.streamFunction (GreenFunction.quadrantPotential P.vorticity) {x | 0 ≤ x 1} :=
  IsHalfPlaneStream.eqOn_quadrantPotential hP.isDecayingVorticity hP.stream

/-- **The profile vorticity in the weighted class**: `‖w₂ ω̄‖_{X₁} ≤ M` and `|ω̄(y)| ≤ M |y|`, from
the truncation at `ν = 1` and its tail. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.exists_sourceNorm_weight_vorticity_le
    (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ M, 0 ≤ M ∧ sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * P.vorticity x) ≤
        ENNReal.ofReal M ∧ ∀ y : ℝ^2, 0 < y 1 → |P.vorticity y| ≤ M * ‖y‖ := by
  obtain ⟨M₁, hM₁, h₁⟩ := exists_sourceNorm_truncatedProfile_le hP hχ
  obtain ⟨C, hC, hT⟩ := exists_sourceNorm_vorticity_sub_truncatedProfile_le hP hχ
  obtain ⟨K, hK0, hK⟩ := hP.exists_abs_vorticity_le
  have hT1 := hT 1 le_rfl
  rw [Real.one_rpow, mul_one] at hT1
  have hw := sourceNorm_weight_mul_le hC hT1
  rw [← sourceNorm_neg] at hw
  have hs := sourceNorm_sub_le hM₁ (by positivity : 0 ≤ 28 * C) (h₁ 1 le_rfl).1 hw
  refine ⟨max (M₁ + 28 * C) K, by positivity, ?_, fun y hy ↦ ?_⟩
  · refine le_trans (le_of_eq ?_) (hs.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    congr 1; funext x; ring
  · have h := hK y hy
    have hp : (1 + ‖y‖) ^ (P.farFieldExponent - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y])
        (by linarith [hP.farFieldExponent_mem.2])
    have hy0 : |y 0| ≤ ‖y‖ := abs_apply_le_norm y 0
    calc |P.vorticity y| ≤ K * |y 0| * (1 + ‖y‖) ^ (P.farFieldExponent - 1) := h
      _ ≤ K * ‖y‖ * 1 := by gcongr
      _ ≤ max (M₁ + 28 * C) K * ‖y‖ := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- **The decay of the profile velocity** (Part I (6.61a) for the weighted class): on the open
upper half-plane `|∇²ψ̄| ≤ C ⟨x⟩^{-1/32}`, `|∂₁ψ̄| ≤ C |x₀| ⟨x⟩^{-1/32}` and
`|∂₀ψ̄| ≤ C x₁ ⟨x⟩^{-1/32}`, so `|ū₀| ≲ x₀`, `|ū₁| ≲ x₁` and `|∇ū| ≲ 1`. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.exists_streamFunction_decay
    (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ C, 0 ≤ C ∧ ∀ x : ℝ^2, 0 < x 1 →
      (∀ k l : Fin 2, |(∂[l] (∂[k] P.streamFunction)) x| ≤ C * (1 + ‖x‖) ^ (-(1 / 32) : ℝ)) ∧
      |(∂[1] P.streamFunction) x| ≤ C * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ∧
      |(∂[0] P.streamFunction) x| ≤ C * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by
  obtain ⟨M, hM, hn, -⟩ := hP.exists_sourceNorm_weight_vorticity_le hχ
  obtain ⟨C, hC, hdec⟩ := exists_decay_of_mul
  refine ⟨C * M, by positivity, fun x hx ↦ ?_⟩
  have heq : EqOn P.streamFunction (GreenFunction.quadrantPotential P.vorticity) upperHalfPlane :=
    fun y (hy : 0 < y 1) ↦ hP.streamFunction_eqOn (show 0 ≤ y 1 from hy.le)
  have h1 : ∀ k : Fin 2, EqOn (∂[k] P.streamFunction)
      (∂[k] (GreenFunction.quadrantPotential P.vorticity)) upperHalfPlane := fun k ↦
    PDE.eqOn_partialDeriv isOpen_upperHalfPlane heq k
  have h2 : ∀ k l : Fin 2, EqOn (∂[l] (∂[k] P.streamFunction))
      (∂[l] (∂[k] (GreenFunction.quadrantPotential P.vorticity))) upperHalfPlane := fun k l ↦
    PDE.eqOn_partialDeriv isOpen_upperHalfPlane (h1 k) l
  obtain ⟨d2, d1, d0, -⟩ := hdec hM hP.vorticity_regular.contDiffOn.continuousOn
    hP.symmetric.vorticity_odd hn x hx
  refine ⟨fun k l ↦ ?_, ?_, ?_⟩
  · rw [h2 k l hx]; simpa [mul_assoc] using d2 k l
  · rw [h1 1 hx]; simpa [mul_assoc] using d1
  · rw [h1 0 hx]; simpa [mul_assoc] using d0

/-- **Lipschitz on the closed half-plane from the interior**: a function continuous on the closed
upper half-plane, differentiable on the open one with `‖Df‖ ≤ D` there, satisfies
`|f y - f z| ≤ D |y - z|` on the closed half-plane (segments of the shifted points lie in the open
half-plane). -/
theorem abs_sub_le_of_norm_fderiv_le_of_upper {f : ℝ^2 → ℝ} {D : ℝ}
    (hc : ContinuousOn f {y | 0 ≤ y 1}) (hd : ∀ y ∈ upperHalfPlane, DifferentiableAt ℝ f y)
    (hD : ∀ y ∈ upperHalfPlane, ‖fderiv ℝ f y‖ ≤ D) {y z : ℝ^2} (hy : 0 ≤ y 1)
    (hz : 0 ≤ z 1) : |f y - f z| ≤ D * ‖y - z‖ := by
  set e : ℝ^2 := EuclideanSpace.single 1 1 with he
  have he1 : e 1 = 1 := by simp [he]
  have hshift : ∀ (w : ℝ^2) (t : ℝ), 0 ≤ w 1 → 0 < t → 0 < (w + t • e) 1 := by
    intro w t hw ht; simp [he1]; linarith
  have hstep : ∀ t : ℝ, 0 < t → |f (y + t • e) - f (z + t • e)| ≤ D * ‖y - z‖ := by
    intro t ht
    have hseg : ∀ w ∈ segment ℝ (z + t • e) (y + t • e), w ∈ upperHalfPlane := by
      rintro w ⟨a, b, ha, hb, hab, rfl⟩
      change 0 < (a • (z + t • e) + b • (y + t • e)) 1
      have h1 := hshift z t hz ht
      have h2 := hshift y t hy ht
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab; subst hab; simpa using h2
      · nlinarith [mul_pos ha' h1, mul_nonneg hb h2.le]
    have h := (convex_segment (z + t • e) (y + t • e)).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ hd w (hseg w hw)) (fun w hw ↦ hD w (hseg w hw))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [Real.norm_eq_abs, show y + t • e - (z + t • e) = y - z by abel] at h
    exact h
  have hlim : ∀ w : ℝ^2, 0 ≤ w 1 →
      Tendsto (fun t : ℝ ↦ f (w + t • e)) (𝓝[>] (0 : ℝ)) (𝓝 (f w)) := by
    intro w hw
    have hcont : Continuous (fun t : ℝ ↦ w + t • e) := by fun_prop
    have hc' : Tendsto (fun t : ℝ ↦ w + t • e) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine (hc w hw).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hc', ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using (hshift w t hw ht).le
  have hT : Tendsto (fun t : ℝ ↦ |f (y + t • e) - f (z + t • e)|) (𝓝[>] (0 : ℝ))
      (𝓝 |f y - f z|) := ((hlim y hy).sub (hlim z hz)).abs
  refine le_of_tendsto hT ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using hstep t ht

/-- **The profile vorticity is a bounded `1/2`-Hölder decaying vorticity**: there are `B` and `L`
with `|ω̄| ≤ B` and `|ω̄(y) - ω̄(z)| ≤ L |y - z|^{1/2}` on the closed upper half-plane. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.exists_vorticity_holder
    (hP : P.Spec) :
    ∃ B L, 0 ≤ B ∧ 0 ≤ L ∧ IncompressibleFlow.IsHolderVorticity (1 / 2) P.vorticity ∧
      (∀ y : ℝ^2, 0 ≤ y 1 → |P.vorticity y| ≤ B) ∧
      ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
        |P.vorticity y - P.vorticity z| ≤ L * ‖y - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := hP.exists_vorticity_decay
  have hα := hP.farFieldExponent_mem
  have hcont : ContinuousOn P.vorticity {y | 0 ≤ y 1} :=
    hP.vorticity_regular.contDiffOn.continuousOn
  have hdecay : ∀ y : ℝ^2, 0 ≤ y 1 → |P.vorticity y| ≤ C * (1 + ‖y‖) ^ P.farFieldExponent := by
    intro y hy
    refine le_of_forall_upper hcont.abs hy ?_ fun w hw ↦ (hC w hw).2.1
    exact (continuous_const.mul ((continuous_const.add continuous_norm).rpow_const
      fun w ↦ Or.inl (by
        have h : (0 : ℝ) < 1 + ‖w‖ := by positivity
        exact ne_of_gt h))).continuousAt
  have hbound : ∀ y : ℝ^2, 0 ≤ y 1 → |P.vorticity y| ≤ C := by
    intro y hy
    have hp : (1 + ‖y‖) ^ P.farFieldExponent ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith [hα.2])
    calc |P.vorticity y| ≤ C * (1 + ‖y‖) ^ P.farFieldExponent := hdecay y hy
      _ ≤ C * 1 := by gcongr
      _ = C := mul_one C
  have hgrad : ∀ y ∈ upperHalfPlane, ‖fderiv ℝ P.vorticity y‖ ≤ C := by
    intro y hy
    have hp : (1 + ‖y‖) ^ (P.farFieldExponent - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith [hα.2])
    calc ‖fderiv ℝ P.vorticity y‖ ≤ C * (1 + ‖y‖) ^ (P.farFieldExponent - 1) := (hC y hy).2.2
      _ ≤ C * 1 := by gcongr
      _ = C := mul_one C
  have hlip := fun (y z : ℝ^2) (hy : 0 ≤ y 1) (hz : 0 ≤ z 1) ↦
    abs_sub_le_of_norm_fderiv_le_of_upper hcont (fun w hw ↦ (hC w hw).1) hgrad hy hz
  have hhol : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |P.vorticity y - P.vorticity z| ≤ 3 * C * ‖y - z‖ ^ (1 / 2 : ℝ) := by
    intro y z hy hz
    rcases le_total ‖y - z‖ 1 with h1 | h1
    · have hs : ‖y - z‖ ≤ ‖y - z‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg (y - z)])
      calc |P.vorticity y - P.vorticity z| ≤ C * ‖y - z‖ := hlip y z hy hz
        _ ≤ C * ‖y - z‖ ^ (1 / 2 : ℝ) := by gcongr
        _ ≤ 3 * C * ‖y - z‖ ^ (1 / 2 : ℝ) := by
            have : 0 ≤ C * ‖y - z‖ ^ (1 / 2 : ℝ) := by positivity
            linarith
    · have hs : 1 ≤ ‖y - z‖ ^ (1 / 2 : ℝ) := Real.one_le_rpow h1 (by norm_num)
      calc |P.vorticity y - P.vorticity z| ≤ |P.vorticity y| + |P.vorticity z| := abs_sub _ _
        _ ≤ C + C := add_le_add (hbound y hy) (hbound z hz)
        _ ≤ 3 * C * ‖y - z‖ ^ (1 / 2 : ℝ) := by nlinarith
  refine ⟨C, 3 * C, hC0, by positivity, ?_, hbound, hhol⟩
  exact { exponent_pos := by norm_num
          exponent_lt_one := by norm_num
          continuousOn := hcont
          odd := hP.symmetric.vorticity_odd
          decay := ⟨C, -P.farFieldExponent, by linarith [hα.2], fun y hy ↦ by
            simpa using hdecay y hy⟩
          holder := fun _ ↦ ⟨3 * C, fun y z hy hz _ _ ↦ hhol y z hy hz⟩ }

/-- **The Hessian of the profile stream is `1/2`-Hölder** on the open upper half-plane, Part I
(6.60) (`IncompressibleFlow.exists_abs_hessian_sub_le_of_holder`). -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.Spec.exists_streamFunction_hessian_holder
    (hP : P.Spec) :
    ∃ L, 0 ≤ L ∧ ∀ x z : ℝ^2, 0 < x 1 → 0 < z 1 → ∀ k l : Fin 2,
      |(∂[l] (∂[k] P.streamFunction)) x - (∂[l] (∂[k] P.streamFunction)) z| ≤
        L * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨B, L, hB0, hL0, hH, hB, hL⟩ := hP.exists_vorticity_holder
  obtain ⟨C₀, hC₀, hT⟩ := IncompressibleFlow.exists_abs_hessian_sub_le_of_holder
    (α := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C₀ * L, by positivity, fun x z hx hz k l ↦ ?_⟩
  have heq : EqOn P.streamFunction (GreenFunction.quadrantPotential P.vorticity) upperHalfPlane :=
    fun y (hy : 0 < y 1) ↦ hP.streamFunction_eqOn (show 0 ≤ y 1 from hy.le)
  have h2 : EqOn (∂[l] (∂[k] P.streamFunction))
      (∂[l] (∂[k] (GreenFunction.quadrantPotential P.vorticity))) upperHalfPlane :=
    PDE.eqOn_partialDeriv isOpen_upperHalfPlane
      (PDE.eqOn_partialDeriv isOpen_upperHalfPlane heq k) l
  rw [h2 hx, h2 hz]
  exact hT hH hB hL x z hx hz k l

/-! ### Point bounds -/

/-- Point bounds of a `C¹` function by its first two iterated derivatives. -/
theorem hasPointBounds_of_contDiffAt {f : ℝ^2 → ℝ} {x : ℝ^2} (hf : ContDiffAt ℝ 1 f x) :
    PDE.HasPointBounds f x ‖iteratedFDeriv ℝ 0 f x‖ ‖iteratedFDeriv ℝ 1 f x‖ where
  differentiableAt := hf.differentiableAt (by norm_num)
  abs_le := by rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  norm_fderiv_le := by rw [norm_iteratedFDeriv_one]

/-- Point bounds of a partial derivative of a `C²` function. -/
theorem hasPointBounds_partialDeriv {f : ℝ^2 → ℝ} {x : ℝ^2} (hf : ContDiffAt ℝ 2 f x)
    (i : Fin 2) :
    PDE.HasPointBounds (∂[i] f) x ‖iteratedFDeriv ℝ 1 f x‖ ‖iteratedFDeriv ℝ 2 f x‖ where
  differentiableAt := (hf.partialDeriv i (k := 1) (by norm_num)).differentiableAt (by norm_num)
  abs_le := by
    rw [norm_iteratedFDeriv_one, ← Real.norm_eq_abs]; exact norm_partialDeriv_le_norm_fderiv i f x
  norm_fderiv_le := by
    rw [← norm_iteratedFDeriv_one]
    exact norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt (m := 1) hf i

/-- Point bounds of a second partial derivative of a `C³` function. -/
theorem hasPointBounds_partialDeriv_partialDeriv {f : ℝ^2 → ℝ} {x : ℝ^2}
    (hf : ContDiffAt ℝ 3 f x) (i j : Fin 2) :
    PDE.HasPointBounds (∂[j] (∂[i] f)) x ‖iteratedFDeriv ℝ 2 f x‖ ‖iteratedFDeriv ℝ 3 f x‖ := by
  have hi : ContDiffAt ℝ 2 (∂[i] f) x := hf.partialDeriv i (by norm_num)
  have h := hasPointBounds_partialDeriv hi j
  exact h.mono (norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt (m := 1) (hf.of_le
    (by norm_num)) i) (norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt (m := 2) hf i)

/-- Point bounds of a coordinate function. -/
theorem hasPointBounds_coord (i : Fin 2) (x : ℝ^2) :
    PDE.HasPointBounds (fun y : ℝ^2 ↦ y i) x |x i| 1 where
  differentiableAt := (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).differentiableAt
  abs_le := le_rfl
  norm_fderiv_le := by
    rw [show (fun y : ℝ^2 ↦ y i) = ⇑(EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ) from rfl,
      ContinuousLinearMap.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    exact abs_apply_le_norm v i

/-- The tails are `C⁴` on the open upper half-plane. -/
theorem contDiffAt_tails (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 0 < ν) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) :
    ContDiffAt ℝ 4 (vorticityTail P χ ν) x ∧ ContDiffAt ℝ 4 (temperatureTail P χ ν) x := by
  have hn : {y : ℝ^2 | 0 ≤ y 1} ∈ 𝓝 x :=
    Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hx) fun y (hy : 0 < y 1) ↦ hy.le
  have hc : ContDiffAt ℝ 4 (fun y ↦ truncationCutoff χ ν y - 1) x :=
    (contDiff_truncationCutoff_sub_one hχ hν).contDiffAt.of_le (by simp)
  exact ⟨hc.mul (hP.vorticity_regular.contDiffOn.contDiffAt hn),
    hc.mul (contDiffAt_const.add (hP.temperature_regular.contDiffOn.contDiffAt hn))⟩

/-- **Point bounds of the tails** on the open upper half-plane, for `ν ≥ 1`:
`Δ₁ ∈ (⟨x⟩^{ᾱ₁}, ⟨x⟩^{ᾱ₁-1})`, `∂ᵢΔ₁ ∈ (⟨x⟩^{ᾱ₁-1}, ⟨x⟩^{ᾱ₁-2})`,
`∂ᵢΔ₂ ∈ (⟨x⟩^{-2/3}, ⟨x⟩^{-5/3})`, `∂ⱼ∂ᵢΔ₂ ∈ (⟨x⟩^{-5/3}, ⟨x⟩^{-8/3})`, up to one constant. -/
theorem exists_hasPointBounds_tails (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ C, 0 ≤ C ∧ ∀ ν, 1 ≤ ν → ∀ x ∈ upperHalfPlane,
      PDE.HasPointBounds (vorticityTail P χ ν) x (C * (1 + ‖x‖) ^ P.farFieldExponent)
          (C * (1 + ‖x‖) ^ (P.farFieldExponent - 1)) ∧
      (∀ i : Fin 2, PDE.HasPointBounds (∂[i] (vorticityTail P χ ν)) x
          (C * (1 + ‖x‖) ^ (P.farFieldExponent - 1)) (C * (1 + ‖x‖) ^ (P.farFieldExponent - 2))) ∧
      (∀ i : Fin 2, PDE.HasPointBounds (∂[i] (temperatureTail P χ ν)) x
          (C * (1 + ‖x‖) ^ (-(2 / 3) : ℝ)) (C * (1 + ‖x‖) ^ (-(5 / 3) : ℝ))) ∧
      ∀ i j : Fin 2, PDE.HasPointBounds (∂[j] (∂[i] (temperatureTail P χ ν))) x
          (C * (1 + ‖x‖) ^ (-(5 / 3) : ℝ)) (C * (1 + ‖x‖) ^ (-(8 / 3) : ℝ)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_iteratedFDeriv_vorticityTail_le hP hχ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_iteratedFDeriv_temperatureTail_le hP hχ
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun ν hν x hx ↦ ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν
  obtain ⟨hc₁, hc₂⟩ := contDiffAt_tails hP hχ hν0 hx
  have e1 : ∀ k : ℕ, k ≤ 3 → ‖iteratedFDeriv ℝ k (vorticityTail P χ ν) x‖ ≤
      max C₁ C₂ * (1 + ‖x‖) ^ (P.farFieldExponent - k) := fun k hk ↦
    (h₁ ν hν k hk x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have e2 : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ‖iteratedFDeriv ℝ k (temperatureTail P χ ν) x‖ ≤
      max C₁ C₂ * (1 + ‖x‖) ^ ((1 / 3 : ℝ) - k) := fun k hk1 hk ↦
    (h₂ ν hν k hk1 hk x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · refine (hasPointBounds_of_contDiffAt (hc₁.of_le (by norm_num))).mono ?_ ?_
    · simpa using e1 0 (by norm_num)
    · simpa using e1 1 (by norm_num)
  · refine (hasPointBounds_partialDeriv (hc₁.of_le (by norm_num)) i).mono ?_ ?_
    · simpa using e1 1 (by norm_num)
    · simpa using e1 2 (by norm_num)
  · refine (hasPointBounds_partialDeriv (hc₂.of_le (by norm_num)) i).mono ?_ ?_
    · have := e2 1 le_rfl (by norm_num); norm_num at this ⊢; exact this
    · have := e2 2 (by norm_num) (by norm_num); norm_num at this ⊢; exact this
  · refine (hasPointBounds_partialDeriv_partialDeriv (hc₂.of_le (by norm_num)) i j).mono ?_ ?_
    · have := e2 2 (by norm_num) (by norm_num); norm_num at this ⊢; exact this
    · have := e2 3 (by norm_num) le_rfl; norm_num at this ⊢; exact this

/-- **Point bounds of the profile velocity** `ū = ∇^⊥ψ̄` on the open upper half-plane:
`|ūᵢ| ≤ C ⟨x⟩` and `|∇ūᵢ| ≤ 2C`. -/
theorem exists_hasPointBounds_velocity (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ upperHalfPlane, ∀ i : Fin 2,
      PDE.HasPointBounds (fun y ↦ planarStreamVelocity P.streamFunction y i) x
        (C * (1 + ‖x‖)) (2 * C) := by
  obtain ⟨C, hC0, hC⟩ := hP.exists_streamFunction_decay hχ
  refine ⟨C, hC0, fun x hx i ↦ ?_⟩
  have hn : {y : ℝ^2 | 0 ≤ y 1} ∈ 𝓝 x :=
    Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hx) fun y (hy : 0 < y 1) ↦ hy.le
  have hψ : ContDiffAt ℝ 4 P.streamFunction x :=
    hP.streamFunction_regular.contDiffAt hn
  obtain ⟨h2, h1, h0⟩ := hC x hx
  have hρ : (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
  have hρ0 : 0 ≤ (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := by positivity
  have hd : ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] P.streamFunction) x := fun k ↦
    (hψ.partialDeriv k (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD : ∀ k : Fin 2, ‖fderiv ℝ (∂[k] P.streamFunction) x‖ ≤ 2 * C := by
    intro k
    refine (norm_fderiv_le_sum_norm_partialDeriv _ x).trans ?_
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    have a := h2 k 0
    have b := h2 k 1
    have : C * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) ≤ C := by nlinarith
    linarith
  have hx0 : |x 0| ≤ 1 + ‖x‖ := (abs_apply_le_norm x 0).trans (by linarith)
  have hx1 : x 1 ≤ 1 + ‖x‖ := (le_abs_self _).trans ((abs_apply_le_norm x 1).trans (by linarith))
  fin_cases i
  · simp only [Fin.zero_eta, planarStreamVelocity_apply_zero]
    refine ⟨(hd 1).neg, ?_, ?_⟩
    · rw [abs_neg]
      calc |(∂[1] P.streamFunction) x| ≤ C * |x 0| * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := h1
        _ ≤ C * (1 + ‖x‖) * 1 := by gcongr
        _ = C * (1 + ‖x‖) := mul_one _
    · rw [fderiv_fun_neg, norm_neg]; exact hD 1
  · simp only [Fin.mk_one, planarStreamVelocity_apply_one]
    refine ⟨hd 0, ?_, hD 0⟩
    calc |(∂[0] P.streamFunction) x| ≤ C * x 1 * (1 + ‖x‖) ^ (-(1 / 32) : ℝ) := h0
      _ ≤ C * (1 + ‖x‖) * 1 := by gcongr
      _ = C * (1 + ‖x‖) := mul_one _

/-! ### The residual tail -/

/-- The temperature part `F̄θ_T = -(c̄_l x + ū)·∇Δ₂ + c̄_θ Δ₂` of the residual tail, with the planar
velocity `ū = ∇^⊥ψ̄` of the profile; its gradient is `(T_η, T_ξ)`. -/
def temperatureResidualTail (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) (x : ℝ^2) : ℝ :=
  -advectiveDerivative (fun y ↦ P.spatialRate • y + planarStreamVelocity P.streamFunction y)
      (temperatureTail P χ ν) x + P.temperatureRate * temperatureTail P χ ν x

/-- **The truncation tail of the residual**, Part I (6.81)-(6.82): `F̄_M - F̄_2D` with the planar
velocity `ū = ∇^⊥ψ̄` of the profile,
`T_ω = -(c̄_l x + ū)·∇Δ₁ + ∂ₓΔ₂ + c̄_ω Δ₁` and `(T_η, T_ξ) = ∇F̄θ_T`. -/
def residualTail (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) : PerturbationState where
  omega x :=
    -advectiveDerivative (fun y ↦ P.spatialRate • y + planarStreamVelocity P.streamFunction y)
        (vorticityTail P χ ν) x + (∂[0] (temperatureTail P χ ν)) x +
      P.vorticityRate * vorticityTail P χ ν x
  eta := ∂[0] (temperatureResidualTail P χ ν)
  xi := ∂[1] (temperatureResidualTail P χ ν)

/-- The vorticity component of the tail in coordinates. -/
theorem residualTail_omega_eq (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) :
    (residualTail P χ ν).omega = fun x ↦
      -((P.spatialRate * x 0 + planarStreamVelocity P.streamFunction x 0) *
            (∂[0] (vorticityTail P χ ν)) x +
          (P.spatialRate * x 1 + planarStreamVelocity P.streamFunction x 1) *
            (∂[1] (vorticityTail P χ ν)) x) +
        (∂[0] (temperatureTail P χ ν)) x + P.vorticityRate * vorticityTail P χ ν x := by
  funext x
  simp only [residualTail, advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- The vorticity component of the tail vanishes near every point of `|x| < ν`. -/
theorem residualTail_omega_eventuallyEq_zero (hχ : IsTruncationCutoff χ) (hν : 0 < ν)
    {x : ℝ^2} (hx : ‖x‖ < ν) : (residualTail P χ ν).omega =ᶠ[𝓝 x] fun _ ↦ 0 := by
  obtain ⟨h₁, h₂⟩ := vorticityTail_eventuallyEq_zero (P := P) hχ hν hx
  have hz : ∀ i : Fin 2, (∂[i] fun _ : ℝ^2 ↦ (0 : ℝ)) = fun _ ↦ 0 := fun i ↦ by
    funext y; exact partialDeriv_const (i := i) (x := y) (0 : ℝ)
  have d₁ : ∀ i : Fin 2, ∂[i] (vorticityTail P χ ν) =ᶠ[𝓝 x] fun _ ↦ 0 := fun i ↦ by
    simpa [hz i] using h₁.partialDeriv i
  have d₂ : ∂[0] (temperatureTail P χ ν) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    simpa [hz 0] using h₂.partialDeriv 0
  rw [residualTail_omega_eq]
  filter_upwards [h₁, d₁ 0, d₁ 1, d₂] with y e e0 e1 e2
  simp [e, e0, e1, e2]

/-- **The point bounds of the vorticity component of the tail**: with `s = max(ᾱ₁, -2/3)`, for
`ν ≥ 1` and `x` in the open upper half-plane, `T_ω` is differentiable with
`|T_ω| ≤ K ⟨x⟩^s` and `|DT_ω| ≤ K ⟨x⟩^{s-1}`. -/
theorem exists_hasPointBounds_residualTail_omega (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ν, 1 ≤ ν → ∀ x ∈ upperHalfPlane,
      PDE.HasPointBounds (residualTail P χ ν).omega x
        (K * (1 + ‖x‖) ^ max P.farFieldExponent (-(2 / 3)))
        (K * (1 + ‖x‖) ^ (max P.farFieldExponent (-(2 / 3)) - 1)) := by
  obtain ⟨C, hC0, hC⟩ := exists_hasPointBounds_tails hP hχ
  obtain ⟨Cv, hCv0, hCv⟩ := exists_hasPointBounds_velocity hP hχ
  set α := P.farFieldExponent with hα
  set s := max α (-(2 / 3)) with hs
  set V := |P.spatialRate| + Cv with hV
  set V' := |P.spatialRate| + 2 * Cv with hV'
  set K := 2 * (V * C) + C + |P.vorticityRate| * C + 2 * (V * C + C * V') with hK
  refine ⟨K, by positivity, fun ν hν x hx ↦ ?_⟩
  obtain ⟨b₀, b₁, -, -⟩ := hC ν hν x hx
  set t := 1 + ‖x‖ with ht
  have ht1 : 1 ≤ t := by linarith [norm_nonneg x]
  have ht0 : 0 < t := by linarith
  have mono : ∀ a b : ℝ, a ≤ b → t ^ a ≤ t ^ b := fun a b hab ↦
    Real.rpow_le_rpow_of_exponent_le ht1 hab
  have tmul : ∀ e : ℝ, t * t ^ (e - 1) = t ^ e := fun e ↦ by
    have h := Real.rpow_add ht0 1 (e - 1)
    rw [Real.rpow_one, show (1 : ℝ) + (e - 1) = e by ring] at h
    exact h.symm
  have hαs : α ≤ s := le_max_left _ _
  have h23 : -(2 / 3 : ℝ) ≤ s := le_max_right _ _
  have hC' : 0 ≤ C * t ^ α := by positivity
  -- the transport coefficients `c̄_l xᵢ + ūᵢ`
  have ha : ∀ i : Fin 2, PDE.HasPointBounds
      (fun y ↦ P.spatialRate * y i + planarStreamVelocity P.streamFunction y i) x (V * t) V' := by
    intro i
    refine (((hasPointBounds_coord i x).const_mul P.spatialRate).add (hCv x hx i)).mono ?_ ?_
    · have hxi : |x i| ≤ t := (abs_apply_le_norm x i).trans (by linarith)
      have := mul_le_mul_of_nonneg_left hxi (abs_nonneg P.spatialRate)
      rw [hV]; nlinarith
    · rw [hV']; linarith
  have hp : ∀ i : Fin 2, PDE.HasPointBounds
      (fun y ↦ (P.spatialRate * y i + planarStreamVelocity P.streamFunction y i) *
        (∂[i] (vorticityTail P χ ν)) y) x (V * C * t ^ α) ((V * C + C * V') * t ^ (α - 1)) := by
    intro i
    refine ((ha i).mul (b₁ i)).mono (le_of_eq ?_) (le_of_eq ?_)
    · calc V * t * (C * t ^ (α - 1)) = V * C * (t * t ^ (α - 1)) := by ring
        _ = V * C * t ^ α := by rw [tmul]
    · have e2 : t * t ^ (α - 2) = t ^ (α - 1) := by
        have := tmul (α - 1); rwa [show α - 1 - 1 = α - 2 by ring] at this
      calc V * t * (C * t ^ (α - 2)) + C * t ^ (α - 1) * V' =
            V * C * (t * t ^ (α - 2)) + C * V' * t ^ (α - 1) := by ring
        _ = (V * C + C * V') * t ^ (α - 1) := by rw [e2]; ring
  obtain ⟨-, -, b₂, -⟩ := hC ν hν x hx
  have h := (((hp 0).add (hp 1)).neg.add (b₂ 0)).add (b₀.const_mul P.vorticityRate)
  rw [residualTail_omega_eq]
  refine h.mono ?_ ?_
  · have m1 := mono α s hαs
    have m2 := mono (-(2 / 3)) s h23
    have hts : 0 ≤ t ^ s := by positivity
    calc V * C * t ^ α + V * C * t ^ α + C * t ^ (-(2 / 3) : ℝ) +
          |P.vorticityRate| * (C * t ^ α) ≤
        V * C * t ^ s + V * C * t ^ s + C * t ^ s + |P.vorticityRate| * (C * t ^ s) := by
          gcongr
      _ = (2 * (V * C) + C + |P.vorticityRate| * C) * t ^ s := by ring
      _ ≤ K * t ^ s := by
          gcongr
          rw [hK]
          have : 0 ≤ 2 * (V * C + C * V') := by positivity
          linarith
  · have m1 := mono (α - 1) (s - 1) (by linarith)
    have m2 := mono (-(5 / 3)) (s - 1) (by linarith)
    have hts : 0 ≤ t ^ (s - 1) := by positivity
    calc (V * C + C * V') * t ^ (α - 1) + (V * C + C * V') * t ^ (α - 1) +
          C * t ^ (-(5 / 3) : ℝ) + |P.vorticityRate| * (C * t ^ (α - 1)) ≤
        (V * C + C * V') * t ^ (s - 1) + (V * C + C * V') * t ^ (s - 1) +
          C * t ^ (s - 1) + |P.vorticityRate| * (C * t ^ (s - 1)) := by
          gcongr
      _ = (2 * (V * C + C * V') + C + |P.vorticityRate| * C) * t ^ (s - 1) := by ring
      _ ≤ K * t ^ (s - 1) := by
          gcongr
          rw [hK]
          have : 0 ≤ 2 * (V * C) := by positivity
          linarith

/-- The vorticity tail is odd and the temperature tail even in `x₀`. -/
theorem isTangentiallyOdd_vorticityTail (hP : P.Spec) :
    IsTangentiallyOdd (vorticityTail P χ ν) := fun x hx ↦ by
  simp only [vorticityTail, truncationCutoff, PDE.Common.norm_coordinateReflection,
    hP.symmetric.vorticity_odd x hx, mul_neg]

/-- The temperature tail is even in `x₀`. -/
theorem isTangentiallyEven_temperatureTail (hP : P.Spec) :
    IsTangentiallyEven (temperatureTail P χ ν) := fun x hx ↦ by
  simp only [temperatureTail, truncationCutoff, PDE.Common.norm_coordinateReflection,
    hP.symmetric.temperature_even x hx]

/-- **The vorticity component of the tail vanishes on the vertical axis**: `ū₀`, `Δ₁` and
`∂ᵧΔ₁` vanish there by the oddness of `ψ̄` and `Δ₁`, and `∂ₓΔ₂` by the evenness of `Δ₂`. -/
theorem residualTail_omega_axis (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 0 < ν)
    {p : ℝ^2} (hp0 : p 0 = 0) (hp1 : 0 < p 1) : (residualTail P χ ν).omega p = 0 := by
  have hp : p ∈ upperHalfPlane := hp1
  obtain ⟨hc₁, hc₂⟩ := contDiffAt_tails hP hχ hν hp
  have hn : {y : ℝ^2 | 0 ≤ y 1} ∈ 𝓝 p :=
    Filter.mem_of_superset (isOpen_upperHalfPlane.mem_nhds hp) fun y (hy : 0 < y 1) ↦ hy.le
  have hψd : DifferentiableAt ℝ P.streamFunction p :=
    (hP.streamFunction_regular.contDiffAt hn).differentiableAt (by norm_num)
  have hu : planarStreamVelocity P.streamFunction p 0 = 0 := by
    rw [planarStreamVelocity_apply_zero,
      IsTangentiallyOdd.partialDeriv_one_eq_zero hP.stream.odd hp0 hp1.le hψd, neg_zero]
  have hodd := isTangentiallyOdd_vorticityTail (χ := χ) (ν := ν) hP
  have hΔ₁ : vorticityTail P χ ν p = 0 := IsTangentiallyOdd.apply_eq_zero hodd hp0 hp1.le
  have hΔ₁' : (∂[1] (vorticityTail P χ ν)) p = 0 :=
    IsTangentiallyOdd.partialDeriv_one_eq_zero hodd hp0 hp1.le
      (hc₁.differentiableAt (by norm_num))
  have hpar : PDE.Common.IsReflectionEigenfunctionOn upperHalfPlane 0 1 (temperatureTail P χ ν) :=
    fun y hy ↦ by rw [one_mul]; exact isTangentiallyEven_temperatureTail hP y (le_of_lt hy)
  have hσ : ∀ y ∈ upperHalfPlane, PDE.Common.coordinateReflection 0 y ∈ upperHalfPlane :=
    fun y (hy : 0 < y 1) ↦ by
      change 0 < (PDE.Common.coordinateReflection 0 y) 1
      rwa [PDE.Common.coordinateReflection_apply_of_ne 0 1 (by decide)]
  have hdiff : DifferentiableOn ℝ (temperatureTail P χ ν) upperHalfPlane := fun y hy ↦
    ((contDiffAt_tails hP hχ hν hy).2.differentiableAt (by norm_num)).differentiableWithinAt
  have hΔ₂ : (∂[0] (temperatureTail P χ ν)) p = 0 := by
    have h := hpar.partialDeriv_same isOpen_upperHalfPlane hσ hdiff
    exact (show PDE.Common.IsReflectionEigenfunctionOn upperHalfPlane 0 (-1)
      (∂[0] (temperatureTail P χ ν)) from h).eq_zero_of_apply_eq_zero hp hp0
  rw [residualTail_omega_eq]
  simp only [hp0, hu, hΔ₁, hΔ₁', hΔ₂]
  ring

end Euler.BoundaryBlowup

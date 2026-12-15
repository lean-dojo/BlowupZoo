/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.Bootstrap
public import EulerBlowup.Boundary.Stability.SplitHistory
public import EulerBlowup.Boundary.Stability.ProfileBounds
public import EulerBlowup.Boundary.Velocity.StrainComparison
public import EulerBlowup.Boundary.LocalTheory.CellStream
public import EulerBlowup.Boundary.LocalTheory.NearWallVelocitySize
public import BoussinesqBlowup.Boundary.Stability.SplitState
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The vorticity rescaling rate in the wall-coordinate bootstrap

## Motivation

The blowup needs the rate `c_ω` of the rescaled Euler solution to stay negative. The Boussinesq
inequalities bound the rate of the Boussinesq profile, and the energy bounds the 2D strain of
the perturbation. How far is the rate of the Euler solution from the sum of these two? (step 4
of the Euler outline, the rate estimate behind Part I (6.112); questions `bb-steps` and
`bb-euler`)

## The idea

The rate estimate behind Part I (6.112): along a bootstrap history the total rate `c_ω` of the
rescaled Euler system is within `C₂ (δ + ν^{-γ})` of `c̄_ω,2D + c_ω,2D(ω)`, the rate of the 2D
Boussinesq profile plus the 2D strain of the perturbation. With `c_l = c̄_l`, the normalization
`c_ω = c̄_l/2 + u_x(0)` and `c̄_ω,2D = c̄_l/2 + c_ω,2D(ω̄)`, the difference splits as

`[u_x(φ)(0) - c_ω,2D(ω)] + [u_x(Ψ̄)(0) - c_ω,2D(ω̄₀)] + [c_ω,2D(ω̄₀) - c_ω,2D(ω̄)]`

for the rescaled streams `φ` of the perturbation `ω = ω_tot - ω̄₀` and `Ψ̄` of the truncated
profile `ω̄₀`. The first two are 3D-versus-2D strain comparisons in the weighted class
`‖w₂ f‖_{X₁} < ∞`, `w₂ = |x|²/(1 + |x|²)` (`exists_abs_rescaledStrain_sub_strainAtOrigin_le`),
each `≲ C_l S`, and the third is the truncation error `≲ ν^{-1/3}`
(`exists_abs_strainAtOrigin_truncatedProfile_sub_le`). The perturbation enters the weighted class
through `ω = ω₁ + ω̂₂`: `ω₁` through the modified energy `E_{4,m}` and `ω̂₂` through its own
weighted bound (`FiniteRankVorticityBound`).

## Main results

* `exists_rateEstimate`: the rate estimate. For `0 < γ ≤ 1/3` there are `C₂` and `ν₁' ≥ ν₁`
  with `RateEstimate P D B χ ν₂ C₂ ν₁' γ` (all profiles with `P.Spec`, all `χ`, `ν₂`, `ν₁ ≥ 1`
  and all `C_V` with `FiniteRankVorticityBound`).
* `RateEstimate` (definition): the estimate `|c_ω - c̄_ω,2D - c_ω,2D(ω)| ≤ C₂ (δ + ν^{-γ})` for
  every bootstrap history under the bootstrap assumption; `RateEstimate.mono` for a larger
  `ν₁`.
* `FiniteRankVorticityBound` (definition): the bound of the vorticity of `Ŵ₂` in the weighted
  class that the rate uses, the consequence of Part I (6.92). It is a predicate;
  `finiteRankVorticityBound_of_certificates` proves it.
* `exists_abs_rescaledStrain_perturbation_le`: `|u_x(φ)(0) - c_ω,2D(ω)| ≤ 2 C_F M δ` with
  `M = perturbationClassBound C_V` (all supported histories with `ν ≥ 1` and `δ ≤ ν_F/4`).
* `exists_abs_rescaledStrain_truncatedProfile_sub_le`: `|u_x(Ψ)(0) - c_ω(ω̄)| ≤ K (c ν + ν^{-1/3})`
  for every rescaled stream `Ψ` of `ω̄₀` at a scale `c` with `c (1 + 2ν) < ν_P` (all `ν ≥ 1`);
  the Lean Theorem 5 uses it at `c = C_l(0)` to pass from the centre `c̄_ω,2D` of the estimate
  to the centre `ū_x(0)` of its strain bound and of its rate bound about `c̄_ω`.
  `exists_abs_rescaledStrain_profileStream_sub_le`: the same along a supported history,
  `|u_x(Ψ̄)(0) - c_ω(ω̄)| ≤ K (δ + ν^{-1/3})` (all supported histories with `ν ≥ 1` and
  `δ ≤ ν_P`).
* `sourceNorm_omega_le_of_modifiedEnergy₄`: `‖ω₁‖_{X₁} ≲ E_{4,m}` and `|ω₁(y)| ≤ (5/3) E_{4,m} |y|`
  (all states).
* `SplitHistory.IsSupportedHistory.perturbation_omega_eq_zero`: the perturbation vanishes beyond
  `2 S(t)`; `SplitHistory.IsSupportedHistory.perturbation_omega_mem_weighted`: the perturbation
  vorticity is in the weighted class with the bound `perturbationClassBound C_V` (definition);
  `SplitHistory.IsSupportedHistory.isSupportedRescaledStream_perturbation` and
  `SplitHistory.IsSupportedHistory.isSupportedRescaledStream_profile`: the perturbation and the
  truncated profile as supported sources of their rescaled streams (all supported histories);
  `isSupportedRescaledStream_truncatedProfile`: the truncated profile as a supported source of
  any of its rescaled streams, at any scale.
* `rescaledStrain_sub`, `rescaledStrain_sum_smul`: the strain `u_x(0)` is linear in the stream
  function; `SplitHistory.support_zero_le`, `isTangentiallyOdd_sub`, `sourceNorm_neg`: small
  facts used in many modules.

## Relations

The strain comparison in the weighted class is
`exists_abs_rescaledStrain_sub_strainAtOrigin_le` (`Velocity/StrainComparison.lean`). The class
of the truncated profile and the truncation error are `exists_sourceNorm_truncatedProfile_le`
and `exists_abs_strainAtOrigin_truncatedProfile_sub_le` (`ProfileBounds.lean`). The histories
and the split are defined in `SplitHistory.lean`.

`exists_modifiedEnergy₄_lt_of_certificates` (`NonlinearStability.lean`) uses
`exists_rateEstimate` for the rate (6.112), and `JetScalars.lean` and
`FarFieldCharacteristics.lean` use `RateEstimate`. `FiniteRankVorticityBound` is used in fifteen
modules and proved in `FiniteRankVorticityBound.lean`. The two strain comparisons along a history
are used by `InnerComparisons.lean`, `NonlinearModes.lean`, `ResidualJets.lean`,
`EnergyRegularity.lean` and `ScalarBounds.lean`; the comparison at one scale by `Closing.lean`.

## What stays open

`FiniteRankVorticityBound` is a hypothesis of `exists_rateEstimate`; it follows from `P.Spec`
and the bundle in `FiniteRankVorticityBound.lean`. The constants `C₂` and `ν₁'` are not
computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.69), (6.92), Section 6.4.7
  (the estimate of `I₁`, `I₂` in the proof of (6.99)) and (6.112).
-/

@[expose] public noncomputable section

open PDE (contDiff_partialDeriv_of_succ partialDeriv_sub)

open EuclideanSpace (abs_apply_le_norm)
open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport
open HalfPlane (lifeSpan)
open scoped ENNReal NNReal Topology

set_option linter.missingDocs true

local notation "𝐑" => PDE.Common.coordinateReflection

/-- **The rate estimate** behind Part I (6.112): for every `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and bootstrap
history, under the bootstrap assumption and (6.91) on `[0, t]`,
`|c_ω(t) - c̄_ω,2D - c_ω,2D(ω(t))| ≤ C₂ (δ + ν^{-γ})` for the total rate `c_ω(t)` of the solution
and the two-dimensional strain `c_ω,2D(ω)` of the perturbation. -/
def RateEstimate (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D)
    (χ : ℝ → ℝ) (ν₂ C₂ ν₁ γ : ℝ) : Prop :=
  ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory, S.IsBootstrapHistory P D χ ν ν₂ δ →
    ∀ t ∈ Icc 0 S.horizon, runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
      (∀ s ∈ Icc 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < B.scalar.nonlinearModeBound k) →
      |S.cω t - P.vorticityRate - strainAtOrigin (S.perturbation P χ ν t).omega| ≤
        C₂ * (δ + ν ^ (-γ))

/-- The rate estimate for a larger `ν₁`. -/
theorem RateEstimate.mono {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ}
    {ν₂ C₂ ν₁ ν₁' γ : ℝ} (h : RateEstimate P D B χ ν₂ C₂ ν₁ γ) (hν₁ : 0 < ν₁) (hle : ν₁ ≤ ν₁') :
    RateEstimate P D B χ ν₂ C₂ ν₁' γ :=
  fun ν hν δ hδ ↦ h ν (hle.trans hν) δ (hδ.trans (inv_anti₀ hν₁ hle))

/-- **The vorticity of `Ŵ₂` in the weighted class**, the consequence of Part I (6.92) that the rate
estimate uses: for every `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and supported history (Assumption 2 is not
needed), under the bootstrap
assumption and (6.91) on `[0, t)`, `‖w₂ ω̂₂(t)‖_{X₁} ≤ C_V` with `w₂(x) = |x|²/(1 + |x|²)` and
`|ω̂₂(t, y)| ≤ C_V |y|` on the open upper half-plane. An unweighted `X₁` bound is false: the
nonlinear modes carry the quadratic jet `x y` at the origin, against the weight `|x|^{-29/10}`.
It follows from the coefficient bounds of the split and the uniform `C⁴` bound of `Ŵ₂`, its fixed
support and the oddness of `ω̂₂` (`finiteRankVorticityBound_of_certificates`); (6.91) on `[0, t)`
suffices, so that the
comparison of the nonlinear modes can use it without circularity. -/
def FiniteRankVorticityBound (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D) (χ : ℝ → ℝ)
    (ν₂ CV ν₁ : ℝ) : Prop :=
  ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ S : SplitHistory, S.IsSupportedHistory P D χ ν ν₂ δ →
    ∀ t ∈ Icc 0 S.horizon, runningMax (S.energy P χ ν) t < ENNReal.ofReal energyThreshold →
      (∀ s ∈ Ico 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < B.scalar.nonlinearModeBound k) →
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (S.finiteRankPart P D χ ν t).omega x) ≤
          ENNReal.ofReal CV ∧
        ∀ y : ℝ^2, 0 < y 1 → |(S.finiteRankPart P D χ ν t).omega y| ≤ CV * ‖y‖

/-! ### Auxiliary facts -/

/-- The `X₁` norm does not see the sign. -/
theorem sourceNorm_neg (f : ℝ^2 → ℝ) : sourceNorm (fun x ↦ -f x) = sourceNorm f := by
  unfold sourceNorm weightedNorm supNormOn weightedHolder HolderSpace.weightedSeminorm
  simp only [neg_mul, eNorm_neg, edist_neg_neg]

/-- A bound `|f(y)| ≤ M |y|` on the quadrant extends to the open upper half-plane for `f` odd
in `x₀`. -/
theorem abs_le_mul_norm_of_isTangentiallyOdd {f : ℝ^2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hodd : IsTangentiallyOdd f) (hq : ∀ y ∈ quadrant, |f y| ≤ M * ‖y‖) {y : ℝ^2}
    (hy : 0 < y 1) : |f y| ≤ M * ‖y‖ := by
  rcases lt_trichotomy (y 0) 0 with h0 | h0 | h0
  · have hR : 𝐑 0 y ∈ quadrant := ⟨by simp [h0], by
      rw [coordinateReflection_zero_apply_one]; exact hy⟩
    have h := hq _ hR
    rw [hodd y hy.le, abs_neg, PDE.Common.norm_coordinateReflection] at h
    exact h
  · rw [eq_zero_of_apply_zero_eq_zero hodd hy.le h0, abs_zero]
    positivity
  · exact hq y ⟨h0, hy⟩

/-- An odd function minus an odd function is odd. -/
theorem isTangentiallyOdd_sub {f g : ℝ^2 → ℝ} (hf : IsTangentiallyOdd f)
    (hg : IsTangentiallyOdd g) : IsTangentiallyOdd fun x ↦ f x - g x := fun x hx ↦ by
  simp only [hf x hx, hg x hx]; ring

/-- The even extension across the wall of a function odd in `x₀` is odd in `x₀`. -/
theorem isTangentiallyOdd_evenReflection {f : ℝ^2 → ℝ} (hf : IsTangentiallyOdd f) :
    IsTangentiallyOdd (PDE.Analysis.evenReflection f) := fun x hx ↦ by
  have hx' : 0 ≤ (𝐑 0 x) 1 := by rw [coordinateReflection_zero_apply_one]; exact hx
  rw [PDE.Analysis.evenReflection_of_nonneg hx',
    PDE.Analysis.evenReflection_of_nonneg hx, hf x hx]

/-! ### The vorticity of `W₁` from the modified energy -/

/-- **The vorticity of `W₁` in `X₁` from `E_{4,m}`**: if `E_{4,m}(W₁, W) ≤ E`, then
`‖ω₁‖_{X₁} ≤ E (1 + μ_{g,1}⁻¹ + μ_{h,1}⁻¹)` (the components `ω₁ φ₁`, `μ_{g,1} ω₁ φ_{g,1}` and
`μ_{h,1} [ω₁ ψ₁]_{g₁}` of the energy) and `|ω₁(y)| ≤ (5/3) E |y|` on the quadrant (from
`φ₁ ≥ (3/5) |x₁|^{-1/2} |x|^{-1/2}`). -/
theorem sourceNorm_omega_le_of_modifiedEnergy₄ {ν E : ℝ} {W₁ W : PerturbationState}
    (hE0 : 0 ≤ E) (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E) :
    sourceNorm W₁.omega ≤ ENNReal.ofReal
        (E * (1 + (EnergyComponent.grow 0).scale⁻¹ + (EnergyComponent.holder 0).scale⁻¹)) ∧
      ∀ y ∈ quadrant, |W₁.omega y| ≤ 5 / 3 * E * ‖y‖ := by
  have hle : ∀ (c : EnergyComponent) (p : c.Point), p ∈ innerDomain ν c →
      c.scale * |c.value W₁ W p| ≤ E := fun c p hp ↦ by
    have h1 := (le_innerEnergy (W₁ := W₁) (W := W) c hp).trans
      ((le_max_left _ _).trans (modifiedEnergy₄_eq_max ν W₁ W).ge |>.trans hE)
    exact (ENNReal.ofReal_le_ofReal_iff hE0).1 h1
  have hsg := (EnergyComponent.grow 0).scale_pos
  have hsh := (EnergyComponent.holder 0).scale_pos
  have hd : ∀ x ∈ quadrant, |W₁.omega x| * decayWeight 0 x ≤ E := fun x hx ↦ by
    have h := hle (.decay 0) x ⟨hx, fun h ↦ absurd h (by decide)⟩
    simp only [EnergyComponent.scale, EnergyComponent.value, PerturbationState.component_zero,
      one_mul, abs_mul, abs_of_nonneg (decayWeight_zero_nonneg x)] at h
    exact h
  set A := E * (1 + (EnergyComponent.grow 0).scale⁻¹ + (EnergyComponent.holder 0).scale⁻¹)
  have hEA : E ≤ A := le_mul_of_one_le_right hE0 (by
    have := inv_pos.2 hsg; have := inv_pos.2 hsh; linarith)
  have hgA : E / (EnergyComponent.grow 0).scale ≤ A := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by have := inv_pos.2 hsh; linarith) hE0
  have hhA : E / (EnergyComponent.holder 0).scale ≤ A := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by have := inv_pos.2 hsg; linarith) hE0
  refine ⟨sourceNorm_le_ofReal (fun x hx ↦ (hd x hx).trans hEA) (fun x hx ↦ ?_)
    (fun x hx z hz ↦ ?_), fun y hy ↦ ?_⟩
  · have h := hle (.grow 0) x ⟨hx, fun h ↦ absurd h (by decide)⟩
    simp only [EnergyComponent.value, PerturbationState.component_zero, abs_mul,
      abs_of_nonneg (growWeight_zero_nonneg x)] at h
    refine le_trans ?_ hgA
    rw [le_div_iff₀ hsg]
    linarith
  · have hg0 : 0 ≤ holderGap 0 (x - z) :=
      anisotropicWeight_nonneg (fun j ↦ holderGapCoeff_zero_pos j) _
    by_cases hxz : x = z
    · subst hxz
      simp only [sub_self, abs_zero, zero_mul]
      exact hE0.trans hEA
    · have h := hle (.holder 0) (x, z) ⟨hx, hz, hxz⟩
      simp only [EnergyComponent.value, PerturbationState.component_zero, abs_mul,
        abs_of_nonneg hg0] at h
      refine le_trans ?_ hhA
      rw [le_div_iff₀ hsh]
      linarith
  · have hd' := hd y hy
    have hy0 : 0 < y 0 := hy.1
    have hn : 0 < ‖y‖ := norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)
    have hy0n : y 0 ≤ ‖y‖ := (le_abs_self _).trans (abs_apply_le_norm y 0)
    -- the weight `φ₁` dominates `(3/5) |x₁|^{-1/2} |x|^{-1/2}`
    have hw : 3 / 5 * (y 0 ^ (-(1 / 2) : ℝ) * ‖y‖ ^ (-(1 / 2) : ℝ)) ≤ decayWeight 0 y := by
      simp only [decayWeight, decayCoeff, decayExponent, Fin.sum_univ_three, Fin.sum_univ_two]
      simp only [Fin.castLE, Fin.natAdd, Fin.isValue]
      norm_num [abs_of_pos hy0]
      have h1 : 0 ≤ y 0 ^ (-(1 / 2) : ℝ) * ‖y‖ ^ (-(12 / 5) : ℝ) := by positivity
      have h2 : 0 ≤ ‖y‖ ^ (-(1 / 6) : ℝ) := by positivity
      nlinarith [h1, h2]
    have hprod : y 0 ^ (-(1 / 2) : ℝ) * ‖y‖ ^ (-(1 / 2) : ℝ) * (y 0 ^ (1 / 2 : ℝ) *
        ‖y‖ ^ (1 / 2 : ℝ)) = 1 := by
      rw [show y 0 ^ (-(1 / 2) : ℝ) * ‖y‖ ^ (-(1 / 2) : ℝ) * (y 0 ^ (1 / 2 : ℝ) *
        ‖y‖ ^ (1 / 2 : ℝ)) = (y 0 ^ (-(1 / 2) : ℝ) * y 0 ^ (1 / 2 : ℝ)) *
          (‖y‖ ^ (-(1 / 2) : ℝ) * ‖y‖ ^ (1 / 2 : ℝ)) by ring,
        ← Real.rpow_add hy0, ← Real.rpow_add hn]
      norm_num
    have hsq : y 0 ^ (1 / 2 : ℝ) * ‖y‖ ^ (1 / 2 : ℝ) ≤ ‖y‖ := by
      calc y 0 ^ (1 / 2 : ℝ) * ‖y‖ ^ (1 / 2 : ℝ) ≤ ‖y‖ ^ (1 / 2 : ℝ) * ‖y‖ ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy0.le hy0n (by norm_num))
              (by positivity)
        _ = ‖y‖ := by rw [← Real.rpow_add hn]; norm_num
    have hpos : 0 < y 0 ^ (-(1 / 2) : ℝ) * ‖y‖ ^ (-(1 / 2) : ℝ) := by positivity
    have hA' : |W₁.omega y| * (3 / 5 * (y 0 ^ (-(1 / 2) : ℝ) * ‖y‖ ^ (-(1 / 2) : ℝ))) ≤ E :=
      (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans hd'
    have key : |W₁.omega y| ≤ 5 / 3 * E * (y 0 ^ (1 / 2 : ℝ) * ‖y‖ ^ (1 / 2 : ℝ)) := by
      have h := mul_le_mul_of_nonneg_right hA' (show 0 ≤ 5 / 3 * (y 0 ^ (1 / 2 : ℝ) *
        ‖y‖ ^ (1 / 2 : ℝ)) by positivity)
      calc |W₁.omega y| = |W₁.omega y| * (3 / 5 * (y 0 ^ (-(1 / 2) : ℝ) *
              ‖y‖ ^ (-(1 / 2) : ℝ))) * (5 / 3 * (y 0 ^ (1 / 2 : ℝ) * ‖y‖ ^ (1 / 2 : ℝ))) := by
            rw [show |W₁.omega y| * (3 / 5 * (y 0 ^ (-(1 / 2) : ℝ) * ‖y‖ ^ (-(1 / 2) : ℝ))) *
              (5 / 3 * (y 0 ^ (1 / 2 : ℝ) * ‖y‖ ^ (1 / 2 : ℝ))) = |W₁.omega y| *
                (y 0 ^ (-(1 / 2) : ℝ) * ‖y‖ ^ (-(1 / 2) : ℝ) * (y 0 ^ (1 / 2 : ℝ) *
                  ‖y‖ ^ (1 / 2 : ℝ))) by ring, hprod, mul_one]
        _ ≤ E * (5 / 3 * (y 0 ^ (1 / 2 : ℝ) * ‖y‖ ^ (1 / 2 : ℝ))) := h
        _ = 5 / 3 * E * (y 0 ^ (1 / 2 : ℝ) * ‖y‖ ^ (1 / 2 : ℝ)) := by ring
    exact key.trans (mul_le_mul_of_nonneg_left hsq (by positivity))

/-! ### The support of the perturbation -/

/-- The bound `28 E_* (1 + μ_{g,1}⁻¹ + μ_{h,1}⁻¹) + (5/3) E_* + |C_V|` of the perturbation
vorticity in the weighted class, for the bound `C_V` of the finite-rank part. -/
def perturbationClassBound (CV : ℝ) : ℝ :=
  28 * ((energyThreshold : ℝ) *
      (1 + (EnergyComponent.grow 0).scale⁻¹ + (EnergyComponent.holder 0).scale⁻¹)) +
    5 / 3 * (energyThreshold : ℝ) + |CV|

/-- The bound of the perturbation vorticity in the weighted class is nonnegative. -/
theorem perturbationClassBound_nonneg (CV : ℝ) : 0 ≤ perturbationClassBound CV := by
  have := inv_pos.2 (EnergyComponent.grow 0).scale_pos
  have := inv_pos.2 (EnergyComponent.holder 0).scale_pos
  have hE : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  unfold perturbationClassBound
  positivity

/-- **The truncated profile as a supported source**: for `ν ≥ 1`, every rescaled stream `Ψ` of
`ω̄₀` at a scale `c > 0` is a rescaled stream of the even extension of `ω̄₀` with support size
`2ν`, continuous and odd in `x₁`. -/
theorem isSupportedRescaledStream_truncatedProfile {P : FrozenProfile} {χ : ℝ → ℝ} {ν c : ℝ}
    {Ψ : ℝ^2 → ℝ} (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 1 ≤ ν) (hc : 0 < c)
    (hΨ : IsRescaledStream c (truncatedProfile P χ ν).1 Ψ) :
    IsSupportedRescaledStream c (2 * ν)
      (PDE.Analysis.evenReflection (truncatedProfile P χ ν).1) Ψ := by
  have hω' : ∀ y : ℝ^2, 0 ≤ y 1 → (truncatedProfile P χ ν).1 y =
      PDE.Analysis.evenReflection (truncatedProfile P χ ν).1 y := fun y hy ↦
    (PDE.Analysis.evenReflection_of_nonneg hy).symm
  exact
    { scale_pos := hc
      one_le := by linarith
      stream := hΨ.congr_vorticity fun x hx ↦ (hω' x hx.2.1.le).symm
      continuous := continuous_evenReflection_truncatedProfile hP hχ ν
      odd := isTangentiallyOdd_evenReflection
        (isTangentiallyOdd_truncatedProfile_fst (χ := χ) (ν := ν) hP)
      support := fun x hx hxS ↦ by
        rw [← hω' x hx]
        exact truncatedProfile_fst_eq_zero hχ (zero_lt_one.trans_le hν) hxS }

namespace SplitHistory

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ} {ν : ℝ}

/-- The support size at time zero is at most the support size at any time (Definition 6.2). -/
theorem support_zero_le (S : SplitHistory) (t : ℝ) : S.support 0 ≤ S.support t := by
  unfold support supportSize
  exact max_le_max (max_le (le_max_right _ _) (le_max_right _ _)) le_rfl

/-- Beyond twice the support size both physical fields vanish, inside the cell by the support
size and outside it by the rescaled solution support. -/
theorem IsSupportedHistory.solution_eq_zero_of_two_mul_support_le {ν₂ δ : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon) {x : ℝ^2} (hx : 0 ≤ x 1) (hxS : 2 * S.support t ≤ ‖x‖) :
    S.sol.temperature x t = 0 ∧ S.sol.vorticity x t = 0 := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have ht' := Icc_subset_lifeSpan hT ht
  have hsol := hA.solution
  have hc := hsol.scale_pos t ht'
  have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
  have hlt : S.support t < ‖x‖ := by linarith
  by_cases hcell : x ∈ cell 2 (S.scale t)
  · refine eq_zero_of_supportSize_lt ⟨1 / (2 * S.scale t), by positivity, fun y hy hρ ↦ ?_⟩
      hcell hlt
    have := hsol.support t ht' y hy.2.1 hρ
    exact ⟨this.2, this.1⟩
  · have hfar : 1 / S.scale t < ‖x‖ := by
      simp only [cell, mem_ofPred_eq, not_and_or, not_le] at hcell
      rcases hcell with h0 | h1 | h1
      · rw [show (2 : ℝ) / (2 * S.scale t) = 1 / S.scale t by field_simp] at h0
        exact h0.trans_le (abs_apply_le_norm x 0)
      · exact absurd hx (not_le.2 h1)
      · exact h1.trans_le ((le_abs_self _).trans (abs_apply_le_norm x 1))
    have h2 : 1 / (2 * S.scale t) ≤ ‖x‖ := by
      refine le_trans ?_ hfar.le
      rw [div_le_div_iff₀ (by positivity) hc]
      linarith
    exact (hsol.support t ht' x hx h2).symm

/-- **The perturbation vanishes beyond twice the support size**: on the closed upper half-plane
outside the disc of radius `2 S(t)`, both the solution (beyond `S(t)`, Definition 6.2, and beyond
`1/(2 C_l)` by the support control of the rescaled system) and the truncated profile (beyond
`2ν ≤ 2 S(0)`) vanish. -/
theorem IsSupportedHistory.perturbation_omega_eq_zero {ν₂ δ : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) (hν : 0 < ν) {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    {x : ℝ^2} (hx : 0 ≤ x 1) (hxS : 2 * S.support t ≤ ‖x‖) :
    (S.perturbation P χ ν t).omega x = 0 := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have hprof : (truncatedProfile P χ ν).1 x = 0 := by
    refine truncatedProfile_fst_eq_zero hA.cutoff hν ?_
    have := h.support_ge
    have := S.support_zero_le t
    linarith
  have hω := (h.solution_eq_zero_of_two_mul_support_le ht hx hxS).2
  change S.sol.vorticity x t - (truncatedProfile P χ ν).1 x = 0
  rw [hω, hprof, sub_zero]

/-- **The perturbation vorticity in the weighted class**: on the horizon of a split history with
`E_{4,m}(t) ≤ E_*`, if the finite-rank vorticity obeys `‖w₂ ω̂₂(t)‖_{X₁} ≤ C_V` and
`|ω̂₂(t, y)| ≤ C_V |y|`, then `ω(t) = ω₁(t) + ω̂₂(t)` obeys the same bounds with
`perturbationClassBound C_V`: `ω₁` through `E_{4,m}` (`sourceNorm_omega_le_of_modifiedEnergy₄`,
`w₂ ≤ 1`), oddness of `ω` and the quadrant bound. -/
theorem IsSupportedHistory.perturbation_omega_mem_weighted {ν₂ δ : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) (hP : P.Spec) {t : ℝ} (ht : t ∈ Icc 0 S.horizon)
    (hE : S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold) {CV : ℝ}
    (hV₁ : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (S.finiteRankPart P D χ ν t).omega x) ≤
      ENNReal.ofReal CV)
    (hV₂ : ∀ y : ℝ^2, 0 < y 1 → |(S.finiteRankPart P D χ ν t).omega y| ≤ CV * ‖y‖) :
    sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (S.perturbation P χ ν t).omega x) ≤
        ENNReal.ofReal (perturbationClassBound CV) ∧
      ∀ y : ℝ^2, 0 < y 1 →
        |(S.perturbation P χ ν t).omega y| ≤ perturbationClassBound CV * ‖y‖ := by
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  set A := E * (1 + (EnergyComponent.grow 0).scale⁻¹ + (EnergyComponent.holder 0).scale⁻¹)
    with hAdef
  have hA0 : 0 ≤ A := mul_nonneg hE0 (by
    have := inv_pos.2 (EnergyComponent.grow 0).scale_pos
    have := inv_pos.2 (EnergyComponent.holder 0).scale_pos
    linarith)
  set M := perturbationClassBound CV with hMdef
  have hM : M = 28 * A + 5 / 3 * E + |CV| := rfl
  have hM0 : 0 ≤ M := perturbationClassBound_nonneg CV
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := h.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  -- `ω₁` is bounded in `X₁` and linearly near the axis by the energy
  obtain ⟨hω₁X, hω₁L⟩ := sourceNorm_omega_le_of_modifiedEnergy₄ hE0 hE
  set ω := (S.perturbation P χ ν t).omega with hωdef
  set ω₁ := (S.remainder t).omega
  set ω₂ := (S.finiteRankPart P D χ ν t).omega
  -- `ω = ω₁ + ω̂₂` on the horizon
  have hdec : ∀ y, ω y = ω₁ y + ω₂ y := fun y ↦ by
    have h' := congrFun (congrArg PerturbationState.omega (h.split.eq_sub t ht)) y
    simp only [PerturbationState.sub_omega, Pi.sub_apply] at h'
    change ω₁ y = ω y - ω₂ y at h'
    linarith
  -- `ω` is odd in `x₀`, as a difference of the solution and the truncated profile
  have hodd : IsTangentiallyOdd ω :=
    isTangentiallyOdd_sub (hA.symmetric t ht').1
      (isTangentiallyOdd_truncatedProfile_fst (χ := χ) (ν := ν) hP)
  refine ⟨?_, fun y hy ↦ ?_⟩
  -- the weighted norm: `w₂ ≤ 1` for `ω₁`, the hypothesis for `ω̂₂`
  · have h1 := sourceNorm_weight_mul_le hA0 hω₁X
    have h2 : sourceNorm (fun x ↦ -(‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω₂ x)) ≤ ENNReal.ofReal |CV| := by
      rw [sourceNorm_neg]
      exact hV₁.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
    have h3 := sourceNorm_sub_le (by positivity) (abs_nonneg _) h1 h2
    have heq : (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x) = fun x ↦
        ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω₁ x - -(‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω₂ x) := by
      funext x; rw [hdec x]; ring
    rw [heq]
    exact h3.trans (ENNReal.ofReal_le_ofReal (by rw [hM]; nlinarith [abs_nonneg CV]))
  -- the linear bound on the quadrant, extended to the open upper half-plane by oddness
  · refine abs_le_mul_norm_of_isTangentiallyOdd hM0 hodd (fun z hz ↦ ?_) hy
    rw [hdec z]
    have h1 := hω₁L z hz
    have h2 := hV₂ z hz.2
    have hn := norm_nonneg z
    calc |ω₁ z + ω₂ z| ≤ |ω₁ z| + |ω₂ z| := abs_add_le _ _
      _ ≤ 5 / 3 * E * ‖z‖ + CV * ‖z‖ := add_le_add h1 h2
      _ ≤ M * ‖z‖ := by
        rw [hM]; nlinarith [le_abs_self CV, mul_nonneg hA0 hn]

/-- **The perturbation as a supported source**: on the horizon of a supported history with
`ν > 0`, the rescaled stream `φ(t)` of the perturbation is a rescaled stream of the even extension
of `ω(t)` at the scale `C_l(t)` with support size `2 S(t)`
(`perturbation_omega_eq_zero`), continuous and odd in `x₁`. -/
theorem IsSupportedHistory.isSupportedRescaledStream_perturbation {ν₂ δ : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) (hP : P.Spec) (hν : 0 < ν) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) :
    IsSupportedRescaledStream (S.scale t) (2 * S.support t)
      (PDE.Analysis.evenReflection (S.perturbation P χ ν t).omega) (S.stream t) := by
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := h.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  have hsol := hA.solution
  have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
  have hsω : IsRescaledStream (S.scale t) (S.perturbation P χ ν t).omega (S.stream t) :=
    (hsol.stream t ht').sub (hA.profileStream t ht')
  set ω := (S.perturbation P χ ν t).omega with hωdef
  have hodd : IsTangentiallyOdd ω :=
    isTangentiallyOdd_sub (hA.symmetric t ht').1
      (isTangentiallyOdd_truncatedProfile_fst (χ := χ) (ν := ν) hP)
  have hcont : ContinuousOn ω {y | 0 ≤ y 1} :=
    ((hA.slices t ht').1.1.continuous.continuousOn).sub
      (continuousOn_truncatedProfile_fst hP hA.cutoff ν)
  have hω' : ∀ y : ℝ^2, 0 ≤ y 1 → ω y = PDE.Analysis.evenReflection ω y := fun y hy ↦
    (PDE.Analysis.evenReflection_of_nonneg hy).symm
  exact
    { scale_pos := hsol.scale_pos t ht'
      one_le := by linarith
      stream := hsω.congr_vorticity fun x hx ↦ (hω' x hx.2.1.le).symm
      continuous := PDE.Analysis.continuous_evenReflection hcont
      odd := isTangentiallyOdd_evenReflection hodd
      support := fun x hx hxS ↦ by
        rw [← hω' x hx]
        exact h.perturbation_omega_eq_zero hν ht hx hxS }

/-- **The truncated profile as a supported source**: on the horizon of a supported history with
`ν ≥ 1`, the profile stream `Ψ̄(t)` is a rescaled stream of the even extension of `ω̄₀` at the
scale `C_l(t)` with support size `2ν`, continuous and odd in `x₁`. -/
theorem IsSupportedHistory.isSupportedRescaledStream_profile {ν₂ δ : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) (hP : P.Spec) (hν : 1 ≤ ν) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) :
    IsSupportedRescaledStream (S.scale t) (2 * ν)
      (PDE.Analysis.evenReflection (truncatedProfile P χ ν).1) (S.profileStream t) := by
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := h.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  exact isSupportedRescaledStream_truncatedProfile hP hA.cutoff hν
    (hA.solution.scale_pos t ht') (hA.profileStream t ht')

end SplitHistory

/-! ### The rate estimate -/

/-- The strain `u_x(0)` of the rescaled velocity is additive in the stream function: for `C²`
streams vanishing on the wall, `u_x(φ₁ - φ₂)(0) = u_x(φ₁)(0) - u_x(φ₂)(0)`. -/
theorem rescaledStrain_sub {c : ℝ} {ω₁ ω₂ φ₁ φ₂ : ℝ^2 → ℝ} (h₁ : IsRescaledStream c ω₁ φ₁)
    (h₂ : IsRescaledStream c ω₂ φ₂) :
    rescaledStrain c (fun x ↦ φ₁ x - φ₂ x) = rescaledStrain c φ₁ - rescaledStrain c φ₂ := by
  have e₁ := partialDeriv_rescaledVelocity_zero_zero h₁
  have e₂ := partialDeriv_rescaledVelocity_zero_zero h₂
  have e := partialDeriv_rescaledVelocity_zero_zero (h₁.sub h₂)
  unfold rescaledStrain
  change (∂[(0 : Fin 2)] (fun y ↦ rescaledVelocity c (φ₁ - φ₂) y 0)) 0 = _
  rw [e, e₁, e₂]
  have hd₁ : Differentiable ℝ φ₁ := h₁.contDiff.differentiable (by norm_num)
  have hd₂ : Differentiable ℝ φ₂ := h₂.contDiff.differentiable (by norm_num)
  have hD : ∂[(1 : Fin 2)] (φ₁ - φ₂) = fun y ↦ (∂[(1 : Fin 2)] φ₁) y - (∂[(1 : Fin 2)] φ₂) y :=
    funext fun y ↦ partialDeriv_sub (hd₁ y) (hd₂ y)
  have h2 : (((1 : ℕ) : WithTop ℕ∞) + 1) = 2 := by norm_num
  have h₁' : ContDiff ℝ 1 (∂[(1 : Fin 2)] φ₁) :=
    contDiff_partialDeriv_of_succ (m := 1) (h2 ▸ h₁.contDiff)
  have h₂' : ContDiff ℝ 1 (∂[(1 : Fin 2)] φ₂) :=
    contDiff_partialDeriv_of_succ (m := 1) (h2 ▸ h₂.contDiff)
  rw [hD, partialDeriv_sub (h₁'.differentiable one_ne_zero 0) (h₂'.differentiable one_ne_zero 0)]
  ring

/-- **The strain is linear on rescaled stream functions**:
`u_x(Σᵢ qᵢ φᵢ)(0) = Σᵢ qᵢ u_x(φᵢ)(0)` for rescaled stream functions `φᵢ` at a common scale. -/
theorem rescaledStrain_sum_smul {c : ℝ} {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    {ω φ : ι → ℝ^2 → ℝ} (h : ∀ i ∈ s, IsRescaledStream c (ω i) (φ i)) :
    rescaledStrain c (∑ i ∈ s, q i • φ i) = ∑ i ∈ s, q i * rescaledStrain c (φ i) := by
  have hs : IsRescaledStream c (∑ i ∈ s, q i • ω i) (∑ i ∈ s, q i • φ i) :=
    IsRescaledStream.sum s fun i hi ↦ (h i hi).const_smul (q i)
  have h2 : (((1 : ℕ) : WithTop ℕ∞) + 1) = 2 := by norm_num
  have hd : ∀ i ∈ s, Differentiable ℝ (φ i) := fun i hi ↦
    (h i hi).contDiff.differentiable (by norm_num)
  have hd1 : ∀ i ∈ s, Differentiable ℝ (∂[(1 : Fin 2)] (φ i)) := fun i hi ↦
    (contDiff_partialDeriv_of_succ (m := 1) (h2 ▸ (h i hi).contDiff)).differentiable one_ne_zero
  unfold rescaledStrain
  rw [partialDeriv_rescaledVelocity_zero_zero hs, partialDeriv_sum_smul_fun s q φ hd,
    partialDeriv_sum_smul s q _ (fun i hi ↦ hd1 i hi 0), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [partialDeriv_rescaledVelocity_zero_zero (h i hi)]
  ring

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **The 3D strain of the perturbation**: there are `ν_F > 0` and `C_F ≥ 0` such that for every
supported history with `ν ≥ 1` and `δ ≤ ν_F/4` and every time of the horizon with
`E_{4,m}(t) ≤ E_*` and the weighted bounds `‖w₂ ω̂₂(t)‖_{X₁} ≤ C_V`, `|ω̂₂(t, y)| ≤ C_V |y|` of the
finite-rank vorticity, the strain `u_x(φ)(0)` of the rescaled velocity of the perturbation is
within `2 C_F M δ` of its 2D strain `c_ω,2D(ω)`, `M = perturbationClassBound C_V`: the weighted
strain comparison applied to the even extension of `ω` with the support radius `2 S(t)` and
`C_l (1 + 2 S(t)) < 2δ`. -/
theorem exists_abs_rescaledStrain_perturbation_le (hP : P.Spec) :
    ∃ νF CF : ℝ, 0 < νF ∧ 0 ≤ CF ∧ ∀ ⦃χ : ℝ → ℝ⦄ ⦃ν ν₂ δ CV t : ℝ⦄ ⦃S : SplitHistory⦄,
      S.IsSupportedHistory P D χ ν ν₂ δ → 1 ≤ ν → δ ≤ νF / 4 → t ∈ Icc 0 S.horizon →
      S.energy P χ ν t ≤ ENNReal.ofReal energyThreshold →
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * (S.finiteRankPart P D χ ν t).omega x) ≤
        ENNReal.ofReal CV →
      (∀ y : ℝ^2, 0 < y 1 → |(S.finiteRankPart P D χ ν t).omega y| ≤ CV * ‖y‖) →
      |rescaledStrain (S.scale t) (S.stream t) - strainAtOrigin (S.perturbation P χ ν t).omega| ≤
        2 * CF * perturbationClassBound CV * δ := by
  obtain ⟨νF, CF, hνF, -, hCF, hF⟩ := exists_abs_rescaledStrain_sub_strainAtOrigin_le
  refine ⟨νF, CF, hνF, hCF, fun χ ν ν₂ δ CV t S hS hν1 hδF ht hEt hV₁ hV₂ ↦ ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν1
  set M := perturbationClassBound CV with hMdef
  have hM0 : 0 ≤ M := perturbationClassBound_nonneg CV
  have hIS := hS.isSupportedRescaledStream_perturbation hP hν0 ht
  set c := S.scale t with hcdef
  have hc : 0 < c := hIS.scale_pos
  have hcS : c * (1 + S.support t) < δ :=
    (hS.support t ht).trans_le (min_le_left _ _)
  have hc2S : c * (1 + 2 * S.support t) < νF := by
    have : c * (1 + 2 * S.support t) ≤ 2 * (c * (1 + S.support t)) := by
      have := mul_le_mul_of_nonneg_left (show 1 + 2 * S.support t ≤ 2 * (1 + S.support t) by
        linarith) hc.le
      linarith
    linarith
  obtain ⟨hwX, hwL⟩ := hS.perturbation_omega_mem_weighted hP ht hEt hV₁ hV₂
  set ω := (S.perturbation P χ ν t).omega with hωdef
  set ω' := PDE.Analysis.evenReflection ω
  have hω' : ∀ y : ℝ^2, 0 ≤ y 1 → ω y = ω' y := fun y hy ↦
    (PDE.Analysis.evenReflection_of_nonneg hy).symm
  have hq : EqOn ω ω' quadrant := fun y hy ↦ hω' y hy.2.le
  have h₁ := hF hIS hc2S
    (by rwa [sourceNorm_congr (g := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x)
      fun y hy ↦ by simp only [hq hy]])
    (fun y hy ↦ by rw [← hω' y hy.le]; exact hwL y hy)
  rw [← strainAtOrigin_congr hq] at h₁
  have hcS' : c * (2 * S.support t) ≤ 2 * δ := by
    have : c * S.support t ≤ c * (1 + S.support t) :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    linarith
  calc |rescaledStrain c (S.stream t) - strainAtOrigin ω| ≤ CF * c * (2 * S.support t) * M := h₁
    _ = CF * M * (c * (2 * S.support t)) := by ring
    _ ≤ CF * M * (2 * δ) := mul_le_mul_of_nonneg_left hcS' (mul_nonneg hCF hM0)
    _ = 2 * CF * M * δ := by ring

/-- **The 3D strain of the truncated profile against the 2D strain of the profile, at one
scale**: there are `K ≥ 0` and `ν_P > 0` such that for `ν ≥ 1`, every scale `c > 0` with
`c (1 + 2ν) < ν_P` and every rescaled stream `Ψ` of `ω̄₀` at the scale `c`,
`|u_x(Ψ)(0) - c_ω(ω̄)| ≤ K (c ν + ν^{-1/3})`: the weighted strain comparison for the truncated
profile (supported in `2ν`) and the truncation error `|c_ω(ω̄₀) - c_ω(ω̄)| ≲ ν^{-1/3}`
(`exists_abs_strainAtOrigin_truncatedProfile_sub_le`). -/
theorem exists_abs_rescaledStrain_truncatedProfile_sub_le (hP : P.Spec) {χ : ℝ → ℝ}
    (hχ : IsTruncationCutoff χ) :
    ∃ K νP : ℝ, 0 ≤ K ∧ 0 < νP ∧ ∀ ⦃ν c : ℝ⦄ ⦃Ψ : ℝ^2 → ℝ⦄, 1 ≤ ν → 0 < c →
      c * (1 + 2 * ν) < νP → IsRescaledStream c (truncatedProfile P χ ν).1 Ψ →
        |rescaledStrain c Ψ - strainAtOrigin P.vorticity| ≤
          K * (c * ν + ν ^ (-(1 / 3 : ℝ))) := by
  -- the weighted strain comparison, the weighted class of `ω̄₀` and the truncation error
  obtain ⟨νF, CF, hνF, -, hCF, hF⟩ := exists_abs_rescaledStrain_sub_strainAtOrigin_le
  obtain ⟨MP, hMP, hPM⟩ := exists_sourceNorm_truncatedProfile_le hP hχ
  obtain ⟨CT, hCT, hT⟩ := exists_abs_strainAtOrigin_truncatedProfile_sub_le hP hχ
  refine ⟨2 * CF * MP + CT, νF, by positivity, hνF, fun ν c Ψ hν1 hc hc2ν hΨ ↦ ?_⟩
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν1
  have hIP := isSupportedRescaledStream_truncatedProfile hP hχ hν1 hc hΨ
  set ωp := (truncatedProfile P χ ν).1
  set ωp' := PDE.Analysis.evenReflection ωp
  have hωp' : ∀ y : ℝ^2, 0 ≤ y 1 → ωp y = ωp' y := fun y hy ↦
    (PDE.Analysis.evenReflection_of_nonneg hy).symm
  have hqP : EqOn ωp ωp' quadrant := fun y hy ↦ hωp' y hy.2.le
  obtain ⟨hPX, hPL⟩ := hPM ν hν1
  -- the 3D strain of `Ψ` against the 2D strain of `ω̄₀`
  have h₂ := hF hIP hc2ν
    (by rwa [sourceNorm_congr (g := fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ωp x)
      fun y hy ↦ by simp only [hqP hy]])
    (fun y hy ↦ by rw [← hωp' y hy.le]; exact hPL y hy.le)
  rw [← strainAtOrigin_congr hqP] at h₂
  -- the 2D strain of `ω̄₀` against the 2D strain of `ω̄`: the truncation error
  have h₃ : |strainAtOrigin ωp - strainAtOrigin P.vorticity| ≤ CT * ν ^ (-(1 / 3 : ℝ)) :=
    hT ν hν1
  have hν3 : 0 ≤ ν ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hν0.le _
  have hcν : 0 ≤ c * ν := mul_nonneg hc.le hν0.le
  have hsplit : rescaledStrain c Ψ - strainAtOrigin P.vorticity =
      (rescaledStrain c Ψ - strainAtOrigin ωp) +
        (strainAtOrigin ωp - strainAtOrigin P.vorticity) := by ring
  rw [hsplit]
  calc |(rescaledStrain c Ψ - strainAtOrigin ωp) +
        (strainAtOrigin ωp - strainAtOrigin P.vorticity)|
      ≤ CF * c * (2 * ν) * MP + CT * ν ^ (-(1 / 3 : ℝ)) :=
        (abs_add_le _ _).trans (add_le_add h₂ h₃)
    _ ≤ (2 * CF * MP + CT) * (c * ν + ν ^ (-(1 / 3 : ℝ))) := by
        have h1 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCF) hMP) hν3
        have h2 := mul_nonneg hCT hcν
        nlinarith

/-- **The 3D strain of the truncated profile against the 2D strain of the profile**: there are
`K ≥ 0` and `ν_P > 0` such that for every supported history with `ν ≥ 1`, `δ ≤ ν_P` and every
time of its horizon, `|u_x(Ψ̄)(0) - c_ω(ω̄)| ≤ K (δ + ν^{-1/3})`: the strain of the truncated
profile at one scale (`exists_abs_rescaledStrain_truncatedProfile_sub_le`) at `C_l(t)`, where
`C_l (1 + 2ν) ≤ 2 C_l (1 + S(t)) < 2δ` since the support reaches `ν`. -/
theorem exists_abs_rescaledStrain_profileStream_sub_le (hP : P.Spec) {χ : ℝ → ℝ}
    (hχ : IsTruncationCutoff χ) :
    ∃ K νP : ℝ, 0 ≤ K ∧ 0 < νP ∧ ∀ ⦃ν ν₂ δ : ℝ⦄ ⦃S : SplitHistory⦄,
      S.IsSupportedHistory P D χ ν ν₂ δ → 1 ≤ ν → δ ≤ νP → ∀ t ∈ Icc 0 S.horizon,
        |rescaledStrain (S.scale t) (S.profileStream t) - strainAtOrigin P.vorticity| ≤
          K * (δ + ν ^ (-(1 / 3 : ℝ))) := by
  obtain ⟨K, νP, hK, hνP, hstr⟩ := exists_abs_rescaledStrain_truncatedProfile_sub_le hP hχ
  refine ⟨K, νP / 2, hK, by positivity, fun ν ν₂ δ S hS hν1 hδP t ht ↦ ?_⟩
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := hS.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  set c := S.scale t with hcdef
  have hc : 0 < c := hA.solution.scale_pos t ht'
  -- `C_l (1 + 2ν) ≤ 2 C_l (1 + S(t)) < 2δ`, since the support reaches `ν`
  have hνS : ν ≤ S.support t := hS.support_ge.trans (S.support_zero_le t)
  have hcS : c * (1 + S.support t) < δ := (hS.support t ht).trans_le (min_le_left _ _)
  have hc2S : c * (1 + 2 * ν) ≤ 2 * (c * (1 + S.support t)) := by
    have := mul_le_mul_of_nonneg_left (show 1 + 2 * ν ≤ 2 * (1 + S.support t) by
      linarith) hc.le
    linarith
  have hcν : c * ν ≤ δ := by
    have : c * ν ≤ c * (1 + S.support t) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    linarith
  calc |rescaledStrain c (S.profileStream t) - strainAtOrigin P.vorticity|
      ≤ K * (c * ν + ν ^ (-(1 / 3 : ℝ))) :=
        hstr hν1 hc (by linarith) (hA.profileStream t ht')
    _ ≤ K * (δ + ν ^ (-(1 / 3 : ℝ))) := mul_le_mul_of_nonneg_left (by linarith) hK

/-- **The rate estimate behind Part I (6.112)**, from `P.Spec` and the weighted bound of the
vorticity of `Ŵ₂`, for `0 < γ ≤ 1/3`: there are `C₂` (depending on the profile, the cutoff and
`C_V` only) and `ν₁' ≥ ν₁` such that `RateEstimate P D B χ ν₂ C₂ ν₁' γ`. With `c = C_l(t)` and the
rescaled streams `φ` of the perturbation and `Ψ̄` of the truncated profile,
`c_ω - c̄_ω,2D - c_ω,2D(ω) = [u_x(φ)(0) - c_ω,2D(ω)] + [u_x(Ψ̄)(0) - c_ω,2D(ω̄₀)]
+ [c_ω,2D(ω̄₀) - c_ω,2D(ω̄)]`: the first is at most `2 C_F M δ`
(`exists_abs_rescaledStrain_perturbation_le`), the last two together at most
`K (δ + ν^{-1/3}) ≤ K (δ + ν^{-γ})` (`exists_abs_rescaledStrain_profileStream_sub_le`). -/
theorem exists_rateEstimate (hP : P.Spec) {χ : ℝ → ℝ} {ν₂ CV ν₁ γ : ℝ} (hν₁ : 1 ≤ ν₁)
    (hγ : 0 < γ) (hγ3 : γ ≤ 1 / 3) (hV : FiniteRankVorticityBound P D B χ ν₂ CV ν₁) :
    ∃ C₂ ν₁', ν₁ ≤ ν₁' ∧ RateEstimate P D B χ ν₂ C₂ ν₁' γ := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, ν₁, le_rfl, fun ν _ δ _ S hS ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := hS.admissible
    exact absurd hA.cutoff hχ
  obtain ⟨νF', CF', hνF', hCF', hPS⟩ := exists_abs_rescaledStrain_perturbation_le (D := D) hP
  obtain ⟨KP, νP, hKP, hνP, hPR⟩ := exists_abs_rescaledStrain_profileStream_sub_le (D := D) hP hχ
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  set M := perturbationClassBound CV with hMdef
  have hM0 : 0 ≤ M := perturbationClassBound_nonneg CV
  set ν₁' := max (max ν₁ (4 / νF')) νP⁻¹ with hν₁'
  have hν₁'pos : 0 < ν₁' := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨2 * CF' * M + KP, ν₁', (le_max_left _ _).trans (le_max_left _ _),
    fun ν hν δ hδ S hS t ht hrun hmode ↦ ?_⟩
  have hνν₁ : ν₁ ≤ ν := ((le_max_left _ _).trans (le_max_left _ _)).trans hν
  have hν1 : 1 ≤ ν := hν₁.trans hνν₁
  have hν0 : 0 < ν := lt_of_lt_of_le one_pos hν1
  have hδν₁ : δ ≤ ν₁⁻¹ :=
    hδ.trans (inv_anti₀ (by linarith) ((le_max_left _ _).trans (le_max_left _ _)))
  have hδF' : δ ≤ νF' / 4 := by
    have h := hδ.trans (inv_anti₀ (by positivity) ((le_max_right _ _).trans (le_max_left _ _)))
    rwa [inv_div] at h
  have hδP : δ ≤ νP := by
    have h := hδ.trans (inv_anti₀ (by positivity) (le_max_right _ _))
    rwa [inv_inv] at h
  obtain ⟨_, _, _, _, _, T, hA, hT₀⟩ := hS.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  have hsol := hA.solution
  set c := S.scale t with hcdef
  -- the streams
  have hstot := hsol.stream t ht'
  have hsbar := hA.profileStream t ht'
  -- the energy and the split
  have hEt : S.energy P χ ν t ≤ ENNReal.ofReal E :=
    (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ S.energy P χ ν s) t ⟨ht.1, le_rfl⟩).trans hrun.le
  obtain ⟨hV₁, hV₂⟩ :=
    hV ν hνν₁ δ hδν₁ S hS.toIsSupportedHistory t ht hrun fun s hs ↦ hmode s (Ico_subset_Icc_self hs)
  set ω := (S.perturbation P χ ν t).omega with hωdef
  -- (1) the perturbation, (2) the profile and its truncation
  have h₁ := hPS hS.toIsSupportedHistory hν1 hδF' ht hEt hV₁ hV₂
  have h₂ := hPR hS.toIsSupportedHistory hν1 hδP t ht
  have hνγ : ν ^ (-(1 / 3 : ℝ)) ≤ ν ^ (-γ) := Real.rpow_le_rpow_of_exponent_le hν1 (by linarith)
  -- the identity
  have hnorm := (hsol.normalization t ht').2.2.1
  rw [hS.cl_eq ht] at hnorm
  have hvr : P.vorticityRate = P.spatialRate / 2 + strainAtOrigin P.vorticity := by
    rw [FrozenProfile.vorticityRate, hP.strain_eq]
  have hlin : rescaledStrain c (S.stream t) =
      rescaledStrain c (fun q ↦ S.sol.streamFunction q t) - rescaledStrain c (S.profileStream t) :=
    rescaledStrain_sub hstot hsbar
  have hcω : S.cω t = P.spatialRate / 2 + rescaledStrain c (fun q ↦ S.sol.streamFunction q t) :=
    hnorm
  have hid : S.cω t - P.vorticityRate - strainAtOrigin ω =
      (rescaledStrain c (S.stream t) - strainAtOrigin ω) +
        (rescaledStrain c (S.profileStream t) - strainAtOrigin P.vorticity) := by
    rw [hcω, hvr, hlin]; ring
  -- the bounds
  have hνγ0 : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  have h₂' : |rescaledStrain c (S.profileStream t) - strainAtOrigin P.vorticity| ≤
      KP * (δ + ν ^ (-γ)) := h₂.trans (mul_le_mul_of_nonneg_left (by linarith) hKP)
  have e : (2 * CF' * M + KP) * (δ + ν ^ (-γ)) =
      2 * CF' * M * δ + KP * (δ + ν ^ (-γ)) + 2 * CF' * M * ν ^ (-γ) := by ring
  have h3 : 0 ≤ 2 * CF' * M * ν ^ (-γ) := by positivity
  rw [hid, e]
  calc |(rescaledStrain c (S.stream t) - strainAtOrigin ω) +
          (rescaledStrain c (S.profileStream t) - strainAtOrigin P.vorticity)|
      ≤ |rescaledStrain c (S.stream t) - strainAtOrigin ω| +
          |rescaledStrain c (S.profileStream t) - strainAtOrigin P.vorticity| := abs_add_le _ _
    _ ≤ 2 * CF' * M * δ + KP * (δ + ν ^ (-γ)) := add_le_add h₁ h₂'
    _ ≤ _ := le_add_of_nonneg_right h3

end Euler.BoundaryBlowup

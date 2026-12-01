/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Integral.EndpointMultiplier
public import DeGregorio.Certificates.ProfileFactors.Signs
public import DeGregorio.Certificates.Residual.Canonical.DerivativeIntegrability
public import DeGregorio.Profiles.EnergyWeights.Profile
public import DeGregorio.Stability.SmoothInitialization.Energy
public import DeGregorio.Stability.Forcing.WeightBounds
public import DeGregorio.Profiles.NonlinearWeightBounds.Derivative

/-!
# Forcing energy from the stationary residual

Endpoint vanishing gives integrability of the residual and its derivative
in the singular weights. Proved weight comparisons reduce the forcing energy
to five scalar integrals. Arbitrary bounds for those integrals then give the
forcing budget used in the energy barrier.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4.1, the error term `error(ω̄)` of (4.47), whose square is the forcing energy.
-/

/-!
## Finite weighted energy of the reference residual

The residual vanishes to second order at the origin and to first order at
the right endpoint. Its weak derivative has one origin factor. These
cancellations match the singularities of the paper's two weights.

The normalized residuals are already square integrable. Their squares times
the normalized weights, whose finite endpoint limits give bounded continuous
extensions, are integrable, so the residual belongs to the energy space. Its
small numerical norm is a separate estimate.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace DeGregorio.Stability

open _root_.DeGregorio _root_.DeGregorio.LinearStability Profiles
open Certificates Certificates.Residual

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "ψ" => derivativeEnergyWeight 10 f₀

/-- Both singularly weighted square integrals of the canonical residual are finite.
The proof uses its endpoint cancellations and no numerical error budget. -/
private theorem weightedEnergyIntegrable_canonicalResidual :
    WeightedEnergyIntegrable originCutoff rightCutoff f₀ canonicalResidual := by
  have hφ : ContinuousOn φ (Ioo 0 10) :=
    fun _ hx ↦ (hasDerivAt_energyWeight_exactSlopes hx).continuousAt.continuousWithinAt
  have hφ5 : ContinuousAt φ 5 :=
    (hasDerivAt_energyWeight_exactSlopes (by norm_num : (5 : ℝ) ∈ Ioo 0 10)).continuousAt
  have hleft : IntegrableOn (fun x ↦ canonicalResidual x ^ 2 * φ x) (Ioo 0 5) := by
    have hn : IntegrableOn (fun x ↦ canonicalLeftNormalizedResidual x ^ 2) (Ioo 0 5) :=
      (memLp_canonicalLeftNormalizedResidual 5 (by norm_num)).integrable_sq
    have hm := hn.mul_of_continuousOn_tendsto_Ioo
        ((continuousOn_id.pow 4).mul
          (hφ.mono (Ioo_subset_Ioo le_rfl (by norm_num))))
        tendsto_pow_four_mul_energyWeight_exactSlopes_origin
        (((continuousAt_id.pow 4).mul hφ5).tendsto.mono_left nhdsWithin_le_nhds)
    apply hm.congr_fun _ measurableSet_Ioo
    intro x hx
    change canonicalLeftNormalizedResidual x ^ 2 * (x ^ 4 * φ x) =
      canonicalResidual x ^ 2 * φ x
    rw [canonicalResidual_eq_leftNormalized ⟨hx.1, hx.2.trans (by norm_num)⟩]
    ring
  have hright : IntegrableOn (fun x ↦ canonicalResidual x ^ 2 * φ x) (Ioo 5 10) := by
    have hn : IntegrableOn (fun x ↦ canonicalRightNormalizedResidual x ^ 2)
        (Ioo 5 10) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (5 : ℝ) ≤ 10)).mp
        ((continuous_canonicalRightNormalizedResidual.pow 2).intervalIntegrable 5 10)
    have hm := hn.mul_of_continuousOn_tendsto_Ioo
      (((continuousOn_const.sub continuousOn_id).pow 2).mul
        (hφ.mono (Ioo_subset_Ioo (by norm_num) le_rfl)))
      ((((continuousAt_const.sub continuousAt_id).pow 2).mul hφ5).tendsto.mono_left
        nhdsWithin_le_nhds)
      tendsto_sq_mul_energyWeight_exactSlopes_left
    apply hm.congr_fun _ measurableSet_Ioo
    intro x hx
    change canonicalRightNormalizedResidual x ^ 2 * ((10 - x) ^ 2 * φ x) =
      canonicalResidual x ^ 2 * φ x
    rw [canonicalResidual_eq_rightNormalized ⟨(by norm_num : (0 : ℝ) < 5).trans hx.1, hx.2⟩]
    ring
  have hψ : ContinuousOn ψ (Ioo 0 10) :=
    continuousOn_derivativeEnergyWeight
      (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.continuousOn
      (fun _ hx ↦ (interpolatedProfile_exactSlopes_neg hx).ne)
  have hderivative :
      IntegrableOn (fun x ↦ canonicalResidualDeriv x ^ 2 * ψ x) (Ioo 0 10) := by
    have hn : IntegrableOn (fun x ↦ canonicalLeftNormalizedResidualDeriv x ^ 2) (Ioo 0 10) :=
      (memLp_canonicalLeftNormalizedResidualDeriv 10).integrable_sq
    have hm := hn.mul_of_continuousOn_tendsto_Ioo ((continuousOn_id.pow 2).mul hψ)
        tendsto_sq_mul_derivativeEnergyWeight_exactSlopes_origin
        (((continuousAt_id.pow 2).tendsto.mono_left nhdsWithin_le_nhds).mul
          tendsto_derivativeEnergyWeight_exactSlopes_left)
    apply hm.congr_fun _ measurableSet_Ioo
    intro x _
    change canonicalLeftNormalizedResidualDeriv x ^ 2 * (x ^ 2 * ψ x) =
      canonicalResidualDeriv x ^ 2 * ψ x
    rw [canonicalResidualDeriv_eq_leftNormalized]
    ring
  refine ⟨?_, hderivative.congr ?_⟩
  · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le
      (by norm_num : (0 : ℝ) ≤ 10)).mp
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le
      (by norm_num : (0 : ℝ) ≤ 5)).mpr hleft).trans
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le
          (by norm_num : (5 : ℝ) ≤ 10)).mpr hright)
  · filter_upwards [deriv_canonicalResidual_ae] with x hx
    rw [hx]

/-- The normalized stationary equation uses exactly the certified canonical residual. -/
theorem canonicalResidual_eq_stationaryResidual :
    canonicalResidual = stationaryResidual 1 (-u₀ 10 / 10) (-u₀ 10 / 10) f₀ u₀ := by
  funext x
  simp only [canonicalResidual, stationaryResidual, Approximation.normalization, one_mul]

/-- The forcing term in the evolution has finite paper energy. -/
theorem weightedEnergyIntegrable_stationaryResidual :
    WeightedEnergyIntegrable originCutoff rightCutoff f₀
      (stationaryResidual 1 (-u₀ 10 / 10) (-u₀ 10 / 10) f₀ u₀) := by
  rw [← canonicalResidual_eq_stationaryResidual]
  exact weightedEnergyIntegrable_canonicalResidual

end DeGregorio.Stability
end
end

/-!
## The vorticity part of the residual energy

We split at the midpoint of the support and apply the weight bounds.
The left contribution uses the inverse-fourth-power and unweighted integrals;
the right contribution uses the inverse-square boundary integral.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace DeGregorio.Stability

open _root_.DeGregorio.LinearStability Profiles Certificates.Residual

local notation "F" => canonicalResidual
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff (interpolatedProfile exactSlopes)
    (deriv (interpolatedProfile exactSlopes))

/-- IF1, IF2 and IF3 control the vorticity part of the forcing energy.
The comparison is unconditional for the canonical spline. -/
private theorem integral_canonicalResidual_sq_mul_weight_le :
    (∫ x in Ioo (0 : ℝ) 10, F x ^ 2 * φ x) ≤
      (7 / 4 : ℝ) * (∫ x in (0 : ℝ)..5, F x ^ 2 / x ^ 4) +
        (143 / 1200 : ℝ) * (∫ x in (5 : ℝ)..10, F x ^ 2 / (x - 10) ^ 2) +
        (1 / 400 : ℝ) * (∫ x in (0 : ℝ)..10, F x ^ 2) := by
  have hFI : IntervalIntegrable (fun x ↦ F x ^ 2 * φ x) volume (0 : ℝ) 10 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 10)).mpr
      weightedEnergyIntegrable_canonicalResidual.vorticity
  have hsubleft : uIcc (0 : ℝ) 5 ⊆ uIcc 0 10 := by
    simp only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 5),
      uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have hsubright : uIcc (5 : ℝ) 10 ⊆ uIcc 0 10 := by
    simp only [uIcc_of_le (by norm_num : (5 : ℝ) ≤ 10),
      uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have hleft : (∫ x in (0 : ℝ)..5, F x ^ 2 * φ x) ≤
      (7 / 4 : ℝ) * (∫ x in (0 : ℝ)..5, F x ^ 2 / x ^ 4) +
        (1 / 400 : ℝ) * (∫ x in (0 : ℝ)..5, F x ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        (intervalIntegrable_canonicalResidual_leftWeighted_sq.const_mul _)
        ((intervalIntegrable_canonicalResidual_sq.mono_set hsubleft).const_mul _)]
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      (hFI.mono_set hsubleft)
      ((intervalIntegrable_canonicalResidual_leftWeighted_sq.const_mul _).add
        ((intervalIntegrable_canonicalResidual_sq.mono_set hsubleft).const_mul _))
    intro x hx
    have h := mul_le_mul_of_nonneg_left
      (Forcing.WeightBounds.energyWeight_le_left hx) (sq_nonneg (F x))
    convert h using 1
    ring
  have hright : (∫ x in (5 : ℝ)..10, F x ^ 2 * φ x) ≤
      (143 / 1200 : ℝ) * (∫ x in (5 : ℝ)..10, F x ^ 2 / (x - 10) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      (hFI.mono_set hsubright)
      (intervalIntegrable_canonicalResidual_rightWeighted_sq.const_mul _)
    intro x hx
    have h := mul_le_mul_of_nonneg_left
      (Forcing.WeightBounds.energyWeight_le_right hx) (sq_nonneg (F x))
    rw [sub_sq_comm 10 x] at h
    convert h using 1
    ring
  have hfull : (∫ x in (0 : ℝ)..5, F x ^ 2) ≤ ∫ x in (0 : ℝ)..10, F x ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by norm_num)
      (by filter_upwards [] with x; exact sq_nonneg _) intervalIntegrable_canonicalResidual_sq
  have he : (∫ x in Ioo (0 : ℝ) 10, F x ^ 2 * φ x) =
      ∫ x in (0 : ℝ)..10, F x ^ 2 * φ x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 10),
      integral_Ioc_eq_integral_Ioo]
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals
    (hFI.mono_set hsubleft) (hFI.mono_set hsubright)]
  linarith

end DeGregorio.Stability
end
end

/-!
## Comparing the residual derivative with the paper's integrals

The certified profile inequality gives `x² ψ(x) ≤ 49/16`. On the left half
we use the origin-weighted residual derivative integral. On the right half
`x ≥ 5`, so the ordinary square integral suffices.

This comparison uses the energy weight `ψ` directly.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace DeGregorio.Stability

open _root_.DeGregorio.LinearStability Profiles Certificates.Residual

local notation "ψ" => derivativeEnergyWeight 10 (interpolatedProfile exactSlopes)
local notation "D" => canonicalResidualDeriv

/-- The derivative part of the forcing energy is bounded by IF4 and IF5,
using the unconditional profile comparison `x² ψ ≤ 49/16`. -/
private theorem integral_deriv_canonicalResidual_sq_mul_weight_le :
    (∫ x in Ioo (0 : ℝ) 10, deriv canonicalResidual x ^ 2 * ψ x) ≤
      (49 / 16 : ℝ) * (∫ x in (0 : ℝ)..5, D x ^ 2 / x ^ 2) +
        (49 / 400 : ℝ) * (∫ x in (0 : ℝ)..10, D x ^ 2) := by
  have hD : IntegrableOn (fun x ↦ D x ^ 2 * ψ x) (Ioo 0 10) := by
    apply weightedEnergyIntegrable_canonicalResidual.derivative.congr
    filter_upwards [deriv_canonicalResidual_ae] with x hx
    rw [hx]
  have hDI : IntervalIntegrable (fun x ↦ D x ^ 2 * ψ x) volume (0 : ℝ) 10 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 10)).mpr hD
  have hsubleft : uIcc (0 : ℝ) 5 ⊆ uIcc 0 10 := by
    simp only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 5),
      uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have hsubright : uIcc (5 : ℝ) 10 ⊆ uIcc 0 10 := by
    simp only [uIcc_of_le (by norm_num : (5 : ℝ) ≤ 10),
      uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have hleft : (∫ x in (0 : ℝ)..5, D x ^ 2 * ψ x) ≤
      (49 / 16 : ℝ) * (∫ x in (0 : ℝ)..5, D x ^ 2 / x ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      (hDI.mono_set hsubleft)
      (intervalIntegrable_canonicalResidualDeriv_leftWeighted_sq.const_mul _)
    intro x hx
    have hw : ψ x ≤ (49 / 16 : ℝ) / x ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hx.1)).mpr
        (by simpa only [mul_comm] using
          sq_mul_derivativeEnergyWeight_exactSlopes_le ⟨hx.1, hx.2.trans (by norm_num)⟩)
    calc
      D x ^ 2 * ψ x ≤ D x ^ 2 * ((49 / 16) / x ^ 2) :=
        mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      _ = (49 / 16) * (D x ^ 2 / x ^ 2) := by ring
  have hright : (∫ x in (5 : ℝ)..10, D x ^ 2 * ψ x) ≤
      (49 / 400 : ℝ) * (∫ x in (5 : ℝ)..10, D x ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      (hDI.mono_set hsubright)
      ((intervalIntegrable_canonicalResidualDeriv_sq.mono_set hsubright).const_mul _)
    intro x hx
    have hx10 : x ∈ Ioo (0 : ℝ) 10 := ⟨(by norm_num : (0 : ℝ) < 5).trans hx.1, hx.2⟩
    have hψ := (derivativeEnergyWeight_pos hx10 (interpolatedProfile_exactSlopes_neg hx10)).le
    have h25 : 25 * ψ x ≤ x ^ 2 * ψ x :=
      mul_le_mul_of_nonneg_right (by nlinarith [hx.1]) hψ
    have hw : ψ x ≤ (49 / 400 : ℝ) := by
      linarith [sq_mul_derivativeEnergyWeight_exactSlopes_le hx10]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hw (sq_nonneg (D x))
  have hfull : (∫ x in (5 : ℝ)..10, D x ^ 2) ≤ ∫ x in (0 : ℝ)..10, D x ^ 2 :=
    intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) le_rfl
      (by filter_upwards [] with x; exact sq_nonneg _) intervalIntegrable_canonicalResidualDeriv_sq
  have he : (∫ x in Ioo (0 : ℝ) 10, deriv canonicalResidual x ^ 2 * ψ x) =
      ∫ x in (0 : ℝ)..10, D x ^ 2 * ψ x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 10),
      integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [deriv_canonicalResidual_ae] with x hx
    rw [hx]
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals
    (hDI.mono_set hsubleft) (hDI.mono_set hsubright)]
  linarith

end DeGregorio.Stability
end
end

/-!
## The residual integrals bound the forcing energy

The squared paper energy of the canonical residual `F` is bounded by five scalar
integrals once their weights are compared with the energy weights: `F²` weighted
by `x⁻⁴` on `(0,5)` and by `(x-10)⁻²` on `(5,10)`, `F²` on `(0,10)`, and `F'²`
weighted by `x⁻²` on `(0,5)` and unweighted on `(0,10)`. The
numerical corollary takes the five integral bounds as hypotheses;
`Dynamics.canonical_forcing_energy_le` supplies them from the certificates.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace DeGregorio.Stability

open Profiles Certificates.Residual

local notation "f₀" => interpolatedProfile exactSlopes
local notation "F" => canonicalResidual
local notation "D" => canonicalResidualDeriv

/-- The squared forcing energy is controlled by five residual integrals, with the
weight-comparison constants proved for the canonical profile. -/
private theorem weightedEnergySquared_canonicalResidual_le :
    weightedEnergySquared originCutoff rightCutoff f₀ F ≤
      (7 / 4 : ℝ) * (∫ x in (0 : ℝ)..5, F x ^ 2 / x ^ 4) +
        (143 / 1200 : ℝ) * (∫ x in (5 : ℝ)..10, F x ^ 2 / (x - 10) ^ 2) +
        (1 / 400 : ℝ) * (∫ x in (0 : ℝ)..10, F x ^ 2) +
        Certificates.energyMix * ((49 / 16 : ℝ) * (∫ x in (0 : ℝ)..5, D x ^ 2 / x ^ 2) +
          (49 / 400 : ℝ) * (∫ x in (0 : ℝ)..10, D x ^ 2)) := by
  unfold weightedEnergySquared _root_.DeGregorio.LinearStability.weightedEnergy
  exact add_le_add integral_canonicalResidual_sq_mul_weight_le
    (mul_le_mul_of_nonneg_left integral_deriv_canonicalResidual_sq_mul_weight_le
      (by norm_num [Certificates.energyMix]))

/-- Any five certified integral bounds combine with the proved comparison weights.
Improving a component bound improves this scalar budget without changing the analytic proof. -/
theorem weightedEnergySquared_canonicalResidual_le_of_integral_bounds
    {B₁ B₂ B₃ B₄ B₅ : ℝ}
    (h₁ : (∫ x in (0 : ℝ)..5, F x ^ 2 / x ^ 4) ≤ B₁)
    (h₂ : (∫ x in (5 : ℝ)..10, F x ^ 2 / (x - 10) ^ 2) ≤ B₂)
    (h₃ : (∫ x in (0 : ℝ)..10, F x ^ 2) ≤ B₃)
    (h₄ : (∫ x in (0 : ℝ)..5, D x ^ 2 / x ^ 2) ≤ B₄)
    (h₅ : (∫ x in (0 : ℝ)..10, D x ^ 2) ≤ B₅) :
    weightedEnergySquared originCutoff rightCutoff f₀ F ≤
      Certificates.forcingIntegralBudget B₁ B₂ B₃ B₄ B₅ := by
  refine weightedEnergySquared_canonicalResidual_le.trans ?_
  unfold Certificates.forcingIntegralBudget
  have hmix : 0 ≤ Certificates.energyMix := by norm_num [Certificates.energyMix]
  gcongr

end DeGregorio.Stability
end
end

/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Multipliers
public import DeGregorio.LinearStability.VelocityMoments.Normalization
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.OriginFloor
public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.EndpointFloor

/-!
# Canonical moment domains before the reserve factor

The six boundary numerators belong to reciprocal-weight L² for the spline.
The apparent cubic poles in the corrected moments cancel against the weight:
what remains is a profile remainder times the square root of the weight.
The first polynomial gives a double zero at the origin, while the last polynomial
gives the one-sided endpoint trace.

These domains use `ϕ`. The nonlocal certificate uses `Rϕ`, so a positive uniform
reserve bound is still needed before these results discharge its vector field.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2.3, the vectors `f₁, ..., f₆` of (4.26), here before the factor `R^{-1/2}`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace DeGregorio.Stability.Nonlocal.Canonical

open Profiles _root_.DeGregorio.LinearStability VelocityMoments

local notation "f₀" => interpolatedProfile exactSlopes
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "μ" => volume.restrict (Ioo (0 : ℝ) 10)
local notation "q₀" => (fun x : ℝ ↦ originCutoff x * (f₀ x - x * deriv f₀ x))
local notation "q₁[" a "]" =>
  (fun x : ℝ ↦ rightCutoff x * (f₀ x - a * (x - 10) * deriv f₀ x))

private theorem continuousOn_weight : ContinuousOn φ (Ioo 0 10) :=
  fun _ hx ↦ (hasDerivAt_energyWeight_exactSlopes hx).continuousAt.continuousWithinAt

private theorem memLp_of_endpoint_limits {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Ioo 0 10))
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 a)) (h10 : Tendsto f (𝓝[<] 10) (𝓝 b)) :
    MemLp f 2 μ := by
  have he := continuousOn_Icc_extendFrom_Ioo hc h0 h10
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn he
  apply MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Ioo) C
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa only [extendFrom_extends hc x hx] using hC x ⟨hx.1.le, hx.2.le⟩

/-- The certified origin comparison gives the origin velocity moment's L² domain. -/
private theorem memLp_originMoment_div_sqrt_weight :
    MemLp (fun x ↦ g0 x / √(φ x)) 2 μ := by
  apply memLp_g0_div_sqrt_of_origin_floor (a := 23 / 20) (by norm_num)
    (continuousOn_weight.aestronglyMeasurable measurableSet_Ioo)
  intro x hx
  have h := TimeDerivative.Coercivity.MixedMoment.OriginFloor.comparisonPhi_le_weight hx
  have hn : 0 ≤ (23 / 20 : ℝ) * (1 / (50 * x ^ 2)) := by positivity
  change comparisonPhi x ≤ φ x at h
  unfold comparisonPhi at h
  rw [mul_add, mul_one_div] at h
  linarith

private theorem endpoint_floor {x : ℝ} (hx : x ∈ Ioo 0 10) :
    (17 / 2000) / (x - 10) ^ 2 ≤ φ x :=
  (le_add_of_nonneg_right (div_nonneg
    (by norm_num : (0 : ℝ) ≤ 17 / 2000) (sq_nonneg (x + 10)))).trans
      (TimeDerivative.Coercivity.MixedMoment.EndpointFloor.endpointPhi_le_weight hx)

/-- The reflected weight comparison controls the endpoint velocity moment. -/
private theorem memLp_endpointMoment_div_sqrt_weight :
    MemLp (fun x ↦ gL 10 x / √(φ x)) 2 μ :=
  memLp_gL_div_sqrt_of_endpoint_floor (by norm_num) (by norm_num)
    (continuousOn_weight.aestronglyMeasurable measurableSet_Ioo)
    (fun _ hx ↦ endpoint_floor hx)

/-- The logarithmic mean moment needs only the same reflected weight floor. -/
private theorem memLp_meanMoment_div_sqrt_weight :
    MemLp (fun x ↦ gc 10 x / √(φ x)) 2 μ :=
  memLp_gc_div_sqrt_of_endpoint_floor (by norm_num) (by norm_num)
    (continuousOn_weight.aestronglyMeasurable measurableSet_Ioo)
    (fun _ hx ↦ endpoint_floor hx)

/-- The origin correction has a double zero, proved from the first polynomial. -/
private theorem exists_originRemainder_polynomial :
    ∃ p : Polynomial ℝ, (fun x ↦ f₀ x - x * deriv f₀ x) =ᶠ[𝓝 0]
      fun x ↦ x ^ 2 * p.eval x := by
  let p := ((referenceInput exactSlopes).polynomialData referenceMesh).piece 0
  have he : f₀ =ᶠ[𝓝 0] p.eval :=
    (referenceInput exactSlopes).compactOddProfile_eventuallyEq_first_piece referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1
        naturalOriginRow_exactSlopes
  have hp0 : p.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact he.eq_of_nhds.symm.trans (odd_interpolatedProfile exactSlopes).map_zero
  have hd : Polynomial.X ^ 2 ∣ p - Polynomial.X * p.derivative := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    interval_cases k <;> simp [Polynomial.coeff_sub, hp0, Polynomial.coeff_derivative]
  obtain ⟨q, hq⟩ := hd
  refine ⟨q, ?_⟩
  filter_upwards [he, he.deriv] with x hx hdx
  rw [hx, hdx, p.deriv]
  have h := congrArg (Polynomial.eval x) hq
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_pow] using h

/-- The corrected origin profile has a finite weighted trace after its double zero. -/
private theorem exists_tendsto_originRemainder_mul_sqrt_weight :
    ∃ a : ℝ, Tendsto (fun x ↦ q₀ x * √(φ x)) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨p, hp⟩ := exists_originRemainder_polynomial
  have hw : Tendsto (fun x ↦ x ^ 2 * √(φ x)) (𝓝[>] 0)
      (𝓝 (√(-5 / (4 * exactSlopes 0)))) := by
    simpa only [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sqrt_mul
      (sq_nonneg (_ : ℝ)), Real.sqrt_sq_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using
      tendsto_pow_four_mul_energyWeight_exactSlopes_origin.sqrt
  refine ⟨p.eval 0 * √(-5 / (4 * exactSlopes 0)), ?_⟩
  apply ((p.continuous.tendsto 0).mono_left nhdsWithin_le_nhds |>.mul hw).congr'
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds,
    (mem_nhdsGT_iff_exists_Ioo_subset).mpr ⟨4, by norm_num, subset_rfl⟩] with x hp hx
  rw [originCutoff_eq_one hx.2.le, one_mul, hp]
  ring

/-- Compactness turns the origin remainder's endpoint traces into its L² domain. -/
private theorem memLp_originRemainder_mul_sqrt_weight :
    MemLp (fun x ↦ q₀ x * √(φ x)) 2 μ := by
  obtain ⟨a, ha⟩ := exists_tendsto_originRemainder_mul_sqrt_weight
  apply memLp_of_endpoint_limits (b := 0)
    (((contDiff_originCutoff (n := 1)).continuous.continuousOn.mul
      ((exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.continuousOn
        |>.sub
        (continuousOn_id.mul continuousOn_profile_deriv))).mul continuousOn_weight.sqrt) ha
  apply tendsto_const_nhds.congr'
  filter_upwards [(mem_nhdsLT_iff_exists_Ioo_subset).mpr
    ⟨6, by norm_num, subset_rfl⟩] with x hx
  simp only [Pi.mul_apply, originCutoff_eq_zero hx.1.le, zero_mul]

/-- Each corrected right profile has a finite one-sided weighted trace. -/
private theorem tendsto_rightRemainder_mul_sqrt_weight (a : ℝ) :
    Tendsto (fun x ↦ q₁[a] x * √(φ x)) (𝓝[<] 10)
      (𝓝 ((a - 1) * exactSlopes (Fin.last 8000) *
        √(3 / (500 * exactSlopes (Fin.last 8000))))) := by
  have hq : Tendsto (fun x ↦ f₀ x / (x - 10)) (𝓝[<] 10)
      (𝓝 (exactSlopes (Fin.last 8000))) := by
    have ht := (hasDerivWithinAt_iff_tendsto_slope'
      (by simp : (10 : ℝ) ∉ Iio 10)).mp
        (hasDerivWithinAt_interpolatedProfile_ten exactSlopes)
    have hf10 : f₀ 10 = 0 := interpolatedProfile_eq_zero exactSlopes (by norm_num)
    apply ht.congr'
    exact Eventually.of_forall fun x ↦ by
      rw [slope_def_field, hf10, sub_zero]
  have hw : Tendsto (fun x ↦ (10 - x) * √(φ x)) (𝓝[<] 10)
      (𝓝 (√(3 / (500 * exactSlopes (Fin.last 8000))))) := by
    apply tendsto_sq_mul_energyWeight_exactSlopes_left.sqrt.congr'
    filter_upwards [(mem_nhdsLT_iff_exists_Ioo_subset).mpr
      ⟨0, by norm_num, subset_rfl⟩] with x hx
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      abs_of_pos (sub_pos.mpr hx.2)]
  have ht := ((tendsto_profile_deriv_left.const_mul a).sub hq).mul hw
  have hv : a * exactSlopes (Fin.last 8000) - exactSlopes (Fin.last 8000) =
      (a - 1) * exactSlopes (Fin.last 8000) := by ring
  rw [hv] at ht
  apply ht.congr'
  filter_upwards [(mem_nhdsLT_iff_exists_Ioo_subset).mpr
    ⟨6, by norm_num, subset_rfl⟩] with x hx
  rw [rightCutoff_eq_one hx.1.le, one_mul]
  have hx10 : x - 10 ≠ 0 := (sub_neg.mpr hx.2).ne
  generalize f₀ x = f, deriv f₀ x = d, √(φ x) = s
  cas

/-- Right corrections are in L² for every fixed coefficient in the profile factor. -/
private theorem memLp_rightRemainder_mul_sqrt_weight (a : ℝ) :
    MemLp (fun x ↦ q₁[a] x * √(φ x)) 2 μ := by
  apply memLp_of_endpoint_limits (a := 0)
    (((contDiff_rightCutoff (n := 1)).continuous.continuousOn.mul
      ((exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.continuousOn
        |>.sub
        (((continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).mul
          continuousOn_profile_deriv))).mul continuousOn_weight.sqrt)
    (h10 := tendsto_rightRemainder_mul_sqrt_weight a)
  apply tendsto_const_nhds.congr'
  filter_upwards [(mem_nhdsGT_iff_exists_Ioo_subset).mpr
    ⟨4, by norm_num, subset_rfl⟩] with x hx
  simp only [Pi.mul_apply, rightCutoff_eq_zero hx.2.le, zero_mul]

/-- Using the defining weight identity exposes the cancellation in the first corrected moment. -/
theorem originCorrectedMoment_eq_remainders {x : ℝ} (hx : x ∈ Ioo 0 10) :
    g1 (deriv f₀) originCutoff φ x =
      (q₀ x + q₁[(1 / 3 : ℝ)] x) * φ x +
        (Real.pi / 250) * gL 10 x - (Real.pi / 800) * g0 x := by
  have hw := profileCombination_mul_energyWeight
    (e := (1 / 200 : ℝ)) (f := (1 / 250 : ℝ))
    (profileCombination_exactSlopes_neg hx).ne
  have hpi := Real.pi_ne_zero
  have hx0 := hx.1.ne'
  have hden : (10 : ℝ) ^ 2 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  simp only [profileCombination, originProfileFactor, rightProfileFactor,
    singularKernel, zpow_neg, zpow_ofNat, inv_eq_one_div] at hw
  unfold g1 gL g0
  dsimp only
  linear_combination (norm := skip) -hw
  cas

/-- The two transport corrections remove the cubic poles in the second moment. -/
theorem meanCorrectedMoment_eq_remainders {x : ℝ} (hx : x ∈ Ioo 0 10) :
    g2 10 (deriv f₀) originCutoff rightCutoff φ x =
      (q₀ x + q₁[(1 : ℝ)] x) * φ x - a3 10 * gc 10 x := by
  have hw := profileCombination_mul_energyWeight
    (e := (1 / 200 : ℝ)) (f := (1 / 250 : ℝ))
    (profileCombination_exactSlopes_neg hx).ne
  have hpi := Real.pi_ne_zero
  have hx0 := hx.1.ne'
  have hden : (10 : ℝ) ^ 2 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  simp only [profileCombination, originProfileFactor, rightProfileFactor,
    singularKernel, zpow_neg, zpow_ofNat, inv_eq_one_div] at hw
  unfold g2 gL
  dsimp only
  linear_combination (norm := skip) -hw
  cas

/-- The first corrected numerator divided by `√φ` belongs to L². -/
private theorem memLp_originCorrectedMoment_div_sqrt_weight :
    MemLp (fun x ↦ g1 (deriv f₀) originCutoff φ x / √(φ x)) 2 μ := by
  have h := ((memLp_originRemainder_mul_sqrt_weight.add
    (memLp_rightRemainder_mul_sqrt_weight (1 / 3))).add
      (memLp_endpointMoment_div_sqrt_weight.const_mul (Real.pi / 250))).sub
        (memLp_originMoment_div_sqrt_weight.const_mul (Real.pi / 800))
  apply h.ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [originCorrectedMoment_eq_remainders hx]
  have hs := Real.sq_sqrt (EvolvedSpatial.energyWeight_pos hx).le
  have hsn := (Real.sqrt_pos.mpr (EvolvedSpatial.energyWeight_pos hx)).ne'
  dsimp only [Pi.sub_apply, Pi.add_apply]
  generalize q₀ x = a, q₁[(1 / 3 : ℝ)] x = b, gL 10 x = c, g0 x = d
  cas

/-- The second corrected numerator has the same domain after both endpoint cancellations. -/
private theorem memLp_meanCorrectedMoment_div_sqrt_weight :
    MemLp (fun x ↦ g2 10 (deriv f₀) originCutoff rightCutoff φ x / √(φ x)) 2 μ := by
  have h := (memLp_originRemainder_mul_sqrt_weight.add
    (memLp_rightRemainder_mul_sqrt_weight 1)).sub
      (memLp_meanMoment_div_sqrt_weight.const_mul (a3 10))
  apply h.ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [meanCorrectedMoment_eq_remainders hx]
  have hs := Real.sq_sqrt (EvolvedSpatial.energyWeight_pos hx).le
  have hsn := (Real.sqrt_pos.mpr (EvolvedSpatial.energyWeight_pos hx)).ne'
  dsimp only [Pi.sub_apply, Pi.add_apply]
  generalize q₀ x = a, q₁[(1 : ℝ)] x = b, gc 10 x = c, a3 10 = d
  cas

/-- The last numerator is the paper's exact linear combination of the other five. -/
private theorem memLp_endpointCorrectedMoment_div_sqrt_weight :
    MemLp (fun x ↦ g3 10 (deriv f₀) rightCutoff φ x / √(φ x)) 2 μ := by
  have h := (((memLp_meanCorrectedMoment_div_sqrt_weight.sub
    memLp_originCorrectedMoment_div_sqrt_weight).sub
      (memLp_originMoment_div_sqrt_weight.const_mul ((1 / 200) * Real.pi / 4))).add
        (memLp_endpointMoment_div_sqrt_weight.const_mul ((1 / 250) * Real.pi / 2 -
          a3 10))).sub (memLp_meanMoment_div_sqrt_weight.const_mul (a3 10))
  apply h.ae_eq
  exact Eventually.of_forall fun x ↦ by
    dsimp only [Pi.sub_apply, Pi.add_apply]
    rw [g3_eq_linear_combination]
    ring

/-- All six fixed moment vectors are in L² with the canonical vorticity weight. The
reserve factor is included in `EndpointDomains`. -/
theorem memLp_numerators_div_sqrt_weight (i : Fin 3 × Bool) :
    MemLp (fun x ↦ numerators 10 (deriv f₀) originCutoff rightCutoff φ i x /
      √(φ x)) 2 μ := by
  rcases i with ⟨i, b⟩
  cases b <;> fin_cases i <;> simp only [numerators, Bool.false_eq_true, ↓reduceIte]
  · exact memLp_originMoment_div_sqrt_weight
  · exact memLp_meanMoment_div_sqrt_weight
  · exact memLp_endpointMoment_div_sqrt_weight
  · exact memLp_originCorrectedMoment_div_sqrt_weight
  · exact memLp_meanCorrectedMoment_div_sqrt_weight
  · exact memLp_endpointCorrectedMoment_div_sqrt_weight

end DeGregorio.Stability.Nonlocal.Canonical

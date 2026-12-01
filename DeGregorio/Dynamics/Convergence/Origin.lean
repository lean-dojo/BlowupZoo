/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Convergence.Derivative
public import DeGregorio.Dynamics.Similarity.Quotient

/-!
# The limiting profile at the origin

The energy bound of `Derivative` concerns `Ω - f₀`. Two consequences do not mention the
reference and are invariant under dilation of `Ω`; they are what a statement without `f₀`
can express.

* The cubic slice estimate `|g(y, s) - f₀(y)| ≤ √(5000/291 · y³) E_*` passes to the pointwise
  limit, so `Ω - f₀ = O(|y|^{3/2})` and `Ω` has the classical slope `s₀ = f₀'(0)` at the
  origin.
* After subtracting its slope and tangent, the profile lies in the paper's weighted spaces near
  the origin: `(Ω' - s₀)² / x²` and `(Ω - s₀ x)² / x⁴` are integrable on `(0, ∞)`. On `(0, 10)`
  this follows from `ψ ≥ (97/100) x⁻²`, `φ ≥ c x⁻⁴` and the Taylor bounds of the `C²` reference
  at the origin; beyond `10` the profile vanishes and both integrands agree almost everywhere
  with `s₀² / x²`.

## Main results

* `LocalInitialization.abs_profile_sub_le`: `|Ω(y) - f₀(y)| ≤ √(5000/291 · y³) E_*` on `(0, 10)`.
* `LocalInitialization.hasDerivAt_profile_zero`: `Ω` has the slope `s₀ = f₀'(0)` at the origin.
* `LocalInitialization.integrableOn_profileDeriv_sub_slope`,
  `LocalInitialization.integrableOn_profile_sub_slope`: `(Ω' - s₀)² / x²` and
  `(Ω - s₀ x)² / x⁴` are integrable on `(0, ∞)`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4.1: the bound `‖ω‖_{L^∞} ≤ ‖ω_x‖_{L¹} ≤ ⟨ω_x², ψ⟩^{1/2} ‖ψ⁻¹‖_{L¹}^{1/2}`, whose
  version on `[0, y]` with `µ = 0.02` and `ψ ≥ 0.97 x⁻²` (supplementary material, (10.1)) is the
  cubic slice estimate, and the orders `φ = O(x⁻⁴)` and `ψ = O(x⁻²)` at the origin; Section 3.3,
  where the limit satisfies `ω_∞ ∈ L²(φ)` and `ω_{∞,x} ∈ L²(ψ)`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis SobolevSpace.GraphSpace Asymptotics
open _root_.DeGregorio _root_.DeGregorio.LinearStability
open scoped Topology Sobolev

namespace DeGregorio.Dynamics

open DynamicRescalingData Profiles Stability Certificates EvolvedSpatial
open Stability.TimeDerivative.Coercivity

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)
local notation "s₀" => exactSlopes 0

/-- The slope quotient `(f₀' - s₀)² / x²` of the reference is bounded on `(0, 10)`. -/
private theorem exists_sq_deriv_sub_slope_div_le :
    ∃ B, ∀ x ∈ Ioo (0 : ℝ) 10, (deriv f₀ x - s₀) ^ 2 / x ^ 2 ≤ B := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_interpolatedProfile exactSlopes
  have hd : DifferentiableAt ℝ (deriv f₀) 0 :=
    ((contDiffOn_two_interpolatedProfile_exactSlopes.deriv_of_isOpen isOpen_Ioo
      (m := 1) (by norm_num)).contDiffAt (Ioo_mem_nhds (by norm_num) (by norm_num))
      ).differentiableAt one_ne_zero
  obtain ⟨C, hC⟩ := hd.isBigO_sub.bound
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hC
  refine ⟨max (C ^ 2) ((K + |s₀|) ^ 2 / δ ^ 2), fun x hx ↦ ?_⟩
  rcases lt_or_ge x δ with hxδ | hxδ
  · have h := hball (show dist x 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hxδ)
    rw [deriv_interpolatedProfile_exactSlopes_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      sub_zero, abs_of_pos hx.1] at h
    refine le_max_of_le_left ?_
    have hx0 := hx.1
    rw [div_le_iff₀ (by positivity)]
    calc
      (deriv f₀ x - s₀) ^ 2 = |deriv f₀ x - s₀| ^ 2 := (sq_abs _).symm
      _ ≤ (C * x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = C ^ 2 * x ^ 2 := by ring
  · refine le_max_of_le_right ?_
    have hfd : |deriv f₀ x| ≤ K := by
      simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := x) hK
    have hnum : (deriv f₀ x - s₀) ^ 2 ≤ (K + |s₀|) ^ 2 := by
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact (abs_sub _ _).trans (add_le_add hfd le_rfl)
    calc
      (deriv f₀ x - s₀) ^ 2 / x ^ 2 ≤ (K + |s₀|) ^ 2 / x ^ 2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (K + |s₀|) ^ 2 / δ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hδ.le hxδ 2)

/-- Beyond `10` the weak derivative of the profile vanishes almost everywhere. -/
private theorem _root_.DeGregorio.PhysicalStationaryLimit.ae_derivative_eq_zero_of_ten_lt
    {fields : Fields} {cl cw : ℝ → ℝ} {times : Set ℝ}
    (result : PhysicalStationaryLimit fields cl cw times) :
    ∀ᵐ x ∂(volume.restrict (Ioi (10 : ℝ))),
      realLineCoordinateCLM (singleDerivIndex 1 0) result.profile x = 0 := by
  have hloc := locallyIntegrableOn_univ.mp
    (hasWeakTimeDerivativeOn_realLineCoordinates result.profile).locallyIntegrable_g
  have hd : ∀ᵐ x ∂volume, HasDerivAt (realLineRepresentative result.profile)
      (realLineCoordinateCLM (singleDerivIndex 1 0) result.profile x) x :=
    SobolevSpace.Slices.ae_hasDerivAt_lineRepresentative_of_locallyIntegrable hloc
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Ioi] with x hx hx10
  have hzero : HasDerivAt (realLineRepresentative result.profile) 0 x := by
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show (10 : ℝ) < x from hx10)] with y hy
    exact result.profile_eq_zero y fun h ↦ (not_lt.mpr (le_of_lt hy)) h.2
  exact hx.unique hzero

variable (p : LocalInitialization (energyThreshold ^ 2)) {g : GlobalNormalizedH2Trajectory p.datum}
  {times : Set ℝ}
  (result : PhysicalStationaryLimit (actualFields g.fields.vorticity) g.forwardRate g.forwardRate
    times)

local notation "data" => ofRates g.forwardRate g.forwardRate
local notation "T" => DynamicRescalingData.lifetime data
local notation "τ" => DynamicRescalingData.rescaledTime data
local notation "Ω" => realLineRepresentative result.profile
local notation "Ω'" => (realLineCoordinateCLM (singleDerivIndex 1 0) result.profile : ℝ → ℝ)

include p in
/-- The cubic estimate passes to the limit: `|Ω(y) - f₀(y)| ≤ √(5000/291 · y³) E_*` on
`(0, 10)`. -/
private theorem LocalInitialization.abs_profile_sub_le {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 10) :
    |Ω y - f₀ y| ≤ √((5000 / 291) * y ^ 3) * energyThreshold := by
  have hlim := ((result.vorticity_tendsto y).sub_const (f₀ y)).abs
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT result.lifetime_pos] with t ht
  have hτ := rescaledTime_ofRates_nonneg g.continuous_forwardRate
    (by norm_num : (0 : ℝ) < 67 / 100) (fun _ hs ↦ p.forwardRate_le g hs) ⟨ht.1.le, ht.2⟩
  rw [vorticityScale_mul_physicallyReconstructedFields]
  exact p.abs_vorticity_sub_le g hτ hy

include p in
/-- The limiting profile has the reference's slope `s₀ = f₀'(0)` as a classical derivative at
the origin. -/
theorem LocalInitialization.hasDerivAt_profile_zero : HasDerivAt Ω s₀ 0 := by
  have hE : 0 ≤ energyThreshold := by norm_num [energyThreshold]
  set C : ℝ := √(5000 / 291) * energyThreshold with hC
  have hC0 : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) hE
  have hodd : Function.Odd (fun y ↦ Ω y - f₀ y) :=
    odd_sub_interpolatedProfile result.odd_profile exactSlopes
  have hbound : ∀ y, |y| < 10 → |Ω y - f₀ y| ≤ C * |y| * √|y| := by
    have hpos : ∀ y, 0 < y → y < 10 → |Ω y - f₀ y| ≤ C * y * √y := by
      intro y hy hy10
      refine (p.abs_profile_sub_le result ⟨hy, hy10⟩).trans_eq ?_
      rw [hC, show (5000 / 291 : ℝ) * y ^ 3 = 5000 / 291 * (y ^ 2 * y) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity), Real.sqrt_sq hy.le]
      ring
    intro y hy
    rcases lt_trichotomy y 0 with hneg | rfl | hpos'
    · have h := hpos (-y) (neg_pos.mpr hneg) (by linarith [neg_abs_le y, (abs_lt.mp hy).1])
      have hy' : Ω (-y) - f₀ (-y) = -(Ω y - f₀ y) := hodd y
      rwa [hy', abs_neg, ← abs_of_neg hneg] at h
    · have h0 : Ω 0 - f₀ 0 = 0 := hodd.map_zero
      simp [h0]
    · rw [abs_of_pos hpos']
      exact hpos y hpos' ((le_abs_self y).trans_lt hy)
  have hv : HasDerivAt (fun y ↦ Ω y - f₀ y) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    rw [isLittleO_iff]
    intro c hc
    have hsmall : ∀ᶠ h in 𝓝 (0 : ℝ), |h| < min 10 ((c / (C + 1)) ^ 2) := by
      have h := (continuous_abs.tendsto (0 : ℝ))
      rw [abs_zero] at h
      exact h.eventually (gt_mem_nhds (lt_min (by norm_num) (by positivity)))
    filter_upwards [hsmall] with h hh
    have hh10 := hh.trans_le (min_le_left _ _)
    have hhc := hh.trans_le (min_le_right _ _)
    have h0 : Ω 0 - f₀ 0 = 0 := hodd.map_zero
    simp only [zero_add, h0, sub_zero, smul_zero, Real.norm_eq_abs]
    have hroot : √|h| ≤ c / (C + 1) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ c / (C + 1))]
      exact Real.sqrt_le_sqrt hhc.le
    calc
      |Ω h - f₀ h| ≤ C * |h| * √|h| := hbound h hh10
      _ ≤ (C + 1) * |h| * (c / (C + 1)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hroot
          (Real.sqrt_nonneg _) (by positivity)
      _ = c * |h| := by field_simp
  have h := hv.add hasDerivAt_interpolatedProfile_exactSlopes_zero
  rw [zero_add] at h
  convert h using 1
  funext y
  simp only [Pi.add_apply, sub_add_cancel]

include p in
/-- After subtracting the slope `s₀`, the profile's derivative lies in the paper's weighted space
near the origin: `(Ω' - s₀)² / x²` is integrable on `(0, ∞)`. -/
theorem LocalInitialization.integrableOn_profileDeriv_sub_slope :
    IntegrableOn (fun x ↦ (Ω' x - s₀) ^ 2 / x ^ 2) (Ioi 0) := by
  obtain ⟨B, hB⟩ := exists_sq_deriv_sub_slope_div_le
  have henergy := (p.profile_energy result).1.derivative
  have hae := ae_deriv_realLineRepresentative_sub result.profile
  have hP1 : IntegrableOn (fun x ↦ (Ω' x - deriv f₀ x) ^ 2 * ψ x) (Ioo 0 10) :=
    henergy.congr (by filter_upwards [hae] with x hx; rw [hx])
  have hmeas : AEStronglyMeasurable (fun x ↦ (Ω' x - s₀) ^ 2 / x ^ 2) volume :=
    ((((Lp.aestronglyMeasurable (realLineCoordinateCLM (singleDerivIndex 1 0)
      result.profile)).aemeasurable.sub_const s₀).pow_const 2).div
      (measurable_id.pow_const 2).aemeasurable).aestronglyMeasurable
  have hlow : IntegrableOn (fun x ↦ (Ω' x - s₀) ^ 2 / x ^ 2) (Ioo 0 10) := by
    refine Integrable.mono' ((hP1.const_mul (200 / 97)).add
      (integrableOn_const (C := 2 * B) (by simp))) hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hfloor := comparisonPsi_le_derivativeEnergyWeight_exactSlopes hx
    unfold comparisonPsi at hfloor
    have hx2 : 0 < x ^ 2 := by have := hx.1; positivity
    have hinv : 1 / x ^ 2 ≤ (100 / 97) * ψ x := by nlinarith [div_pos one_pos hx2]
    have hsplit : (Ω' x - s₀) ^ 2 ≤ 2 * (Ω' x - deriv f₀ x) ^ 2 + 2 * (deriv f₀ x - s₀) ^ 2 := by
      nlinarith [sq_nonneg (Ω' x - deriv f₀ x - (deriv f₀ x - s₀))]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      (Ω' x - s₀) ^ 2 / x ^ 2 ≤
          (2 * (Ω' x - deriv f₀ x) ^ 2 + 2 * (deriv f₀ x - s₀) ^ 2) / x ^ 2 :=
        div_le_div_of_nonneg_right hsplit hx2.le
      _ = 2 * (Ω' x - deriv f₀ x) ^ 2 * (1 / x ^ 2) + 2 * ((deriv f₀ x - s₀) ^ 2 / x ^ 2) := by
        ring
      _ ≤ 2 * (Ω' x - deriv f₀ x) ^ 2 * ((100 / 97) * ψ x) + 2 * B := by
        gcongr
        exact hB x hx
      _ = 200 / 97 * ((Ω' x - deriv f₀ x) ^ 2 * ψ x) + 2 * B := by ring
  have hhigh : IntegrableOn (fun x ↦ (Ω' x - s₀) ^ 2 / x ^ 2) (Ici 10) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 10)).const_mul (s₀ ^ 2)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      result.ae_derivative_eq_zero_of_ten_lt] with x hx hd
    rw [hd, zero_sub, neg_sq, Real.rpow_neg (by linarith [mem_Ioi.mp hx]), Real.rpow_two,
      div_eq_mul_inv]
  rw [← Ioo_union_Ici_eq_Ioi (by norm_num : (0 : ℝ) < 10)]
  exact hlow.union hhigh

include p in
/-- After subtracting the tangent `s₀ x`, the profile lies in the paper's order-zero weighted
space near the origin: `(Ω - s₀ x)² / x⁴` is integrable on `(0, ∞)`. -/
theorem LocalInitialization.integrableOn_profile_sub_slope :
    IntegrableOn (fun x ↦ (Ω x - s₀ * x) ^ 2 / x ^ 4) (Ioi 0) := by
  obtain ⟨B, hB⟩ := exists_sq_sub_slope_mul_div_le
  have hvort := (p.profile_energy result).1.vorticity
  have cert := Stability.Nonlocal.Canonical.profileCertificate
  have hc := cert.originFloor_pos
  have hmeas : AEStronglyMeasurable (fun x ↦ (Ω x - s₀ * x) ^ 2 / x ^ 4) volume :=
    (((result.continuous_profile.sub (continuous_const.mul continuous_id)).pow 2).measurable.div
      (measurable_id.pow_const 4)).aestronglyMeasurable
  have hlow : IntegrableOn (fun x ↦ (Ω x - s₀ * x) ^ 2 / x ^ 4) (Ioo 0 10) := by
    refine Integrable.mono' ((hvort.const_mul (2 / cert.originFloor)).add
      (integrableOn_const (C := 2 * B) (by simp))) hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hfloor := cert.origin_floor x hx
    have hx4 : 0 < x ^ 4 := by have := hx.1; positivity
    have hinv : 1 / x ^ 4 ≤ (1 / cert.originFloor) * weight x := by
      rw [div_le_iff₀ hx4] at hfloor
      rw [div_le_iff₀ hx4, one_div_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    have hsplit : (Ω x - s₀ * x) ^ 2 ≤ 2 * (Ω x - f₀ x) ^ 2 + 2 * (f₀ x - s₀ * x) ^ 2 := by
      nlinarith [sq_nonneg (Ω x - f₀ x - (f₀ x - s₀ * x))]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      (Ω x - s₀ * x) ^ 2 / x ^ 4 ≤ (2 * (Ω x - f₀ x) ^ 2 + 2 * (f₀ x - s₀ * x) ^ 2) / x ^ 4 :=
        div_le_div_of_nonneg_right hsplit hx4.le
      _ = 2 * (Ω x - f₀ x) ^ 2 * (1 / x ^ 4) + 2 * ((f₀ x - s₀ * x) ^ 2 / x ^ 4) := by ring
      _ ≤ 2 * (Ω x - f₀ x) ^ 2 * ((1 / cert.originFloor) * weight x) + 2 * B := by
        gcongr
        exact hB x hx
      _ = 2 / cert.originFloor * ((Ω x - f₀ x) ^ 2 * weight x) + 2 * B := by ring
  have hhigh : IntegrableOn (fun x ↦ (Ω x - s₀ * x) ^ 2 / x ^ 4) (Ici 10) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 10)).const_mul (s₀ ^ 2)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans (by norm_num) (mem_Ioi.mp hx)
    rw [result.profile_eq_zero x fun h ↦ (not_lt.mpr (mem_Ioi.mp hx).le) h.2,
      Real.rpow_neg hx0.le, Real.rpow_two]
    field_simp
    ring
  rw [← Ioo_union_Ici_eq_Ioi (by norm_num : (0 : ℝ) < 10)]
  exact hlow.union hhigh

end DeGregorio.Dynamics

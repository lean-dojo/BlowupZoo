/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalization
public import DeGregorio.Certificates.Residual.Canonical.CoarseBounds

/-!
# Quantitative velocity quotients for the origin transfer

The compact profile error is Lipschitz with constant `4 * GlobalReplay.slopeError`.
The Hilbert quotient isometry bounds the square integral of its velocity
gradient after subtracting the origin trace. Hardy then gives the primitive
quotient, including its domain and vanishing singular boundary flux.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open DeGregorio.Profiles Approximation
open scoped Topology NNReal

namespace DeGregorio.Certificates.Residual.OriginTransfer

/-- The first velocity quotient with its origin trace removed. -/
def velocityGradient (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (deriv u x - deriv u 0) / x

/-- The velocity remainder after removing its linear jet at zero. -/
def velocityRemainder (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (u x - deriv u 0 * x) / x ^ 2

/-- A velocity and its origin-subtracted quotient are paired with the divided profile. -/
private theorem isHilbertPair_velocityGradient {f u : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hc : HasCompactSupport f) (hf0 : f 0 = 0)
    (hu : ∀ x, HasDerivAt u (hilbertPV f x) x) :
    IsHilbertPair (fun x ↦ f x / x) (velocityGradient u) := by
  unfold velocityGradient
  simp_rw [(hu _).deriv]
  simpa only [sub_zero] using
    isHilbertPair_div_sub hf hc hf0

/-- Support in `[-10,10]` and a Lipschitz zero give an explicit quotient norm. -/
private theorem integral_velocityGradient_sq_le {f u : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hc : HasCompactSupport f) (hf0 : f 0 = 0)
    (hs : ∀ x, 10 ≤ |x| → f x = 0)
    (hu : ∀ x, HasDerivAt u (hilbertPV f x) x) :
    (∫ x, velocityGradient u x ^ 2) ≤ 20 * (K : ℝ) ^ 2 := by
  have hp := isHilbertPair_velocityGradient hf hc hf0 hu
  rw [hp.integral_sq_eq]
  have heq : (∫ x in Icc (-10 : ℝ) 10, (f x / x) ^ 2) =
      ∫ x, (f x / x) ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hge : 10 ≤ |x| := le_of_not_gt fun h ↦ hx (abs_le.mp h.le)
    simp only [hs x hge, zero_div, zero_pow (by decide : 2 ≠ 0)]
  rw [← heq]
  calc
    _ ≤ ∫ _x in Icc (-10 : ℝ) 10, (K : ℝ) ^ 2 := by
      apply integral_mono hp.memLp_left.integrable_sq.integrableOn
        (integrableOn_const (by simp [Real.volume_Icc]))
      intro x
      have hb : |f x / x| ≤ K := by
        by_cases hx : x = 0
        · simp only [hx, div_zero, abs_zero]
          exact K.coe_nonneg
        have h := hf.norm_sub_le x 0
        rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
        rw [abs_div]
        exact (div_le_iff₀ (abs_pos.mpr hx)).mpr h
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) K.coe_nonneg).mpr hb
    _ = 20 * (K : ℝ) ^ 2 := by
      rw [setIntegral_const]
      norm_num [Real.volume_real_Icc]

/-- Hardy supplies the primitive quotient domain from the gradient quotient domain. -/
private theorem memLp_velocityRemainder {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu0 : u 0 = 0)
    (hq : MemLp (velocityGradient u) 2 volume) {L : ℝ} (hL : 0 < L) :
    MemLp (velocityRemainder u) 2 (volume.restrict (Ioo 0 L)) := by
  unfold velocityGradient at hq
  unfold velocityRemainder
  apply SobolevSpace.Hardy.memLp_primitive_div_pow (k := 1) (by norm_num)
    (fun x ↦ ?_) (by simp [hu0])
    (by simpa only [pow_one] using hq) hL
  exact (hu x).hasDerivAt.sub (hasDerivAt_const_mul _)

/-- The singular boundary flux is derived, so the Hardy norm estimate has no trace premise. -/
private theorem integral_velocityRemainder_sq_le {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu0 : u 0 = 0)
    (hq : MemLp (velocityGradient u) 2 volume) {L : ℝ} (hL : 0 < L) :
    (∫ x in Ioo 0 L, velocityRemainder u x ^ 2) ≤ ∫ x, velocityGradient u x ^ 2 := by
  let v : ℝ → ℝ := fun x ↦ u x - deriv u 0 * x
  have hv (x : ℝ) : HasDerivAt v (deriv u x - deriv u 0) x :=
    (hu x).hasDerivAt.sub (hasDerivAt_const_mul _)
  have hv0 : v 0 = 0 := by simp only [v, hu0, mul_zero, sub_zero]
  have hQ : MemLp (fun x ↦ (deriv u x - deriv u 0) / x ^ (1 : ℕ)) 2 volume := by
    unfold velocityGradient at hq
    simpa only [pow_one] using hq
  have hleft := SobolevSpace.Hardy.tendsto_primitive_sq_div_pow_zero 1 hv hv0 hQ
  have hright : Tendsto v (𝓝[<] L) (𝓝 (v L)) :=
    ((hu.continuous.sub (continuous_const.mul continuous_id)).tendsto L).mono_left
      (nhdsWithin_le_nhds (s := Iio L))
  have h := SobolevSpace.Hardy.integral_weighted_hardy_four_ninths hL
    (fun x _ ↦ hv x) (hq.restrict _) (memLp_velocityRemainder hu hu0 hq hL)
    hleft hright
  simp only [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← div_pow, v] at h
  have hmono : (∫ x in Ioo 0 L, velocityGradient u x ^ 2) ≤
      ∫ x, velocityGradient u x ^ 2 :=
    integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun x ↦ sq_nonneg _) hq.integrable_sq
  have hnonneg := integral_nonneg (μ := volume) (fun x ↦ sq_nonneg (velocityGradient u x))
  have hboundary : 0 ≤ 2 * (u L - deriv u 0 * L) ^ 2 / (3 * L ^ 3) := by positivity
  change (∫ x in Ioo 0 L, velocityRemainder u x ^ 2) ≤
    (4 / 9 : ℝ) * (∫ x in Ioo 0 L, velocityGradient u x ^ 2) - _ at h
  linarith

/-- The canonical profile inherits an explicit Lipschitz constant from the candidate. -/
private theorem lipschitzWith_exact_profile :
    LipschitzWith 5 (interpolatedProfile exactSlopes) := by
  have h := lipschitzWith_profileError.add lipschitzWith_candidate_profile
  have heq : (fun x ↦ profileError x + interpolatedProfile GlobalReplay.candidateSlopes x) =
      interpolatedProfile exactSlopes := by
    funext x
    simp only [profileError, Pi.sub_apply, sub_add_cancel]
  rw [heq] at h
  apply h.weaken
  change 4 * GlobalReplay.slopeError + 4 ≤ (5 : ℝ)
  norm_num [GlobalReplay.slopeError,
    GlobalReplay.residualBudget, GlobalReplay.denominator]

/-- The canonical gradient quotient has its full real-line `L²` domain. -/
theorem memLp_exact_velocityGradient :
    MemLp (velocityGradient (interpolatedVelocity exactSlopes)) 2 volume :=
  (isHilbertPair_velocityGradient lipschitzWith_exact_profile
    (hasCompactSupport_interpolatedProfile exactSlopes)
    (odd_interpolatedProfile exactSlopes).map_zero
    (hasDerivAt_interpolatedVelocity exactSlopes)).memLp_right

/-- A coarse absolute norm bound for the exact velocity quotient. -/
theorem integral_exact_velocityGradient_sq_le :
    (∫ x, velocityGradient (interpolatedVelocity exactSlopes) x ^ 2) ≤ 500 := by
  convert integral_velocityGradient_sq_le
    lipschitzWith_exact_profile (hasCompactSupport_interpolatedProfile exactSlopes)
    (odd_interpolatedProfile exactSlopes).map_zero
    (fun _ hx ↦ interpolatedProfile_eq_zero _ hx) (hasDerivAt_interpolatedVelocity exactSlopes)
    using 1
  norm_num

/-- The error quotient domain follows from the Lipschitz profile error. -/
theorem memLp_error_velocityGradient :
    MemLp (velocityGradient velocityError) 2 volume :=
  (isHilbertPair_velocityGradient lipschitzWith_profileError hasCompactSupport_profileError
    profileError_zero hasDerivAt_velocityError).memLp_right

/-- Plancherel retains the square of the certified slope uncertainty. -/
theorem integral_error_velocityGradient_sq_le :
    (∫ x, velocityGradient velocityError x ^ 2) ≤ 320 * GlobalReplay.slopeError ^ 2 := by
  have h := integral_velocityGradient_sq_le lipschitzWith_profileError
    hasCompactSupport_profileError profileError_zero
    (fun _ hx ↦ profileError_eq_zero hx) hasDerivAt_velocityError
  change (∫ x, velocityGradient velocityError x ^ 2) ≤ 20 * (4 * GlobalReplay.slopeError) ^ 2 at h
  convert h using 1
  cas

/-- The canonical primitive remainder has a derived `L²` domain. -/
theorem memLp_exact_velocityRemainder :
    MemLp (velocityRemainder (interpolatedVelocity exactSlopes)) 2
      (volume.restrict (Ioo (0 : ℝ) 5)) :=
  memLp_velocityRemainder (contDiff_one_interpolatedVelocity exactSlopes).differentiable_one
    (interpolatedVelocity_zero exactSlopes) memLp_exact_velocityGradient (by norm_num)

/-- The exact primitive remainder is bounded by the exact gradient quotient. -/
theorem integral_exact_velocityRemainder_sq_le :
    (∫ x in Ioo (0 : ℝ) 5, velocityRemainder (interpolatedVelocity exactSlopes) x ^ 2) ≤
      500 :=
  (integral_velocityRemainder_sq_le
    (contDiff_one_interpolatedVelocity exactSlopes).differentiable_one
    (interpolatedVelocity_zero exactSlopes) memLp_exact_velocityGradient (by norm_num)).trans
      integral_exact_velocityGradient_sq_le

/-- The primitive velocity error needs no assumed endpoint regularity. -/
theorem memLp_error_velocityRemainder :
    MemLp (velocityRemainder velocityError) 2 (volume.restrict (Ioo (0 : ℝ) 5)) :=
  memLp_velocityRemainder (fun x ↦ (hasDerivAt_velocityError x).differentiableAt)
    velocityError_zero memLp_error_velocityGradient (by norm_num)

/-- Hardy gives the same small squared budget for the primitive velocity error. -/
theorem integral_error_velocityRemainder_sq_le :
    (∫ x in Ioo (0 : ℝ) 5, velocityRemainder velocityError x ^ 2) ≤
      320 * GlobalReplay.slopeError ^ 2 :=
  (integral_velocityRemainder_sq_le (fun x ↦ (hasDerivAt_velocityError x).differentiableAt)
    velocityError_zero memLp_error_velocityGradient (by norm_num)).trans
      integral_error_velocityGradient_sq_le

end DeGregorio.Certificates.Residual.OriginTransfer

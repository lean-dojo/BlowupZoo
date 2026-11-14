/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import NavierStokes.Profiles.Natural.Entrance
public import NavierStokes.Profiles.Reference.Path

/-!
# Ordered jet bounds for the reference path

These are the parameter bounds in the proof of Lemma B.4. Coefficient-space norm bounds for the
analytic axis profile of Proposition B.2 give constants for the normalized fields `Λ(U - U*)`,
`Λ(∂_η U - 4)`, `Λ X ∂_X U` and the logarithmic parameter gradient of `f` that do not depend on the
normalization `C`, and the amplitude `f` is bounded by `K/C`. The short cutoff time `t₁` of (B.22),
here the transition length `δ`, is chosen only after `C` and the natural profile are fixed, so that
the reference fields stay close to their values at the entrance endpoint. All bounds hold on
`[0, 110] × [-1, 1]`.

## Main definitions

* `jetConstant`, `amplitudeConstant`, `uniformBound`: the jet constants.
* `holdRegion`: the region `[0, 110] × [-1, 1]`.
* `TransitionControl`: closeness of the reference fields to their endpoint values.
* `JetBounds`: the normalized jet bounds on the hold region.

## Main results

* `natural_U_bounds`, `natural_amplitude_bounds`: bounds on the entrance set.
* `exists_transition_control`: a short transition gives `TransitionControl`.
* `bounds_of_control`: transition control gives `JetBounds`.
* `ordered_reference_bounds`: the ordered parameter bounds of Lemma B.4.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma B.4: the parameter bounds, fixed in the order `Λ`, `C`, `t₁`.
-/

public section

noncomputable section

namespace NavierStokes.ReferenceJetBounds

private local instance (ε : ℝ) : NormedAddCommGroup (NaturalEntrance.CoefficientPair ε) :=
  inferInstance

open Set Filter MeasureTheory
open scoped Topology ContDiff
open ProfileHistories NaturalAxisCoefficients NaturalAxisBridge NaturalProfile NaturalEntrance


/-- A smooth field has the parameter partial as its derivative in `η`. -/
theorem parameter_deriv {F : ProfileHistories.Field} {p : Point} (hF : ContDiffAt ℝ ∞ F p) :
    HasDerivAt (fun η ↦ F (p.1, η)) (parameterPartial F p) p.2 := by
  simpa only [parameterPartial, Function.comp_def, id_eq, Prod.eta] using
    (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

/-- A smooth field has the radial partial as its derivative in `X`. -/
theorem radial_deriv {F : ProfileHistories.Field} {p : Point} (hF : ContDiffAt ℝ ∞ F p) :
    HasDerivAt (fun X ↦ F (X, p.2)) (radialPartial F p) p.1 := by
  simpa only [radialPartial, Function.comp_def, id_eq, Prod.eta] using
    (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

/-- The parameter partial agrees with `partialEta`. -/
theorem parameterPartial_eq_partialEta {F : ProfileHistories.Field} {p : Point}
    (hF : ContDiffAt ℝ ∞ F p) :
    parameterPartial F p = NaturalAxisBridge.partialEta F p := (parameter_deriv hF).deriv.symm

/-- The radial partial agrees with `partialY`. -/
theorem radialPartial_eq_partialY {F : ProfileHistories.Field} {p : Point}
    (hF : ContDiffAt ℝ ∞ F p) :
    radialPartial F p = NaturalAxisBridge.partialY F p := (radial_deriv hF).deriv.symm

/-- The bound for the mixed `(k, m)` jet of the axis series near the reference pair. -/
@[expose] def jetConstant {h j σ : ℝ} {P0 : ℝ → ℝ} (v : CoefficientFamily h j σ P0) (k m : ℕ) : ℝ :=
  AxisEvaluation.jetBound v.epsilon 5 k m * (‖referencePair v‖ + 1)

/-- The jet constant is nonnegative. -/
theorem jetConstant_nonneg {h j σ : ℝ} {P0 : ℝ → ℝ}
    (v : CoefficientFamily h j σ P0) (k m : ℕ) : 0 ≤ jetConstant v k m :=
  mul_nonneg (AxisEvaluation.jetBound_nonneg v.epsilon_pos (by norm_num) k m)
    (by positivity)

/-- Coefficient pairs within one of the reference pair have mixed jets bounded by the jet constant
for `|Y| ≤ 5`. -/
theorem coefficient_jet_bound {h j σ : ℝ} {P0 : ℝ → ℝ}
    (v : CoefficientFamily h j σ P0) (x : CoefficientPair v.epsilon)
    (hx : ‖x - referencePair v‖ ≤ 1) (k m : ℕ) {p : Point} (hp : |p.1| ≤ 5) :
    |AxisEvaluation.mixedSeries window v.epsilon x.1 k m p| ≤ jetConstant v k m ∧
      |AxisEvaluation.mixedSeries window v.epsilon x.2 k m p| ≤ jetConstant v k m := by
  have hb (A : AxisCoefficientSpace.AxisSpace window v.epsilon) (hA : ‖A‖ ≤ ‖x‖) :
      |AxisEvaluation.mixedSeries window v.epsilon A k m p| ≤ jetConstant v k m := by
    have h := AxisEvaluation.mixedSeries_bound window v.epsilon_pos (by norm_num)
      (by norm_num) A k m hp
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (hA.trans (norm_le_of_mem_closedBall (mem_closedBall_iff_norm.2 hx)))
      (AxisEvaluation.jetBound_nonneg v.epsilon_pos (by norm_num) k m))
  exact ⟨hb x.1 (norm_fst_le x), hb x.2 (norm_snd_le x)⟩

section Natural

variable {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : AnalyticInputs h j σ P0}
variable (F : CoefficientProfile d Λ C)

/-- The logarithmic radial slope of `f` from the angular coefficient profile. -/
private theorem natural_log_radial (hC : 0 < C) {p : Point} (hp : p ∈ domain Λ)
    :
    p.1 * radialPartial F.family.f p / F.family.f p =
      (rescalePoint Λ p).1 *
        NaturalAxisBridge.partialY (AxisEvaluation.profile window d.coefficients.epsilon
          F.coefficients.1)
          (rescalePoint Λ p) /
            AxisEvaluation.profile window d.coefficients.epsilon F.coefficients.1
              (rescalePoint Λ p) := by
  have hpart : radialPartial F.family.f p = NaturalAxisBridge.partialY F.family.f p :=
    radialPartial_eq_partialY (F.family.natural.f_smooth.contDiffAt ((domain_isOpen Λ).mem_nhds hp))
  rw [hpart, F.f_eq]
  exact angularProfile_radial_log_derivative
    (AxisEvaluation.profile_smooth window d.coefficients.epsilon_pos F.coefficients.1) hp
      (realAmplitude_pos h j σ Λ hC p.2).ne'

/-- On the entrance set the normalized axial fields `Λ(U - U*)`, `Λ(∂_η U - 4)` and `Λ X ∂_X U`
are bounded by jet constants. -/
private theorem natural_U_bounds (hΛ : 0 < Λ) {p : Point} (hp : rescalePoint Λ p ∈ entranceSet) :
    |Λ * (F.family.U p - NaturalAxisData.U j p.2)| ≤ jetConstant d.coefficients 0 0 ∧
      |Λ * (parameterPartial F.family.U p - 4)| ≤ jetConstant d.coefficients 0 1 ∧
        |Λ * p.1 * radialPartial F.family.U p| ≤ 5 * jetConstant d.coefficients 1 0 := by
  have hdom : p ∈ domain Λ := entrance_mem_strip hp
  have hΛ0 := hΛ.ne'
  have hU : ContDiffAt ℝ ∞ F.family.U p :=
    F.family.natural.U_smooth.contDiffAt ((domain_isOpen Λ).mem_nhds hdom)
  have hb (k m : ℕ) := (coefficient_jet_bound d.coefficients F.coefficients F.norm_ball k m
    (entrance_abs_le_five hp)).2
  have h0 := hb 0 0
  rw [AxisEvaluation.mixedSeries_zero] at h0
  have hv : Λ * (F.family.U p - NaturalAxisData.U j p.2) =
      AxisEvaluation.profile window d.coefficients.epsilon F.coefficients.2 (rescalePoint Λ p) := by
    rw [F.U_eq]
    dsimp [axialField, affineProfile, pullback]
    field_simp; ring
  have hη : Λ * (parameterPartial F.family.U p - 4) = NaturalAxisBridge.partialEta
      (AxisEvaluation.profile window d.coefficients.epsilon F.coefficients.2)
      (rescalePoint Λ p) := by
    rw [parameterPartial_eq_partialEta hU, F.U_eq, axialField, affineProfile_partialEta
      (AxisEvaluation.profile_smooth window d.coefficients.epsilon_pos F.coefficients.2)
      (1 / Λ) Λ hdom (uStar_hasDerivAt j p.2)]
    field_simp; ring
  have hx : Λ * p.1 * radialPartial F.family.U p =
      (rescalePoint Λ p).1 * NaturalAxisBridge.partialY
      (AxisEvaluation.profile window d.coefficients.epsilon F.coefficients.2)
      (rescalePoint Λ p) := by
    rw [radialPartial_eq_partialY hU, F.U_eq,
      axialField_partialY d.coefficients.epsilon_pos hΛ0 F.coefficients hdom]
    rfl
  rw [hv, hη, hx, partialEta_profile window d.coefficients.epsilon_pos _ hdom,
    partialY_profile window d.coefficients.epsilon_pos _ hdom, abs_mul]
  exact ⟨h0, hb 0 1, mul_le_mul (entrance_abs_le_five hp) (hb 1 0) (abs_nonneg _) (by norm_num)⟩

/-- On the entrance set the logarithmic parameter gradient of `f` is within eight jet constants of
`Λ` times the leading gradient. -/
theorem natural_log_bound (hσ : 0 < σ) (hC : 0 < C)
    (hscale : AxisReference.stabilityScale d.coefficients.epsilon (profileErrorConstant d) ≤ Λ)
    {p : Point} (hp : rescalePoint Λ p ∈ entranceSet) :
    |parameterPartial F.family.f p / F.family.f p - Λ * realGradient h j σ p.2| ≤
      8 * jetConstant d.coefficients 0 1 := by
  have hφ := coefficient_phi_lower d.coefficients hσ (profileErrorConstant_nonneg d)
    hscale F.coefficients F.norm_error hp.1.1 hp.1.2 (original_interval_interior hp.2)
  have hφpos : 0 < AxisEvaluation.profile window d.coefficients.epsilon F.coefficients.1
    (rescalePoint Λ p) :=
    lt_trans (by norm_num) hφ
  have hdom : p ∈ domain Λ := entrance_mem_strip hp
  have hf : ContDiffAt ℝ ∞ F.family.f p :=
    F.family.natural.f_smooth.contDiffAt ((domain_isOpen Λ).mem_nhds hdom)
  rw [parameterPartial_eq_partialEta hf, F.f_eq,
    angularField, angularProfile_parameter_log_derivative
      (AxisEvaluation.profile_smooth window d.coefficients.epsilon_pos F.coefficients.1) hdom
      (realAmplitude_pos h j σ Λ hC p.2).ne' hφpos.ne'
      (d.realAmplitude_hasDerivAt Λ C ⟨hdom.2.1.le, hdom.2.2.le⟩), add_sub_cancel_left,
    abs_div, abs_of_pos hφpos]
  have hη := (coefficient_jet_bound d.coefficients F.coefficients F.norm_ball 0 1
    (entrance_abs_le_five hp)).1
  rw [partialEta_profile window d.coefficients.epsilon_pos _ (entrance_mem_strip hp)]
  apply (div_le_iff₀ hφpos).2
  have hE := jetConstant_nonneg d.coefficients 0 1
  nlinarith

/-- The constant `K` in the amplitude bound `|f| ≤ K/C`. -/
def amplitudeConstant (d : AnalyticInputs h j σ P0) (Λ G : ℝ) : ℝ :=
  d.normalizationThreshold Λ * jetConstant d.coefficients 0 0 *
    (1 + Λ * G + 8 * jetConstant d.coefficients 0 1)

/-- On the entrance set `|f|` and `|∂_η f|` are at most `K/C`. -/
private theorem natural_amplitude_bounds (hσ : 0 < σ) (hΛ : 0 < Λ) (hC : 0 < C)
    (hscale : AxisReference.stabilityScale d.coefficients.epsilon (profileErrorConstant d) ≤ Λ)
    {G : ℝ} (hG : 0 ≤ G) {p : Point} (hp : rescalePoint Λ p ∈ entranceSet)
    (hgrad : |realGradient h j σ p.2| ≤ G) :
    |F.family.f p| ≤ amplitudeConstant d Λ G / C ∧
      |parameterPartial F.family.f p| ≤ amplitudeConstant d Λ G / C := by
  have hE0 := jetConstant_nonneg d.coefficients 0 0
  have hE1 := jetConstant_nonneg d.coefficients 0 1
  have hT : 0 < d.normalizationThreshold Λ := Real.exp_pos _
  have hbase : 0 ≤ d.normalizationThreshold Λ * jetConstant d.coefficients 0 0 / C := by positivity
  have hφ := (coefficient_jet_bound d.coefficients F.coefficients F.norm_ball 0 0
    (entrance_abs_le_five hp)).1
  rw [AxisEvaluation.mixedSeries_zero] at hφ
  have ha := realAmplitude_le_threshold d hΛ.le hC
    (show p.2 ∈ window.interval from ⟨(original_interval_interior hp.2).1.le,
      (original_interval_interior hp.2).2.le⟩)
  have hf0 : |F.family.f p| ≤ d.normalizationThreshold Λ * jetConstant d.coefficients 0 0 / C := by
    rw [F.f_eq]
    change |realAmplitude h j σ Λ C p.2 *
      AxisEvaluation.profile window d.coefficients.epsilon F.coefficients.1 (rescalePoint Λ p)| ≤ _
    rw [abs_mul, abs_of_pos (realAmplitude_pos h j σ Λ hC p.2)]
    calc
      _ ≤ (d.normalizationThreshold Λ / C) * jetConstant d.coefficients 0 0 :=
        mul_le_mul ha hφ (abs_nonneg _) (div_nonneg hT.le hC.le)
      _ = _ := by ring
  have hfp : 0 < F.family.f p := F.family.positive p (entrance_mem_strip hp) hp.1.1 hp.1.2
  have hl := natural_log_bound F hσ hC hscale hp
  have hL : 0 ≤ Λ * G + 8 * jetConstant d.coefficients 0 1 := by positivity
  have hlg : |parameterPartial F.family.f p / F.family.f p| ≤
      1 + (Λ * G + 8 * jetConstant d.coefficients 0 1) := by
    have := abs_sub_abs_le_abs_sub (parameterPartial F.family.f p / F.family.f p)
      (Λ * realGradient h j σ p.2)
    rw [abs_mul, abs_of_pos hΛ] at this
    linarith [mul_le_mul_of_nonneg_left hgrad hΛ.le]
  have hK : amplitudeConstant d Λ G / C = d.normalizationThreshold Λ *
      jetConstant d.coefficients 0 0 / C * (1 + (Λ * G + 8 * jetConstant d.coefficients 0 1)) := by
    cas
  rw [hK]
  refine ⟨hf0.trans (le_mul_of_one_le_right hbase (by linarith)), ?_⟩
  calc
    _ = |F.family.f p| * |parameterPartial F.family.f p / F.family.f p| := by grind
    _ ≤ _ := mul_le_mul hf0 hlg (abs_nonneg _) hbase

end Natural

/-- The hold region `[0, Xᵢ] × [-1, 1]` with `Xᵢ = 110`. -/
@[expose] def holdRegion : Set Point := Icc (0 : ℝ) 110 ×ˢ Icc (-1 : ℝ) 1

/-- The reference domain contains `X ≥ 0`, `η ∈ [-1, 1]`. -/
theorem reference_mem (N : ReferencePath.Input) {p : Point} (hX : 0 ≤ p.1)
    (hη : p.2 ∈ Icc (-1 : ℝ) 1) : p ∈ N.radialDomain.carrier := by
  change -20 < N.scale * p.1 ∧ p.2 ∈ ReferencePath.parameterInterval
  exact ⟨lt_of_lt_of_le (by norm_num) (mul_nonneg N.scale_pos.le hX), original_interval_interior hη⟩

/-- The entrance endpoint lies in the natural domain. -/
theorem endpoint_mem (N : ReferencePath.Input) {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1) :
    (N.endpoint, η) ∈ domain N.scale := by
  change (-20 < N.scale * N.endpoint ∧ N.scale * N.endpoint < 20) ∧
    η ∈ ReferencePath.parameterInterval
  rw [N.scale_endpoint]
  exact ⟨by norm_num, original_interval_interior hη⟩

/-- The first parameter derivative of a difference of two slices. -/
theorem first_parameter_difference {F G : ProfileHistories.Field} {x y η : ℝ}
    (hF : ContDiffAt ℝ ∞ F (x, η)) (hG : ContDiffAt ℝ ∞ G (y, η)) :
    iteratedDeriv 1 (fun z ↦ F (x, z) - G (y, z)) η =
      parameterPartial F (x, η) - parameterPartial G (y, η) := by
  rw [iteratedDeriv_one]
  have hdF : HasDerivAt (fun z ↦ F (x, z)) (parameterPartial F (x, η)) η := parameter_deriv hF
  have hdG : HasDerivAt (fun z ↦ G (y, z)) (parameterPartial G (y, η)) η := parameter_deriv hG
  exact (hdF.sub hdG).deriv

/-- The first parameter derivative of a difference of two logarithmic slices. -/
theorem first_log_difference {F G : ProfileHistories.Field} {x y η : ℝ}
    (hF : ContDiffAt ℝ ∞ F (x, η)) (hG : ContDiffAt ℝ ∞ G (y, η))
    (hFn : F (x, η) ≠ 0) (hGn : G (y, η) ≠ 0) :
    iteratedDeriv 1 (fun z ↦ Real.log (F (x, z)) - Real.log (G (y, z))) η =
      parameterPartial F (x, η) / F (x, η) - parameterPartial G (y, η) / G (y, η) := by
  rw [iteratedDeriv_one]
  exact (((parameter_deriv hF).log hFn).sub ((parameter_deriv hG).log hGn)).deriv

/-- After the endpoint, the reference fields and their parameter derivatives stay within the
tolerances of their endpoint values. -/
structure TransitionControl (N : ReferencePath.Input) (δ εU εF : ℝ) : Prop where
  /-- The transition length is positive. -/
  length_pos : 0 < δ
  /-- The transition fits inside the ramp. -/
  length_bound : 2 * δ < ReferencePath.rampLimit
  /-- The axial value stays within `εU` of its endpoint value. -/
  U_value : ∀ p : Point, N.endpoint ≤ p.1 → p.2 ∈ Icc (-1 : ℝ) 1 →
    |N.refU δ p - N.U (N.endpoint, p.2)| < εU
  /-- The axial parameter derivative stays within `εU` of its endpoint value. -/
  U_parameter : ∀ p : Point, N.endpoint ≤ p.1 → p.2 ∈ Icc (-1 : ℝ) 1 →
    |parameterPartial (N.refU δ) p - parameterPartial N.U (N.endpoint, p.2)| < εU
  /-- The logarithmic parameter gradient of `f` stays within one of its endpoint value. -/
  log_parameter : ∀ p : Point, N.endpoint ≤ p.1 → p.2 ∈ Icc (-1 : ℝ) 1 →
    |parameterPartial (N.refF δ) p / N.refF δ p -
      parameterPartial N.f (N.endpoint, p.2) / N.f (N.endpoint, p.2)| < 1
  /-- The amplitude stays within `εF` of its endpoint value. -/
  f_value : ∀ p : Point, N.endpoint ≤ p.1 → p.2 ∈ Icc (-1 : ℝ) 1 →
    |N.refF δ p - N.f (N.endpoint, p.2)| < εF
  /-- The amplitude parameter derivative stays within `εF` of its endpoint value. -/
  f_parameter : ∀ p : Point, N.endpoint ≤ p.1 → p.2 ∈ Icc (-1 : ℝ) 1 →
    |parameterPartial (N.refF δ) p - parameterPartial N.f (N.endpoint, p.2)| < εF

/-- For tolerances `εU, εF > 0` there is `r > 0` such that every transition length `δ < r`
gives `TransitionControl`. -/
theorem exists_transition_control (N : ReferencePath.Input) {εU εF : ℝ}
    (hεU : 0 < εU) (hεF : 0 < εF) :
    ∃ r > 0, ∀ δ, 0 < δ → δ < r → TransitionControl N δ εU εF := by
  obtain ⟨u0, hu0, hU0⟩ := N.ref_U_error_jet_close isCompact_Icc original_interval_interior 0 hεU
  obtain ⟨u1, hu1, hU1⟩ := N.ref_U_error_jet_close isCompact_Icc original_interval_interior 1 hεU
  obtain ⟨l1, hl1, hL1⟩ :=
    N.ref_log_error_jet_close isCompact_Icc original_interval_interior 1 zero_lt_one
  obtain ⟨f0, hf0, hF0⟩ :=
    N.ref_field_error_jet_close isCompact_Icc original_interval_interior 0 hεF
  obtain ⟨f1, hf1, hF1⟩ :=
    N.ref_field_error_jet_close isCompact_Icc original_interval_interior 1 hεF
  refine ⟨min (ReferencePath.rampLimit / 4) (min u0 (min u1 (min l1 (min f0 f1)))),
    by
      simp only [gt_iff_lt, lt_min_iff]
      exact ⟨by linarith [ReferencePath.rampLimit_pos], hu0, hu1, hl1, hf0, hf1⟩,
    fun δ hδ hδr ↦ ?_⟩
  simp only [lt_min_iff] at hδr
  obtain ⟨hlim, hδu0, hδu1, hδl1, hδf0, hδf1⟩ := hδr
  have hδT : 2 * δ < ReferencePath.rampLimit := by linarith
  refine ⟨hδ, hδT, fun p hX hη ↦ by
      simpa only [iteratedDeriv_zero, Prod.eta] using hU0 δ hδ hδu0 p.1 hX p.2 hη, ?_, ?_,
    fun p hX hη ↦ by
      simpa only [iteratedDeriv_zero, Prod.eta] using hF0 δ hδ hδf0 p.1 hX p.2 hη, ?_⟩ <;>
  intro p hX hη <;>
  have hXp := N.endpoint_pos.le.trans hX <;>
  have hmem := reference_mem N hXp hη <;>
  have hr := N.radialDomain.isOpen.mem_nhds hmem <;>
  have hn := (domain_isOpen N.scale).mem_nhds (endpoint_mem N hη)
  · simpa only [first_parameter_difference ((N.refU_smooth hδ hδT).contDiffAt hr)
      (N.U_smooth.contDiffAt hn)] using hU1 δ hδ hδu1 p.1 hX p.2 hη
  · simpa only [first_log_difference ((N.refF_smooth hδ hδT).contDiffAt hr)
      (N.f_smooth.contDiffAt hn) (N.refF_pos δ hmem hXp).ne'
      (N.endpoint_f_pos (original_interval_interior hη)).ne'] using hL1 δ hδ hδl1 p.1 hX p.2 hη
  · simpa only [first_parameter_difference ((N.refF_smooth hδ hδT).contDiffAt hr)
      (N.f_smooth.contDiffAt hn)] using hF1 δ hδ hδf1 p.1 hX p.2 hη

/-- Up to the endpoint the reference partials equal the natural partials. -/
private theorem reference_initial_partials (N : ReferencePath.Input) {δ : ℝ}
    (hδ : 0 < δ) (hδT : 2 * δ < ReferencePath.rampLimit) {p : Point}
    (hX : p.1 ≤ N.endpoint) (hη : p.2 ∈ Icc (-1 : ℝ) 1) :
    parameterPartial (N.refF δ) p = parameterPartial N.f p ∧
      parameterPartial (N.refU δ) p = parameterPartial N.U p ∧
        radialPartial (N.refU δ) p = radialPartial N.U p := by
  have he : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδ
  have hm : p.1 < N.endpoint * Real.exp δ := by nlinarith [N.endpoint_pos]
  have hn : ∀ᶠ q in 𝓝 p, q.1 < N.endpoint * Real.exp δ ∧ q.2 ∈ ReferencePath.parameterInterval :=
    (continuousAt_fst.eventually (Iio_mem_nhds hm)).and
      (continuousAt_snd.eventually (ReferencePath.parameterInterval_open.mem_nhds
        (original_interval_interior hη)))
  have hF : N.refF δ =ᶠ[𝓝 p] N.f := by
    filter_upwards [hn] with q hq
    exact N.refF_eq_natural hδ hδT hq.2 hq.1.le
  have hU : N.refU δ =ᶠ[𝓝 p] N.U := by
    filter_upwards [hn] with q hq
    exact N.refU_eq_natural hδ hδT hq.2 hq.1.le
  unfold parameterPartial radialPartial
  rw [hF.fderiv_eq, hU.fderiv_eq]
  exact ⟨rfl, rfl, rfl⟩

/-- Points with `X ≤ 4/Λ` rescale into the entrance set. -/
private theorem initial_entrance {Λ : ℝ} (hΛ : 0 < Λ) {p : Point}
    (hX : 0 ≤ p.1) (hupper : p.1 ≤ 4 / Λ) (hη : p.2 ∈ Icc (-1 : ℝ) 1) :
    rescalePoint Λ p ∈ entranceSet := by
  change (0 ≤ Λ * p.1 ∧ Λ * p.1 ≤ 41 / 10) ∧ p.2 ∈ Icc (-1 : ℝ) 1
  have hh : Λ * p.1 ≤ 4 := by rwa [le_div_iff₀' hΛ] at hupper
  exact ⟨⟨mul_nonneg hΛ.le hX, by linarith⟩, hη⟩

/-- Before the ramp limit, points rescale into the entrance set. -/
private theorem logtime_entrance (N : ReferencePath.Input) {p : Point} (hX : 0 < p.1)
    (hη : p.2 ∈ Icc (-1 : ℝ) 1) (ht : N.logTime p.1 < ReferencePath.rampLimit) :
    rescalePoint N.scale p ∈ entranceSet := by
  have he : Real.exp (N.logTime p.1) < 41 / 40 := by
    simpa only [ReferencePath.rampLimit, Real.exp_log (by norm_num : (0 : ℝ) < 41 / 40)]
      using Real.exp_lt_exp.mpr ht
  have hs := N.fromLog_scaled (N.logTime p.1, p.2)
  rw [N.fromLog_logTime hX] at hs
  change (0 ≤ N.scale * p.1 ∧ N.scale * p.1 ≤ 41 / 10) ∧ p.2 ∈ Icc (-1 : ℝ) 1
  refine ⟨⟨(mul_pos N.scale_pos hX).le, ?_⟩, hη⟩
  dsimp only at hs
  rw [hs]
  linarith

/-- The bound `B` for the normalized jets, independent of `Λ` and `C`. -/
def uniformBound {h j σ : ℝ} {P0 : ℝ → ℝ} (v : CoefficientFamily h j σ P0) : ℝ :=
  2 + jetConstant v 0 0 + 9 * jetConstant v 0 1 + 5 * jetConstant v 1 0

/-- The uniform bound dominates each normalized jet bound. -/
private theorem uniformBound_controls {h j σ : ℝ} {P0 : ℝ → ℝ} (v : CoefficientFamily h j σ P0) :
    1 < uniformBound v ∧ 1 + jetConstant v 0 0 ≤ uniformBound v ∧
      1 + jetConstant v 0 1 ≤ uniformBound v ∧ 5 * jetConstant v 1 0 ≤ uniformBound v ∧
        1 + 8 * jetConstant v 0 1 ≤ uniformBound v := by
  have h0 := jetConstant_nonneg v 0 0
  have h1 := jetConstant_nonneg v 0 1
  have hx := jetConstant_nonneg v 1 0
  dsimp [uniformBound]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The normalized jet bounds on the hold region: the axial fields by `B`, the amplitude by
`K/C`. -/
structure JetBounds (h j σ Λ C B K : ℝ) (f U : ProfileHistories.Field) : Prop where
  /-- `|Λ(U - U*)| ≤ B`. -/
  axial_value : ∀ p ∈ holdRegion, |Λ * (U p - NaturalAxisData.U j p.2)| ≤ B
  /-- `|Λ(∂_η U - 4)| ≤ B`. -/
  axial_parameter : ∀ p ∈ holdRegion, |Λ * (parameterPartial U p - 4)| ≤ B
  /-- `|Λ X ∂_X U| ≤ B`. -/
  axial_radial : ∀ p ∈ holdRegion, |Λ * p.1 * radialPartial U p| ≤ B
  /-- The logarithmic parameter gradient of `f` is within `B` of `Λ` times the leading gradient. -/
  log_parameter : ∀ p ∈ holdRegion,
    |parameterPartial f p / f p - Λ * realGradient h j σ p.2| ≤ B
  /-- `|f| ≤ K/C`. -/
  angular_value : ∀ p ∈ holdRegion, |f p| ≤ K / C
  /-- `|∂_η f| ≤ K/C`. -/
  angular_parameter : ∀ p ∈ holdRegion, |parameterPartial f p| ≤ K / C

section ReferenceEstimates

variable {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : AnalyticInputs h j σ P0}
variable (F : CoefficientProfile d Λ C) (hΛ : 0 < Λ)

/-- The reference path input built from the natural profile. -/
abbrev referenceInput : ReferencePath.Input := ReferencePath.Input.ofNatural hΛ F.family

/-- `Λ X ∂_X U` for the reference is bounded on the hold region. -/
private theorem reference_U_radial_bound {δ : ℝ} (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) {p : Point} (hp : p ∈ holdRegion) :
    |Λ * p.1 * radialPartial ((referenceInput F hΛ).refU δ) p| ≤
      5 * jetConstant d.coefficients 1 0 := by
  let N := referenceInput F hΛ
  have hE := jetConstant_nonneg d.coefficients 1 0
  by_cases hz : p.1 = 0
  · simp only [hz, mul_zero, zero_mul, abs_zero]
    positivity
  have hX : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm hz)
  have hm := reference_mem N hp.1.1 hp.2
  have hd : deriv (fun X ↦ N.refU δ (X, p.2)) p.1 = radialPartial (N.refU δ) p :=
    (radial_deriv ((N.refU_smooth hδ hδT).contDiffAt (N.radialDomain.isOpen.mem_nhds hm))).deriv
  by_cases ht : N.logTime p.1 < ReferencePath.rampLimit
  · have hs := N.same_radius_U_slope hδ hδT (original_interval_interior hp.2) hX ht
    rw [hd] at hs
    have heq : Λ * p.1 * radialPartial (N.refU δ) p =
        ReferencePath.slopeCutoff δ (N.logTime p.1) * (Λ * p.1 * radialPartial F.family.U p) := by
      rw [mul_assoc, hs]
      change Λ * (ReferencePath.slopeCutoff δ (N.logTime p.1) *
        (p.1 * radialPartial F.family.U p)) = _
      ring
    rw [heq, abs_mul, abs_of_nonneg (ReferencePath.slopeCutoff_mem δ (N.logTime p.1)).1]
    have hb := (natural_U_bounds F hΛ (logtime_entrance N hX hp.2 ht)).2.2
    exact (mul_le_mul_of_nonneg_left hb (ReferencePath.slopeCutoff_mem δ (N.logTime p.1)).1).trans
      (mul_le_of_le_one_left (by positivity) (ReferencePath.slopeCutoff_mem δ (N.logTime p.1)).2)
  · have hzcut := ReferencePath.slopeCutoff_zero hδ (hδT.le.trans (le_of_not_gt ht))
    have hs := (N.refU_hasDerivAt hδ hδT (original_interval_interior hp.2) hX).deriv
    rw [hd, hzcut, zero_mul, zero_div] at hs
    change |Λ * p.1 * radialPartial (N.refU δ) p| ≤ _
    rw [hs, mul_zero, abs_zero]
    positivity

/-- `|a - b| ≤ 1/Λ` and `|Λ(b - c)| ≤ s` give `|Λ(a - c)| ≤ 1 + s`. -/
private theorem scaled_transfer (hpos : 0 < Λ) {a b c s : ℝ} (hclose : |a - b| ≤ 1 / Λ)
    (hbase : |Λ * (b - c)| ≤ s) : |Λ * (a - c)| ≤ 1 + s := by
  rw [abs_mul, abs_of_pos hpos] at hbase ⊢
  have := (le_div_iff₀ hpos).mp hclose
  linarith [mul_le_mul_of_nonneg_left (abs_sub_le a b c) hpos.le]

/-- Transition control with tolerances `1/Λ` and `1/C` gives the normalized jet bounds on the
hold region, with amplitude constant `1 + K`. -/
private theorem bounds_of_control (hσ : 0 < σ) (hC : 0 < C)
    (hscale : AxisReference.stabilityScale d.coefficients.epsilon (profileErrorConstant d) ≤ Λ)
    {G : ℝ} (hG : 0 ≤ G) (hgrad : ∀ η ∈ Icc (-1 : ℝ) 1, |realGradient h j σ η| ≤ G)
    {δ : ℝ} (hc : TransitionControl (referenceInput F hΛ) δ (1 / Λ) (1 / C)) :
    JetBounds h j σ Λ C (uniformBound d.coefficients) (1 + amplitudeConstant d Λ G)
      ((referenceInput F hΛ).refF δ) ((referenceInput F hΛ).refU δ) := by
  let N := referenceInput F hΛ
  have hB := uniformBound_controls d.coefficients
  have hinit (p : Point) (hp : p ∈ holdRegion) (hx : p.1 ≤ N.endpoint) :
      rescalePoint Λ p ∈ entranceSet := initial_entrance hΛ hp.1.1 hx hp.2
  have hend (η : ℝ) (hη : η ∈ Icc (-1 : ℝ) 1) :
      rescalePoint Λ (N.endpoint, η) ∈ entranceSet :=
    initial_entrance hΛ N.endpoint_pos.le le_rfl hη
  have hKle : amplitudeConstant d Λ G / C ≤ (1 + amplitudeConstant d Λ G) / C :=
    div_le_div_of_nonneg_right (by linarith) hC.le
  change JetBounds h j σ Λ C (uniformBound d.coefficients) (1 + amplitudeConstant d Λ G)
    (N.refF δ) (N.refU δ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases le_or_gt p.1 N.endpoint with hx | hx
    · rw [N.refU_eq_natural_initial δ hx]
      exact (natural_U_bounds F hΛ (hinit p hp hx)).1.trans (by linarith [hB.2.1])
    · have hb := (natural_U_bounds F hΛ (hend p.2 hp.2)).1
      exact (scaled_transfer hΛ (hc.U_value p hx.le hp.2).le hb).trans hB.2.1
  · intro p hp
    rcases le_or_gt p.1 N.endpoint with hx | hx
    · rw [(reference_initial_partials N hc.length_pos hc.length_bound hx hp.2).2.1]
      exact (natural_U_bounds F hΛ (hinit p hp hx)).2.1.trans (by linarith [hB.2.2.1])
    · have hb := (natural_U_bounds F hΛ (hend p.2 hp.2)).2.1
      exact (scaled_transfer hΛ (hc.U_parameter p hx.le hp.2).le hb).trans hB.2.2.1
  · intro p hp
    exact (reference_U_radial_bound F hΛ hc.length_pos hc.length_bound hp).trans hB.2.2.2.1
  · intro p hp
    rcases le_or_gt p.1 N.endpoint with hx | hx
    · rw [N.refF_eq_natural_initial δ hx,
        (reference_initial_partials N hc.length_pos hc.length_bound hx hp.2).1]
      exact (natural_log_bound F hσ hC hscale (hinit p hp hx)).trans (by linarith [hB.2.2.2.2])
    · have hb := natural_log_bound F hσ hC hscale (hend p.2 hp.2)
      exact ((abs_sub_le _ _ _).trans (add_le_add (hc.log_parameter p hx.le hp.2).le hb)).trans
        hB.2.2.2.2
  · intro p hp
    rcases le_or_gt p.1 N.endpoint with hx | hx
    · rw [N.refF_eq_natural_initial δ hx]
      exact (natural_amplitude_bounds F hσ hΛ hC hscale hG (hinit p hp hx) (hgrad p.2 hp.2)).1.trans
        hKle
    · have hb := (natural_amplitude_bounds F hσ hΛ hC hscale hG (hend p.2 hp.2) (hgrad p.2 hp.2)).1
      change |N.f (N.endpoint, p.2)| ≤ _ at hb
      rw [add_div]
      linarith [abs_sub_abs_le_abs_sub (N.refF δ p) (N.f (N.endpoint, p.2)),
        hc.f_value p hx.le hp.2]
  · intro p hp
    rcases le_or_gt p.1 N.endpoint with hx | hx
    · rw [(reference_initial_partials N hc.length_pos hc.length_bound hx hp.2).1]
      exact (natural_amplitude_bounds F hσ hΛ hC hscale hG (hinit p hp hx) (hgrad p.2 hp.2)).2.trans
        hKle
    · have hb := (natural_amplitude_bounds F hσ hΛ hC hscale hG (hend p.2 hp.2) (hgrad p.2 hp.2)).2
      change |parameterPartial N.f (N.endpoint, p.2)| ≤ _ at hb
      rw [add_div]
      linarith [abs_sub_abs_le_abs_sub (parameterPartial (N.refF δ) p)
        (parameterPartial N.f (N.endpoint, p.2)), hc.f_parameter p hx.le hp.2]

end ReferenceEstimates

/-- The constant in the `1/Λ` radial jet error of the angular profile. -/
def radialErrorConstant {h j σ : ℝ} {P0 : ℝ → ℝ} (d : AnalyticInputs h j σ P0) : ℝ :=
  AxisEvaluation.jetBound d.coefficients.epsilon 5 1 0 * profileErrorConstant d

/-- The radial error constant is nonnegative. -/
private theorem radialErrorConstant_nonneg {h j σ : ℝ} {P0 : ℝ → ℝ} (d : AnalyticInputs h j σ P0) :
    0 ≤ radialErrorConstant d :=
  mul_nonneg (AxisEvaluation.jetBound_nonneg d.coefficients.epsilon_pos (by norm_num) 1 0)
    (profileErrorConstant_nonneg d)

/-- The radial jet of the angular profile is within `K_err/Λ` of the reference source jet. -/
private theorem natural_radial_jet_error {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : AnalyticInputs h j σ P0}
    (F : CoefficientProfile d Λ C) (hΛ : 0 < Λ) {p : Point} (hp : p ∈ entranceSet) :
    |NaturalAxisBridge.partialY (AxisEvaluation.profile window d.coefficients.epsilon
      F.coefficients.1) p -
      sourceJets d.coefficients.epsilon_pos (referencePair d.coefficients) p 1| ≤
        radialErrorConstant d / Λ := by
  rw [partialY_profile window d.coefficients.epsilon_pos _ (entrance_mem_strip hp)]
  change |AxisEvaluation.mixedSeries window d.coefficients.epsilon F.coefficients.1 1 0 p -
    AxisEvaluation.mixedSeries window d.coefficients.epsilon
      (referencePair d.coefficients).1 1 0 p| ≤ _
  have hb := AxisEvaluation.mixedSeries_sub_bound window d.coefficients.epsilon_pos
    (by norm_num) (by norm_num) F.coefficients.1 (referencePair d.coefficients).1 1 0
      (entrance_abs_le_five hp)
  have hn := (norm_fst_le (F.coefficients - referencePair d.coefficients)).trans F.norm_error
  have hj := AxisEvaluation.jetBound_nonneg d.coefficients.epsilon_pos
    (by norm_num : (1 : ℝ) ≤ 5) 1 0
  have hk := profileErrorConstant_nonneg d
  rw [Real.norm_eq_abs] at hb
  apply hb.trans
  apply (mul_le_mul_of_nonneg_left hn hj).trans
  have he : AxisEvaluation.jetBound d.coefficients.epsilon 5 1 0 *
      (profileErrorConstant d / (2 * Λ)) = radialErrorConstant d / Λ / 2 := by cas
  rw [he]
  have hnn : 0 ≤ radialErrorConstant d / Λ := div_nonneg (radialErrorConstant_nonneg d) hΛ.le
  linarith

/-- A finite-dimensional source sample, with the radial jet error
still controlled by the coefficient norm. -/
structure SlopeSample {h j σ : ℝ} {P0 : ℝ → ℝ} (d : AnalyticInputs h j σ P0)
    (Λ B Kerr : ℝ) (f : ProfileHistories.Field) (p : Point) where
  /-- The sample point in the entrance coordinate. -/
  Y : ℝ
  /-- The interpolation parameter. -/
  theta : ℝ
  /-- The angular factor. -/
  phi : ℝ
  /-- The radial jet error. -/
  error : ℝ
  /-- The sample point lies in the entrance set. -/
  point_mem : (Y, p.2) ∈ entranceSet
  /-- The interpolation parameter lies in `[0, 1]`. -/
  theta_mem : theta ∈ Icc (0 : ℝ) 1
  /-- The angular factor is at least `1/8`. -/
  phi_lower : 1 / 8 ≤ phi
  /-- The angular factor is at most `B`. -/
  phi_upper : phi ≤ B
  /-- The radial jet error is at most `K_err/Λ`. -/
  error_bound : |error| ≤ Kerr / Λ
  /-- The logarithmic slope in terms of the sample. -/
  slope_eq : p.1 * radialPartial f p / f p = theta * Y *
    (sourceJets d.coefficients.epsilon_pos (referencePair d.coefficients) (Y, p.2) 1 + error) / phi

/-- After the endpoint the reference logarithmic slope has a source sample. -/
private theorem reference_slope_sample {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : AnalyticInputs h j σ P0}
    (F : CoefficientProfile d Λ C) (hΛ : 0 < Λ) (hσ : 0 < σ) (hC : 0 < C)
    (hscale : AxisReference.stabilityScale d.coefficients.epsilon (profileErrorConstant d) ≤ Λ)
    {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < ReferencePath.rampLimit)
    {p : Point} (hX : (referenceInput F hΛ).endpoint ≤ p.1) (hη : p.2 ∈ Icc (-1 : ℝ) 1) :
    Nonempty (SlopeSample d Λ (uniformBound d.coefficients) (radialErrorConstant d)
      ((referenceInput F hΛ).refF δ) p) := by
  let N := referenceInput F hΛ
  have hXp : 0 < p.1 := N.endpoint_pos.trans_le hX
  have hmem := reference_mem N hXp.le hη
  have hfpos := N.refF_pos δ hmem hXp.le
  have hd : deriv (fun X ↦ Real.log (N.refF δ (X, p.2))) p.1 =
      radialPartial (N.refF δ) p / N.refF δ p :=
    ((radial_deriv ((N.refF_smooth hδ hδT).contDiffAt (N.radialDomain.isOpen.mem_nhds hmem))).log
      hfpos.ne').deriv
  by_cases ht : N.logTime p.1 < ReferencePath.rampLimit
  · have hp := logtime_entrance N hXp hη ht
    have hφ := coefficient_phi_lower d.coefficients hσ (profileErrorConstant_nonneg d)
      hscale F.coefficients F.norm_error hp.1.1 hp.1.2 (original_interval_interior hη)
    have hφpos : 0 < AxisEvaluation.profile window d.coefficients.epsilon F.coefficients.1
      (rescalePoint Λ p) :=
      lt_trans (by norm_num) hφ
    let φ := AxisEvaluation.profile window d.coefficients.epsilon F.coefficients.1
      (rescalePoint Λ p)
    let e := NaturalAxisBridge.partialY (AxisEvaluation.profile window d.coefficients.epsilon
      F.coefficients.1)
      (rescalePoint Λ p) - sourceJets d.coefficients.epsilon_pos (referencePair d.coefficients)
        (rescalePoint Λ p) 1
    refine ⟨{
      Y := Λ * p.1
      theta := ReferencePath.slopeCutoff δ (N.logTime p.1)
      phi := φ
      error := e
      point_mem := hp
      theta_mem := ReferencePath.slopeCutoff_mem δ (N.logTime p.1)
      phi_lower := hφ.le
      phi_upper := ?_
      error_bound := natural_radial_jet_error F hΛ hp
      slope_eq := ?_ }⟩
    · have hb := (coefficient_jet_bound d.coefficients F.coefficients F.norm_ball 0 0
        (entrance_abs_le_five hp)).1
      rw [AxisEvaluation.mixedSeries_zero] at hb
      exact (le_abs_self φ).trans
        (hb.trans (by linarith [(uniformBound_controls d.coefficients).2.1]))
    · have hs := N.same_radius_log_slope hδ hδT (original_interval_interior hη) hXp ht
      rw [hd] at hs
      change p.1 * (radialPartial (N.refF δ) p / N.refF δ p) =
        ReferencePath.slopeCutoff δ (N.logTime p.1) *
          (p.1 * radialPartial F.family.f p / F.family.f p) at hs
      rw [natural_log_radial F hC (entrance_mem_strip hp)] at hs
      dsimp [e, φ]
      simpa only [add_sub_cancel, rescalePoint, mul_div_assoc, mul_assoc] using hs
  · have hcut := ReferencePath.slopeCutoff_zero hδ (hδT.le.trans (le_of_not_gt ht))
    have hz := (N.log_refF_hasDerivAt hδ hδT (original_interval_interior hη) hXp).deriv
    rw [hd, hcut, zero_mul, zero_div] at hz
    refine ⟨{
      Y := 0
      theta := 0
      phi := 1
      error := 0
      point_mem := ⟨by norm_num, hη⟩
      theta_mem := ⟨le_rfl, zero_le_one⟩
      phi_lower := by norm_num
      phi_upper := (uniformBound_controls d.coefficients).1.le
      error_bound := by simpa only [abs_zero] using div_nonneg (radialErrorConstant_nonneg d) hΛ.le
      slope_eq := ?_ }⟩
    rw [mul_div_assoc, hz]
    simp only [mul_zero, zero_mul, zero_div]

/-- The leading logarithmic gradient is bounded on `[-1, 1]`. -/
private theorem exists_gradient_bound (h j : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ G > 0, ∀ η ∈ Icc (-1 : ℝ) 1, |realGradient h j σ η| ≤ G := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (NaturalEntrance.realGradient_continuous h j hσ).continuousOn
  exact ⟨max R 1, lt_max_of_lt_right one_pos, fun η hη ↦ (hR η hη).trans (le_max_left _ _)⟩

/-- The ordered parameter bounds in the proof of Lemma B.4: `B`, `M` and `K_err` are fixed
first, then `K_Λ` for each `Λ ≥ M`, and the transition bound `r` only after `C` and the natural
coefficient profile. -/
theorem ordered_reference_bounds {h j σ : ℝ} {P0 : ℝ → ℝ}
    (d : AnalyticInputs h j σ P0) (hσ : 0 < σ) :
    ∃ B M Kerr : ℝ, 1 < B ∧ 0 < M ∧ 0 ≤ Kerr ∧
      ∀ Λ : ℝ, ∀ hΛ : 0 < Λ, M ≤ Λ → ∃ KΛ > 0,
        ∀ C : ℝ, d.normalizationThreshold Λ ≤ C → ∀ F : CoefficientProfile d Λ C,
          ∃ r > 0, ∀ δ : ℝ, 0 < δ → δ < r →
            TransitionControl (referenceInput F hΛ) δ (1 / Λ) (1 / C) ∧
            JetBounds h j σ Λ C B KΛ ((referenceInput F hΛ).refF δ) ((referenceInput F hΛ).refU δ) ∧
            ∀ p ∈ holdRegion, (referenceInput F hΛ).endpoint ≤ p.1 →
              Nonempty (SlopeSample d Λ B Kerr ((referenceInput F hΛ).refF δ) p) := by
  obtain ⟨G, hG, hgrad⟩ := exists_gradient_bound h j hσ
  let M := max 1 (AxisReference.stabilityScale d.coefficients.epsilon (profileErrorConstant d))
  refine ⟨uniformBound d.coefficients, M, radialErrorConstant d,
    (uniformBound_controls d.coefficients).1, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      radialErrorConstant_nonneg d, ?_⟩
  intro Λ hΛ hM
  have hscale : AxisReference.stabilityScale d.coefficients.epsilon (profileErrorConstant d) ≤ Λ :=
    (le_max_right _ _).trans hM
  refine ⟨1 + amplitudeConstant d Λ G, ?_, ?_⟩
  · have := jetConstant_nonneg d.coefficients 0 1
    have := jetConstant_nonneg d.coefficients 0 0
    have : 0 < d.normalizationThreshold Λ := Real.exp_pos _
    unfold amplitudeConstant
    positivity
  intro C hC F
  have hCp : 0 < C := (Real.exp_pos _).trans_le hC
  obtain ⟨r, hr, hc⟩ := exists_transition_control (referenceInput F hΛ)
    (one_div_pos.mpr hΛ) (one_div_pos.mpr hCp)
  refine ⟨r, hr, fun δ hδ hδr ↦ ⟨hc δ hδ hδr, bounds_of_control F hΛ hσ hCp hscale hG.le hgrad
    (hc δ hδ hδr), fun p hp hX ↦ reference_slope_sample F hΛ hσ hCp hscale
      (hc δ hδ hδr).length_pos (hc δ hδ hδr).length_bound hX hp.2⟩⟩


end NavierStokes.ReferenceJetBounds

end

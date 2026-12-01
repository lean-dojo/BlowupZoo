/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.LeiRen.Bessel
import NavierStokes.LeiRen.AxisData
import NavierStokes.Profiles.Natural.Entrance
import Questions.NavierStokes

/-!
# An exit margin `29/10` for entrance profiles at large scale, with explicit cutoff parameters

## Motivation

The default library constructs the analytic core near the axis as a natural profile
(`NavierStokes.NaturalEntrance.EntranceProfile`) and proves the exit margin
`coneSize f U (4/Λ, η) > 9/4` (the bound (B.19) of the paper that the default library
formalizes, first entry of the References, with `c_ex = 1/4`; that paper has `p₁ > 2.3` and
`c_ex = 0.2`, Lei and Ren state `5/2` for their core). The cone of the construction needs a
cone size above `2`. How much room above this threshold can the core have at its exit, and with
which cutoff parameters? This belongs to Question `perturbation` (Hou's first question: a small
change of the force or of the start), thought experiment `perturb`: the margin above `2` is the
room that a change of the core could use. It is no statement about a perturbed flow.

## The idea

Two inputs of the proof of the default library can be sharpened. First, the logarithmic slope
of the comparison profile at `Y = 4` is above `3`, not only above `2.36`. At the stability scale
of the default library an entrance profile is within `1/1000` of the comparison profile in
value and in radial derivative, so its first cone coordinate at the exit is above `29/10`
wherever the cutoff has `χ ≥ 99/100`. Second, where `χ < 99/100` the cutoff condition (B.2)
gives `|Z∗| > δ`. Then the axial slope exceeds `δ/2` in absolute value while the swirl is at
most `δ/(100 Λ)`, so the second cone coordinate exceeds `66` in absolute value, and the cone
size exceeds `29/10` again. The cutoff parameters `δ∗, σ∗` of (B.2) can be the explicit `j/5`
and `j/500`, so no compactness argument is needed for them. With these inputs the existence
machinery of the default library gives entrance profiles with the stronger margin, for every
admissible pair of cutoff parameters and every scale beyond a threshold.

The steps are `three_lt_reference_slope` (the slope `3` of the reference profile of the default
library, from `NavierStokes.LeiRen.Bessel.three_lt_profile_log_slope`), `slope_stability` and
`slope_of_uniformMixedError` (the slope `29/10` at the stability scale), `p1_gt` (the angular
bound at the exit), `second_coordinate_gt` and `coneSize_gt_of_second` (the axial bound).

## Main results

* **family** `NavierStokes.LeiRen.CoreMargin.coneSize_gt`: let `0 < h ≤ 1/100`, `0 < j ≤ 1/20`,
  and let the cutoff parameters `σ, δ > 0` satisfy the cutoff condition (B.2): `|Z∗(η)| ≤ δ`
  implies `χ(η) > 99/100` on `[-1, 1]`. Every entrance profile `E : EntranceProfile d Λ C` of
  the default library with `Λ ≥ 1`, `Λ` at least the stability scale and the axial scale
  `1 + 2 jetBound K / δ`, and `C ≥ entranceNormalization d Λ δ` has `coneSize > 29/10` at the
  exit `X = 4/Λ`, for all `|η| ≤ 1`. The default library proves `9/4`. The three scale
  conditions are conditions that the existence proof of the default library imposes on `Λ`
  (`exists_entranceProfile`); the field `EntranceProfile.cone_margin` itself has no scale
  hypothesis. This is a family of profiles; it is not identified with the profile that the
  construction selects.
* **family** `NavierStokes.LeiRen.CoreMargin.exists_entranceProfile_margin`: the existence
  statement of the default library with the margin `29/10`. Given analytic inputs `d`, the
  parameter range, a smooth pressure and positive cutoff parameters with the cutoff condition,
  there is `M > 0` such that for all `Λ ≥ M` and all `C ≥ entranceNormalization d Λ δ` there is
  an entrance profile over `d` with `coneSize > 29/10` at the exit, for all `|η| ≤ 1`.
* **family** `NavierStokes.LeiRen.CoreMargin.exists_entranceProfile_explicit`: the same with the
  explicit cutoff parameters `σ = j/500`, `δ = j/5`, for every pressure datum with
  `PressureData` that is supplied with analytic inputs at `σ = j/500`. The threshold `M` is
  existential.
* **family** `NavierStokes.LeiRen.CoreMargin.exists_core`: for `0 < h ≤ 1/100`, `0 < j ≤ 1/20`
  and the pressure datum of an admissible outer profile with ideal prefix (`g = B² e^(y/5)`,
  `a = 1` for `y ≤ 0`, `B ≥ 2`) such analytic inputs exist, so the family of the previous item
  exists for it.
* **general lemma** `NavierStokes.LeiRen.CoreMargin.slope_of_uniformMixedError`: at the stability
  scale of the default library (value and radial derivative within `1/1000` of the comparison
  profile) the slope `-8 ∂_Y Φ / Φ` at `Y = 4` is above `29/10` wherever `99/100 ≤ χ ≤ 1`. The
  default library has `23/10` under the same hypotheses.

## Relations

* The two sharpened inputs are `NavierStokes.LeiRen.Bessel.three_lt_profile_log_slope` (the
  slope `3` of the comparison profile at `Y = 4`) and
  `NavierStokes.LeiRen.AxisData.chi_gt_of_abs_Z_le` (the explicit cutoff parameters).
* The existence machinery is `NavierStokes.NaturalEntrance.exists_entranceProfile` of the
  default library. `exists_entranceProfile_margin` adds the margin `29/10` to its conclusion,
  by `coneSize_gt`. `exists_entranceProfile_explicit` is the case `σ = j/500`, `δ = j/5` of
  `exists_entranceProfile_margin`. `exists_core` is `exists_entranceProfile_explicit` for the
  analytic inputs of the lemma `exists_analyticInputs`, with
  `NavierStokes.NaturalAxisData.pressureData_of_ideal_prefix` for the pressure.
* Six statements of this file are twins of statements of the default library: their proofs
  follow the proofs there, with other constants. `three_lt_reference_slope`,
  `slope_of_uniformMixedError` and `second_coordinate_gt` have the hypotheses of
  `NavierStokes.AxisReference.referenceCoefficients_log_slope_at_four`,
  `NavierStokes.AxisReference.log_slope_of_uniformMixedError` and the private
  `second_coordinate_large`, and a stronger conclusion, so they contain these statements as
  special cases. `slope_stability`, `coneSize_gt_of_second` and `coneSize_gt` differ from the
  private `log_slope_stability`, `cone_size_of_second_large` and
  `CoefficientProfile.cone_at_four` in the hypotheses as well, and do not contain them. The six
  are kept here, as twins with sharper constants, because this library leaves the default
  modules unchanged.
* No later module uses this one.

## What stays open

`coneSize_gt` applies to every entrance profile that satisfies its hypotheses, for all
`0 < h ≤ 1/100`, `0 < j ≤ 1/20`. The threshold `M` for `Λ` is existential (it contains the
constants of the contraction), as in the default library, in the paper that it formalizes and in
the paper of Lei and Ren. `exists_core` supplies such a family for every admissible pressure
datum with ideal prefix, at the explicit cutoff. The pressure datum of the construction is of
this kind (`NavierStokes.NominalProfile.prepare_axis_with_cutoff`). This file has no theorem
that identifies its analytic inputs, scale, normalization or profile with those of the
construction that the default library selects, which keeps the cutoff parameters of the
existential theorem: the bound `29/10` is proved for this family, not for the selected profile.
The number `29/10` is not claimed to be the best one, and nothing is proved about a perturbed
flow.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*, Propositions B.2 and B.3, (B.11), (B.19).
* Z. Lei and X. Ren, *Finite-Time Blowup for Navier-Stokes with Smooth Forcing, Part I*,
  arXiv:2609.35406v3, Section 6.1 and Proposition 6.1: the exit margin `5/2` of the nonlinear
  core.
-/

noncomputable section

namespace NavierStokes.LeiRen.CoreMargin

open Set NavierStokes.NaturalProfile NavierStokes.NaturalAxisBridge
open NavierStokes.NaturalAxisCoefficients NavierStokes.NaturalEntrance
open NavierStokes.AxisCoefficientSpace NavierStokes.AxisWeightEstimates
open scoped ContDiff

open NavierStokes.AxisReference (referenceCoefficients_profile_eq_series
  referenceCoefficients_gt_quarter value_deriv_error_le)

/-- For compatible coefficient data, `ε > 0` and `η` in the window with `99/100 ≤ χ(η) ≤ 1`, the
reference profile of the default library has logarithmic slope `-8 ∂_Y Φ / Φ > 3` at `Y = 4`.
The default library has `2.36` (`AxisReference.referenceCoefficients_log_slope_at_four`). -/
theorem three_lt_reference_slope (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ : AxisSpace I ε) (d : AxisContraction.AxisData (AxisSpace I ε))
    (hd : CompatibleData I ε χ d) {η : ℝ} (hη : η ∈ I.interval)
    (hχ99 : 99 / 100 ≤ inputValue I ε χ η) (hχ1 : inputValue I ε χ η ≤ 1) :
    3 < -8 * deriv (fun y ↦ AxisEvaluation.profile I ε
        (referenceCoefficients I hε χ d).1 (y, η)) 4 /
          AxisEvaluation.profile I ε (referenceCoefficients I hε χ d).1 (4, η) := by
  rw [AxisReference.referenceCoefficients_deriv_Y_eq I hε χ d hd hη,
    referenceCoefficients_profile_eq_series I hε χ d hd hη]
  exact Bessel.three_lt_profile_log_slope _ (by linarith) (by linarith)

/-- If `v₀ > 1/4`, `-8 d₀ / v₀ > 3` and the errors `|v - v₀|`, `|d - d₀|` are at most `1/1000`,
then `-8 d / v > 29/10`. -/
theorem slope_stability {v₀ v d₀ d : ℝ} (hv₀ : 1 / 4 < v₀) (hvalue : |v - v₀| ≤ 1 / 1000)
    (hderiv : |d - d₀| ≤ 1 / 1000) (hslope : 3 < -8 * d₀ / v₀) :
    29 / 10 < -8 * d / v := by
  obtain ⟨hv1, hv2⟩ := abs_le.mp hvalue
  obtain ⟨hd1, hd2⟩ := abs_le.mp hderiv
  have hvpos : 0 < v := by linarith
  have hv₀pos : 0 < v₀ := by linarith
  rw [lt_div_iff₀ hvpos]
  rw [lt_div_iff₀ hv₀pos] at hslope
  linarith

/-- At the stability scale of the default library, a profile that is uniformly close to the
reference profile has slope `-8 ∂_Y Φ / Φ > 29/10` at `Y = 4` wherever `99/100 ≤ χ ≤ 1`. The
hypotheses are those of `AxisReference.log_slope_of_uniformMixedError`, which gives `23/10`.

Why it matters: this slope is the first cone coordinate of a natural profile at the exit, so
it is the angular half of the margin `29/10` (`p1_gt`).
Proof idea: the reference profile has value above `1/4` and slope above `3`
(`three_lt_reference_slope`); the errors of value and derivative are at most `1/1000` at the
stability scale, and `slope_stability` turns this into `29/10`. -/
theorem slope_of_uniformMixedError (I : Window) {ε K Λ : ℝ} (hε : 0 < ε)
    (χ : AxisSpace I ε) (d : AxisContraction.AxisData (AxisSpace I ε))
    (hd : CompatibleData I ε χ d) (hK : 0 ≤ K) (hΛ : AxisReference.stabilityScale ε K ≤ Λ)
    {Φ u u₀ : ℝ × ℝ → ℝ}
    (herr : UniformMixedError I ε (K / (2 * Λ)) Φ u
      (AxisEvaluation.profile I ε (referenceCoefficients I hε χ d).1) u₀)
    {η : ℝ} (hη : η ∈ Ioo I.left I.right)
    (hχ99 : 99 / 100 ≤ inputValue I ε χ η) (hχ1 : inputValue I ε χ η ≤ 1) :
    29 / 10 < -8 * partialY Φ (4, η) / Φ (4, η) := by
  have hη' : η ∈ I.interval := ⟨hη.1.le, hη.2.le⟩
  have href := referenceCoefficients_gt_quarter I hε χ d hd hη'
    (by linarith : 0 ≤ inputValue I ε χ η) hχ1
    (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 41 / 10)
  have hslope := three_lt_reference_slope I hε χ d hd hη' hχ99 hχ1
  have he := value_deriv_error_le I hε hK hΛ herr (p := (4, η)) (by norm_num) hη
  exact slope_stability href he.1 he.2 hslope

/-- The angular exit bound for the natural profiles: for `σ > 0`, `Λ > 0`, `C > 0` and a
coefficient profile whose scale `Λ` is beyond the stability scale, the first cone coordinate at
the exit radius `X = 4/Λ` exceeds `29/10` at every `η` in the open window with
`χ(η) ≥ 99/100`. -/
theorem p1_gt {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : AnalyticInputs h j σ P0}
    (F : CoefficientProfile d Λ C) (hσ : 0 < σ) (hΛ : 0 < Λ) (hC : 0 < C)
    (hscale : AxisReference.stabilityScale d.coefficients.epsilon (profileErrorConstant d) ≤ Λ)
    {η : ℝ} (hη : η ∈ Ioo window.left window.right)
    (hchi : 99 / 100 ≤ NaturalAxisData.chi h j σ η) :
    29 / 10 < p1 F.family.f (4 / Λ, η) := by
  have hK : 0 ≤ profileErrorConstant d := profileErrorConstant_nonneg d
  have he := uniformMixedError_of_norm window d.coefficients.epsilon_pos F.coefficients
    (referencePair d.coefficients) (profileErrorConstant d / (2 * Λ)) F.norm_error
  have hval : 1 / 8 <
      AxisEvaluation.profile window d.coefficients.epsilon F.coefficients.1 (4, η) :=
    coefficient_phi_lower d.coefficients hσ hK hscale F.coefficients F.norm_error
      (by norm_num) (by norm_num) hη
  have hslope : 29 / 10 <
      -8 * partialY (AxisEvaluation.profile window d.coefficients.epsilon F.coefficients.1)
        (4, η) / AxisEvaluation.profile window d.coefficients.epsilon F.coefficients.1 (4, η) := by
    apply slope_of_uniformMixedError window d.coefficients.epsilon_pos
      (d.coefficients.elements .chi) d.coefficients.axisData d.coefficients.compatible hK hscale
      he hη
    · rw [d.coefficients.value .chi ⟨hη.1.le, hη.2.le⟩]
      exact hchi
    · rw [d.coefficients.value .chi ⟨hη.1.le, hη.2.le⟩]
      exact (NaturalAxisData.chi_bounds h j hσ η).2.le
  have heq := angularProfile_log_slope_at_four hΛ
    (AxisEvaluation.profile_smooth window d.coefficients.epsilon_pos F.coefficients.1) hη
    (realAmplitude_pos h j σ Λ hC η) (lt_trans (by norm_num) hval)
  have hp1 : p1 F.family.f (4 / Λ, η) =
      -8 * partialY (AxisEvaluation.profile window d.coefficients.epsilon F.coefficients.1)
        (4, η) / AxisEvaluation.profile window d.coefficients.epsilon F.coefficients.1 (4, η) := by
    rw [← heq]
    unfold p1 ProfileFamily.f
    rw [F.phi_eq]
  rw [hp1]
  exact hslope

/-- A large axial slope and a small angular profile force `|p₂| > 66` at `X = 4/Λ`: for
`Λ ≥ 1`, `δ > 0` and `f > 0`, if `100 Λ f ≤ δ` and `|n| > δ/2`, then
`(4/Λ) |n| / (√(8/Λ) f) > 66`. -/
theorem second_coordinate_gt {Λ δ f n : ℝ} (hΛ : 1 ≤ Λ) (hδ : 0 < δ) (hf : 0 < f)
    (hsmall : 100 * Λ * f ≤ δ) (hn : δ / 2 < |n|) :
    66 < |(4 / Λ) * n / (Real.sqrt (2 * (4 / Λ)) * f)| := by
  have hΛpos : 0 < Λ := by linarith
  have hX : 0 < 4 / Λ := by positivity
  have hprod : Λ * (4 / Λ) = 4 := by field_simp
  have hXupper : 4 / Λ ≤ 4 := by nlinarith
  have hsqrt : Real.sqrt (2 * (4 / Λ)) ≤ 3 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by linarith⟩
  have hsqrt_pos : 0 < Real.sqrt (2 * (4 / Λ)) := Real.sqrt_pos.mpr (by positivity)
  have hE : 0 < Real.sqrt (2 * (4 / Λ)) * f := mul_pos hsqrt_pos hf
  have hEb : Λ * (Real.sqrt (2 * (4 / Λ)) * f) ≤ 3 * δ / 100 := by
    have h1 : Real.sqrt (2 * (4 / Λ)) * (Λ * f) ≤ 3 * (Λ * f) :=
      mul_le_mul_of_nonneg_right hsqrt (by positivity)
    nlinarith
  have hn' : 2 * δ < Λ * ((4 / Λ) * |n|) := by
    rw [← mul_assoc, hprod]
    linarith
  have hlarge : 66 * (Real.sqrt (2 * (4 / Λ)) * f) < (4 / Λ) * |n| := by
    by_contra hc
    have h1 : Λ * ((4 / Λ) * |n|) ≤ Λ * (66 * (Real.sqrt (2 * (4 / Λ)) * f)) :=
      mul_le_mul_of_nonneg_left (le_of_not_gt hc) hΛpos.le
    nlinarith
  rw [abs_div, abs_mul, abs_of_pos hX, abs_of_pos hE]
  exact (lt_div_iff₀ hE).mpr hlarge

/-- A positive first coordinate `a` and `|b| > 66` give `a + b²/a > 29/10`. -/
theorem coneSize_gt_of_second {a b : ℝ} (ha : 0 < a) (hb : 66 < |b|) :
    29 / 10 < a + b ^ 2 / a := by
  have hb2 : (66 : ℝ) ^ 2 < b ^ 2 := by
    rw [← sq_abs b]
    exact pow_lt_pow_left₀ hb (by norm_num) (by norm_num)
  rw [show a + b ^ 2 / a = (a ^ 2 + b ^ 2) / a by field_simp, lt_div_iff₀ ha]
  nlinarith [sq_nonneg (a - 66)]

/-- **The exit margin `29/10` for entrance profiles at large scale.** Let `0 < h ≤ 1/100`,
`0 < j ≤ 1/20`, and let `E` be an entrance profile of the default library whose scale `Λ ≥ 1` is
beyond the stability scale and beyond the axial scale `1 + 2 jetBound K / δ`, with
`C ≥ entranceNormalization d Λ δ` and cutoff parameters `δ, σ` as in (B.2). Then
`coneSize f U (4/Λ, η) > 29/10` for all `|η| ≤ 1`. These are scale conditions that the existence
proof of the default library imposes on `Λ` (`exists_entranceProfile`). The field
`EntranceProfile.cone_margin` itself has no scale hypothesis.

Why it matters: the default library proves the margin `9/4` above the threshold `2` of the
cone; for this family the room is `9/10` instead of `1/4`. The family is not identified with
the profile that the construction selects.
Proof idea: two cases at each `η`. Where `χ(η) ≥ 99/100` the first cone coordinate exceeds
`29/10` (`p1_gt`). Elsewhere the cutoff condition gives `|Z∗(η)| > δ`, the axial slope exceeds
`δ/2` in absolute value and the swirl is at most `δ/(100 Λ)`, so the second cone coordinate
exceeds `66` in absolute value (`second_coordinate_gt`, `coneSize_gt_of_second`). -/
@[answers perturbation : family]
theorem coneSize_gt {h j σ Λ C δ : ℝ} {P0 : ℝ → ℝ} {d : AnalyticInputs h j σ P0}
    (E : EntranceProfile d Λ C) (hsmall : NaturalAxisRange.Parameters h j) (hσ : 0 < σ)
    (hδ : 0 < δ) (hΛ : 1 ≤ Λ)
    (hscale : AxisReference.stabilityScale d.coefficients.epsilon (profileErrorConstant d) ≤ Λ)
    (hscale' : 1 + 2 * AxisEvaluation.jetBound d.coefficients.epsilon 5 1 0 *
      profileErrorConstant d / δ ≤ Λ)
    (hC : entranceNormalization d Λ δ ≤ C)
    (hcut : ∀ η ∈ Icc (-1 : ℝ) 1, |NaturalAxisData.Z h j P0 η| ≤ δ →
      99 / 100 < NaturalAxisData.chi h j σ η)
    {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1) :
    29 / 10 < coneSize E.profile.family.f E.profile.family.U (4 / Λ, η) := by
  have hΛpos : 0 < Λ := by linarith
  have hCpos : 0 < C :=
    (Real.exp_pos _).trans_le ((entranceNormalization_ge d hΛpos hδ).trans hC)
  -- the exit point `X = 4/Λ` is the point `Y = 4` of the rescaled entrance rectangle
  have hrescale : rescalePoint Λ (4 / Λ, η) = (4, η) := by
    unfold rescalePoint
    congr 1
    field_simp
  have hpoint : rescalePoint Λ (4 / Λ, η) ∈ entranceSet := by
    rw [hrescale]
    exact ⟨by norm_num, hη⟩
  -- the first cone coordinate is positive there
  have hp1 : 0 < p1 E.profile.family.f (4 / Λ, η) :=
    E.slope_positive (4 / Λ, η) hpoint (show (0 : ℝ) < 4 / Λ by positivity)
  by_cases hchi : 99 / 100 ≤ NaturalAxisData.chi h j σ η
  -- where `χ ≥ 99/100`: the first cone coordinate alone exceeds `29/10`
  · have hs := p1_gt E.profile hσ hΛpos hCpos hscale (original_interval_interior hη) hchi
    have hnonneg := div_nonneg
      (sq_nonneg (p2 E.profile.family.f E.profile.family.U (4 / Λ, η))) hp1.le
    unfold coneSize
    linarith
  -- where `χ < 99/100`: the cutoff condition gives `|Z∗| > δ`; then the axial slope is large
  -- and the swirl is small, so the second cone coordinate exceeds `66` in absolute value
  · have hZ : δ < |NaturalAxisData.Z h j P0 η| := by
      by_contra hc
      exact hchi (hcut η hη (le_of_not_gt hc)).le
    have hns : δ / 2 < |ns E.profile.family.U (4 / Λ, η)| := by
      rw [E.profile.U_eq]
      exact ns_separated d.coefficients hsmall (profileErrorConstant_nonneg d) hδ hscale'
        E.profile.coefficients E.profile.norm_error hpoint hZ
    have hf : 0 < E.profile.family.f (4 / Λ, η) :=
      E.profile.family.positive (4 / Λ, η) (entrance_mem_strip hpoint) hpoint.1.1 hpoint.1.2
    have hsmallf : 100 * Λ * E.profile.family.f (4 / Λ, η) ≤ δ := by
      rw [E.profile.f_eq]
      exact angularField_small d hΛpos hδ hC E.profile.coefficients E.profile.norm_ball hpoint
    have hb : 66 < |p2 E.profile.family.f E.profile.family.U (4 / Λ, η)| :=
      second_coordinate_gt hΛ hδ hf hsmallf hns
    exact coneSize_gt_of_second hp1 hb

/-- The existence statement of the default library (`exists_entranceProfile`) with the exit
margin `29/10`: given analytic inputs, `Parameters h j`, a smooth pressure and positive cutoff
parameters `δ, σ` with the cutoff implication, there is `M > 0` such that for all `Λ ≥ M` and
all `C ≥ entranceNormalization d Λ δ` there is an entrance profile whose cone size at
`X = 4/Λ` exceeds `29/10` for all `|η| ≤ 1`. The threshold `M` is existential.

Why it matters: the family of `coneSize_gt` is not empty: for every scale beyond the threshold
and every admissible normalization it has a member.
Proof idea: take the threshold of `exists_entranceProfile`, enlarged to be at least `1`, the
stability scale and the axial scale; the profile that the default library gives then satisfies
the hypotheses of `coneSize_gt`. -/
theorem exists_entranceProfile_margin {h j σ δ : ℝ} {P0 : ℝ → ℝ}
    (d : AnalyticInputs h j σ P0) (hsmall : NaturalAxisRange.Parameters h j)
    (hσ : 0 < σ) (hP0 : ContDiff ℝ ∞ P0) (hδ : 0 < δ)
    (hcut : ∀ η ∈ Icc (-1 : ℝ) 1, |NaturalAxisData.Z h j P0 η| ≤ δ →
      99 / 100 < NaturalAxisData.chi h j σ η) :
    ∃ M : ℝ, 0 < M ∧ ∀ Λ : ℝ, M ≤ Λ → ∀ C : ℝ, entranceNormalization d Λ δ ≤ C →
      ∃ E : EntranceProfile d Λ C, ∀ η ∈ Icc (-1 : ℝ) 1,
        29 / 10 < coneSize E.profile.family.f E.profile.family.U (4 / Λ, η) := by
  obtain ⟨M₀, hM₀, hex⟩ := exists_entranceProfile d hsmall hσ hP0 hδ hcut
  refine ⟨max M₀ (max 1 (max
    (AxisReference.stabilityScale d.coefficients.epsilon (profileErrorConstant d))
    (1 + 2 * AxisEvaluation.jetBound d.coefficients.epsilon 5 1 0 *
      profileErrorConstant d / δ))), lt_of_lt_of_le hM₀ (le_max_left _ _), ?_⟩
  intro Λ hΛ C hC
  have h0 : M₀ ≤ Λ := (le_max_left _ _).trans hΛ
  have ha := (le_max_right _ _).trans hΛ
  have h1 : 1 ≤ Λ := (le_max_left _ _).trans ha
  have hb := (le_max_right _ _).trans ha
  obtain ⟨E⟩ := hex Λ h0 C hC
  exact ⟨E, fun η hη ↦ coneSize_gt E hsmall hσ hδ h1 ((le_max_left _ _).trans hb)
    ((le_max_right _ _).trans hb) hC hcut hη⟩

/-- The same existence statement with the explicit cutoff parameters `σ = j/500` and `δ = j/5`,
for every pressure datum with `PressureData` that is supplied with analytic inputs at
`σ = j/500`: no compactness argument is needed for the cutoff. In full: let `0 < h ≤ 1/100`,
`0 < j ≤ 1/20`, let `P0` satisfy `PressureData` and let `d` be analytic inputs for `P0` at the
cutoff width `j/500`. Then there is `M > 0` such that for every `Λ ≥ M` and every
`C ≥ entranceNormalization d Λ (j/5)` there is an entrance profile over `d` whose cone size at
`X = 4/Λ` exceeds `29/10` for all `|η| ≤ 1`. The threshold `M` is existential.

Why it matters: the margin `29/10` is reached with cutoff parameters that are numbers, where
the default library takes them from an existence statement.
Proof idea: `exists_entranceProfile_margin` with `σ = j/500` and `δ = j/5`; the cutoff
condition is `AxisData.chi_gt_of_abs_Z_le`. -/
@[answers perturbation : family]
theorem exists_entranceProfile_explicit {h j : ℝ} {P0 : ℝ → ℝ}
    (d : AnalyticInputs h j (j / 500) P0) (hsmall : NaturalAxisRange.Parameters h j)
    (pP : NaturalAxisData.PressureData P0) :
    ∃ M : ℝ, 0 < M ∧ ∀ Λ : ℝ, M ≤ Λ → ∀ C : ℝ, entranceNormalization d Λ (j / 5) ≤ C →
      ∃ E : EntranceProfile d Λ C, ∀ η ∈ Icc (-1 : ℝ) 1,
        29 / 10 < coneSize E.profile.family.f E.profile.family.U (4 / Λ, η) :=
  exists_entranceProfile_margin d hsmall (by linarith [hsmall.j_pos]) pP.smooth
    (by linarith [hsmall.j_pos]) fun _ hη hZ ↦ AxisData.chi_gt_of_abs_Z_le hsmall pP hη hZ

/-- The hypotheses are satisfiable for the pressure datum of the outer construction: for
`0 < h ≤ 1/100`, `0 < j ≤ 1/20` and an admissible pressure datum with ideal prefix
`g = B² e^(y/5)`, `a = 1` for `y ≤ 0`, `B ≥ 2`, there are analytic inputs with the cutoff width
`σ = j/500` and a threshold `M > 0` such that for every scale `Λ ≥ M` and every
`C ≥ entranceNormalization d Λ (j/5)` there is an entrance profile with exit margin `29/10`.
These are the hypotheses under which the default library obtains its own analytic inputs. The
inputs here are at the cutoff width `σ = j/500`; no relation to the inputs of the default
library is proved.

Why it matters: the two hypotheses of `exists_entranceProfile_explicit`, a pressure with
`PressureData` and analytic inputs at the width `j/500`, hold together for the kind of pressure
datum that the construction uses. So the family statement is not vacuous.
Proof idea: the lemma `exists_analyticInputs` of the default library gives the inputs at the
width `j/500`, and `NaturalAxisData.pressureData_of_ideal_prefix` gives `PressureData`; then
apply `exists_entranceProfile_explicit`. -/
@[answers perturbation : family]
theorem exists_core {h j : ℝ} (hsmall : NaturalAxisRange.Parameters h j) {g a : ℝ → ℝ}
    {cap B : ℝ} (hp : PressureDatum.Admissible g a cap) (hB : 2 ≤ B)
    (hg : ∀ y ≤ 0, g y = B ^ 2 * Real.exp ((1 / 5 : ℝ) * y)) (ha : ∀ y ≤ 0, a y = 1) :
    ∃ d : AnalyticInputs h j (j / 500) (PressureDatum.pressure g a), ∃ M : ℝ, 0 < M ∧
      ∀ Λ : ℝ, M ≤ Λ → ∀ C : ℝ, entranceNormalization d Λ (j / 5) ≤ C →
        ∃ E : EntranceProfile d Λ C, ∀ η ∈ Icc (-1 : ℝ) 1,
          29 / 10 < coneSize E.profile.family.f E.profile.family.U (4 / Λ, η) := by
  obtain ⟨d⟩ := exists_analyticInputs hsmall (show 0 < j / 500 by linarith [hsmall.j_pos]) hp
  exact ⟨d, exists_entranceProfile_explicit d hsmall
    (NaturalAxisData.pressureData_of_ideal_prefix hp hB hg ha)⟩

end NavierStokes.LeiRen.CoreMargin

end

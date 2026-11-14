/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import NavierStokes.Analysis.Smooth.Families.ParameterIntegral

import NavierStokes.Analysis.Parametric.Rephase
public import NavierStokes.Profiles.Similarity.Profile
public import NavierStokes.Profiles.Heat.HeatedOutgoing
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The renormalized angular moment and physical axial viscosity

Proposition A.7 of the paper replaces the terminal power law by the heat
profile and keeps the renormalized angular moment `∫ (H - Hpow) dX` fixed
pointwise in the angle. This moment is what makes the axial
viscosity term of the physical swirl integrate to zero. The reference power
`C (r^2/2)^(-A)` is not integrable at infinity, but it does not depend on
the physical axial position, so it is subtracted before integration. Local
constancy of the exterior heat carrier then gives compact support for every
axial derivative of the difference, and differentiation under the integral is
justified. The last sections change variables from `r` to `X = r^2/2`, match
the reference normalization with the outgoing schedule, and specialize to the
heated outgoing witness, whose heat region starts at `e^3` times the switch
radius, matching `Xb = e^3 Xtail` in (A.12).

## Main definitions

* `renormalizedMoment`: the moment `∫ r^2 (u(z,r) - reference r) dr`.
* `referencePower`, `heatCarrier`: the reference power and the heat carrier.
* `profileMoment`, `xMoment`: the profile moment in `r` and in `X`.
* `heatThreshold`: the start of the heat region.

## Main results

* `axial_viscosity_moment_zero`: vanishing renormalized moments give a zero
  axial viscosity moment.
* `physical_axial_viscosity_moment_zero`: the same for the physical swirl.
* `physical_axial_viscosity_zero_of_X_profile`: the same for an `X`-profile.
* `heated_nominal_axial_viscosity`: the statement for the heated outgoing witness.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition A.7 and the proof of Lemma 5.2, Step 4: the renormalized moment (5.19).
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokes.RenormalizedHeatMoment

/-! ## Smooth integrals of locally uniformly supported differences -/

/-- The `n`-th derivative of `F` in its first variable, with the second held fixed. -/
noncomputable def parameterJet (F : ℝ × ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv n (fun z ↦ F (z, p.2)) p.1

/-- Parameter jets of smooth functions are continuous. -/
private theorem parameterJet_continuous {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    Continuous (parameterJet F n) := by
  have hj : ContDiff ℝ ∞ (ParametricRephase.parameterJet F n) := by
    simpa only [univ_prod_univ, contDiffOn_univ] using
      ParametricRephase.parameterJet_contDiffOn F univ isOpen_univ hF.contDiffOn n
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) ℝ).symm.continuous.comp hj.continuous

/-- Only the positive integration half-line needs a common support radius. -/
def LocallyUniformSupport (F : ℝ × ℝ → ℝ) : Prop :=
  ∀ z : ℝ, ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧
    ∀ y ∈ Metric.ball z ε, ∀ r : ℝ, B ≤ r → F (y, r) = 0

/-- A smooth function with locally uniform support in `r` has locally dominated parameter
derivatives on the half-line. -/
private theorem supported_locally_dominated {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : LocallyUniformSupport F) :
    SmoothParameterIntegral.LocallyDominatedDeriv (fun z r ↦ F (z, r))
      (volume.restrict (Ioi 0)) := by
  intro n z
  obtain ⟨ε, B, hε, _, hsupport⟩ := hs z
  have hc : IsCompact (Metric.closedBall z (ε / 2) ×ˢ Icc (0 : ℝ) B) :=
    (isCompact_closedBall z (ε / 2)).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (parameterJet_continuous hF n).continuousOn
  let bound : ℝ → ℝ := (Icc (0 : ℝ) B).indicator (fun _ ↦ max C 0)
  have hb : Integrable bound (volume.restrict (Ioi 0)) := by
    have hc : IntegrableOn (fun _ : ℝ ↦ max C 0) (Icc (0 : ℝ) B) :=
        continuous_const.integrableOn_Icc
    exact (hc.integrable_indicator measurableSet_Icc).restrict
  refine ⟨ε / 2, by linarith, bound, hb, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  intro y hy
  by_cases hrB : r ≤ B
  · have hp : r ∈ Icc (0 : ℝ) B := ⟨hr.le, hrB⟩
    rw [show bound r = max C 0 by exact indicator_of_mem hp _]
    exact (hC (y, r) ⟨Metric.ball_subset_closedBall hy, hp⟩).trans (le_max_left _ _)
  · have hy' : y ∈ Metric.ball z ε := Metric.ball_subset_ball (by linarith) hy
    have hz : (fun x ↦ F (x, r)) =ᶠ[𝓝 y] (fun _ ↦ 0) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy'] with x hx
      exact hsupport x hx r (le_of_not_ge hrB)
    have hj : parameterJet F n (y, r) = 0 := by
      simpa only [parameterJet, iteratedDeriv_fun_const_zero] using hz.iteratedDeriv_eq n
    change ‖parameterJet F n (y, r)‖ ≤ bound r
    rw [hj, norm_zero]
    exact indicator_nonneg (fun _ _ ↦ le_max_right C 0) r

private theorem parameterJet_measurable {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (n : ℕ) (z : ℝ) :
    AEStronglyMeasurable (fun r ↦ parameterJet F n (z, r)) (volume.restrict (Ioi 0)) :=
  ((parameterJet_continuous hF n).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

/-- The weighted difference `r^2 (u(z,r) - u(z0,r))` from a fixed axial position `z0`. -/
noncomputable def centered (u : ℝ × ℝ → ℝ) (z0 : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 ^ 2 * (u p - u (z0, p.2))

/-- The renormalized moment `∫ r^2 (u(z,r) - reference r) dr` over the half-line. -/
noncomputable def renormalizedMoment (u : ℝ × ℝ → ℝ) (reference : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ 2 * (u (z, r) - reference r)

/-- A locally common exterior carrier is independent of the axial parameter. -/
def CommonExterior (u : ℝ × ℝ → ℝ) (tail : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧
    ∀ y ∈ Metric.ball z ε, ∀ r : ℝ, B ≤ r → u (y, r) = tail r

/-- If the renormalized moment vanishes at every axial position, the weighted second axial
derivative is integrable with zero integral. The tail is subtracted before integration, and the
differentiated integrand is integrable by local compact support. -/
private theorem axial_viscosity_moment_zero {u : ℝ × ℝ → ℝ} {reference tail : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (he : CommonExterior u tail)
    (hi : ∀ z, IntegrableOn (fun r ↦ r ^ 2 * (u (z, r) - reference r)) (Ioi 0))
    (hm : ∀ z, renormalizedMoment u reference z = 0) (z : ℝ) :
    IntegrableOn (fun r ↦ r ^ 2 * iteratedDeriv 2 (fun y ↦ u (y, r)) z) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), r ^ 2 * iteratedDeriv 2 (fun y ↦ u (y, r)) z) = 0 := by
  have hc : ContDiff ℝ ∞ (centered u 0) :=
    (contDiff_snd.pow 2).mul (hu.sub (hu.comp (contDiff_const.prodMk contDiff_snd)))
  have hs : LocallyUniformSupport (centered u 0) := by
    obtain ⟨ε0, B0, hε0, _, he0⟩ := he 0
    intro z
    obtain ⟨ε, B, hε, hB, hz⟩ := he z
    refine ⟨ε, max B B0, hε, hB.trans_le (le_max_left _ _), fun y hy r hr ↦ ?_⟩
    simp only [centered, hz y hy r ((le_max_left _ _).trans hr),
      he0 0 (Metric.mem_ball_self hε0) r ((le_max_right _ _).trans hr), sub_self, mul_zero]
  have hj : (fun r ↦ parameterJet (centered u 0) 2 (z, r)) =
      fun r ↦ r ^ 2 * iteratedDeriv 2 (fun y ↦ u (y, r)) z := by
    funext r
    have hc : ContDiff ℝ ∞ (fun y ↦ u (y, r)) := hu.comp (contDiff_id.prodMk contDiff_const)
    change iteratedDeriv 2 (fun y ↦ r ^ 2 * (u (y, r) - u (0, r))) z = _
    rw [iteratedDeriv_const_mul _ ((hc.sub contDiff_const).contDiffAt.of_le (by simp))]
    congr 1
    rw [show (fun y ↦ u (y, r) - u (0, r)) = fun y ↦ -u (0, r) + u (y, r) from
      funext fun y ↦ by ring, iteratedDeriv_const_add two_pos]
  obtain ⟨ε, hε, b, hb, hbound⟩ := supported_locally_dominated hc hs 2 z
  refine ⟨?_, ?_⟩
  · rw [← hj]
    exact hb.mono' (parameterJet_measurable hc 2 z)
      (hbound.mono fun r hr ↦ hr z (Metric.mem_ball_self hε))
  have h0 : (fun y ↦ ∫ r in Ioi (0 : ℝ), centered u 0 (y, r)) = fun _ ↦ 0 := by
    funext y
    have hdiff : (fun r ↦ centered u 0 (y, r)) = fun r ↦
        r ^ 2 * (u (y, r) - reference r) - r ^ 2 * (u (0, r) - reference r) := by
      funext r
      unfold centered
      ring
    have hy := hm y
    have h0 := hm 0
    unfold renormalizedMoment at hy h0
    rw [hdiff, integral_sub (hi y) (hi 0), hy, h0, sub_zero]
  have hd : iteratedDeriv 2 (fun y ↦ ∫ r in Ioi (0 : ℝ), centered u 0 (y, r)) z =
      ∫ r in Ioi (0 : ℝ), parameterJet (centered u 0) 2 (z, r) :=
    SmoothParameterIntegral.iteratedDeriv_integral
      (Eventually.of_forall fun r ↦ hc.comp (contDiff_id.prodMk contDiff_const))
      (parameterJet_measurable hc) (supported_locally_dominated hc hs) 2 z
  rw [h0, iteratedDeriv_fun_const_zero, hj] at hd
  exact hd.symm

/-! ## The implicit physical coordinates -/

/-- The exponent `A = 1/2 + h`. -/
@[expose] noncomputable def A (h : ℝ) : ℝ := 1 / 2 + h
/-- The similarity scale `q(τ, z)`. -/
noncomputable def Q (h τ z : ℝ) : ℝ := SimilarityCoordinates.coordinateQ (2 * h) (τ, z)
/-- The similarity angle `η(τ, z)`. -/
noncomputable def eta (h τ z : ℝ) : ℝ := SimilarityCoordinates.coordinateEta (2 * h) (τ, z)

/-- The reference power `C (r^2/2)^(-A)`. -/
noncomputable def referencePower (h C r : ℝ) : ℝ := C * (r ^ 2 / 2) ^ (-A h)

/-- The exterior heat carrier `C` times the radial heat profile of order `1 + h`. -/
noncomputable def heatCarrier (h C τ r : ℝ) : ℝ :=
  C * RadialHeatProfile.radialProfile (1 + h) τ r

private theorem spatialExponent_eq (h : ℝ) : RadialHeatProfile.spatialExponent (1 + h) = -A h := by
  unfold RadialHeatProfile.spatialExponent A
  ring

/-- `F` is the signed radial angular profile, with parameter second. -/
noncomputable def velocity (h τ : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Q h τ p.1 ^ (-A h) * F (p.2 / Real.sqrt (Q h τ p.1), eta h τ p.1)

/-- For `0 < h < 1 / 2` and `τ > 0`, the similarity scale `Q h τ z` is positive. -/
theorem Q_pos {h τ : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hτ : 0 < τ) (z : ℝ) :
    0 < Q h τ z :=
  (SimilarityCoordinates.coordinateQ_spec (by linarith) (by linarith) (p := (τ, z)) hτ).1

private theorem eta_mem {h τ : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hτ : 0 < τ) (z : ℝ) :
    eta h τ z ∈ Ioo (-1 : ℝ) 1 :=
  abs_lt.mp (SimilarityCoordinates.coordinateEta_abs_lt_one
    (by linarith) (by linarith) (p := (τ, z)) hτ)

/-- The identity `1 - η^2 = τ / q`. -/
private theorem diffusion_identity {h τ : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hτ : 0 < τ) (z : ℝ) : 1 - eta h τ z ^ 2 = τ / Q h τ z := by
  have he := SimilarityCoordinates.tau_coordinate_identity
    (by linarith : 0 < 2 * h) (by linarith : 2 * h < 1) (p := (τ, z)) hτ
  apply (eq_div_iff (Q_pos hh hh1 hτ z).ne').mpr
  simpa only [Q, eta, mul_comm] using he.symm

/-- Every interior profile parameter is realized at a physical point with
`q=1`, namely `t=eta^2` and `z=eta`. -/
theorem normalized_coordinates {h e : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (he : e ∈ Ioo (-1 : ℝ) 1) :
    e ^ 2 < 1 ∧ Q h (1 - e ^ 2) e = 1 ∧ eta h (1 - e ^ 2) e = e := by
  have hτ : 0 < 1 - e ^ 2 := by
    have hp := mul_pos (show 0 < 1 - e by linarith [he.2])
      (show 0 < 1 + e by linarith [he.1])
    nlinarith
  have hq : Q h (1 - e ^ 2) e = 1 :=
    (SimilarityCoordinates.eq_coordinateQ (by linarith : 0 < 2 * h)
      (by linarith : 2 * h < 1) (p := (1 - e ^ 2, e)) hτ zero_lt_one
      (by simp [SimilarityCoordinates.forwardScalar])).symm
  refine ⟨by linarith, hq, ?_⟩
  change e / Q h (1 - e ^ 2) e ^ ((1 - 2 * h) / 2) = e
  rw [hq, Real.one_rpow, div_one]

/-- The similarity scale is smooth in `z`. -/
private theorem Q_contDiff {h τ : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hτ : 0 < τ) :
    ContDiff ℝ ∞ (Q h τ) :=
  contDiff_iff_contDiffAt.mpr fun z ↦ (SimilarityCoordinates.coordinateQ_smooth
      (by linarith) (by linarith)
    (p := (τ, z)) hτ).comp z (contDiffAt_const.prodMk contDiffAt_id)

/-- The similarity angle is smooth in `z`. -/
private theorem eta_contDiff {h τ : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hτ : 0 < τ) :
    ContDiff ℝ ∞ (eta h τ) :=
  contDiff_iff_contDiffAt.mpr fun z ↦ (SimilarityCoordinates.coordinateEta_smooth
      (by linarith) (by linarith)
    (p := (τ, z)) hτ).comp z (contDiffAt_const.prodMk contDiffAt_id)

/-- The physical swirl is smooth in `(z, r)`. -/
private theorem velocity_contDiff {h τ : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hτ : 0 < τ)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Ioo (-1 : ℝ) 1)) :
    ContDiff ℝ ∞ (velocity h τ F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have hq := ((Q_contDiff hh hh1 hτ).comp contDiff_fst).contDiffAt (x := p)
  have hη := ((eta_contDiff hh hh1 hτ).comp contDiff_fst).contDiffAt (x := p)
  have hR : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ p.2 / Real.sqrt (Q h τ p.1)) p :=
    contDiffAt_snd.div (hq.sqrt (Q_pos hh hh1 hτ p.1).ne')
      (Real.sqrt_pos.mpr (Q_pos hh hh1 hτ p.1)).ne'
  exact (hq.rpow_const_of_ne (Q_pos hh hh1 hτ p.1).ne').mul
    ((hF.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ _, eta_mem hh hh1 hτ p.1⟩)).comp p (hR.prodMk hη))

/-- The heat carrier is invariant under the self-similar scaling with rescaled time. -/
private theorem heatCarrier_scaling (h C : ℝ) {q τ ν r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hν : ν = τ / q) :
    q ^ (-A h) * heatCarrier h C ν (r / Real.sqrt q) = heatCarrier h C τ r := by
  have hp : (r / Real.sqrt q) ^ 2 / 2 = (r ^ 2 / 2) / q := by grind
  have hs : 0 < r ^ 2 / 2 := by positivity
  simp only [heatCarrier, RadialHeatProfile.radialProfile,
    RadialHeatProfile.spatialProfile, spatialExponent_eq, hp, hν,
    ParametricHeatTail.heat_ratio_physical hq hs]
  rw [Real.div_rpow hs.le hq.le]
  field_simp [(Real.rpow_pos_of_pos hq (-A h)).ne']

/-- A profile equal to the heat carrier for `R ≥ B` gives a physical swirl with a
common exterior. -/
private theorem velocity_commonExterior {h τ C B : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hτ : 0 < τ) (hB : 0 < B)
    {F : ℝ × ℝ → ℝ}
    (he : ∀ eta ∈ Ioo (-1 : ℝ) 1, ∀ R : ℝ, B ≤ R →
      F (R, eta) = heatCarrier h C (1 - eta ^ 2) R) :
    CommonExterior (velocity h τ F) (heatCarrier h C τ) := by
  intro z
  let Bz := B * Real.sqrt (Q h τ z) + 1
  have hBz : 0 < Bz := by dsimp [Bz]; positivity
  have hc : Continuous (fun y ↦ B * Real.sqrt (Q h τ y)) :=
    continuous_const.mul (Real.continuous_sqrt.comp (Q_contDiff hh hh1 hτ).continuous)
  have hev : ∀ᶠ y in 𝓝 z, B * Real.sqrt (Q h τ y) < Bz :=
    hc.continuousAt.eventually (gt_mem_nhds (by dsimp [Bz]; linarith))
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨ε, Bz, hε, hBz, ?_⟩
  intro y hy r hr
  have hq := Q_pos hh hh1 hτ y
  have hR : B ≤ r / Real.sqrt (Q h τ y) := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hq)).mpr
    exact (hεs hy).le.trans hr
  rw [velocity, he _ (eta_mem hh hh1 hτ y) _ hR]
  exact heatCarrier_scaling h C hq (hBz.trans_le hr) (diffusion_identity hh hh1 hτ y)

/-- The weighted profile difference `r^2 (F(r, η) - referencePower r)`. -/
noncomputable def radialDifference (h C : ℝ) (F : ℝ × ℝ → ℝ) (eta r : ℝ) : ℝ :=
  r ^ 2 * (F (r, eta) - referencePower h C r)

/-- The renormalized angular moment of the profile at angle `η`. -/
noncomputable def profileMoment (h C : ℝ) (F : ℝ × ℝ → ℝ) (eta : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), radialDifference h C F eta r

/-- The physical weighted difference is a rescaled profile difference. -/
private theorem physical_difference_scaling {h τ : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hτ : 0 < τ) (C : ℝ) (F : ℝ × ℝ → ℝ) (z r : ℝ) :
    r ^ 2 * (velocity h τ F (z, r) - referencePower h C r) =
      (Q h τ z * Q h τ z ^ (-A h)) *
        radialDifference h C F (eta h τ z) (r / Real.sqrt (Q h τ z)) := by
  have hq := Q_pos hh hh1 hτ z
  have hs : Q h τ z ^ (-A h) * referencePower h C (r / Real.sqrt (Q h τ z)) =
      referencePower h C r := by
    rw [referencePower, referencePower, div_pow, Real.sq_sqrt hq.le,
      show r ^ 2 / Q h τ z / 2 = (r ^ 2 / 2) / Q h τ z by ring, Real.div_rpow (by positivity) hq.le]
    field_simp [(Real.rpow_pos_of_pos hq (-A h)).ne']
  rw [← hs]
  simp only [velocity, radialDifference, div_pow, Real.sq_sqrt hq.le]
  field_simp [hq.ne']

/-- Integrability of the profile differences gives integrability of the physical difference. -/
private theorem profileMoment_integrable_physical {h τ C : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hτ : 0 < τ) {F : ℝ × ℝ → ℝ}
    (hi : ∀ eta ∈ Ioo (-1 : ℝ) 1, IntegrableOn (radialDifference h C F eta) (Ioi 0))
    (z : ℝ) :
    IntegrableOn (fun r ↦ r ^ 2 * (velocity h τ F (z, r) - referencePower h C r)) (Ioi 0) := by
  have hq := Q_pos hh hh1 hτ z
  have hc : IntegrableOn (fun r ↦ radialDifference h C F (eta h τ z)
      (r / Real.sqrt (Q h τ z))) (Ioi 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using
      (integrableOn_Ioi_comp_mul_right_iff (radialDifference h C F (eta h τ z)) 0
        (inv_pos.mpr (Real.sqrt_pos.mpr hq))).mpr
        (by simpa only [zero_mul] using hi _ (eta_mem hh hh1 hτ z))
  apply (hc.const_mul (Q h τ z * Q h τ z ^ (-A h))).congr
  filter_upwards with r
  exact (physical_difference_scaling hh hh1 hτ C F z r).symm

/-- The physical renormalized moment is `q^(1-h)` times the profile moment at `η`. -/
private theorem physical_moment_scaling {h τ : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hτ : 0 < τ) (C : ℝ) (F : ℝ × ℝ → ℝ) (z : ℝ) :
    renormalizedMoment (velocity h τ F) (referencePower h C) z =
      Q h τ z ^ (1 - h) * profileMoment h C F (eta h τ z) := by
  have hq := Q_pos hh hh1 hτ z
  have he : (fun r ↦ r ^ 2 * (velocity h τ F (z, r) - referencePower h C r)) =
      (fun r ↦ (Q h τ z * Q h τ z ^ (-A h)) *
        radialDifference h C F (eta h τ z) (r / Real.sqrt (Q h τ z))) :=
    funext (physical_difference_scaling hh hh1 hτ C F z)
  rw [renormalizedMoment, he, integral_const_mul]
  have hscale := integral_comp_mul_right_Ioi (radialDifference h C F (eta h τ z)) 0
    (inv_pos.mpr (Real.sqrt_pos.mpr hq))
  simp only [inv_inv, smul_eq_mul, ← div_eq_mul_inv, zero_div] at hscale
  rw [hscale]
  have hp : Q h τ z * Q h τ z ^ (-A h) * Real.sqrt (Q h τ z) = Q h τ z ^ (1 - h) := by
    calc
      _ = Q h τ z ^ (1 : ℝ) * Q h τ z ^ (-A h) * Q h τ z ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = Q h τ z ^ ((1 + -A h) + 1 / 2) := by rw [Real.rpow_add hq, Real.rpow_add hq]
      _ = _ := by congr 1; unfold A; ring
  rw [← mul_assoc, hp]
  rfl

/-! ## Integrability at the axis and at infinity -/

/-- `r^2` times the reference power is `C 2^A r^(1-2h)` for `r > 0`. -/
private theorem weighted_referencePower (h C : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * referencePower h C r = C * (2 : ℝ) ^ A h * r ^ (1 - 2 * h) := by
  unfold referencePower
  rw [Real.div_rpow (sq_nonneg r) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    div_inv_eq_mul, ← Real.rpow_natCast_mul hr.le]
  calc
    _ = C * (2 : ℝ) ^ A h * (r ^ (2 : ℝ) * r ^ ((2 : ℕ) * -A h)) := by cas
    _ = _ := by
      rw [← Real.rpow_add hr]
      congr 2
      unfold A
      norm_num
      ring

/-- The weighted heat carrier minus reference power decays like `r^(-1-2h)`. -/
private theorem weighted_heat_difference_bound {h ν r : ℝ} (hh : 0 < h) (hν : ν ∈ Icc (0 : ℝ) 1)
    (hr : 0 < r) (C : ℝ) :
    |r ^ 2 * (heatCarrier h C ν r - referencePower h C r)| ≤
      (4 * |C| * (2 : ℝ) ^ A h * h * (1 + h)) * r ^ (-1 - 2 * h) := by
  have hν0 : 0 ≤ ν := hν.1
  have hz : 0 ≤ 2 * ν / (r ^ 2 / 2) := by positivity
  have hH := RadialHeatProfile.profile_h_sub_one_bound hh hz
  have he : r ^ 2 * (heatCarrier h C ν r - referencePower h C r) =
      (r ^ 2 * referencePower h C r) *
        (RadialHeatProfile.profile (1 + h) (2 * ν / (r ^ 2 / 2)) - 1) := by
    simp only [heatCarrier, RadialHeatProfile.radialProfile,
      RadialHeatProfile.spatialProfile, spatialExponent_eq, referencePower]
    ring
  rw [he, weighted_referencePower h C hr, abs_mul, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _),
    abs_of_pos (Real.rpow_pos_of_pos hr _)]
  calc
    _ ≤ |C| * (2 : ℝ) ^ A h * r ^ (1 - 2 * h) *
        (h * (1 + h) * (2 * ν / (r ^ 2 / 2))) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    _ ≤ |C| * (2 : ℝ) ^ A h * r ^ (1 - 2 * h) *
        (h * (1 + h) * (2 * 1 / (r ^ 2 / 2))) := by gcongr; exact hν.2
    _ = (4 * |C| * (2 : ℝ) ^ A h * h * (1 + h)) * (r ^ (1 - 2 * h) / r ^ 2) := by ring
    _ = _ := by
      rw [← Real.rpow_two, ← Real.rpow_sub hr]
      congr 2
      ring

/-- The profile difference is integrable on the half-line when the profile is the heat carrier
beyond `B`. -/
private theorem radialDifference_integrable {h C B : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hB : 0 < B) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Ioo (-1 : ℝ) 1))
    (he : ∀ eta ∈ Ioo (-1 : ℝ) 1, ∀ R : ℝ, B ≤ R →
      F (R, eta) = heatCarrier h C (1 - eta ^ 2) R)
    {eta : ℝ} (hη : eta ∈ Ioo (-1 : ℝ) 1) :
    IntegrableOn (radialDifference h C F eta) (Ioi 0) := by
  have hν : 1 - eta ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ParametricHeatTail.diffusion_mem ⟨hη.1.le, hη.2.le⟩
  have hf : Continuous (fun r ↦ F (r, eta)) :=
    hF.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ ↦ ⟨mem_univ _, hη⟩)
  have hcont : ContinuousOn (radialDifference h C F eta) (Ioi B) := by
    intro r hr
    have hrp : 0 < r := hB.trans hr
    have hp : ContinuousAt (referencePower h C) r :=
      continuousAt_const.mul (((continuousAt_id.pow 2).div_const 2).rpow_const
        (Or.inl (by positivity : r ^ 2 / 2 ≠ 0)))
    exact ((continuousAt_id.pow 2).mul (hf.continuousAt.sub hp)).continuousWithinAt
  have hnear : IntegrableOn (radialDifference h C F eta) (Icc 0 B) := by
    have hp : ContinuousOn (fun r : ℝ ↦ C * (2 : ℝ) ^ A h * r ^ (1 - 2 * h)) (Icc 0 B) :=
      continuousOn_const.mul (continuousOn_id.rpow_const (fun _ _ ↦ Or.inr (by linarith)))
    apply ((((continuous_id.pow 2).mul hf).continuousOn.sub hp).integrableOn_Icc).congr_fun _
      measurableSet_Icc
    intro r hr
    change r ^ 2 * F (r, eta) - C * (2 : ℝ) ^ A h * r ^ (1 - 2 * h) = _
    unfold radialDifference
    rcases hr.1.eq_or_lt with rfl | hr0
    · simp [referencePower, Real.zero_rpow (by linarith : 1 - 2 * h ≠ 0)]
    · rw [mul_sub, weighted_referencePower h C hr0]
  have hout : IntegrableOn (radialDifference h C F eta) (Ioi B) := by
    apply ((integrableOn_Ioi_rpow_of_lt (a := -1 - 2 * h) (by linarith) hB).const_mul
      (4 * |C| * (2 : ℝ) ^ A h * h * (1 + h))).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, radialDifference, he eta hη r hr.le]
    exact weighted_heat_difference_bound hh hν (hB.trans hr) C
  apply (hnear.union hout).mono_set
  intro r hr
  by_cases hb : r ≤ B
  · exact Or.inl ⟨hr.le, hb⟩
  · exact Or.inr (lt_of_not_ge hb)

/-- Vanishing profile moments make the axial viscosity moment of the physical swirl vanish. -/
private theorem physical_axial_viscosity_moment_zero {h τ C B : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hτ : 0 < τ) (hB : 0 < B)
    {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Ioo (-1 : ℝ) 1))
    (he : ∀ eta ∈ Ioo (-1 : ℝ) 1, ∀ R : ℝ, B ≤ R →
      F (R, eta) = heatCarrier h C (1 - eta ^ 2) R)
    (hm : ∀ eta ∈ Ioo (-1 : ℝ) 1, profileMoment h C F eta = 0) (z : ℝ) :
    IntegrableOn (fun r ↦ r ^ 2 * iteratedDeriv 2 (fun y ↦ velocity h τ F (y, r)) z) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), r ^ 2 * iteratedDeriv 2 (fun y ↦ velocity h τ F (y, r)) z) = 0 := by
  apply axial_viscosity_moment_zero (reference := referencePower h C)
    (velocity_contDiff hh hh1 hτ hF) (velocity_commonExterior hh hh1 hτ hB he)
  · exact profileMoment_integrable_physical hh hh1 hτ
      (fun eta hη ↦ radialDifference_integrable hh hh1 hB hF he hη)
  · intro y
    rw [physical_moment_scaling hh hh1 hτ C F y, hm _ (eta_mem hh hh1 hτ y), mul_zero]

/-! ## The nominal `X`-moment and the physical velocity -/

/-- The renormalized angular moment in the variable `X`, with reference `C X^(-A)`. -/
noncomputable def xMoment (h C : ℝ) (E : ℝ × ℝ → ℝ) (eta : ℝ) : ℝ :=
  ∫ X in Ioi (0 : ℝ), Real.sqrt (2 * X) * (E (X, eta) - C * X ^ (-A h))

/-- The radial and `X` moments agree when `F(R, η) = E(R^2/2, η)`. -/
private theorem profileMoment_eq_xMoment (h C : ℝ) {F E : ℝ × ℝ → ℝ}
    (hFE : ∀ R : ℝ, 0 < R → ∀ eta ∈ Ioo (-1 : ℝ) 1,
      F (R, eta) = E (R ^ 2 / 2, eta)) {eta : ℝ} (hη : eta ∈ Ioo (-1 : ℝ) 1) :
    profileMoment h C F eta = xMoment h C E eta := by
  have hc := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r (_ : r ∈ Ioi (0 : ℝ)) ↦ (RadialHeatProfile.radiusSquared_hasDerivAt r).hasDerivWithinAt)
    (fun r hr s hs h ↦ (sq_eq_sq₀ hr.le hs.le).mp (by dsimp only at h; linarith))
    (fun X ↦ Real.sqrt (2 * X) * (E (X, eta) - C * X ^ (-A h)))
  have hi : (fun r : ℝ ↦ r ^ 2 / 2) '' Ioi 0 = Ioi 0 := by
    ext X
    refine ⟨fun ⟨r, hr, hX⟩ ↦ hX ▸ show 0 < r ^ 2 / 2 from by positivity [hr.out], fun hX ↦ ?_⟩
    refine ⟨Real.sqrt (2 * X), Real.sqrt_pos.mpr (mul_pos two_pos hX), ?_⟩
    dsimp only
    rw [Real.sq_sqrt (mul_nonneg zero_le_two hX.le)]
    ring
  rw [hi] at hc
  rw [profileMoment, xMoment, hc]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [abs_of_pos hr, smul_eq_mul, show 2 * (r ^ 2 / 2) = r ^ 2 by ring, Real.sqrt_sq hr.le,
    radialDifference, referencePower, hFE r hr eta hη]
  ring

/-- The physical swirl built from an `X`-profile `E`. -/
noncomputable def profileVelocity (h τ : ℝ) (E : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Q h τ p.1 ^ (-A h) * E (p.2 ^ 2 / (2 * Q h τ p.1), eta h τ p.1)

/-- The physical swirl at time `t`, with `τ = 1 - t`. -/
noncomputable def uTheta (h : ℝ) (E : ℝ × ℝ → ℝ) (t r z : ℝ) : ℝ :=
  profileVelocity h (1 - t) E (z, r)

/-- A heat exterior in `X` beyond `T` gives a heat exterior in `R` beyond `√(2T)`. -/
private theorem radial_exterior_of_X_exterior {h C T : ℝ} (hT : 0 < T) {F E : ℝ × ℝ → ℝ}
    (hFE : ∀ R : ℝ, 0 < R → ∀ eta ∈ Ioo (-1 : ℝ) 1,
      F (R, eta) = E (R ^ 2 / 2, eta))
    (he : ∀ eta ∈ Ioo (-1 : ℝ) 1, ∀ X : ℝ, T ≤ X →
      E (X, eta) = C * X ^ (-A h) *
        RadialHeatProfile.profile (1 + h) (2 * (1 - eta ^ 2) / X)) :
    ∀ eta ∈ Ioo (-1 : ℝ) 1, ∀ R : ℝ, Real.sqrt (2 * T) ≤ R →
      F (R, eta) = heatCarrier h C (1 - eta ^ 2) R := by
  intro eta hη R hR
  have hRp : 0 < R := (Real.sqrt_pos.mpr (mul_pos (by norm_num) hT)).trans_le hR
  have hXT : T ≤ R ^ 2 / 2 := by
    have hs := Real.sq_sqrt (show 0 ≤ 2 * T from mul_nonneg (by norm_num) hT.le)
    have hsq := sq_le_sq₀ (Real.sqrt_nonneg (2 * T)) hRp.le
    nlinarith [(hsq.mpr hR)]
  rw [hFE R hRp eta hη, he eta hη _ hXT]
  simp only [heatCarrier, RadialHeatProfile.radialProfile,
      RadialHeatProfile.spatialProfile, spatialExponent_eq]
  ring

/-- The only hypothesis involving an integral is the renormalized moment itself;
its differentiated moment is derived. -/
private theorem physical_axial_viscosity_zero_of_X_profile {h τ C T : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hτ : 0 < τ) (hT : 0 < T)
    {F E : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Ioo (-1 : ℝ) 1))
    (hFE : ∀ R : ℝ, 0 < R → ∀ eta ∈ Ioo (-1 : ℝ) 1,
      F (R, eta) = E (R ^ 2 / 2, eta))
    (he : ∀ eta ∈ Ioo (-1 : ℝ) 1, ∀ X : ℝ, T ≤ X →
      E (X, eta) = C * X ^ (-A h) *
        RadialHeatProfile.profile (1 + h) (2 * (1 - eta ^ 2) / X))
    (hm : ∀ eta ∈ Ioo (-1 : ℝ) 1, xMoment h C E eta = 0) (z : ℝ) :
    IntegrableOn (fun r ↦ r ^ 2 * iteratedDeriv 2 (fun y ↦ profileVelocity h τ E (y, r)) z)
        (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), r ^ 2 * iteratedDeriv 2 (fun y ↦ profileVelocity h τ E (y, r)) z) =
          0 := by
  have hrad := radial_exterior_of_X_exterior hT hFE he
  have hmF : ∀ eta ∈ Ioo (-1 : ℝ) 1, profileMoment h C F eta = 0 := by
    intro eta hη
    rw [profileMoment_eq_xMoment h C hFE hη, hm eta hη]
  obtain ⟨hi, hz⟩ := physical_axial_viscosity_moment_zero hh hh1 hτ
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) hT)) hF hrad hmF z
  have hfg : (fun r ↦ r ^ 2 * iteratedDeriv 2 (fun y ↦ velocity h τ F (y, r)) z) =ᵐ[
      volume.restrict (Ioi 0)]
      (fun r ↦ r ^ 2 * iteratedDeriv 2 (fun y ↦ profileVelocity h τ E (y, r)) z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hf : (fun y ↦ velocity h τ F (y, r)) = fun y ↦ profileVelocity h τ E (y, r) := by
      funext z
      have hq := Q_pos hh hh1 hτ z
      rw [velocity, hFE _ (div_pos hr (Real.sqrt_pos.mpr hq)) _ (eta_mem hh hh1 hτ z), div_pow,
        Real.sq_sqrt hq.le, div_div, mul_comm (Q h τ z)]
      rfl
    rw [hf]
  exact ⟨hi.congr hfg, (integral_congr_ae hfg).symm.trans hz⟩

/-- The swirl is the similarity pullback of `E` with exponent `-A`. -/
theorem uTheta_eq_similarity_pullback (h : ℝ) (E : ℝ × ℝ → ℝ) (t r z : ℝ) :
    uTheta h E t r z = SimilarityProfile.pullback h (-A h) E (t, (r ^ 2 / 2, z)) := by
  unfold uTheta profileVelocity SimilarityProfile.pullback SimilarityProfile.inner
    SimilarityProfile.X SimilarityProfile.q SimilarityProfile.eta Q eta
  have he : r ^ 2 / (2 * SimilarityCoordinates.coordinateQ (2 * h) (1 - t, z)) =
      (r ^ 2 / 2) / SimilarityCoordinates.coordinateQ (2 * h) (1 - t, z) := by ring
  rw [he]

/-! ## The reference normalization of the constructed outgoing schedule -/

/-- The power-law amplitude `c∞ XR^A` of the outgoing profile. -/
noncomputable def outgoingPowerAmplitude (P : OutgoingProfile.Profile) (XR : ℝ) : ℝ :=
  OutgoingTail.powerConstant P.data * XR ^ A P.data.h

/-- The outgoing power law in terms of the power amplitude. -/
theorem outgoing_powerH (P : OutgoingProfile.Profile) {XR X : ℝ}
    (hXR : 0 < XR) (hX : 0 < X) :
    OutgoingDilation.powerH P XR X =
      Real.sqrt (2 * X) * (outgoingPowerAmplitude P XR * X ^ (-A P.data.h)) := by
  rw [OutgoingDilation.powerH, OutgoingDilation.powerE_coefficient P XR X hXR hX]
  rfl

/-- The start of the heat region, `e^3` times the switch radius, matching `Xb = e^3 Xtail`
in (A.12). -/
@[expose] noncomputable def heatThreshold (P : OutgoingProfile.Profile) (XR : ℝ) : ℝ :=
  OutgoingDilation.switchRadius P XR * Real.exp 3

private theorem heatThreshold_pos (P : OutgoingProfile.Profile) {XR : ℝ} (hXR : 0 < XR) :
    0 < heatThreshold P XR :=
  mul_pos (OutgoingDilation.switchRadius_pos P XR hXR) (Real.exp_pos _)

/-- Beyond the heat threshold the heated profile is the power amplitude times the heat profile. -/
theorem heated_exterior (P : OutgoingProfile.Profile) {XR : ℝ} (hXR : 0 < XR)
    (c : ℝ → TerminalCompensation.Coeff) (eta : ℝ) {X : ℝ} (hX : heatThreshold P XR ≤ X) :
    HeatedOutgoing.E P XR c (X, eta) =
      outgoingPowerAmplitude P XR * X ^ (-A P.data.h) *
        RadialHeatProfile.profile (1 + P.data.h) (2 * (1 - eta ^ 2) / X) := by
  have hK := OutgoingDilation.switchRadius_pos P XR hXR
  have hXp := (heatThreshold_pos P hXR).trans_le hX
  have hdiv : Real.exp 3 ≤ X / OutgoingDilation.switchRadius P XR := by
    apply (le_div_iff₀ hK).mpr
    simpa only [heatThreshold, mul_comm] using hX
  have hlog : 3 ≤ Real.log (X / OutgoingDilation.switchRadius P XR) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 3) hdiv
  have he := HeatedOutgoing.E_eventual_heat P XR c eta X hXR hXp (by linarith)
  have ha : OutgoingDilation.carrierAmplitude P *
      OutgoingDilation.switchRadius P XR ^ HeatTailEdit.exponent P.data.h =
        outgoingPowerAmplitude P XR := by
    change (OutgoingTail.powerConstant P.data * Real.exp
        (-A P.data.h * HeatTailEdit.switchStart P.data)) *
        (XR * Real.exp (HeatTailEdit.switchStart P.data)) ^ A P.data.h =
      OutgoingTail.powerConstant P.data * XR ^ A P.data.h
    rw [Real.mul_rpow hXR.le (Real.exp_pos _).le, ← Real.exp_mul, neg_mul, Real.exp_neg,
      mul_comm (HeatTailEdit.switchStart _)]
    field_simp
  rw [ha] at he
  rw [he]
  simp only [RadialHeatProfile.spatialProfile, spatialExponent_eq, ParametricHeatTail.diffusion]
  ring

/-- Specialization to the heated and compensated outgoing witness.
The remaining upstream conditions are precisely the nominal axis gluing and
its original reset moment, not an axial-viscosity moment or derivative bound. -/
theorem heated_nominal_axial_viscosity (P : OutgoingProfile.Profile)
    {XR cost t : ℝ} (w : HeatedOutgoing.CompensationWitness P XR cost)
    (hh1 : P.data.h < 1 / 2) (ht : t < 1) (L : ℝ)
    {F E : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Ioo (-1 : ℝ) 1))
    (hFE : ∀ R : ℝ, 0 < R → ∀ eta ∈ Ioo (-1 : ℝ) 1,
      F (R, eta) = E (R ^ 2 / 2, eta))
    (hmatch : ∀ eta ∈ Ioo (-1 : ℝ) 1, ∀ X : ℝ, L ≤ X →
      E (X, eta) = HeatedOutgoing.E P XR w.coefficients (X, eta))
    (hreset : ∀ eta ∈ Ioo (-1 : ℝ) 1,
      (∫ X in Ioi (0 : ℝ), Real.sqrt (2 * X) * E (X, eta) - OutgoingDilation.powerH P XR X) =
      ∫ X in Ioi (0 : ℝ), HeatedOutgoing.H P XR w.coefficients (X, eta) -
        OutgoingDilation.powerH P XR X) (z : ℝ) :
    IntegrableOn (fun r ↦ r ^ 2 * deriv (deriv (uTheta P.data.h E t r)) z) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), r ^ 2 * deriv (deriv (uTheta P.data.h E t r)) z) = 0 := by
  let T := max L (heatThreshold P XR)
  have hT : 0 < T := (heatThreshold_pos P w.radius_pos).trans_le (le_max_right _ _)
  have he : ∀ eta ∈ Ioo (-1 : ℝ) 1, ∀ X : ℝ, T ≤ X →
      E (X, eta) = outgoingPowerAmplitude P XR * X ^ (-A P.data.h) *
        RadialHeatProfile.profile (1 + P.data.h) (2 * (1 - eta ^ 2) / X) := by
    intro eta hη X hX
    rw [hmatch eta hη X ((le_max_left _ _).trans hX)]
    exact heated_exterior P w.radius_pos w.coefficients eta ((le_max_right _ _).trans hX)
  have hm : ∀ eta ∈ Ioo (-1 : ℝ) 1, xMoment P.data.h (outgoingPowerAmplitude P XR) E eta = 0 := by
    intro eta hη
    have hx : xMoment P.data.h (outgoingPowerAmplitude P XR) E eta =
        ∫ X in Ioi (0 : ℝ), Real.sqrt (2 * X) * E (X, eta) - OutgoingDilation.powerH P XR X :=
      setIntegral_congr_fun measurableSet_Ioi fun X hX ↦ by
        rw [outgoing_powerH P w.radius_pos hX]
        ring
    rw [hx, hreset eta hη]
    exact w.renormalized_zero eta ⟨hη.1.le, hη.2.le⟩
  unfold uTheta
  simpa only [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_zero] using
    physical_axial_viscosity_zero_of_X_profile P.data.h_pos hh1 (sub_pos.mpr ht)
      hT hF hFE he hm z

end NavierStokes.RenormalizedHeatMoment

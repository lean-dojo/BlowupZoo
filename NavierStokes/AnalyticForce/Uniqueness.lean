/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.R3.Comparison.FiniteEnergyComparison
import NavierStokes.R3.Scaling.Viscosity
import Questions.NavierStokes

/-!
# Whole-space comparison with a bounded reference flow without compact support

## Motivation

Do the residual and the initial velocity determine the velocity of a smooth flow of uniformly
bounded energy when the reference flow has no compact support in space (question `force`, Hou's
second question, "Where does the blowup need the force, and can the force be removed?",
thought experiment `relax`, option "no compact support of velocity and pressure"; it is needed
for question `analytic`, Hou's third question, thought experiment `analytic-force`)? Lemma 10.5
of the paper of Theorem 1.1 says: at viscosity one and for `T < 1`, a smooth solution on
`[0, T] × ℝ³` with the force of Theorem 1.1, zero initial velocity and uniformly bounded energy
agrees with the flow of Theorem 1.1, whose velocity has compact support in space. The library
has it as `NavierStokesR3.WholeSpaceUniqueness.classical_uniqueness_on_Icc`, with one compact
set that contains the supports of the reference velocity. This file proves the comparison for a
reference flow without any support condition: on `[0, T] × ℝ³` the reference velocity is smooth,
divergence free, of uniformly bounded energy, bounded, and has a bounded spatial gradient.

## The idea

The competitor is as in Lemma 10.5: a smooth solution with the same residual and the same
initial velocity, of uniformly bounded energy, with no other condition.

The library proof uses the compact support of the reference velocity `u` in four places. Three of
them are bounds: for the energy and for the spatial gradient, which are hypotheses here, and for
the `L³` norm, which follows here from the energy bound and the bound for `u`. The fourth place
is the transport flux `∫ ‖w‖² Dχ_R[v]` through the cutoff `χ_R`, where `w = u - v`: the paper
takes `χ_R` equal to one near the support of `u`. Here `v = u - w`. The part with `w` is the
estimate of the library (`NavierStokesR3.LocalizedFluxEstimates.transport_flux_bound` for the
pair `(0, v - u)`). The part with `u` is at most `8 (C₁ / R) sup ‖u‖ ‖w‖₂²`, of the same order
`R⁻¹` as the other error terms of the Gronwall estimate.

The statement at viscosity `ν` follows from viscosity one with the dilation (10.22) of the
paper, read backwards.

## Main results

* **all** `NavierStokes.AnalyticForce.uniqueness_on_Icc`: for `ν > 0` and `T > 0`, two smooth
  flows on `[0, T] × ℝ³` with the same residual at viscosity `ν`, divergence free, of uniformly
  bounded energy, with the same velocity at time zero, have the same velocity on `[0, T] × ℝ³`
  if the first one is bounded with bounded spatial gradient.

## Relations

* Generalizes `NavierStokesR3.WholeSpaceUniqueness.classical_uniqueness_on_Icc` (Lemma 10.5):
  that theorem is the statement at viscosity one with a compact set that contains the supports
  of the reference velocity `u`. Here the viscosity is any `ν > 0`, and three bounds on `u` take
  the place of the compact set: the energy bound, the bound for `u` and the bound for its
  spatial gradient. The link is checked in Lean: `NavierStokes.AnalyticForce.Relations` proves
  the comparison for a reference flow with compact support, the statement of
  `NavierStokesR3.Reduction.eq_on_Icc`, again from `uniqueness_on_Icc` (with `recovers`).
* The private theorem `eq_of_flux_bound` repeats the proof of
  `NavierStokesR3.WholeSpaceComparisonClosure.eq_of_pressure_flux_bound` with one more
  transport term. The library theorem asks the identity
  `fderiv ℝ (weight R) x (u (t, x)) = 0`, which is not available without compact support; here
  a bound for `u` takes its place.
* Uses unchanged, of the older library: the transport estimate
  `NavierStokesR3.LocalizedFluxEstimates.transport_flux_bound`, the pressure flux bound
  `NavierStokesR3.PressureFlux.exists_uniform_pressure_flux_bound`, the localized energy balance
  `NavierStokesR3.LocalizedDifferenceEnergy.difference_energy_balance`,
  `NavierStokesR3.ComparisonRateBound.exists_uniform_rate_bound` and
  `NavierStokesR3.WholeSpaceEnergyLimit.eq_zero_of_weighted_rate_bound`.
* For the viscosity: `rescale`, `rescale_residual`, `rescale_divergence` of
  `NavierStokesR3.ViscosityScaling`, `UniformFiniteEnergy.spatial_smul`, and the lemmas
  `rescale_smooth_on`, `rescale_spatialDerivative` of `NavierStokes.R3.Scaling.Viscosity`.
* Used by `velocity_eq_of_smoothBlowup` of `NavierStokes.AnalyticForce.NoGlobalSolution`.

## What stays open

The pressures are not compared: the conclusion is the equality of the velocities only. The
theorem needs `ν > 0`, the energy bounds of both flows, and the bound for the reference
velocity and the bound for its spatial gradient on `[0, T] × ℝ³`. Nothing is proved here
without these bounds, or at the viscosity zero.

## Implementation notes

The private theorem `eq_of_flux_bound` repeats the proof of
`NavierStokesR3.WholeSpaceComparisonClosure.eq_of_pressure_flux_bound` with the new term. The
library theorem asks the identity `fderiv ℝ (weight R) x (u (t, x)) = 0`, which is not available
without compact support, and this library may not change its module. The pressure flux bound
(`NavierStokesR3.PressureFlux.exists_uniform_pressure_flux_bound`), the localized energy balance,
the absorption step and the Gronwall step of the library have no support hypothesis and are used
unchanged. The statement at viscosity `ν` follows from viscosity one with the dilation (10.22)
of the paper, read backwards; the lemmas `rescale_smooth_on` and `rescale_spatialDerivative` of
`NavierStokes.R3.Scaling.Viscosity` are used.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 10.5 and its proof; the dilation (10.22).
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace NavierStokes.AnalyticForce

open NavierStokes.ProblemStatement (Space VelocityField PressureField spatialDerivative
  spatialDivergence)
open NavierStokes.PeriodicUniqueness (slab time_differentiable_at_interior)
open NavierStokesR3
open NavierStokesR3.ProblemStatement (navierStokesResidual UniformFiniteEnergy)
open NavierStokesR3.Comparison (comparisonLpNorm l2Sq weightedEnergy weightedEnergyRate
  weightedDissipation dissipationRoot cutoffL6 uniformFiniteEnergy_sub
  uniformFiniteEnergy_l2Sq_bound uniformFiniteEnergy_lpNorm_two_bound
  uniformFiniteEnergy_tensorDiff_lpNorm_one_bound)
open NavierStokesR3.ComparisonCutoffs (cutoff weight derivativeConstant derivativeConstant_pos
  cutoff_smooth cutoff_nonneg cutoff_le_one cutoff_hasCompactSupport cutoff_fderiv_le
  weight_smooth weight_nonneg weight_hasCompactSupport)
open NavierStokesR3.WholeSpaceComparisonClosure (pressureEnvelope)
open NavierStokesR3.ViscosityScaling (rescale rescale_divergence rescale_residual)

open NavierStokesR3.ViscosityScaling (rescale_smooth_on rescale_spatialDerivative)

/-! ## The bounds that replace the compact support -/

/-- A continuous square integrable field on space that is bounded by `B` is in `L³`, and its
`L³` norm is at most `(B ∫ ‖w‖²) ^ (1/3)`. -/
private theorem lpNorm_three_le {w : Space → Space} (hw : Continuous w)
    (h2 : Integrable (fun x ↦ ‖w x‖ ^ 2)) {B : ℝ} (hB : ∀ x, ‖w x‖ ≤ B) :
    MemLp w 3 volume ∧ comparisonLpNorm 3 w ≤ (B * l2Sq w) ^ (3 : ℝ)⁻¹ := by
  -- pointwise `‖w‖³ ≤ B ‖w‖²`, so `‖w‖³` is integrable and `w` is in `L³`
  have hpt (x : Space) : ‖w x‖ ^ 3 ≤ B * ‖w x‖ ^ 2 := by
    calc ‖w x‖ ^ 3 = ‖w x‖ * ‖w x‖ ^ 2 := by ring
      _ ≤ B * ‖w x‖ ^ 2 := mul_le_mul_of_nonneg_right (hB x) (sq_nonneg _)
  have h3 : Integrable (fun x ↦ ‖w x‖ ^ 3) :=
    (h2.const_mul B).mono' (hw.norm.pow 3).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
        exact hpt x)
  have hLp : MemLp w 3 volume := by
    rw [← integrable_norm_rpow_iff hw.aestronglyMeasurable (by norm_num) (by norm_num)]
    simpa using h3
  refine ⟨hLp, ?_⟩
  -- the `L³` norm is the cube root of `∫ ‖w‖³`
  have hnorm : comparisonLpNorm 3 w = (∫ x, ‖w x‖ ^ 3) ^ (3 : ℝ)⁻¹ := by
    rw [comparisonLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hLp.aestronglyMeasurable]
    norm_num
  rw [hnorm]
  refine Real.rpow_le_rpow (integral_nonneg fun x ↦ pow_nonneg (norm_nonneg _) 3) ?_
    (by positivity)
  calc (∫ x, ‖w x‖ ^ 3) ≤ ∫ x, B * ‖w x‖ ^ 2 := integral_mono h3 (h2.const_mul B) hpt
    _ = B * l2Sq w := integral_const_mul _ _

/-- The transport flux through the cutoff when the reference velocity `u` is bounded by `B` at
the time `t`: for `w = u - v`,
`∫ ‖w‖² Dχ_R[v] ≤ 8 (C₁ / R) B ‖w‖₂² + 8 (C₁ / R) ‖w‖₂^{3/2} ‖φ_R⁴ w‖₆^{3/2}`.
The second term is `NavierStokesR3.LocalizedFluxEstimates.transport_flux_bound` for the pair
`(0, v - u)`; the first term bounds the part of the flux that contains `u`. -/
private theorem transport_le {R : ℝ} (hR : 0 < R) {u v : VelocityField} {t B : ℝ}
    (hu : Continuous fun x ↦ u (t, x)) (hv : Continuous fun x ↦ v (t, x))
    (hw2 : MemLp (fun x ↦ (u - v) (t, x)) 2 volume) (hB : ∀ x, ‖u (t, x)‖ ≤ B) :
    (∫ x : Space, ‖(u - v) (t, x)‖ ^ 2 * fderiv ℝ (weight R) x (v (t, x))) ≤
      8 * (derivativeConstant 1 / R) * B * comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ 2 +
        8 * (derivativeConstant 1 / R) *
          comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ (3 / 2 : ℝ) *
            cutoffL6 (cutoff R) (u - v) t ^ (3 / 2 : ℝ) := by
  have hL0 : 0 ≤ derivativeConstant 1 / R := div_nonneg (derivativeConstant_pos 1).le hR.le
  have hc0 : 0 ≤ 8 * (derivativeConstant 1 / R) := mul_nonneg (by norm_num) hL0
  have hw : Continuous fun x ↦ (u - v) (t, x) := hu.sub hv
  -- the part with `v - u`: the estimate of the library for the pair `(0, v - u)`
  have h0 : (0 : VelocityField) - (v - u) = u - v := by simp
  have hT := LocalizedFluxEstimates.transport_flux_bound (u := 0) (v := v - u) (t := t)
    ((cutoff_smooth R).of_le (by simp)) (cutoff_hasCompactSupport hR)
    (show Continuous fun _ : Space ↦ (0 : Space) from continuous_const) (hv.sub hu)
    (by rw [h0]; exact hw2) (cutoff_nonneg R) (cutoff_le_one R) hL0 (cutoff_fderiv_le hR)
    (fun x ↦ by simp)
  rw [h0] at hT
  have hT' : Integrable (fun x ↦
        ‖(u - v) (t, x)‖ ^ 2 * fderiv ℝ (weight R) x ((v - u) (t, x))) volume ∧
      |∫ x, ‖(u - v) (t, x)‖ ^ 2 * fderiv ℝ (weight R) x ((v - u) (t, x))| ≤
        8 * (derivativeConstant 1 / R) *
          comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ (3 / 2 : ℝ) *
            cutoffL6 (cutoff R) (u - v) t ^ (3 / 2 : ℝ) := hT
  -- the part with `u`: `‖D(φ_R⁸)‖ ≤ 8 C₁ / R`
  have hD (x z : Space) : ‖fderiv ℝ (weight R) x z‖ ≤ 8 * (derivativeConstant 1 / R) * ‖z‖ := by
    have hφ : DifferentiableAt ℝ (cutoff R) x :=
      (contDiff_infty.1 (cutoff_smooth R) 1).differentiable (by simp) x
    have h8 : fderiv ℝ (weight R) x = (8 * cutoff R x ^ 7) • fderiv ℝ (cutoff R) x := by
      rw [show weight R = fun y ↦ cutoff R y ^ 8 from rfl]
      simpa only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub] using
        ((hasDerivAt_pow 8 _).comp_hasFDerivAt x hφ.hasFDerivAt).fderiv
    have h7 : cutoff R x ^ 7 ≤ 1 := pow_le_one₀ (cutoff_nonneg R x) (cutoff_le_one R x)
    have h70 : 0 ≤ cutoff R x ^ 7 := pow_nonneg (cutoff_nonneg R x) 7
    have hd : ‖fderiv ℝ (cutoff R) x z‖ ≤ derivativeConstant 1 / R * ‖z‖ :=
      ((fderiv ℝ (cutoff R) x).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (cutoff_fderiv_le hR x) (norm_nonneg z))
    rw [h8, _root_.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs (8 * _),
      abs_of_nonneg (mul_nonneg (by norm_num) h70)]
    calc 8 * cutoff R x ^ 7 * ‖fderiv ℝ (cutoff R) x z‖ ≤
          8 * 1 * (derivativeConstant 1 / R * ‖z‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h7 (by norm_num)) hd (norm_nonneg _)
            (by norm_num)
      _ = 8 * (derivativeConstant 1 / R) * ‖z‖ := by ring
  have hsq : Integrable fun x ↦ ‖(u - v) (t, x)‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hw2.aestronglyMeasurable).mp hw2
  have hbound (x : Space) : ‖‖(u - v) (t, x)‖ ^ 2 * fderiv ℝ (weight R) x (u (t, x))‖ ≤
      8 * (derivativeConstant 1 / R) * B * ‖(u - v) (t, x)‖ ^ 2 := by
    rw [norm_mul, norm_pow, norm_norm]
    calc ‖(u - v) (t, x)‖ ^ 2 * ‖fderiv ℝ (weight R) x (u (t, x))‖ ≤
          ‖(u - v) (t, x)‖ ^ 2 * (8 * (derivativeConstant 1 / R) * B) :=
          mul_le_mul_of_nonneg_left
            ((hD x _).trans (mul_le_mul_of_nonneg_left (hB x) hc0)) (sq_nonneg _)
      _ = _ := by ring
  have hmajor := hsq.const_mul (8 * (derivativeConstant 1 / R) * B)
  have hcont : Continuous fun x ↦ ‖(u - v) (t, x)‖ ^ 2 * fderiv ℝ (weight R) x (u (t, x)) :=
    (hw.norm.pow 2).mul (((weight_smooth R).continuous_fderiv (by simp)).clm_apply hu)
  have hI : Integrable fun x ↦ ‖(u - v) (t, x)‖ ^ 2 * fderiv ℝ (weight R) x (u (t, x)) :=
    hmajor.mono' hcont.aestronglyMeasurable (Eventually.of_forall hbound)
  have h1 : |∫ x, ‖(u - v) (t, x)‖ ^ 2 * fderiv ℝ (weight R) x (u (t, x))| ≤
      8 * (derivativeConstant 1 / R) * B * comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ 2 := by
    calc |∫ x, ‖(u - v) (t, x)‖ ^ 2 * fderiv ℝ (weight R) x (u (t, x))| ≤
          ∫ x, 8 * (derivativeConstant 1 / R) * B * ‖(u - v) (t, x)‖ ^ 2 :=
          norm_integral_le_of_norm_le hmajor (Eventually.of_forall hbound)
      _ = 8 * (derivativeConstant 1 / R) * B * l2Sq (fun x ↦ (u - v) (t, x)) :=
          integral_const_mul _ _
      _ = _ := by rw [← LpNormTools.lpNorm_two_sq_eq_l2Sq hw2.aestronglyMeasurable]
  -- split `v = u + (v - u)` in the flux and add the two bounds
  have hsplit : (fun x ↦ ‖(u - v) (t, x)‖ ^ 2 * fderiv ℝ (weight R) x (v (t, x))) = fun x ↦
      ‖(u - v) (t, x)‖ ^ 2 * fderiv ℝ (weight R) x (u (t, x)) +
        ‖(u - v) (t, x)‖ ^ 2 * fderiv ℝ (weight R) x ((v - u) (t, x)) := by
    funext x
    simp only [Pi.sub_apply, map_sub]
    ring
  rw [hsplit, integral_add hI hT'.1]
  exact add_le_add ((le_abs_self _).trans h1) ((le_abs_self _).trans hT'.2)

/-! ## The comparison at viscosity one -/

/-- The energy estimate of Lemma 10.5 for a bounded reference velocity. Given the bound of the
localized pressure flux by `pressureEnvelope`, two smooth flows on `[0, T] × ℝ³` with the same
residual at viscosity one and the same velocity at time zero, whose difference is uniformly
bounded in `L²`, have the same velocity if the first one is bounded by `B` with spatial gradient
bounded by `G`. This is `NavierStokesR3.WholeSpaceComparisonClosure.eq_of_pressure_flux_bound`
with the bound `B` in place of the identity `fderiv ℝ (weight R) x (u (t, x)) = 0`; the proof is
the proof of that theorem with the term of `transport_le` that contains `B`. -/
private theorem eq_of_flux_bound {T M G B CP : ℝ} {u v : VelocityField} {p q : PressureField}
    (hT : 0 ≤ T) (hM0 : 0 ≤ M) (hG0 : 0 ≤ G) (hB0 : 0 ≤ B) (hCP0 : 0 ≤ CP)
    (hu : ContDiffOn ℝ ∞ u (slab 0 T)) (hv : ContDiffOn ℝ ∞ v (slab 0 T))
    (hp : ContDiffOn ℝ ∞ p (slab 0 T)) (hq : ContDiffOn ℝ ∞ q (slab 0 T))
    (hwu : ∀ t ∈ Icc (0 : ℝ) T, MemLp (fun x ↦ (u - v) (t, x)) 2 volume)
    (hM : ∀ t ∈ Icc (0 : ℝ) T, comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ≤ M)
    (hG : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖spatialDerivative u t x‖ ≤ G)
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u (t, x)‖ ≤ B)
    (hdu : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence u t x = 0)
    (hdv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence v t x = 0)
    (hNS : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x,
      navierStokesResidual 1 u p t x = navierStokesResidual 1 v q t x)
    (hzero : ∀ x, u (0, x) = v (0, x))
    (hpressure : ∀ R ≥ 1, ∀ t ∈ Ioo (0 : ℝ) T,
      |∫ x : Space, (p - q) (t, x) * fderiv ℝ (weight R) x ((u - v) (t, x))| ≤
        CP * pressureEnvelope R (dissipationRoot (cutoff R) (u - v) t)
          (cutoffL6 (cutoff R) (u - v) t)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, u (t, x) = v (t, x) := by
  have hdc : 0 < derivativeConstant 1 := derivativeConstant_pos 1
  have hC0 : 0 ≤ LocalizedFluxEstimates.weightLaplacianConstant * M ^ 2 / 2 :=
    div_nonneg (mul_nonneg
      LocalizedFluxEstimates.weightLaplacianConstant_pos.le (sq_nonneg M)) (by norm_num)
  have hC1 : 0 ≤ 4 * derivativeConstant 1 * M ^ (3 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hdc.le) (Real.rpow_nonneg hM0 _)
  have hC3 : 0 ≤ 4 * derivativeConstant 1 * B * M ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hdc.le) hB0) (sq_nonneg M)
  -- one constant `D`, independent of the radius, for the differential inequality
  obtain ⟨D, hD, hrate⟩ := ComparisonRateBound.exists_uniform_rate_bound
    (M := derivativeConstant 1 * M) hC0 hC1 hCP0 WeightedSobolev.weightedSobolevConstant_pos.le
  have hwzero : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, (u - v) (t, x) = 0 := by
    -- the final step of the library: a bound for the rate of the weighted energy of `u - v`
    apply WholeSpaceEnergyLimit.eq_zero_of_weighted_rate_bound (w := u - v) (K := 2 * G)
      (C := D + 2 * (4 * derivativeConstant 1 * B * M ^ 2)) (R₀ := 1)
      hT (mul_nonneg (by norm_num) hG0) (add_nonneg hD (mul_nonneg (by norm_num) hC3))
      (hu.sub hv)
    · intro t ht
      exact (memLp_two_iff_integrable_sq_norm (hwu t ht).aestronglyMeasurable).mp (hwu t ht)
    · intro x
      simp only [Pi.sub_apply, hzero x, sub_self]
    -- the rate bound at a radius `R ≥ 1` and a time `0 < t < T`
    · intro R hR t ht
      have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
      have hRpos : 0 < R := zero_lt_one.trans_le hR1
      have htcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
      have hut := hu.contDiff_prodMk_right htcc
      have hvt := hv.contDiff_prodMk_right htcc
      have hwt := hut.sub hvt
      have hw2 := hwu t htcc
      let A := dissipationRoot (cutoff R) (u - v) t
      let Bc := cutoffL6 (cutoff R) (u - v) t
      have hA : 0 ≤ A := Real.sqrt_nonneg _
      have hBc : 0 ≤ Bc := ENNReal.toReal_nonneg
      have hm : 0 ≤ comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) := ENNReal.toReal_nonneg
      have hAsq : A ^ 2 = weightedDissipation (weight R) (u - v) t := by
        apply Real.sq_sqrt
        exact LocalizedDifferenceEnergy.weightedDissipation_nonneg (weight_nonneg R) _ _
      -- the weighted Sobolev inequality for the cutoff difference
      have hSob0 := WeightedSobolev.cutoffL6_le
        ((cutoff_smooth R).of_le (by simp)) (cutoff_hasCompactSupport hRpos)
        (hwt.of_le (by simp)) hw2 (cutoff_nonneg R) (cutoff_le_one R)
        (div_nonneg hdc.le hRpos.le) (cutoff_fderiv_le hRpos)
      have hSob : Bc ≤ WeightedSobolev.weightedSobolevConstant *
          (A + (derivativeConstant 1 * M) / R) := by
        apply hSob0.trans
        apply mul_le_mul_of_nonneg_left _ WeightedSobolev.weightedSobolevConstant_pos.le
        apply add_le_add_right
        calc
          derivativeConstant 1 / R * comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ≤
              derivativeConstant 1 / R * M := mul_le_mul_of_nonneg_left (hM t htcc)
                (div_nonneg hdc.le hRpos.le)
          _ = _ := by ring
      -- the coupling term, with the bound `G` for the gradient of `u`
      have hc := LocalizedFluxEstimates.neg_coupling_le_weightedEnergy
        (u := u) (w := u - v) (t := t)
        (weight_smooth R).continuous (weight_hasCompactSupport hRpos) (weight_nonneg R)
        (hut.of_le (by simp)) hwt.continuous (hG t htcc)
      have hlle := (le_abs_self _).trans
        (LocalizedFluxEstimates.weight_laplacian_flux_bound hRpos hw2).2
      -- the transport flux: the bound `B` for `u` takes the place of the compact support
      have htle : (∫ x : Space, ‖(u - v) (t, x)‖ ^ 2 * fderiv ℝ (weight R) x (v (t, x))) ≤
          8 * (derivativeConstant 1 / R) * B *
              comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ 2 +
            8 * (derivativeConstant 1 / R) *
              comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ (3 / 2 : ℝ) * Bc ^ (3 / 2 : ℝ) :=
        transport_le hRpos hut.continuous hvt.continuous hw2 (hB t htcc)
      have hple : (∫ x : Space, (p - q) (t, x) * fderiv ℝ (weight R) x ((u - v) (t, x))) ≤
          CP * ((Bc ^ (1 / 2 : ℝ) + 1) * (A / R + 1 / R ^ 2) +
            R ^ (-7 / 4 : ℝ) * Bc ^ (3 / 4 : ℝ)) :=
        (le_abs_self _).trans (hpressure R hR1 t ht)
      -- the localized energy balance of the difference
      have hbalance := LocalizedDifferenceEnergy.difference_energy_balance
        (weight_smooth R) (weight_hasCompactSupport hRpos) hut hvt
        (hp.contDiff_prodMk_right htcc) (hq.contDiff_prodMk_right htcc)
        (time_differentiable_at_interior hu ht) (time_differentiable_at_interior hv ht)
        (hdu t ht) (hdv t ht) (hNS t ht)
      have hm2 : comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ hm (hM t htcc) 2
      have hm32 : comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ (3 / 2 : ℝ) ≤
          M ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hm (hM t htcc) (by norm_num)
      have hc8 : 0 ≤ 8 * (derivativeConstant 1 / R) :=
        mul_nonneg (by norm_num) (div_nonneg hdc.le hRpos.le)
      have e1 : LocalizedFluxEstimates.weightLaplacianConstant / R ^ 2 *
            comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ 2 ≤
          LocalizedFluxEstimates.weightLaplacianConstant / R ^ 2 * M ^ 2 :=
        mul_le_mul_of_nonneg_left hm2
          (div_nonneg LocalizedFluxEstimates.weightLaplacianConstant_pos.le (sq_nonneg _))
      have e2 : 8 * (derivativeConstant 1 / R) * B *
            comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ 2 ≤
          8 * (derivativeConstant 1 / R) * B * M ^ 2 :=
        mul_le_mul_of_nonneg_left hm2 (mul_nonneg hc8 hB0)
      have e3 : 8 * (derivativeConstant 1 / R) *
            comparisonLpNorm 2 (fun x ↦ (u - v) (t, x)) ^ (3 / 2 : ℝ) * Bc ^ (3 / 2 : ℝ) ≤
          8 * (derivativeConstant 1 / R) * M ^ (3 / 2 : ℝ) * Bc ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm32 hc8)
          (Real.rpow_nonneg hBc _)
      have i1 : LocalizedFluxEstimates.weightLaplacianConstant * M ^ 2 / 2 / R ^ 2 =
          (1 / 2) * (LocalizedFluxEstimates.weightLaplacianConstant / R ^ 2 * M ^ 2) := by ring
      have i2 : 2 * (4 * derivativeConstant 1 * B * M ^ 2) / R =
          8 * (derivativeConstant 1 / R) * B * M ^ 2 := by ring
      have i3 : 4 * derivativeConstant 1 * M ^ (3 / 2 : ℝ) / R * Bc ^ (3 / 2 : ℝ) =
          (1 / 2) * (8 * (derivativeConstant 1 / R) * M ^ (3 / 2 : ℝ) * Bc ^ (3 / 2 : ℝ)) := by
        ring
      -- the inequality of the library proof with the new term `2 (4 C₁ B M²) / R`
      have hkey : (1 / 2 : ℝ) * (weightedEnergyRate (weight R) (u - v) t -
            2 * (4 * derivativeConstant 1 * B * M ^ 2) / R) + A ^ 2 ≤
          G * weightedEnergy (weight R) (u - v) t +
            LocalizedFluxEstimates.weightLaplacianConstant * M ^ 2 / 2 / R ^ 2 +
            4 * derivativeConstant 1 * M ^ (3 / 2 : ℝ) / R * Bc ^ (3 / 2 : ℝ) +
            CP * ((Bc ^ (1 / 2 : ℝ) + 1) * (A / R + 1 / R ^ 2) +
              R ^ (-7 / 4 : ℝ) * Bc ^ (3 / 4 : ℝ)) := by
        rw [hAsq]
        linarith
      have hfin := hrate R hR1 A hA Bc hBc hSob _ _ G hkey
      have i4 : (D + 2 * (4 * derivativeConstant 1 * B * M ^ 2)) / R =
          D / R + 2 * (4 * derivativeConstant 1 * B * M ^ 2) / R := by ring
      linarith
  intro t ht x
  exact sub_eq_zero.mp (hwzero t ht x)

/-- The comparison at viscosity one: two smooth flows on `[0, T] × ℝ³`, `T > 0`, with the same
residual at viscosity one, divergence free, of uniformly bounded energy, with the same velocity
at time zero, have the same velocity if the first one is bounded by `B` with spatial gradient
bounded by `G`. -/
private theorem uniqueness_on_Icc_one {T B G : ℝ} (hT : 0 < T) {u v : VelocityField}
    {p q : PressureField}
    (hu : ContDiffOn ℝ ∞ u (slab 0 T)) (hv : ContDiffOn ℝ ∞ v (slab 0 T))
    (hp : ContDiffOn ℝ ∞ p (slab 0 T)) (hq : ContDiffOn ℝ ∞ q (slab 0 T))
    (heu : UniformFiniteEnergy (Icc (0 : ℝ) T) u)
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u (t, x)‖ ≤ B)
    (hG : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖spatialDerivative u t x‖ ≤ G)
    (hev : UniformFiniteEnergy (Icc (0 : ℝ) T) v)
    (hdu : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence u t x = 0)
    (hdv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence v t x = 0)
    (hNS : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x,
      navierStokesResidual 1 u p t x = navierStokesResidual 1 v q t x)
    (hzero : ∀ x, u (0, x) = v (0, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, u (t, x) = v (t, x) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0 0)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 h0 0)
  let H : PressureRecovery.Hypotheses T u v p q :=
    ⟨hT, hu, hv, hp, hq, hdu, hdv, (fun t ht x ↦ by simpa using hNS t ht x), heu, hev⟩
  have hum : ∀ t ∈ Icc (0 : ℝ) T, AEStronglyMeasurable (fun x ↦ u (t, x)) volume :=
    fun t ht ↦ (hu.contDiff_prodMk_right ht).continuous.aestronglyMeasurable
  have hvm : ∀ t ∈ Icc (0 : ℝ) T, AEStronglyMeasurable (fun x ↦ v (t, x)) volume :=
    fun t ht ↦ (hv.contDiff_prodMk_right ht).continuous.aestronglyMeasurable
  have hew := uniformFiniteEnergy_sub hum hvm heu hev
  obtain ⟨M, hM0, hM⟩ := uniformFiniteEnergy_lpNorm_two_bound
    (fun t ht ↦ (hum t ht).sub (hvm t ht)) hew
  -- the `L³` bound for `u`, from the energy bound and the bound `B`
  obtain ⟨U, hU0, hU⟩ : ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Icc (0 : ℝ) T,
      MemLp (fun x ↦ u (t, x)) 3 volume ∧ comparisonLpNorm 3 (fun x ↦ u (t, x)) ≤ U := by
    obtain ⟨L, hL0, hL⟩ := uniformFiniteEnergy_l2Sq_bound heu
    refine ⟨(B * L) ^ (3 : ℝ)⁻¹, Real.rpow_nonneg (mul_nonneg hB0 hL0) _, fun t ht ↦ ?_⟩
    obtain ⟨hint, hle⟩ := hL t ht
    obtain ⟨h3, hn⟩ :=
      lpNorm_three_le (hu.contDiff_prodMk_right ht).continuous hint (hB t ht)
    exact ⟨h3, hn.trans (Real.rpow_le_rpow
      (mul_nonneg hB0 (integral_nonneg fun x ↦ sq_nonneg _))
      (mul_le_mul_of_nonneg_left hle hB0) (by positivity))⟩
  obtain ⟨G₀, hG₀, hTensor⟩ := uniformFiniteEnergy_tensorDiff_lpNorm_one_bound hum hvm heu hev
  -- the pressure flux bound of the library, which has no support hypothesis
  obtain ⟨CP, hCP, hpressure⟩ := PressureFlux.exists_uniform_pressure_flux_bound
    H M U G₀ hM0 hU0 hG₀ hM hU hTensor
  apply eq_of_flux_bound hT.le hM0 hG0 hB0 hCP hu hv hp hq
    (fun t ht ↦ (hM t ht).1) (fun t ht ↦ (hM t ht).2) hG hB hdu hdv hNS hzero
  intro R hR t ht
  simpa only [pressureEnvelope, neg_div] using hpressure R hR t ht

/-! ## The comparison at every positive viscosity -/

/-- **Comparison with a bounded reference flow without support condition.** Let `ν > 0` and
`T > 0`. Let `(u, p)` and `(v, q)` be smooth on `[0, T] × ℝ³`, with divergence free velocities
for `0 < t < T`, with the same Navier-Stokes residual at viscosity `ν` for `0 < t < T`, with the
same velocity at time zero, and with uniformly bounded kinetic energy on `[0, T]`. If `u` is
bounded by `B` and its spatial gradient is bounded by `G` on `[0, T] × ℝ³`, then `u = v` on
`[0, T] × ℝ³`. Nothing is asked of the supports, of the pressures beyond smoothness, or of the
decay of `v` beyond its energy bound. The pressures are not compared. The theorem
`NavierStokesR3.WholeSpaceUniqueness.classical_uniqueness_on_Icc` (Lemma 10.5) is the statement
at viscosity one with a compact set that contains the supports of `u` in place of the three
bounds on `u`.

Why it matters: the companion flows of this folder come with no support condition, so
Lemma 10.5 does not apply to them as stated; this theorem is the comparison that
`velocity_eq_of_smoothBlowup` uses in its place.

Proof idea: at viscosity one it is the energy estimate of Lemma 10.5 for `w = u - v`, where the
part of the transport flux that contains `u` is of order `R⁻¹` by the bound `B`; the case of a
viscosity `ν > 0` follows with the dilation (10.22) of the paper, read backwards. -/
@[answers force analytic : all]
theorem uniqueness_on_Icc {ν T B G : ℝ} (hν : 0 < ν) (hT : 0 < T) {u v : VelocityField}
    {p q : PressureField}
    (hu : ContDiffOn ℝ ∞ u (slab 0 T)) (hv : ContDiffOn ℝ ∞ v (slab 0 T))
    (hp : ContDiffOn ℝ ∞ p (slab 0 T)) (hq : ContDiffOn ℝ ∞ q (slab 0 T))
    (heu : UniformFiniteEnergy (Icc (0 : ℝ) T) u)
    (hB : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u (t, x)‖ ≤ B)
    (hG : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖spatialDerivative u t x‖ ≤ G)
    (hev : UniformFiniteEnergy (Icc (0 : ℝ) T) v)
    (hdu : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence u t x = 0)
    (hdv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence v t x = 0)
    (hNS : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x,
      navierStokesResidual ν u p t x = navierStokesResidual ν v q t x)
    (hzero : ∀ x, u (0, x) = v (0, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, u (t, x) = v (t, x) := by
  -- the dilation factor `a = (√ν)⁻¹`, with `a² ν = 1`
  have ha : 0 < (Real.sqrt ν)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hν)
  have hcoef : (Real.sqrt ν)⁻¹ ^ 2 * ν = 1 := by
    rw [inv_pow, Real.sq_sqrt hν.le, inv_mul_cancel₀ hν.ne']
  generalize (Real.sqrt ν)⁻¹ = a at ha hcoef
  have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha.ne'
  have hres (w : VelocityField) (r : PressureField) (t : ℝ) (x : Space) :
      navierStokesResidual 1 (rescale a a⁻¹ w) (rescale (a ^ 2) a⁻¹ r) t x =
        a • navierStokesResidual ν w r t (a⁻¹ • x) := by
    rw [← hcoef]
    exact rescale_residual ν a ha.ne' w r t x
  -- the comparison at viscosity one for the rescaled flows
  have key : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, rescale a a⁻¹ u (t, x) = rescale a a⁻¹ v (t, x) := by
    refine uniqueness_on_Icc_one hT (B := a * B) (G := G) (p := rescale (a ^ 2) a⁻¹ p)
      (q := rescale (a ^ 2) a⁻¹ q) (rescale_smooth_on hu a a⁻¹) (rescale_smooth_on hv a a⁻¹)
      (rescale_smooth_on hp (a ^ 2) a⁻¹) (rescale_smooth_on hq (a ^ 2) a⁻¹)
      (heu.spatial_smul a a⁻¹ ha') (fun t ht x ↦ ?_) (fun t ht x ↦ ?_)
      (hev.spatial_smul a a⁻¹ ha') (fun t ht x ↦ ?_) (fun t ht x ↦ ?_) (fun t ht x ↦ ?_)
      (fun x ↦ ?_)
    · change ‖a • u (t, a⁻¹ • x)‖ ≤ a * B
      rw [norm_smul, Real.norm_of_nonneg ha.le]
      exact mul_le_mul_of_nonneg_left (hB t ht _) ha.le
    · rw [rescale_spatialDerivative, mul_inv_cancel₀ ha.ne', one_smul]
      exact hG t ht _
    · rw [rescale_divergence, hdu t ht, mul_zero]
    · rw [rescale_divergence, hdv t ht, mul_zero]
    · rw [hres, hres, hNS t ht]
    · change a • u (0, a⁻¹ • x) = a • v (0, a⁻¹ • x)
      rw [hzero]
  intro t ht x
  have h := key t ht (a • x)
  simp only [rescale, smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at h
  exact smul_right_injective Space ha.ne' h

end NavierStokes.AnalyticForce

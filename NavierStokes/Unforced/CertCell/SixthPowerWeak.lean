/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.SixthPowerWeakCutoff

/-!
# The sixth power inequality for fields with a weak gradient, by mollification

The Sobolev inequality `(∫ ‖w‖⁶)^(1/3) ≤ C ∫ matSq G` passes from continuously differentiable fields
with compact support to fields `w` that have only a weak gradient `G`, with the same constant. The
main result is `Breakdown.sixthPowerGradientBound_of`: if `0 ≤ C` and `SmoothSixthPowerBound C`
holds, then `SixthPowerGradientBound C` holds. The proof mollifies `w` and passes to the limit with
the lemma of Fatou. `Breakdown.sixthPowerGradientBound_four_thirds` in
`NavierStokes.Unforced.CertCell.SixthPower` applies it with `C = 4/3`.

## Motivation

The Sobolev inequality for the sixth power is first proved for continuously differentiable
fields. The perturbations of the cell layer have only a weak gradient. This module passes
from the first class to the second, with the same constant. It serves the cell layer
(question `unforced`).

## The idea

Let `w` have the weak gradient `G`, with `∫ ‖w‖⁶` and `∫ matSq G` finite. Convolve with a
smooth probability density `ρ` of small support. The convolution `ρ * w` is continuously
differentiable and its derivative is `ρ * G`, by the definition of the weak gradient. By the
convexity of the square and of the sixth power, `‖ρ * w‖⁶ ≤ ρ * ‖w‖⁶` and
`matSq(ρ * G) ≤ ρ * matSq G` at every point; so both integrals are finite and
`∫ matSq D(ρ * w) ≤ ∫ matSq G`. The inequality for continuously differentiable fields with
finite integrals, from the cutoff module, gives `∫ ‖ρ * w‖⁶ ≤ (C ∫ matSq G)³`. Along a
sequence of densities whose supports shrink to the origin, `ρ * w` tends to `w` almost
everywhere, and the lemma of Fatou gives `∫ ‖w‖⁶ ≤ (C ∫ matSq G)³`.

## Main results

* **general lemma** `Breakdown.sixthPowerGradientBound_of`: if `0 ≤ C` and `SmoothSixthPowerBound C`
  holds, then `SixthPowerGradientBound C` holds.

The 8 private declarations are the continuity and the nonnegativity of `matSq`, the two
convexity inequalities for an average with a probability density, the tangent line
inequality `a⁶ + 6 a⁵ (r - a) ≤ r⁶`, the derivative of the convolution, the bound for one
mollified field, and the sequence of shrinking bumps.

## Relations

The two propositions are defined in `NavierStokes.Unforced.CertCell.SixthPowerStatements`.
The module uses `Breakdown.sixthPower_le_of_contDiff_integrable` of
`NavierStokes.Unforced.CertCell.SixthPowerWeakCutoff`. The theorem is used by
`Breakdown.sixthPowerGradientBound_four_thirds` in
`NavierStokes.Unforced.CertCell.SixthPower`.

## What stays open

`SmoothSixthPowerBound C` is a hypothesis; the library proves it for `C = 4/3`
(`Breakdown.smoothSixthPowerBound_of`).
-/

@[expose] public section

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped Convolution ContDiff ENNReal

noncomputable section

namespace Breakdown

private lemma fderiv_convolution_column (φ : ContDiffBump (0 : Space)) {w : Space → Space}
    {G : Space → (Space →L[ℝ] Space)} (hw : IsWeakGradient w G) (x : Space) (i : Fin 3) :
    fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] w) x (unitVector i) =
      ∫ t, φ.normed volume t • G (x - t) (unitVector i) := by
  have hc1 : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed
  have hd := φ.hasCompactSupport_normed.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hc1 hw.1 x
  have hex : ConvolutionExistsAt (fderiv ℝ (φ.normed volume)) w x
      (precompL Space (lsmul ℝ ℝ)) volume :=
    (φ.hasCompactSupport_normed.fderiv ℝ).convolutionExists_left _
      (hc1.continuous_fderiv one_ne_zero) hw.1 x
  rw [hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hex]
  simp only [precompL_apply, lsmul_apply]
  have hψ : IsTestFunction (fun y => φ.normed volume (x - y)) :=
    ⟨φ.contDiff_normed.comp (contDiff_const.sub contDiff_id),
      φ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)⟩
  have hweak := hw.2.2 _ hψ i
  have hder : ∀ y, fderiv ℝ (fun y => φ.normed volume (x - y)) y (unitVector i) =
      -fderiv ℝ (φ.normed volume) (x - y) (unitVector i) := by
    intro y
    have h1 : HasFDerivAt (fun y => φ.normed volume (x - y))
        ((fderiv ℝ (φ.normed volume) (x - y)).comp (-ContinuousLinearMap.id ℝ Space)) y :=
      ((hc1.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_sub x)
    rw [h1.fderiv]
    simp
  simp_rw [hder, neg_smul, integral_neg, neg_neg] at hweak
  have e1 : ∫ t, φ.normed volume t • G (x - t) (unitVector i) =
      ∫ y, φ.normed volume (x - y) • G y (unitVector i) := by
    rw [← integral_sub_left_eq_self (fun y => φ.normed volume (x - y) • G y (unitVector i))
      volume x]
    simp only [sub_sub_cancel]
  have e2 : ∫ t, (fderiv ℝ (φ.normed volume) t (unitVector i)) • w (x - t) =
      ∫ y, (fderiv ℝ (φ.normed volume) (x - y) (unitVector i)) • w y := by
    rw [← integral_sub_left_eq_self
      (fun y => (fderiv ℝ (φ.normed volume) (x - y) (unitVector i)) • w y) volume x]
    simp only [sub_sub_cancel]
  rw [e1, e2, hweak]

/-- A mollified field `ρ * w` satisfies `∫ ‖ρ * w‖⁶ ≤ (C ∫ matSq G)³` when `w` has the weak gradient
`G`. The hypotheses are `0 ≤ C`, `SmoothSixthPowerBound C`, and that `‖w‖⁶` and `matSq G` are
integrable; `ρ` is a normed bump function. The proof shows `‖ρ * w‖⁶ ≤ ρ * ‖w‖⁶` and
`matSq D(ρ * w) ≤ ρ * matSq G` at every point by convexity, so that both integrals are finite, and
applies `sixthPower_le_of_contDiff_integrable` to `ρ * w`. -/
private lemma mollified_sixthPower_bound {C : ℝ} (hC : 0 ≤ C) (h : SmoothSixthPowerBound C)
    (φ : ContDiffBump (0 : Space)) {w : Space → Space} {G : Space → (Space →L[ℝ] Space)}
    (hw : IsWeakGradient w G) (h6 : Integrable (fun y => ‖w y‖ ^ 6))
    (h2 : Integrable (fun y => matSq (G y))) :
    Integrable (fun y => ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] w) y‖ ^ 6) ∧
      ∫ y, ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] w) y‖ ^ 6 ≤ (C * ∫ y, matSq (G y)) ^ 3 := by
  have hρ0 : ∀ t, 0 ≤ φ.normed volume t := φ.nonneg_normed
  have hρc : Continuous (φ.normed volume) := (φ.contDiff_normed (n := 0)).continuous
  have hρs : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have hρi : Integrable (φ.normed volume) := hρc.integrable_of_hasCompactSupport hρs
  have hρ1 : ∫ t, φ.normed volume t = 1 := φ.integral_normed
  have hWc : ContDiff ℝ 1 (φ.normed volume ⋆[lsmul ℝ ℝ, volume] w) :=
    hρs.contDiff_convolution_left _ φ.contDiff_normed hw.1
  have hpt6 : ∀ x, ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] w) x‖ ^ 6 ≤
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun y => ‖w y‖ ^ 6)) x := by
    intro x
    have ha : ConvolutionExistsAt (φ.normed volume) w x (lsmul ℝ ℝ) volume :=
      hρs.convolutionExists_left _ hρc hw.1 x
    have hb : ConvolutionExistsAt (φ.normed volume) (fun y => ‖w y‖ ^ 6) x (lsmul ℝ ℝ) volume :=
      hρs.convolutionExists_left _ hρc h6.locallyIntegrable x
    simp only [convolution_def, lsmul_apply, smul_eq_mul]
    exact sixth_norm_average_le hρ0 hρi hρ1 ha (by simpa [ConvolutionExistsAt] using hb)
  have hI6 : Integrable (φ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun y => ‖w y‖ ^ 6)) :=
    hρi.integrable_convolution _ h6
  have hW6 : Integrable (fun y => ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] w) y‖ ^ 6) :=
    hI6.mono' (hWc.continuous.norm.pow 6).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hpt6 x)
  have hptG : ∀ x, matSq (fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] w) x) ≤
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun y => matSq (G y))) x := by
    intro x
    have hGm : AEStronglyMeasurable (fun t => G (x - t)) volume :=
      hw.2.1.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_left_of_right_invariant volume x)
    have hF : ConvolutionExistsAt (φ.normed volume) (fun y => matSq (G y)) x (lsmul ℝ ℝ)
        volume := hρs.convolutionExists_left _ hρc h2.locallyIntegrable x
    have hF' : Integrable (fun t => φ.normed volume t * matSq (G (x - t))) := by
      simpa [ConvolutionExistsAt] using hF
    have hM : ConvolutionExistsAt (φ.normed volume) G x (lsmul ℝ ℝ) volume :=
      hρs.convolutionExists_left _ hρc hw.2.1 x
    have hv : ∀ i : Fin 3, Integrable (fun t => φ.normed volume t • G (x - t) (unitVector i)) := by
      intro i
      simpa using (ContinuousLinearMap.apply ℝ Space (unitVector i)).integrable_comp hM
    have hv2 : ∀ i : Fin 3,
        Integrable (fun t => φ.normed volume t * ‖G (x - t) (unitVector i)‖ ^ 2) := by
      intro i
      refine hF'.mono' (hρc.aestronglyMeasurable.mul
        ((((ContinuousLinearMap.apply ℝ Space (unitVector i)).continuous.comp_aestronglyMeasurable
          hGm).norm).pow 2)) (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hρ0 t) (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (hρ0 t)
      unfold matSq
      exact Finset.single_le_sum (f := fun j => ‖G (x - t) (unitVector j)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simp only [convolution_def, lsmul_apply, smul_eq_mul]
    unfold matSq
    simp_rw [fderiv_convolution_column φ hw x, Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => hv2 i)]
    exact Finset.sum_le_sum fun i _ => sq_norm_average_le hρ0 hρi hρ1 (hv i) (hv2 i)
  have hIG : Integrable (φ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun y => matSq (G y))) :=
    hρi.integrable_convolution _ h2
  have hDW : Integrable (fun y => matSq (fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] w) y)) :=
    hIG.mono' ((continuous_entrySq.comp (hWc.continuous_fderiv one_ne_zero)).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (matSq_nonneg _)]
        exact hptG x)
  have hY : ∫ y, matSq (fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] w) y) ≤
      ∫ y, matSq (G y) := by
    refine (integral_mono hDW hIG hptG).trans (le_of_eq ?_)
    rw [integral_convolution _ hρi h2, hρ1]
    simp
  refine ⟨hW6, (sixthPower_le_of_contDiff_integrable hC h _ hWc hW6 hDW).trans ?_⟩
  exact pow_le_pow_left₀ (mul_nonneg hC (integral_nonneg fun _ => matSq_nonneg _))
    (mul_le_mul_of_nonneg_left hY hC) 3

private def shrinkingBump (n : ℕ) : ContDiffBump (0 : Space) where
  rIn := 1 / ((n : ℝ) + 2)
  rOut := 2 / ((n : ℝ) + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr; norm_num

/-- The sixth power inequality for fields with a weak gradient follows from the one for smooth
fields. If `0 ≤ C` and `SmoothSixthPowerBound C` holds, the inequality for continuously
differentiable fields with compact support, then `SixthPowerGradientBound C` holds, with the same
`C`. The proof applies `mollified_sixthPower_bound` to bumps whose supports shrink to the origin:
the mollified fields tend to `w` almost everywhere, and the lemma of Fatou passes the bound to `w`.
-/
theorem sixthPowerGradientBound_of {C : ℝ} (hC : 0 ≤ C) (h : SmoothSixthPowerBound C) :
    SixthPowerGradientBound C := by
  intro w G hw h6 h2
  have hw6 : Integrable (fun y => ‖w y‖ ^ 6) :=
    ⟨hw.1.aestronglyMeasurable.norm.pow 6,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => by positivity)).2 h6⟩
  have hG2 : Integrable (fun y => matSq (G y)) :=
    ⟨continuous_entrySq.comp_aestronglyMeasurable hw.2.1.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => matSq_nonneg _)).2 h2⟩
  have hCY : 0 ≤ C * ∫ y, matSq (G y) := mul_nonneg hC (integral_nonneg fun _ => matSq_nonneg _)
  have hK0 : 0 ≤ (C * ∫ y, matSq (G y)) ^ 3 := pow_nonneg hCY 3
  have hbound := fun n => mollified_sixthPower_bound hC h (shrinkingBump n) hw hw6 hG2
  have hrad : Tendsto (fun n => (shrinkingBump n).rOut) atTop (𝓝 0) := by
    simp only [shrinkingBump]
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume) (K := 2)
    hrad (Eventually.of_forall fun n => by simp only [shrinkingBump]; rw [mul_one_div]) hw.1
  have hlim : ∫⁻ y, ENNReal.ofReal (‖w y‖ ^ 6) ≤
      ENNReal.ofReal ((C * ∫ y, matSq (G y)) ^ 3) := by
    calc ∫⁻ y, ENNReal.ofReal (‖w y‖ ^ 6)
        = ∫⁻ y, liminf (fun n => ENNReal.ofReal
            (‖((shrinkingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] w) y‖ ^ 6)) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with y hy
          exact (((ENNReal.continuous_ofReal.tendsto _).comp
            ((hy.norm).pow 6))).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal
            (‖((shrinkingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] w) y‖ ^ 6)) atTop :=
          lintegral_liminf_le' fun n => (hbound n).1.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal ((C * ∫ y, matSq (G y)) ^ 3) := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hbound n).1
            (Eventually.of_forall fun y => by positivity)]
          exact ENNReal.ofReal_le_ofReal (hbound n).2
  have hX : ∫ y, ‖w y‖ ^ 6 ≤ (C * ∫ y, matSq (G y)) ^ 3 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => by positivity)
      hw6.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hK0 hlim
  calc (∫ y, ‖w y‖ ^ 6) ^ ((1 : ℝ) / 3) ≤ ((C * ∫ y, matSq (G y)) ^ 3) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hX (by norm_num)
    _ = C * ∫ y, matSq (G y) := by
        rw [show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast hCY (by norm_num)

end Breakdown

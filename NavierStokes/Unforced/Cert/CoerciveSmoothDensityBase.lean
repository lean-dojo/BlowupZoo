/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveNodes
public import NavierStokes.Unforced.Cert.CoercivePairingSplit
public import NavierStokes.Unforced.Cert.CoercivePieceAbsorbMeasure
public import NavierStokes.Unforced.Cert.ExtendedCoerciveDefsLemmas
import PDE.Analysis.Scalar.Inequalities

/-!
# The negative part of the base density is integrable

## Motivation

Lower bounds by densities can be added only when their negative parts have finite integrals.
This module proves that for the base density of a smooth perturbation with admissible mode
weights. It serves the coercive estimate of a certificate (question `unforced`). The chains
coercive and cell reach it.

## The idea

For admissible weights the coefficients of the base density are bounded: `convD`, `convZ` and
the weight function are bounded, `‖∇²convD‖` is bounded, and `‖∇²convZ‖ ≤ B/(1 + |y|)²`. The
amplitudes of the curl modes are bounded by those of the gradient modes. So the negative part
of the density of the mode `ι` is at most `A (|∇²v_ι|² + |∇v_ι|²) + B_Z |v_ι|²/(1 + |y|)²`. By the
Parseval identity for the modes, the sums over `ι` of the integrals of the three squares are
the integrals over one period of `|∇²v|²`, `|∇v|²` and `|v|²/(1 + |y|)²`, which are finite for a
smooth perturbation. The last one is the Parseval identity for the field `v/(1 + |y|)`.

## Main results

* **all** `Breakdown.Coercive.Internal.SmoothDensity.base_neg_finite`: if `ModeSquareSumHolds`
  holds, then for admissible mode weights, a bounded weight function and a smooth perturbation
  `v`, the integral over one period of the sum over the modes of the negative part of the base
  density is finite.
* **all** `Breakdown.Coercive.Internal.SmoothDensity.BaseBound.pointwise`: for admissible mode
  weights and a bounded weight function there are constants `A`, `B_Z ≥ 0` such that, for every
  field `v`, mode, time and point, the negative part of the base density is at most
  `A |∇²v_ι|² + A |∇v_ι|² + B_Z |(v/(1 + |y|))_ι|²`.
* **all** `Breakdown.Coercive.Internal.SmoothDensity.BaseBound.secondDerivD_bound`: for
  admissible mode weights, `‖∇²convD‖` is bounded uniformly in the class and the point.
* **all** `Breakdown.Coercive.Internal.SmoothDensity.BaseBound.secondDeriv_facts`,
  `Breakdown.Coercive.Internal.SmoothDensity.BaseBound.grad_facts`,
  `Breakdown.Coercive.Internal.SmoothDensity.BaseBound.scaled_facts`: for a smooth perturbation
  the fields `∇²v`, `∇v` and `v/(1 + |y|)` are measurable, periodic in time and square
  integrable over one period.

There are 10 further lemmas on norms and on real inequalities.

## Relations

`Breakdown.Coercive.baseDensity` is defined in
`NavierStokes.Unforced.Cert.ExtendedCoerciveDefs` and `Breakdown.ModeWeights.IsAdmissible` in
`NavierStokes.Unforced.Cert.CoerciveStatement`. The main result is used by
`Breakdown.Coercive.modeDensitySmoothHolds_of`, and the bound of `‖∇²convD‖` in
`NavierStokes.Unforced.Cert.CoerciveDensityPassageRestBound`.

The module uses the shared lemmas `Breakdown.scaledField` of `NavierStokes.Unforced.Space.Coord`.

The module uses the shared lemmas `Breakdown.cnormSq_modeVel_scaledField` of
`NavierStokes.Unforced.Cert.CoerciveStatementLemmas`.

## What stays open

`ModeSquareSumHolds` is a hypothesis of the main result. The module gives finiteness, with
constants that are not computed.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothDensity

open PairingSplitInternal (periodMeasure)
open ModeL2Internal (IsSquareField)

namespace BaseBound

variable {P : ℝ} {v : ℝ → Space → Space}

theorem norm_secondDerivField (σ : ℝ) (y : Space) :
    ‖secondDerivField v σ y‖ = ‖iteratedFDeriv ℝ 2 (v σ) y‖ := by
  unfold secondDerivField
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

theorem secondDeriv_facts (hv : IsSmoothPerturbation P v) :
    AEStronglyMeasurable (fun z : ℝ × Space => secondDerivField v z.1 z.2) volume ∧ IsTimePeriodic (secondDerivField v) ∧
      periodLIntegral (fun σ y => secondDerivSq (secondDerivField v σ y)) < ⊤ := by
  refine ⟨(Internal.PieceAbsorb.measurable_secondDeriv_slice (smooth_two hv)).aestronglyMeasurable, fun σ y => ?_, ?_⟩
  · unfold secondDerivField
    rw [show v (σ + 1) = v σ from funext (hv.periodic σ)]
  · refine lt_top_of_le (c := 9) (by norm_num) (fun σ y => ?_) (hv.derivatives_finite 2 (by norm_num))
    rw [← norm_secondDerivField]
    exact secondDerivSq_le _

theorem grad_facts (hv : IsSmoothPerturbation P v) :
    AEStronglyMeasurable (fun z : ℝ × Space => gradField v z.1 z.2) volume ∧ IsTimePeriodic (gradField v) ∧
      periodLIntegral (fun σ y => matSq (gradField v σ y)) < ⊤ := by
  refine ⟨(continuous_fderiv_slice (smooth_two hv)).aestronglyMeasurable,
    fun σ y => ?_, ?_⟩
  · unfold gradField
    rw [show v (σ + 1) = v σ from funext (hv.periodic σ)]
  · refine lt_top_of_le (c := 3) (by norm_num) (fun σ y => ?_) (hv.derivatives_finite 1 le_rfl)
    rw [norm_iteratedFDeriv_one]
    exact matNorm_le _

theorem scaled_facts (hv : IsSmoothPerturbation P v) :
    AEStronglyMeasurable (fun z : ℝ × Space => scaledField v z.1 z.2) volume ∧ IsTimePeriodic (scaledField v) ∧
      periodLIntegral (fun σ y => ‖scaledField v σ y‖ ^ 2) < ⊤ := by
  have hc : Continuous (fun z : ℝ × Space => (1 + ‖z.2‖)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun z => by positivity
  refine ⟨(hc.smul hv.smooth.continuous).aestronglyMeasurable, fun σ y => ?_, ?_⟩
  · unfold scaledField
    rw [hv.periodic σ y]
  · have e : (fun σ y => ‖scaledField v σ y‖ ^ 2) = fun σ y => ‖v σ y‖ ^ 2 / (1 + ‖y‖) ^ 2 := by
      funext σ y
      have hpos : 0 < 1 + ‖y‖ := by positivity
      unfold scaledField
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_pow, div_eq_inv_mul]
    rw [e]
    exact hv.weighted_finite

end BaseBound

namespace BaseBound

variable {C : Type} {m : ModeWeights C} {P : ℝ} {b : FlowBounds C} {w : Space → ℝ} {v : ℝ → Space → Space}
  {w₀ epsSup epsGradSup ratio : ℝ}

theorem secondDerivD_bound (hm : m.IsAdmissible P b w w₀ epsSup epsGradSup ratio) :
    ∃ HD, ∀ c y, ModeWeights.secondDerivNorm (m.convD c) y ≤ HD := by
  obtain ⟨BD, hBD⟩ := hm.convD_decay
  have hK : ∀ c, ∃ K, ∀ y ∈ Metric.closedBall (0 : Space) 1, ‖iteratedFDeriv ℝ 2 (m.convD c) y‖ ≤ K :=
    fun c => (isCompact_closedBall 0 1).exists_bound_of_continuousOn
      ((ContDiff.continuous_iteratedFDeriv (m := 2) le_rfl (hm.convD_smooth c)).continuousOn)
  choose K hK using hK
  have := hm.finite_classes
  have := Fintype.ofFinite C
  refine ⟨|BD| + ∑ c, |K c|, fun c y => ?_⟩
  unfold ModeWeights.secondDerivNorm
  have hKc : |K c| ≤ ∑ c, |K c| := Finset.single_le_sum (fun c _ => abs_nonneg (K c)) (Finset.mem_univ c)
  have hs : 0 ≤ ∑ c, |K c| := Finset.sum_nonneg fun c _ => abs_nonneg (K c)
  by_cases hy : ‖y‖ ≤ 1
  · have h := hK c y (by simpa using hy)
    linarith [le_abs_self (K c), abs_nonneg BD]
  · replace hy := not_le.1 hy
    have h2 := hBD c y 2 le_rfl
    have hn := norm_nonneg (iteratedFDeriv ℝ 2 (m.convD c) y)
    have h1 : 1 ≤ ‖y‖ ^ 2 := by nlinarith
    have : ‖iteratedFDeriv ℝ 2 (m.convD c) y‖ ≤ BD := by nlinarith
    linarith [le_abs_self BD]

end BaseBound

namespace BaseBound

variable {C : Type} {m : ModeWeights C} {P : ℝ} {b : FlowBounds C} {w : Space → ℝ} {v : ℝ → Space → Space}
  {w₀ epsSup epsGradSup ratio : ℝ}

theorem pointwise (hm : m.IsAdmissible P b w w₀ epsSup epsGradSup ratio) (hwb : ∃ B, ∀ y, w y ≤ B) :
    ∃ A BZ : ℝ, 0 ≤ A ∧ 0 ≤ BZ ∧ ∀ ι σ y,
      ENNReal.ofReal (-modeValues v ι σ y (baseDensity m.convD m.convZ (m.classOf ι) m.c w y)) ≤
        ENNReal.ofReal A * ENNReal.ofReal (cnormSq (modeSecondDeriv ι (secondDerivField v) σ y))
          + ENNReal.ofReal A * ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) σ y))
          + ENNReal.ofReal BZ * ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) σ y)) := by
  obtain ⟨BD, hBD⟩ := hm.convD_decay
  obtain ⟨BZ, hBZ⟩ := hm.convZ_decay
  obtain ⟨Bw, hBw⟩ := hwb
  obtain ⟨HD, hHD⟩ := secondDerivD_bound hm
  have hc := hm.c_pos
  have hBZ0 : 0 ≤ BZ := by
    have := hBZ (m.classOf 0) 0 0 (by norm_num)
    exact (mul_nonneg (by positivity) (norm_nonneg _)).trans this
  set A := m.c + BD + 1 + BZ + |HD| + m.c * |Bw| with hAdef
  have hBD0 : 0 ≤ BD := by
    have := hBD (m.classOf 0) 0 0 (by norm_num)
    exact (mul_nonneg (by positivity) (norm_nonneg _)).trans this
  have hA : 0 ≤ A := by
    rw [hAdef]
    have := abs_nonneg HD
    have := mul_nonneg hc.le (abs_nonneg Bw)
    linarith
  refine ⟨730 * A, BZ, by positivity, hBZ0, fun ι σ y => ?_⟩
  set h := cnormSq (modeSecondDeriv ι (secondDerivField v) σ y) with hh
  set g := cnormSq (modeGrad ι (gradField v) σ y) with hg
  have hh0 : 0 ≤ h := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg0 : 0 ≤ g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := cnormSq_modeVel_scaledField v ι σ y
  have hv0 : 0 ≤ cnormSq (modeVel ι v σ y) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsn : 0 ≤ cnormSq (modeVel ι (scaledField v) σ y) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hxc : cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι (secondDerivField v) σ y)) ≤ 729 * h :=
    Internal.PieceAbsorb.cnormSq_curlGradOfSecondDeriv_le _
  have hxo : cnormSq (curlOfGrad (modeGrad ι (gradField v) σ y)) ≤ 243 * g :=
    Internal.PieceAbsorb.cnormSq_curlOfGrad_le _
  have hc0 : 0 ≤ cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι (secondDerivField v) σ y)) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ho0 : 0 ≤ cnormSq (curlOfGrad (modeGrad ι (gradField v) σ y)) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd0 := hm.convD_nonneg (m.classOf ι) y
  have hdB : m.convD (m.classOf ι) y ≤ BD := by
    have := hBD (m.classOf ι) y 0 (by norm_num)
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hz : |m.convZ (m.classOf ι) y| ≤ BZ := by
    have := hBZ (m.classOf ι) y 0 (by norm_num)
    rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hhz : (1 + ‖y‖) ^ 2 * ModeWeights.secondDerivNorm (m.convZ (m.classOf ι)) y ≤ BZ :=
    hBZ (m.classOf ι) y 2 le_rfl
  have key := neg_sum_five_mul_le (c := m.c) (d := m.convD (m.classOf ι) y) (z := m.convZ (m.classOf ι) y)
    (hd := ModeWeights.secondDerivNorm (m.convD (m.classOf ι)) y) (hz := ModeWeights.secondDerivNorm (m.convZ (m.classOf ι)) y)
    (w := w y) (r := ‖y‖) (X2 := h) (Xc := cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι (secondDerivField v) σ y)))
    (Xo := cnormSq (curlOfGrad (modeGrad ι (gradField v) σ y))) (X1 := g)
    (X0 := cnormSq (modeVel ι v σ y)) hc hd0 hdB hz (hHD _ y) (hBw y) (by positivity) hhz hh0 hc0 ho0 hg0 hv0
  have hval : modeValues v ι σ y (baseDensity m.convD m.convZ (m.classOf ι) m.c w y) =
      (m.convD (m.classOf ι) y - m.c) * h
        + (1 - m.convD (m.classOf ι) y) * cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι (secondDerivField v) σ y))
        + (1 / 4 - m.convZ (m.classOf ι) y) * cnormSq (curlOfGrad (modeGrad ι (gradField v) σ y))
        + (m.convZ (m.classOf ι) y - ModeWeights.secondDerivNorm (m.convD (m.classOf ι)) y - m.c * w y) * g
        - ModeWeights.secondDerivNorm (m.convZ (m.classOf ι)) y * cnormSq (modeVel ι v σ y) := by
    unfold modeValues baseDensity
    rw [Real.sq_sqrt hh0, Real.sq_sqrt hc0, Real.sq_sqrt ho0, Real.sq_sqrt hg0, Real.sq_sqrt hv0]
  have hAin : A * (h + cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι (secondDerivField v) σ y))
      + cnormSq (curlOfGrad (modeGrad ι (gradField v) σ y)) + g) ≤ 730 * A * h + 730 * A * g := by
    nlinarith [mul_le_mul_of_nonneg_left hxc hA, mul_le_mul_of_nonneg_left hxo hA,
      mul_nonneg hA hh0, mul_nonneg hA hg0]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hBZ0, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg hBZ0 hsn)]
  apply ENNReal.ofReal_le_ofReal
  rw [hval, hs]
  linarith

end BaseBound

namespace BaseBound

theorem lint3 {μ : Measure (ℝ × Space)} {a b c : ℝ≥0∞} {f g h : ℝ × Space → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤) :
    ∫⁻ x, (a * f x + b * g x + c * h x) ∂μ = a * ∫⁻ x, f x ∂μ + b * ∫⁻ x, g x ∂μ + c * ∫⁻ x, h x ∂μ := by
  have h1 : ∫⁻ x, (a * f x + b * g x + c * h x) ∂μ = ∫⁻ x, (a * f x + b * g x) ∂μ + ∫⁻ x, c * h x ∂μ :=
    lintegral_add_left' ((hf.const_mul a).add (hg.const_mul b)) _
  have h2 : ∫⁻ x, (a * f x + b * g x) ∂μ = ∫⁻ x, a * f x ∂μ + ∫⁻ x, b * g x ∂μ :=
    lintegral_add_left' (hf.const_mul a) _
  rw [h1, h2, lintegral_const_mul' _ _ ha, lintegral_const_mul' _ _ hb, lintegral_const_mul' _ _ hc]

end BaseBound

variable {C : Type} {m : ModeWeights C} {P : ℝ} {b : FlowBounds C} {w : Space → ℝ} {W v : ℝ → Space → Space}
  {w₀ epsSup epsGradSup ratio : ℝ}

theorem base_neg_finite (hPars : ModeSquareSumHolds) (hm : m.IsAdmissible P b w w₀ epsSup epsGradSup ratio)
    (hwb : ∃ B, ∀ y, w y ≤ B) (hv : IsSmoothPerturbation P v) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι,
      ENNReal.ofReal (-modeValues v ι σ y (baseDensity m.convD m.convZ (m.classOf ι) m.c w y))) < ⊤ := by
  obtain ⟨A, BZ, _, _, hpt⟩ := BaseBound.pointwise (v := v) hm hwb
  obtain ⟨hH1, hH2, hH3⟩ := BaseBound.secondDeriv_facts hv
  obtain ⟨hG1, hG2, hG3⟩ := BaseBound.grad_facts hv
  obtain ⟨hS1, hS2, hS3⟩ := BaseBound.scaled_facts hv
  have mh : ∀ ι, AEMeasurable (fun z : ℝ × Space =>
      ENNReal.ofReal (cnormSq (modeSecondDeriv ι (secondDerivField v) z.1 z.2))) periodMeasure := fun ι =>
    Internal.PieceAbsorb.aemeasurable_ofReal_cnormSq (Internal.PieceAbsorb.aemeasurable_modeSecondDeriv hH1 ι)
  have mg : ∀ ι, AEMeasurable (fun z : ℝ × Space =>
      ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) z.1 z.2))) periodMeasure := fun ι =>
    Internal.PieceAbsorb.aemeasurable_ofReal_cnormSq ((aemeasurable_pi_iff.2 fun ij =>
      (Internal.FieldModes.aestronglyMeasurable_modeGrad hG1 ι ij).aemeasurable).mono_ac PairingSplitInternal.period_ac)
  have ms : ∀ ι, AEMeasurable (fun z : ℝ × Space =>
      ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) z.1 z.2))) periodMeasure := fun ι =>
    Internal.PieceAbsorb.aemeasurable_ofReal_cnormSq ((aemeasurable_pi_iff.2 fun i =>
      (Internal.FieldModes.aestronglyMeasurable_modeVel hS1 ι i).aemeasurable).mono_ac PairingSplitInternal.period_ac)
  have mF : ∀ ι, AEMeasurable (fun z : ℝ × Space =>
      ENNReal.ofReal A * ENNReal.ofReal (cnormSq (modeSecondDeriv ι (secondDerivField v) z.1 z.2))
        + ENNReal.ofReal A * ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) z.1 z.2))
        + ENNReal.ofReal BZ * ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) z.1 z.2))) periodMeasure :=
    fun ι => (((mh ι).const_mul _).add ((mg ι).const_mul _)).add ((ms ι).const_mul _)
  have fh : (∑' ι, ∫⁻ z, ENNReal.ofReal (cnormSq (modeSecondDeriv ι (secondDerivField v) z.1 z.2)) ∂periodMeasure) < ⊤ := by
    have e : ∀ ι, (∫⁻ z, ENNReal.ofReal (cnormSq (modeSecondDeriv ι (secondDerivField v) z.1 z.2)) ∂periodMeasure) =
        ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeSecondDeriv ι (secondDerivField v) σ y)) :=
      fun ι => lintegral_prod _ (mh ι)
    simp only [e]
    rw [← hPars.2.2.1 _ hH1 hH2 hH3]
    exact hH3
  have fg : (∑' ι, ∫⁻ z, ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) z.1 z.2)) ∂periodMeasure) < ⊤ := by
    have e : ∀ ι, (∫⁻ z, ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) z.1 z.2)) ∂periodMeasure) =
        ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) σ y)) :=
      fun ι => lintegral_prod _ (mg ι)
    simp only [e]
    rw [← hPars.2.1 _ hG1 hG2 hG3]
    exact hG3
  have fs : (∑' ι, ∫⁻ z, ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) z.1 z.2)) ∂periodMeasure)
      < ⊤ := by
    have e : ∀ ι, (∫⁻ z, ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) z.1 z.2)) ∂periodMeasure) =
        ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) σ y)) :=
      fun ι => lintegral_prod _ (ms ι)
    simp only [e]
    rw [← hPars.1 _ hS1 hS2 hS3]
    exact hS3
  calc (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι,
        ENNReal.ofReal (-modeValues v ι σ y (baseDensity m.convD m.convZ (m.classOf ι) m.c w y)))
      ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ∑' ι,
        (ENNReal.ofReal A * ENNReal.ofReal (cnormSq (modeSecondDeriv ι (secondDerivField v) σ y))
          + ENNReal.ofReal A * ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) σ y))
          + ENNReal.ofReal BZ * ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) σ y))) :=
        lintegral_mono fun σ => lintegral_mono fun y => tsum_le_tsum fun ι => hpt ι σ y
    _ = ∫⁻ z, ∑' ι, (ENNReal.ofReal A * ENNReal.ofReal (cnormSq (modeSecondDeriv ι (secondDerivField v) z.1 z.2))
          + ENNReal.ofReal A * ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) z.1 z.2))
          + ENNReal.ofReal BZ * ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) z.1 z.2)))
          ∂periodMeasure := (lintegral_prod _ (AEMeasurable.tsum mF)).symm
    _ = ∑' ι, ∫⁻ z, (ENNReal.ofReal A * ENNReal.ofReal (cnormSq (modeSecondDeriv ι (secondDerivField v) z.1 z.2))
          + ENNReal.ofReal A * ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) z.1 z.2))
          + ENNReal.ofReal BZ * ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) z.1 z.2)))
          ∂periodMeasure := lintegral_tsum mF
    _ = ∑' ι, (ENNReal.ofReal A * ∫⁻ z, ENNReal.ofReal (cnormSq (modeSecondDeriv ι (secondDerivField v) z.1 z.2)) ∂periodMeasure
          + ENNReal.ofReal A * ∫⁻ z, ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) z.1 z.2)) ∂periodMeasure
          + ENNReal.ofReal BZ * ∫⁻ z, ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) z.1 z.2))
            ∂periodMeasure) := by
        congr 1
        funext ι
        exact BaseBound.lint3 (mh ι) (mg ι) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal A * (∑' ι, ∫⁻ z, ENNReal.ofReal (cnormSq (modeSecondDeriv ι (secondDerivField v) z.1 z.2)) ∂periodMeasure)
          + ENNReal.ofReal A * (∑' ι, ∫⁻ z, ENNReal.ofReal (cnormSq (modeGrad ι (gradField v) z.1 z.2))
            ∂periodMeasure)
          + ENNReal.ofReal BZ * (∑' ι, ∫⁻ z, ENNReal.ofReal (cnormSq (modeVel ι (scaledField v) z.1 z.2))
            ∂periodMeasure) := by
        rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
          ENNReal.tsum_mul_left]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top fh,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top fg⟩, ENNReal.mul_lt_top ENNReal.ofReal_lt_top fs⟩

end Internal.SmoothDensity

end Coercive

end Breakdown

/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveNodes
public import NavierStokes.Unforced.Cert.CoercivePieceAbsorb
public import NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityRest

/-!
# The stretch form and the vorticity energy of a smooth perturbation are integrable

To add lower bounds, the integral of `|∇ curl v|² + ¼ |curl v|² + stretchForm` over a period is
split into the vorticity energy and the positive and negative parts of the stretch form.
`Breakdown.Coercive.Internal.SmoothPieceDensity.energy_split` proves the split for a smooth
perturbation `v` and a decaying `C²` profile `W`, with finite integrals of both parts. The stretch
form is bounded by a constant times `|∇v|² + |v|²/(1 + |y|)²`, which is integrable over a period.
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceDensity` uses the split.

## Motivation

The energy identity gives the pairing of the right side with `-Δv` as one integral of three
terms. To add lower bounds, this integral must be split into the vorticity energy and the
positive and negative parts of the stretch form. This module proves the integrability that
the split needs. It serves the coercive theorems (chains coercive and cell;
question `unforced`).

## The idea

The stretch form is a sum of products of two factors from `v`, `∇v` with one factor from
`∇W`, `∇²W`. The profile decays, `|∇W| ≤ D/(1 + |y|)²` and `|∇²W| ≤ D/(1 + |y|)³`. So the
stretch form is bounded by a constant times `|∇v|² + |v|²/(1 + |y|)²`, which is integrable
over a period for a smooth perturbation. The density `|∇ curl v|² + ¼ |curl v|²` of the
vorticity energy is bounded by a constant times `|∇²v|² + |∇v|²`. For an integrable `S`,
`∫ S = ∫ S⁺ - ∫ S⁻`, and this gives the split.

## Main results

* **all** `Breakdown.Coercive.Internal.SmoothPieceDensity.energy_split`: for a `C²` profile `W`
  with decay and a smooth perturbation `v`, the positive and the negative part of the stretch
  form are almost everywhere measurable and have finite integrals over a period, and the
  integral of `|∇ curl v|² + ¼ |curl v|² + stretchForm` is `vorticityEnergy v` plus the
  integral of the positive part minus the integral of the negative part.
* **all** `Breakdown.Coercive.Internal.SmoothPieceDensity.stretch_integrable_slab`,
  `Breakdown.Coercive.Internal.SmoothPieceDensity.aemeasurable_stretch_slab`: under the same
  hypotheses the stretch form is integrable on one period times space; it is almost everywhere
  measurable for every `C²` profile.
* **all** `Breakdown.Coercive.Internal.SmoothPieceDensity.vorticity_integrable_slab`: for a
  smooth perturbation the density of the vorticity energy is integrable on one period times
  space.

The module has no further public declarations.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveSmoothEnergyIdentityRest`.
`Breakdown.Coercive.pieceDensitySmoothHolds_of` uses the split after the energy identity
`Breakdown.Coercive.EnergyIdentitySmoothHolds`.
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityEnergy` uses the integrability of the
vorticity energy.

## What stays open

Nothing: the lemmas are proved as stated. The energy identity itself is not proved here.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothPieceDensity

open Internal.PieceAbsorb SmoothEnergyIdentityInternal SmoothEnergyIdentityInternal.Rest EnergyIdentityInternal

section Pieces

variable {C : Type} {nE nM : ℕ} (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (w : Space → ℝ)
  (W v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
  (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))

theorem aemeasurable_stretch_slab (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2))
    (hv : IsSmoothPerturbation P v) :
    AEMeasurable (fun z : ℝ × Space => stretchForm W v (gradField v) z.1 z.2) slabMeasure := by
  have h2 : ContDiff ℝ 2 (fun z : ℝ × Space => v z.1 z.2) := hv.smooth.of_le (by norm_cast)
  have hvm : AEStronglyMeasurable (fun z : ℝ × Space => v z.1 z.2) volume := h2.continuous.aestronglyMeasurable
  have hGm : AEStronglyMeasurable (fun z : ℝ × Space => gradField v z.1 z.2) volume :=
    (continuous_fderiv_slice h2).aestronglyMeasurable
  rw [slabMeasure_eq]
  exact (aem_stretchForm hW hvm hGm).restrict

theorem stretch_integrable_slab (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2))
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hv : IsSmoothPerturbation P v) :
    Integrable (fun z : ℝ × Space => stretchForm W v (gradField v) z.1 z.2) slabMeasure := by
  obtain ⟨D, hD⟩ := hWdecay
  have hD0 : 0 ≤ D := by
    have := hD 0 0 0 (by norm_num)
    simp at this
    exact (norm_nonneg _).trans this
  have h0 := hv.smooth
  have j1 : ContDiff ℝ ∞ (fun z : ℝ × Space => fderiv ℝ (v z.1) z.2) :=
    joint_partial v h0 (by simp) (by simp)
  have c0 : Continuous (fun z : ℝ × Space => v z.1 z.2) := h0.continuous
  have c1 := j1.continuous
  have i0 := joint_integrable (fun σ y => ‖v σ y‖ ^ 2 / (1 + ‖y‖) ^ 2)
    (by
      refine Continuous.div ((continuous_norm.comp c0).pow 2)
        ((continuous_const.add (continuous_norm.comp continuous_snd)).pow 2) (fun z => by positivity))
    (fun σ y => by positivity) hv.weighted_finite
  have e1 : (fun σ y => ‖iteratedFDeriv ℝ 1 (v σ) y‖ ^ 2) = fun σ y => ‖fderiv ℝ (v σ) y‖ ^ 2 := by
    funext σ y
    rw [norm_iteratedFDeriv_one]
  have p1 := hv.derivatives_finite 1 le_rfl
  rw [e1] at p1
  have i1 := joint_integrable (fun σ y => ‖fderiv ℝ (v σ) y‖ ^ 2) ((continuous_norm.comp c1).pow 2)
    (fun σ y => by positivity) p1
  have hM0 : 0 ≤ 81 * ‖curlCLM‖ + 729 / 2 := by positivity
  refine Integrable.mono' ((i1.const_mul (9 * ‖curlCLM‖ ^ 2 * D + (81 * ‖curlCLM‖ + 729 / 2) * D / 2)).add
    (i0.const_mul ((81 * ‖curlCLM‖ + 729 / 2) * D / 2)))
    (aemeasurable_stretch_slab P W v hW hv).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun z => ?_)
  obtain ⟨σ, y⟩ := z
  simp only [Pi.add_apply]
  have hWσ1 := hD σ y 1 (by norm_num)
  have hWσ2 := hD σ y 2 (by norm_num)
  rw [norm_iteratedFDeriv_one] at hWσ1
  rw [norm_iter_two] at hWσ2
  have hy1 : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have dWle : ‖fderiv ℝ (W σ) y‖ ≤ D := by
    refine hWσ1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (1 + ‖y‖) ^ (1 + 1) := one_le_pow₀ hy1
    nlinarith
  have h3 : ‖fderiv ℝ (fun x => fderiv ℝ (W σ) x) y‖ ≤ D / (1 + ‖y‖) := by
    refine hWσ2.trans ?_
    apply div_le_div_of_nonneg_left hD0 (by positivity)
    calc 1 + ‖y‖ = (1 + ‖y‖) ^ 1 := (pow_one _).symm
      _ ≤ (1 + ‖y‖) ^ (2 + 1) := pow_le_pow_right₀ hy1 (by norm_num)
  have hWle : ‖fderiv ℝ (fun x => fderiv ℝ (W σ) x) y‖ * ‖v σ y‖ ≤ D * (‖v σ y‖ / (1 + ‖y‖)) := by
    calc ‖fderiv ℝ (fun x => fderiv ℝ (W σ) x) y‖ * ‖v σ y‖
        ≤ D / (1 + ‖y‖) * ‖v σ y‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ = D * (‖v σ y‖ / (1 + ‖y‖)) := by ring
  have hst : |stretchForm W v (gradField v) σ y| ≤
      3 * (3 * (‖curlCLM‖ * ‖fderiv ℝ (v σ) y‖ * ‖fderiv ℝ (W σ) y‖ * (‖curlCLM‖ * ‖fderiv ℝ (v σ) y‖)))
        + (81 * ‖curlCLM‖ + 729 / 2) * (‖fderiv ℝ (fun x => fderiv ℝ (W σ) x) y‖ * ‖v σ y‖)
          * ‖fderiv ℝ (v σ) y‖ :=
    (stretch_le (fderiv ℝ (v σ) y) (fderiv ℝ (W σ) y) (fderiv ℝ (fun x => fderiv ℝ (W σ) x) y)
      (v σ y)).trans (le_of_eq (by ring))
  have hB0 : 0 ≤ ‖fderiv ℝ (v σ) y‖ := norm_nonneg _
  have hA0 : 0 ≤ ‖v σ y‖ / (1 + ‖y‖) := by positivity
  have q1 : 3 * (3 * (‖curlCLM‖ * ‖fderiv ℝ (v σ) y‖ * ‖fderiv ℝ (W σ) y‖ * (‖curlCLM‖ * ‖fderiv ℝ (v σ) y‖)))
      ≤ 9 * ‖curlCLM‖ ^ 2 * D * ‖fderiv ℝ (v σ) y‖ ^ 2 := by
    have e : 3 * (3 * (‖curlCLM‖ * ‖fderiv ℝ (v σ) y‖ * ‖fderiv ℝ (W σ) y‖ * (‖curlCLM‖ * ‖fderiv ℝ (v σ) y‖)))
        = 9 * ‖curlCLM‖ ^ 2 * ‖fderiv ℝ (v σ) y‖ ^ 2 * ‖fderiv ℝ (W σ) y‖ := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left dWle (by positivity : (0 : ℝ) ≤ 9 * ‖curlCLM‖ ^ 2 * ‖fderiv ℝ (v σ) y‖ ^ 2)]
  have q2 : (81 * ‖curlCLM‖ + 729 / 2) * (‖fderiv ℝ (fun x => fderiv ℝ (W σ) x) y‖ * ‖v σ y‖)
        * ‖fderiv ℝ (v σ) y‖
      ≤ (81 * ‖curlCLM‖ + 729 / 2) * D / 2 * (‖fderiv ℝ (v σ) y‖ ^ 2 + (‖v σ y‖ / (1 + ‖y‖)) ^ 2) := by
    have s1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWle hM0) hB0
    have s2 : (‖v σ y‖ / (1 + ‖y‖)) * ‖fderiv ℝ (v σ) y‖
        ≤ (‖fderiv ℝ (v σ) y‖ ^ 2 + (‖v σ y‖ / (1 + ‖y‖)) ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖v σ y‖ / (1 + ‖y‖) - ‖fderiv ℝ (v σ) y‖)]
    have s3 := mul_le_mul_of_nonneg_left s2 (mul_nonneg hM0 hD0)
    calc _ ≤ (81 * ‖curlCLM‖ + 729 / 2) * (D * (‖v σ y‖ / (1 + ‖y‖))) * ‖fderiv ℝ (v σ) y‖ := s1
      _ = (81 * ‖curlCLM‖ + 729 / 2) * D * ((‖v σ y‖ / (1 + ‖y‖)) * ‖fderiv ℝ (v σ) y‖) := by ring
      _ ≤ (81 * ‖curlCLM‖ + 729 / 2) * D * ((‖fderiv ℝ (v σ) y‖ ^ 2 + (‖v σ y‖ / (1 + ‖y‖)) ^ 2) / 2) := s3
      _ = _ := by ring
  rw [Real.norm_eq_abs]
  refine hst.trans ((add_le_add q1 q2).trans (le_of_eq ?_))
  rw [div_pow]
  ring

/-- For a smooth perturbation `v` with vorticity `ω = curl v`, the density `|∇ω|² + ¼ |ω|²` of the
vorticity energy is integrable on one period times space. -/
theorem vorticity_integrable_slab (hv : IsSmoothPerturbation P v) :
    Integrable (fun z : ℝ × Space => matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v z.1) x)) z.2)
      + (1 / 4 : ℝ) * ‖curlVec (fderiv ℝ (v z.1) z.2)‖ ^ 2) slabMeasure := by
  have h0 := hv.smooth
  have j1 : ContDiff ℝ ∞ (fun z : ℝ × Space => fderiv ℝ (v z.1) z.2) :=
    joint_partial v h0 (by simp) (by simp)
  have j2 : ContDiff ℝ ∞ (fun z : ℝ × Space => fderiv ℝ (fun x => fderiv ℝ (v z.1) x) z.2) :=
    joint_partial (fun σ x => fderiv ℝ (v σ) x) j1 (by simp) (by simp)
  have j3 : ContDiff ℝ ∞ (fun z : ℝ × Space => fderiv ℝ (fun x => curlCLM (fderiv ℝ (v z.1) x)) z.2) :=
    joint_partial (fun σ x => curlCLM (fderiv ℝ (v σ) x)) (curlCLM.contDiff.comp j1) (by simp) (by simp)
  have c1 := j1.continuous
  have c2 := j2.continuous
  have c3 := j3.continuous
  have e1 : (fun σ y => ‖iteratedFDeriv ℝ 1 (v σ) y‖ ^ 2) = fun σ y => ‖fderiv ℝ (v σ) y‖ ^ 2 := by
    funext σ y
    rw [norm_iteratedFDeriv_one]
  have e2 : (fun σ y => ‖iteratedFDeriv ℝ 2 (v σ) y‖ ^ 2) =
      fun σ y => ‖fderiv ℝ (fun x => fderiv ℝ (v σ) x) y‖ ^ 2 := by
    funext σ y
    rw [norm_iter_two]
  have p1 := hv.derivatives_finite 1 le_rfl
  have p2 := hv.derivatives_finite 2 (by norm_num)
  rw [e1] at p1
  rw [e2] at p2
  have i1 := joint_integrable (fun σ y => ‖fderiv ℝ (v σ) y‖ ^ 2) ((continuous_norm.comp c1).pow 2)
    (fun σ y => by positivity) p1
  have i2 := joint_integrable (fun σ y => ‖fderiv ℝ (fun x => fderiv ℝ (v σ) x) y‖ ^ 2)
    ((continuous_norm.comp c2).pow 2) (fun σ y => by positivity) p2
  have hdv : ∀ σ y, fderiv ℝ (fun x => curlVec (fderiv ℝ (v σ) x)) y =
      curlCLM.comp (fderiv ℝ (fun x => fderiv ℝ (v σ) x) y) := by
    intro σ y
    have hd : DifferentiableAt ℝ (fun x => fderiv ℝ (v σ) x) y := by
      have hs : ContDiff ℝ ∞ (v σ) := h0.comp (contDiff_const.prodMk contDiff_id)
      exact ((hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y
    exact fderiv_clm_left curlCLM hd
  refine Integrable.mono' ((i2.const_mul (3 * ‖curlCLM‖ ^ 2)).add (i1.const_mul (‖curlCLM‖ ^ 2 / 4))) ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    simp only [matSq, ← curlCLM_apply]
    fun_prop
  · refine Filter.Eventually.of_forall (fun z => ?_)
    obtain ⟨σ, y⟩ := z
    simp only [Pi.add_apply]
    have hfr : matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v σ) x)) y) ≤
        3 * ‖curlCLM‖ ^ 2 * ‖fderiv ℝ (fun x => fderiv ℝ (v σ) x) y‖ ^ 2 := by
      rw [hdv]
      refine (matNorm_le _).trans ?_
      have h1 := ContinuousLinearMap.opNorm_comp_le curlCLM (fderiv ℝ (fun x => fderiv ℝ (v σ) x) y)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow] at h2
      linarith
    have hcu : ‖curlVec (fderiv ℝ (v σ) y)‖ ^ 2 ≤ ‖curlCLM‖ ^ 2 * ‖fderiv ℝ (v σ) y‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (EnergyIdentityInternal.curl_norm_le (fderiv ℝ (v σ) y)) 2
      rwa [mul_pow] at h2
    have hf0 := matSq_nonneg (fderiv ℝ (fun x => curlVec (fderiv ℝ (v σ) x)) y)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith

theorem energy_split (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (_hWp : IsTimePeriodic W)
    (_hWdiv : ∀ σ y, divergenceAt (W σ) y = 0)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hv : IsSmoothPerturbation P v) :
    AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (stretchForm W v (gradField v) z.1 z.2)) slabMeasure ∧
      AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (-stretchForm W v (gradField v) z.1 z.2)) slabMeasure ∧
      (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (stretchForm W v (gradField v) σ y)) < ⊤ ∧
      (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-stretchForm W v (gradField v) σ y)) < ⊤ ∧
      ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v σ) x)) y)
        + (1 / 4 : ℝ) * ‖curlVec (fderiv ℝ (v σ) y)‖ ^ 2 + stretchForm W v (gradField v) σ y)
        = vorticityEnergy v
          + ((∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (stretchForm W v (gradField v) σ y)).toReal
            - (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-stretchForm W v (gradField v) σ y)).toReal) := by
  have hf := stretch_integrable_slab P W v hW hWdecay hv
  have ha := vorticity_integrable_slab P v hv
  have hfm := aemeasurable_stretch_slab P W v hW hv
  have mp : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (stretchForm W v (gradField v) z.1 z.2))
      slabMeasure := ENNReal.measurable_ofReal.comp_aemeasurable hfm
  have mn : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (-stretchForm W v (gradField v) z.1 z.2))
      slabMeasure := ENNReal.measurable_ofReal.comp_aemeasurable hfm.neg
  have ep : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (stretchForm W v (gradField v) σ y))
      = ∫⁻ z, ENNReal.ofReal (stretchForm W v (gradField v) z.1 z.2) ∂slabMeasure := (lintegral_prod _ mp).symm
  have en : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (-stretchForm W v (gradField v) σ y))
      = ∫⁻ z, ENNReal.ofReal (-stretchForm W v (gradField v) z.1 z.2) ∂slabMeasure := (lintegral_prod _ mn).symm
  refine ⟨mp, mn, ?_, ?_, ?_⟩
  · rw [ep]
    exact hf.lintegral_lt_top
  · rw [en]
    exact hf.neg.lintegral_lt_top
  · have e1 : (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v σ) x)) y)
        + (1 / 4 : ℝ) * ‖curlVec (fderiv ℝ (v σ) y)‖ ^ 2 + stretchForm W v (gradField v) σ y))
        = ∫ z, ((matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v z.1) x)) z.2)
          + (1 / 4 : ℝ) * ‖curlVec (fderiv ℝ (v z.1) z.2)‖ ^ 2) + stretchForm W v (gradField v) z.1 z.2)
          ∂slabMeasure := (integral_prod _ (ha.add hf)).symm
    have e2 : vorticityEnergy v = ∫ z, (matSq (fderiv ℝ (fun x => curlVec (fderiv ℝ (v z.1) x)) z.2)
          + (1 / 4 : ℝ) * ‖curlVec (fderiv ℝ (v z.1) z.2)‖ ^ 2) ∂slabMeasure := (integral_prod _ ha).symm
    rw [e1, integral_add ha hf, e2, ep, en, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]

end Pieces

end Internal.SmoothPieceDensity

end Coercive

end Breakdown

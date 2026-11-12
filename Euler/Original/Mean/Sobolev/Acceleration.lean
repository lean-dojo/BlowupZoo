/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Mean.Fixed.CoefficientGevrey

public import Euler.Original.Mean.Continuous.AccelerationGevrey
public import Euler.Analysis.Time.Lp.Acceleration.Sobolev

/-!
# Sobolev bounds for the mean acceleration

This is the Gevrey estimate for the coordinate acceleration `z_tt` of (3.24), in the fixed-order
external word blocks of Lemma 3.2. The acceleration is controlled at one shift above the
velocity and forcing, with the same radius.

## Main results

* `meanAcceleration_translation_block_gevrey`: the Gevrey bound for `z_tt`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3 and Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4 and 8.
-/

public section

noncomputable section

namespace Euler.MeanAccelerationSobolev

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal
  Euler.MeanTimeTranslation Euler.MeanOperatorTranslation Euler.MeanVariationalInverse
  Euler.MeanGramTranslation Euler.MeanAccelerationGevrey Euler.TimeLp
  Euler.MeanFixedCoefficientRegularity Euler.MeanFixedCoefficientGevrey Euler.TimeLpGramSobolev
  Euler.TimeLpAccelerationSobolev Euler.ParameterWordGevrey Euler.Gevrey
open scoped ContDiff

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) :=
  inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) :=
  inferInstance


variable {ι : Type*} [Fintype ι]

/-- Gevrey bound for the coordinate acceleration `z_tt`, one shift above the velocity and
forcing blocks, at the same Sobolev order and radius. -/
theorem meanAcceleration_translation_block_gevrey
    (directions : ι → ℝ^3) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (T : ℝ) (hT : 0 ≤ T) (F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (c : ℝ) (hc : 0 < c) (hLower : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖solenoidalFrame T F t v‖ ^ 2)
    (v : TimeLp T solenoidalSpace) (f : TimeLp T L2)
    (hF : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a v))
    (hf : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeTranslation T a f))
    (Rc R CF CF₁ Cf Cv : ℝ) (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv)
    (hstrong : 2*gramBlockCost ι q c Rc CF (accelerationBlockAmplitude ι q Rc CF CF₁ Cf Cv)*
      (sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translatePath T b F) a‖ ≤
      CF*majorant Rc 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translatePath T b F₁) a‖ ≤
      CF₁*majorant Rc 0 n)
    (d : ℕ)
    (hfb : ∀ n a, block directions q (fun b : ℝ^3 ↦ timeTranslation T b f) n a ≤
      Cf*majorant R d n)
    (hvb : ∀ n a, block directions q (fun b : ℝ^3 ↦ timeSolenoidalTranslation T b v) n a ≤
      Cv*majorant R d n)
    (n : ℕ) (a : ℝ^3) :
    block directions q (fun b : ℝ^3 ↦
      timeSolenoidalTranslation T b (meanAcceleration T hT F F₁ c hc hLower v f)) n a ≤
        majorant R (d+1) n := by
  let Q := fun b : ℝ^3 ↦ solenoidalFrame T (translatePath T b F)
  let Q₁ := fun b : ℝ^3 ↦ solenoidalFrame T (translatePath T b F₁)
  have hQ : ContDiff ℝ ∞ Q := contDiff_solenoidalFrame T (fun b ↦ translatePath T b F) hF
  have hQ₁ : ContDiff ℝ ∞ Q₁ := contDiff_solenoidalFrame T (fun b ↦ translatePath T b F₁) hF₁
  have hbQ : ∀ k b, ‖iteratedFDeriv ℝ k Q b‖ ≤ CF*majorant Rc 0 k :=
    solenoidalFrame_bound T (fun b ↦ translatePath T b F) hF Rc CF hRc hCF 0 hFb
  have hbQ₁ : ∀ k b, ‖iteratedFDeriv ℝ k Q₁ b‖ ≤ CF₁*majorant Rc 0 k :=
    solenoidalFrame_bound T (fun b ↦ translatePath T b F₁) hF₁ Rc CF₁ hRc hCF₁ 0 hF₁b
  have hs := solution_block_bound directions hd q T hT Q Q₁ c hc
    (translatedFrame_lower T F c hLower) (fun b ↦ timeTranslation T b f)
    (fun b ↦ timeSolenoidalTranslation T b v) hQ hQ₁ hf hv
    Rc R CF CF₁ Cf Cv hRc hRcR hCF hCF₁ hCf hCv hstrong hbQ hbQ₁ d hfb hvb n a
  exact (congrArg (fun g : ℝ^3 → TimeLp T solenoidalSpace ↦ block directions q g n a)
    (meanAcceleration_orbit_eq T hT F F₁ c hc hLower v f)).trans_le hs

end Euler.MeanAccelerationSobolev

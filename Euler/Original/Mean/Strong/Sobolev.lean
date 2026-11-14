/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Grades.MajorantShift

import Euler.Original.Mean.Sobolev.Acceleration
import Euler.Original.Mean.Classical.SpatialTime
public import Euler.Mean.Strong.ContinuousGevrey
public import Euler.Original.Mean.Continuous.Pressure

/-!
# Fixed Sobolev bounds for the classical mean field

The one-shift coordinate bound of the weak inverse bounds the continuous physical field `B = F z_t`
of (3.26) at shift `d+2`, and its time derivative and the pressure force at shift `d+3`. All bounds
use the same external radius, as in Lemma 3.2.

## Main results

* `strong_time_block_bounds`: Gevrey bounds for `B`, `B_t` and the pressure force.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3 and Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4 and 8.
-/

public section

noncomputable section

namespace Euler.MeanVariationalInverse.StrongMeanEvolution

open Set MeasureTheory ContinuousLinearMap EulerMeanSolenoidal Euler.MeanTimeTranslation
  Euler.MeanOperatorTranslation Euler.MeanTimeContinuousTranslation Euler.MeanCoordinatePath
  Euler.MeanContinuousAcceleration Euler.MeanContinuousSobolev Euler.MeanTimeSobolev
  Euler.MeanAccelerationSobolev Euler.MeanStrongGevrey Euler.MeanStrongContinuousGevrey Euler.TimeLp
  Euler.VolterraConvolution Euler.TimeLpGramSobolev Euler.ParameterWordGevrey Euler.Gevrey
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- Gevrey bounds for `B`, `B_t` and the pressure force at the forcing radius, with `B_t` the time
derivative within `[0, T]`, endpoints included. -/
theorem strong_time_block_bounds {ι : Type*} [Fintype ι]
    (directions : ι → ℝ^3) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (hTpos : 0 < T) (c : ℝ) (hc : 0 < c)
    (hLower : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖solenoidalFrame T F t v‖ ^ 2)
    (fC : C(Icc (0 : ℝ) T, L2))
    (hRep : (f : ℝ → L2) =ᵐ[timeMeasure T] extendPath T hT fC)
    (hFTime : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hF : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a s.velocityLp))
    (hf : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeTranslation T a f))
    (hfC : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a fC))
    (Rc R CF CF₁ Cf : ℝ) (hRc : 0 ≤ Rc) (hR : 1 ≤ R)
    (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCf : 0 ≤ Cf)
    (hstrong : 2*gramBlockCost ι q c Rc CF (accelerationBlockAmplitude ι q Rc CF CF₁ Cf 1)*
      (sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hstrongC : 2*gramBlockCost ι q c Rc CF
      (accelerationBlockAmplitude ι q Rc CF CF₁ Cf (coordinateTraceCost T))*
      (sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translatePath T b F) a‖ ≤
      CF*majorant Rc 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translatePath T b F₁) a‖ ≤
      CF₁*majorant Rc 0 n)
    (d : ℕ)
    (hfb : ∀ n a, block directions q (fun b : ℝ^3 ↦ timeTranslation T b f) n a ≤
      Cf*majorant R d n)
    (hfCb : ∀ n a, block directions q (fun b : ℝ^3 ↦ pathTranslation T b fC) n a ≤
      Cf*majorant R d n)
    (hvb : ∀ n a, block directions q (fun b : ℝ^3 ↦ timeSolenoidalTranslation T b s.velocityLp) n
      a ≤ majorant R (d+1) n) :
    (∀ n a, block directions q (fun b : ℝ^3 ↦ pathTranslation T b s.continuousVelocity) n a ≤
      (3*sobolevCoefficientAmplitude ι q Rc CF*coordinateTraceCost T)*majorant R (d+2) n) ∧
    (∀ n a, block directions q
      (fun b : ℝ^3 ↦ pathTranslation T b (s.classicalPhysicalDerivative c hc hLower fC)) n a ≤
      (3*(sobolevCoefficientAmplitude ι q Rc CF₁*coordinateTraceCost T+
        sobolevCoefficientAmplitude ι q Rc CF))*majorant R (d+3) n) ∧
    (∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT s.continuousVelocity)
      (s.classicalPhysicalDerivative c hc hLower fC t) (Icc (0 : ℝ) T) t) ∧
    (∀ n a, block directions q
      (fun b : ℝ^3 ↦ pathTranslation T b (s.pressurePath c hc hLower fC)) n a ≤
      (Cf+3*sobolevCoefficientAmplitude ι q Rc CF+
        6*sobolevCoefficientAmplitude ι q Rc CF₁*coordinateTraceCost T)*majorant R (d+3) n) := by
  have htrace : 0 ≤ coordinateTraceCost T := coordinateTraceCost_nonneg T hT
  have hf1 (n a) : block directions q (fun b : ℝ^3 ↦ timeTranslation T b f) n a ≤
      Cf*majorant R (d+1) n :=
    (hfb n a).trans (mul_le_mul_of_nonneg_left (majorant_shift_mono R hR d n) hCf)
  have hv1 (n a) : block directions q
      (fun b : ℝ^3 ↦ timeSolenoidalTranslation T b s.velocityLp) n a ≤
      1*majorant R (d+1) n := by simpa only [one_mul] using hvb n a
  have hat (n a) : block directions q
      (fun b : ℝ^3 ↦ timeSolenoidalTranslation T b s.acceleration) n a ≤
      majorant R (d+2) n := by
    refine (congrArg (fun v : TimeLp T solenoidalSpace ↦
      block directions q (fun b : ℝ^3 ↦ timeSolenoidalTranslation T b v) n a)
      (s.acceleration_eq_meanAcceleration c hc hLower)).trans_le ?_
    simpa only [Nat.add_assoc] using meanAcceleration_translation_block_gevrey directions hd q
      T hT F F₁ c hc hLower s.velocityLp f hF hF₁ hv hf Rc R CF CF₁ Cf 1
      hRc hRcR hCF hCF₁ hCf zero_le_one hstrong hFb hF₁b (d+1) hf1 hv1 n a
  have ha := s.acceleration_orbit_contDiff c hc hLower hF hF₁ hv hf
  have hv2 (n a) : block directions q
      (fun b : ℝ^3 ↦ timeSolenoidalTranslation T b s.velocityLp) n a ≤
      1*majorant R (d+2) n := by
    simpa only [one_mul] using (hvb n a).trans (majorant_shift_mono R hR (d+1) n)
  have hat1 (n a) : block directions q
      (fun b : ℝ^3 ↦ timeSolenoidalTranslation T b s.acceleration) n a ≤
      1*majorant R (d+2) n := by simpa only [one_mul] using hat n a
  have hvc := s.coordinateVelocityPath_translation_contDiff hTpos hv ha
  have hvcb (n a) : block directions q
      (fun b : ℝ^3 ↦ coordinatePathTranslation T b s.coordinateVelocityPath) n a ≤
      coordinateTraceCost T*majorant R (d+2) n := by
    simpa only [mul_one, coordinateTraceCost] using
      s.coordinateVelocityPath_translation_block_gevrey directions q hTpos hv ha R 1 1
          (d+2) hv2 hat1 n a
  have hfc2 (n a) : block directions q (fun b : ℝ^3 ↦ pathTranslation T b fC) n a ≤
      Cf*majorant R (d+2) n :=
    (hfCb n a).trans (mul_le_mul_of_nonneg_left (majorant_mono_shift R hR d (d+2) n (by omega)) hCf)
  have hac (n a) : block directions q
      (fun b : ℝ^3 ↦ coordinatePathTranslation T b (s.classicalAcceleration c hc hLower fC)) n a
        ≤
        majorant R (d+3) n := by
    simpa only [Nat.add_assoc, meanAccelerationPath, classicalAcceleration]
      using meanAccelerationPath_translation_block_gevrey
      T F F₁ c hc hLower s.coordinateVelocityPath fC directions hd q hF hF₁ hvc hfC
      Rc R CF CF₁ Cf (coordinateTraceCost T) hRc hRcR hCF hCF₁ hCf htrace
      hstrongC hFb hF₁b (d+2) hfc2 hvcb n a
  have hacs := s.classicalAcceleration_translation_contDiff c hc hLower fC hF hF₁ hvc hfC
  have hvc3 (n a) : block directions q
      (fun b : ℝ^3 ↦ coordinatePathTranslation T b s.coordinateVelocityPath) n a ≤
      coordinateTraceCost T*majorant R (d+3) n :=
    (hvcb n a).trans (mul_le_mul_of_nonneg_left (majorant_shift_mono R hR (d+2) n) htrace)
  have hac1 (n a) : block directions q
      (fun b : ℝ^3 ↦ coordinatePathTranslation T b (s.classicalAcceleration c hc hLower fC)) n a
        ≤
        1*majorant R (d+3) n := by simpa only [one_mul] using hac n a
  have hfc3 (n a) : block directions q (fun b : ℝ^3 ↦ pathTranslation T b fC) n a ≤
      Cf*majorant R (d+3) n :=
    (hfCb n a).trans (mul_le_mul_of_nonneg_left (majorant_mono_shift R hR d (d+3) n (by omega)) hCf)
  refine ⟨?_, ?_, s.continuousVelocity_hasDerivWithinAt c hc hLower fC hTpos hRep hFTime, ?_⟩
  · intro n a
    rw [s.continuousVelocity_eq_frame hTpos hFTime]
    exact framePathApply_translation_block_gevrey directions hd q T F s.coordinateVelocityPath
      hF hvc Rc R CF (coordinateTraceCost T) hRc hRcR hCF htrace (d+2) hFb hvcb n a
  · intro n a
    simpa only [mul_one] using s.classicalPhysicalDerivative_translation_block_gevrey
      directions hd q c hc hLower fC hF hF₁ hvc hacs Rc R CF CF₁ (coordinateTraceCost T) 1
      hRc hRcR hCF hCF₁ htrace zero_le_one (d+3) hFb hF₁b hvc3 hac1 n a
  · intro n a
    simpa only [mul_one] using s.pressurePath_translation_block_gevrey c hc hLower fC
      directions hd q hF hF₁ hvc hacs hfC Rc R CF CF₁ Cf (coordinateTraceCost T) 1
      hRc hRcR hCF hCF₁ htrace zero_le_one (d+3) hFb hF₁b hfc3 hvc3 hac1 n a

end Euler.MeanVariationalInverse.StrongMeanEvolution

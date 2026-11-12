/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.Sobolev.Product.Gevrey
import Euler.Original.Mean.Fixed.CoefficientGevrey

public import Euler.Analysis.Continuous.Acceleration.Sobolev
public import Euler.Original.Mean.Continuous.Physical
import Euler.Analysis.Time.H1.SobolevReconstruction
public import Euler.Mean.Continuous.Velocity

/-!
# Sobolev bounds for mean time traces and physical fields

The time reconstruction of `z_t` from `z_tt` and the frame products `F z_tt`, `F_t z_t` preserve
the input radius. This gives the fixed-order word bounds for the acceleration path, the
coordinate velocity and the physical fields `B` and `B_t` of (3.26), without converting forcing
or solution tensors.

## Main results

* `meanAccelerationPath_translation_block_gevrey`: the bound for the acceleration path.
* `coordinateVelocityPath_translation_block_gevrey`: the bound for `z_t`.
* `classicalPhysicalDerivative_translation_block_gevrey`: the bound for `B_t`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

section

noncomputable section

namespace Euler.MeanContinuousSobolev

open Set ContinuousLinearMap EulerMeanSolenoidal Euler.MeanTimeTranslation
  Euler.MeanOperatorTranslation Euler.MeanVariationalInverse Euler.MeanTimeContinuousTranslation
  Euler.MeanCoordinatePath Euler.MeanGramTranslation Euler.MeanFixedCoefficientRegularity
  Euler.MeanFixedCoefficientGevrey Euler.Gevrey Euler.MeanContinuousAcceleration
  Euler.ParameterWordGevrey Euler.TimeLpGramSobolev
open scoped ContDiff

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) :=
  inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) :=
  inferInstance

variable (T : ℝ) (F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (c : ℝ) (hc : 0 < c)
  (hLower : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖solenoidalFrame T F t v‖ ^ 2)
  (v : C(Icc (0 : ℝ) T, solenoidalSpace)) (f : C(Icc (0 : ℝ) T, L2))

/-- Factorial translation block bounds for the mean acceleration path, from bounds on the
deformation, its derivative, the forcing and the velocity. -/
theorem meanAccelerationPath_translation_block_gevrey
    {ι : Type*} [Fintype ι] (directions : ι → ℝ^3) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (hF : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ coordinatePathTranslation T a v))
    (hf : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a f))
    (Rc R CF CF₁ Cf Cv : ℝ) (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv)
    (hstrong : 2*gramBlockCost ι q c Rc CF
      (accelerationBlockAmplitude ι q Rc CF CF₁ Cf Cv)*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translatePath T b F) a‖ ≤
      CF*majorant Rc 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translatePath T b F₁) a‖ ≤
      CF₁*majorant Rc 0 n)
    (d : ℕ)
    (hfb : ∀ n a, block directions q (fun b : ℝ^3 ↦ pathTranslation T b f) n a ≤
      Cf*majorant R d n)
    (hvb : ∀ n a, block directions q (fun b : ℝ^3 ↦ coordinatePathTranslation T b v) n a ≤
      Cv*majorant R d n)
    (n : ℕ) (a : ℝ^3) :
    block directions q (fun b : ℝ^3 ↦
      coordinatePathTranslation T b (meanAccelerationPath T F F₁ c hc hLower v f)) n a ≤
      majorant R (d+1) n := by
  have hs := Euler.ContinuousAccelerationSobolev.acceleration_block_bound directions hd q T
    (fun a : ℝ^3 ↦ solenoidalFrame T (translatePath T a F))
    (fun a : ℝ^3 ↦ solenoidalFrame T (translatePath T a F₁))
    c hc (translatedFrame_lower T F c hLower)
    (fun a : ℝ^3 ↦ coordinatePathTranslation T a v) (fun a : ℝ^3 ↦ pathTranslation T a f)
    (contDiff_solenoidalFrame T (fun a ↦ translatePath T a F) hF)
    (contDiff_solenoidalFrame T (fun a ↦ translatePath T a F₁) hF₁) hv hf
    Rc R CF CF₁ Cf Cv hRc hRcR hCF hCF₁ hCf hCv hstrong
    (solenoidalFrame_bound T (fun b ↦ translatePath T b F) hF Rc CF hRc hCF 0 hFb)
    (solenoidalFrame_bound T (fun b ↦ translatePath T b F₁) hF₁ Rc CF₁ hRc hCF₁ 0 hF₁b)
    d hfb hvb n a
  exact (congrArg (fun g : ℝ^3 → C(Icc (0 : ℝ) T,solenoidalSpace) ↦ block directions q g n a)
    (meanAccelerationPath_orbit_eq T F F₁ c hc hLower v f)).trans_le hs

end Euler.MeanContinuousSobolev

end

end

section

/-!
## Time traces and physical fields in fixed word blocks

The time reconstruction and the frame products preserve the input radius.
-/

noncomputable section

namespace Euler.MeanTimeSobolev

open Set ContinuousLinearMap EulerMeanSolenoidal Euler.MeanOperatorTranslation
  Euler.MeanVariationalInverse Euler.MeanTimeContinuousTranslation Euler.MeanCoordinatePath
  Euler.MeanContinuousPhysical Euler.MeanFixedCoefficientRegularity Euler.MeanFixedCoefficientGevrey
  Euler.ContinuousTimeIntegral Euler.ContinuousPathCalculus Euler.Gevrey Euler.ParameterWordGevrey
open scoped ContDiff

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) :=
  inferInstance
private local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) :=
  inferInstance

/-- Gevrey bound for `F v` at the same Sobolev order and radius as `v`, with the coefficient cost
of `F` paid once. -/
theorem framePathApply_translation_block_gevrey {ι : Type*} [Fintype ι]
    (directions : ι → ℝ^3) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (T : ℝ) (F : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (v : C(Icc (0 : ℝ) T, solenoidalSpace))
    (hF : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F))
    (hv : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ coordinatePathTranslation T a v))
    (Rc R CF Cv : ℝ) (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hCF : 0 ≤ CF) (hCv : 0 ≤ Cv) (d : ℕ)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translatePath T b F) a‖ ≤
      CF*majorant Rc 0 n)
    (hvb : ∀ n a, block directions q (fun b : ℝ^3 ↦ coordinatePathTranslation T b v) n a ≤
      Cv*majorant R d n)
    (n : ℕ) (a : ℝ^3) :
    block directions q
    (fun b : ℝ^3 ↦ pathTranslation T b (multiplier (solenoidalFrame T F) v)) n a ≤
      (3*sobolevCoefficientAmplitude ι q Rc CF*Cv)*majorant R d n := by
  let Q := fun b : ℝ^3 ↦ solenoidalFrame T (translatePath T b F)
  let A := fun b : ℝ^3 ↦ multiplier (Q b)
  have hQ : ContDiff ℝ ∞ Q := contDiff_solenoidalFrame T (fun b ↦ translatePath T b F) hF
  have hA : ContDiff ℝ ∞ A := contDiff_multiplier Q hQ
  have hbA := multiplier_bound Q hQ Rc CF hRc hCF 0
    (solenoidalFrame_bound T (fun b ↦ translatePath T b F) hF Rc CF hRc hCF 0 hFb)
  have hs := block_clm_apply_gevrey_of_tensor_bound directions hd q A
    (fun b ↦ coordinatePathTranslation T b v) hA hv Rc R CF Cv hRc hRcR hCF hCv hbA d hvb n a
  exact (congrArg (fun g : ℝ^3 → C(Icc (0 : ℝ) T,L2) ↦ block directions q g n a)
    (framePathApply_orbit_eq T F v)).trans_le hs

end Euler.MeanTimeSobolev

namespace Euler.MeanVariationalInverse.StrongMeanEvolution

open Set ContinuousLinearMap EulerMeanSolenoidal Euler.MeanTimeTranslation
  Euler.MeanOperatorTranslation Euler.MeanTimeContinuousTranslation Euler.MeanCoordinatePath
  Euler.MeanContinuousPhysical Euler.MeanContinuousAcceleration Euler.MeanTimeSobolev
  Euler.ContinuousTimeIntegral Euler.TimeH1SobolevReconstruction Euler.TimeLp
  Euler.VolterraConvolution Euler.ParameterWordGevrey Euler.Gevrey
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- Gevrey bound for the continuous coordinate velocity from the bounds on its L² class and on
the acceleration. -/
theorem coordinateVelocityPath_translation_block_gevrey {ι : Type*} [Fintype ι]
    (directions : ι → ℝ^3) (q : ℕ) (hTpos : 0 < T)
    (hv : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a s.velocityLp))
    (ha : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a s.acceleration))
    (R Cv Ca : ℝ) (d : ℕ)
    (hvb : ∀ n a, block directions q (fun b : ℝ^3 ↦ timeSolenoidalTranslation T b s.velocityLp) n
      a ≤ Cv*majorant R d n)
    (hab : ∀ n a, block directions q (fun b : ℝ^3 ↦ timeSolenoidalTranslation T b s.acceleration)
      n a ≤ Ca*majorant R d n)
    (n : ℕ) (a : ℝ^3) :
    block directions q
    (fun b : ℝ^3 ↦ coordinatePathTranslation T b s.coordinateVelocityPath) n a ≤
      (T⁻¹*Real.sqrt T*Cv+2*Real.sqrt T*Ca)*majorant R d n :=
  (congrArg (fun g : ℝ^3 → C(Icc (0 : ℝ) T,solenoidalSpace) ↦ block directions q g n a)
    (s.coordinateVelocityPath_orbit_eq hTpos)).trans_le
      (reconstruction_block_gevrey directions q T hTpos
        (fun b : ℝ^3 ↦ timeSolenoidalTranslation T b s.velocityLp)
        (fun b : ℝ^3 ↦ timeSolenoidalTranslation T b s.acceleration) hv ha R Cv Ca d hvb hab n a)

/-- The continuous physical velocity is the frame product at every time. -/
theorem continuousVelocity_eq_frame (hTpos : 0 < T)
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t) :
    s.continuousVelocity = multiplier (solenoidalFrame T F) s.coordinateVelocityPath := by
  apply ContinuousMap.ext
  intro t
  exact (s.continuousVelocity_eq_physicalPath hTpos hF t).trans
    (congrArg (fun r : Icc (0 : ℝ) T ↦ F r (s.velocity t : L2))
      (projIcc_of_mem hT t.property))

/-- Gevrey bound for `B_t = F z_tt + F_t z_t` from the bounds on its two frame products, in the
same Sobolev blocks. -/
theorem classicalPhysicalDerivative_translation_block_gevrey {ι : Type*} [Fintype ι]
    (directions : ι → ℝ^3) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (c : ℝ) (hc : 0 < c) (hLower : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖solenoidalFrame T F t v‖ ^ 2)
    (fC : C(Icc (0 : ℝ) T, L2))
    (hF : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ coordinatePathTranslation T a s.coordinateVelocityPath))
    (ha : ContDiff ℝ ∞
      (fun a : ℝ^3 ↦ coordinatePathTranslation T a (s.classicalAcceleration c hc hLower fC)))
    (Rc R CF CF₁ Cv Ca : ℝ) (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCv : 0 ≤ Cv) (hCa : 0 ≤ Ca) (d : ℕ)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translatePath T b F) a‖ ≤
      CF*majorant Rc 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translatePath T b F₁) a‖ ≤
      CF₁*majorant Rc 0 n)
    (hvb : ∀ n a, block directions q
      (fun b : ℝ^3 ↦ coordinatePathTranslation T b s.coordinateVelocityPath) n a ≤
        Cv*majorant R d n)
    (hab : ∀ n a, block directions q
      (fun b : ℝ^3 ↦ coordinatePathTranslation T b (s.classicalAcceleration c hc hLower fC)) n a
        ≤ Ca*majorant R d n)
    (n : ℕ) (a : ℝ^3) :
    block directions q
    (fun b : ℝ^3 ↦ pathTranslation T b (s.classicalPhysicalDerivative c hc hLower fC)) n a ≤
      (3*(sobolevCoefficientAmplitude ι q Rc CF₁*Cv+
        sobolevCoefficientAmplitude ι q Rc CF*Ca))*majorant R d n := by
  have he : (fun b : ℝ^3 ↦ pathTranslation T b (s.classicalPhysicalDerivative c hc hLower fC)) =
      (fun b : ℝ^3 ↦ pathTranslation T b
          (multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath)) +
      (fun b : ℝ^3 ↦ pathTranslation T b
          (multiplier (solenoidalFrame T F) (s.classicalAcceleration c hc hLower fC))) := by
    funext b
    exact (congrArg (pathTranslation T b)
      (s.classicalPhysicalDerivative_eq_products c hc hLower fC)).trans
      ((pathTranslation T b).map_add _ _)
  have hb := block_add_gevrey directions q
    (fun b : ℝ^3 ↦ pathTranslation T b
        (multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath))
    (fun b : ℝ^3 ↦ pathTranslation T b
        (multiplier (solenoidalFrame T F) (s.classicalAcceleration c hc hLower fC)))
    (framePathApply_translation_contDiff T F₁ s.coordinateVelocityPath hF₁ hv)
    (framePathApply_translation_contDiff T F (s.classicalAcceleration c hc hLower fC) hF ha)
    R (3*sobolevCoefficientAmplitude ι q Rc CF₁*Cv) (3*sobolevCoefficientAmplitude ι q Rc CF*Ca) d
    (framePathApply_translation_block_gevrey directions hd q T F₁ s.coordinateVelocityPath
      hF₁ hv Rc R CF₁ Cv hRc hRcR hCF₁ hCv d hF₁b hvb)
    (framePathApply_translation_block_gevrey directions hd q T F
      (s.classicalAcceleration c hc hLower fC)
      hF ha Rc R CF Ca hRc hRcR hCF hCa d hFb hab) n a
  rw [he]
  exact hb.trans_eq (by ring)

end Euler.MeanVariationalInverse.StrongMeanEvolution

end

end

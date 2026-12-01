/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Mean.Reconstruction.Momentum.Regularity

public import Euler.Original.Mean.Sobolev.Time
import Euler.Analysis.Parameters.Sobolev.Algebra.Operations

/-!
# The continuous mean pressure residual

The continuous acceleration gives the pressure force `dq̄ = f - B_t - MB` of (3.26) as a
continuous path in L². At every time, not only almost every time, its `F`-adjoint lies in the
closed gradient space. The physical equation (3.19) and the fixed-Sobolev Gevrey bounds hold in
the same continuous path space, and the pressure gradient costs no further factorial shift.

## Main definitions

* `pressurePath`: the continuous pressure force `dq̄ = f - B_t - MB`.

## Main results

* `pressurePath_gradient`: its `F`-adjoint is a gradient at every time.
* `pressurePath_equation`: the mean equation of (3.19) holds at every time.
* `pressurePath_translation_block_gevrey`: the pressure force has Gevrey bounds with no further
  shift.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanVariationalInverse.StrongMeanEvolution

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal
  Euler.MeanOperatorTranslation Euler.MeanTimeContinuousTranslation Euler.MeanCoordinatePath
  Euler.MeanContinuousPhysical Euler.MeanTimeSobolev Euler.ContinuousTimeIntegral
  Euler.ContinuousGramAcceleration Euler.TimeLp Euler.VolterraConvolution Euler.ParameterWordGevrey
  Euler.Gevrey
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)
  (c : ℝ) (hc : 0 < c) (hLower : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖solenoidalFrame T F t v‖ ^ 2)
  (fC : C(Icc (0 : ℝ) T, L2))

/-- The pressure force `dq̄ = f - B_t - MB` of (3.26) as a continuous path in L², written as `f - F
z_tt - 2 F_t z_t`. -/
@[expose] def pressurePath : C(Icc (0 : ℝ) T,L2) :=
  fC-multiplier (solenoidalFrame T F) (s.classicalAcceleration c hc hLower fC)-
    (2 : ℝ) • multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath

/-- At every time `t`, the `F`-adjoint `F(t)ᵀ dq̄(t)` of the pressure force lies in the closed
gradient space. -/
theorem pressurePath_gradient (t : Icc (0 : ℝ) T) :
    (F t).adjoint (s.pressurePath c hc hLower fC t) ∈ gradientSpace := by
  have hg := accelerationPath_equation T (solenoidalFrame T F) (solenoidalFrame T F₁)
    c hc hLower s.coordinateVelocityPath fC t
  have hz : (solenoidalFrame T F t).adjoint (s.pressurePath c hc hLower fC t) = 0 := by
    have he : s.pressurePath c hc hLower fC t =
        fC t-(2 : ℝ) • solenoidalFrame T F₁ t (s.coordinateVelocityPath t)-
          solenoidalFrame T F t (s.classicalAcceleration c hc hLower fC t) := by
      change fC t-solenoidalFrame T F t (s.classicalAcceleration c hc hLower fC t)-
        (2 : ℝ) • solenoidalFrame T F₁ t (s.coordinateVelocityPath t) = _
      abel
    exact (congrArg (solenoidalFrame T F t).adjoint he).trans
      (((solenoidalFrame T F t).adjoint.map_sub _ _).trans (sub_eq_zero.mpr hg.symm))
  apply (solenoidalProjection_eq_zero_iff _).1
  have hh := congrArg (fun z : solenoidalSpace ↦ (z : L2)) hz
  exact (congrArg (fun G : L2 →L[ℝ] solenoidalSpace ↦
    (G (s.pressurePath c hc hLower fC t) : L2)) (solenoidalFrame_adjoint T F t)).symm.trans hh

/-- If `F_t = M F`, then `B_t + M B + dq̄ = f` at every time, which is the equation of (3.19). -/
theorem pressurePath_equation (hTpos : 0 < T)
    (hFTime : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (M : C(Icc (0 : ℝ) T,L2 →L[ℝ] L2))
    (hMF : ∀ t v, F₁ t v = M t (F t v)) (t : Icc (0 : ℝ) T) :
    s.classicalPhysicalDerivative c hc hLower fC t+M t (s.continuousVelocity t)+
      s.pressurePath c hc hLower fC t = fC t := by
  rw [s.continuousVelocity_eq_frame hTpos hFTime]
  change F₁ t (s.coordinateVelocityPath t : L2)+
    F t (s.classicalAcceleration c hc hLower fC t : L2)+
    M t (F t (s.coordinateVelocityPath t : L2))+
    (fC t-F t (s.classicalAcceleration c hc hLower fC t : L2)-
      (2 : ℝ) • F₁ t (s.coordinateVelocityPath t : L2)) = fC t
  rw [← hMF]
  simp only [two_smul]
  abel

/-- The translation orbit of the pressure force is `f - F z_tt - 2 F_t z_t` with every term
translated. -/
private theorem pressurePath_orbit_eq :
    (fun a : ℝ^3 ↦ pathTranslation T a (s.pressurePath c hc hLower fC)) =
      (fun a : ℝ^3 ↦ pathTranslation T a fC)-
      (fun a : ℝ^3 ↦ pathTranslation T a (multiplier (solenoidalFrame T F)
        (s.classicalAcceleration c hc hLower fC)))-
      (fun a : ℝ^3 ↦ (2 : ℝ) • pathTranslation T a
        (multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath)) := by
  funext a
  simp only [pressurePath, map_sub, map_smul, Pi.sub_apply]

/-- If the translation orbits of the coefficients, of `z_t`, `z_tt` and of `f` are smooth, so is the
translation orbit of the pressure force. -/
theorem pressurePath_translation_contDiff
    (hF : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ coordinatePathTranslation T a s.coordinateVelocityPath))
    (ha : ContDiff ℝ ∞
      (fun a : ℝ^3 ↦ coordinatePathTranslation T a (s.classicalAcceleration c hc hLower fC)))
    (hfC : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a fC)) :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a (s.pressurePath c hc hLower fC)) := by
  rw [s.pressurePath_orbit_eq c hc hLower fC]
  exact (hfC.sub (framePathApply_translation_contDiff T F _ hF ha)).sub
    ((framePathApply_translation_contDiff T F₁ _ hF₁ hv).const_smul 2)

/-- Gevrey bound for the pressure force with the same radius `R` and shift `d` as the bounds on `f`,
`z_t` and `z_tt`. -/
theorem pressurePath_translation_block_gevrey {ι : Type*} [Fintype ι]
    (directions : ι → ℝ^3) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (hF : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ coordinatePathTranslation T a s.coordinateVelocityPath))
    (ha : ContDiff ℝ ∞
      (fun a : ℝ^3 ↦ coordinatePathTranslation T a (s.classicalAcceleration c hc hLower fC)))
    (hfC : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a fC))
    (Rc R CF CF₁ Cf Cv Ca : ℝ) (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCv : 0 ≤ Cv) (hCa : 0 ≤ Ca) (d : ℕ)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translatePath T b F) a‖ ≤
      CF*majorant Rc 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translatePath T b F₁) a‖ ≤
      CF₁*majorant Rc 0 n)
    (hfb : ∀ n a, block directions q (fun b : ℝ^3 ↦ pathTranslation T b fC) n a ≤
      Cf*majorant R d n)
    (hvb : ∀ n a, block directions q
      (fun b : ℝ^3 ↦ coordinatePathTranslation T b s.coordinateVelocityPath) n a ≤
        Cv*majorant R d n)
    (hab : ∀ n a, block directions q
      (fun b : ℝ^3 ↦ coordinatePathTranslation T b (s.classicalAcceleration c hc hLower fC)) n a
        ≤ Ca*majorant R d n)
    (n : ℕ) (a : ℝ^3) :
    block directions q (fun b : ℝ^3 ↦ pathTranslation T b (s.pressurePath c hc hLower fC)) n a ≤
      (Cf+3*sobolevCoefficientAmplitude ι q Rc CF*Ca+
        6*sobolevCoefficientAmplitude ι q Rc CF₁*Cv)*majorant R d n := by
  have hbA := framePathApply_translation_block_gevrey directions hd q T F _ hF ha
    Rc R CF Ca hRc hRcR hCF hCa d hFb hab
  have hbV := framePathApply_translation_block_gevrey directions hd q T F₁ _ hF₁ hv
    Rc R CF₁ Cv hRc hRcR hCF₁ hCv d hF₁b hvb
  have hb2V (k b) : block directions q (fun x : ℝ^3 ↦ (2 : ℝ) • pathTranslation T x
      (multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath)) k b ≤
        (6*sobolevCoefficientAmplitude ι q Rc CF₁*Cv)*majorant R d k := by
    have hh := block_smul_gevrey directions q 2 _
      (framePathApply_translation_contDiff T F₁ _ hF₁ hv) R
      (3*sobolevCoefficientAmplitude ι q Rc CF₁*Cv) d hbV k b
    norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
    convert hh using 1
    ring
  have hbsub := block_sub_gevrey directions q _ _ hfC
    (framePathApply_translation_contDiff T F _ hF ha)
    R Cf (3*sobolevCoefficientAmplitude ι q Rc CF*Ca) d hfb hbA
  rw [s.pressurePath_orbit_eq c hc hLower fC]
  exact block_sub_gevrey directions q _ _
    (hfC.sub (framePathApply_translation_contDiff T F _ hF ha))
    ((framePathApply_translation_contDiff T F₁ _ hF₁ hv).const_smul 2)
    R (Cf+3*sobolevCoefficientAmplitude ι q Rc CF*Ca)
    (6*sobolevCoefficientAmplitude ι q Rc CF₁*Cv) d hbsub hb2V n a

end Euler.MeanVariationalInverse.StrongMeanEvolution

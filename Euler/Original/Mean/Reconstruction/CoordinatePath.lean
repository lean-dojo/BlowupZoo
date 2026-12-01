/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Classical.Time
public import Euler.Original.Mean.Strong.Gevrey
public import Euler.Analysis.Time.H1.Reconstruction.Naturality

/-!
# Spatial orbits of the coordinate velocity

The continuous coordinate velocity `z_t` is rebuilt from its L² class and its acceleration by
the terminal reconstruction map. Reconstruction commutes with spatial translation, so the
spatial orbit of `z_t` is the reconstruction of the translated data. Its uniform-time spatial
derivatives therefore obey the same fixed `H¹` trace bound as the physical velocity.

## Main definitions

* `coordinatePathTranslation`: spatial translation of continuous solenoidal paths.

## Main results

* `coordinateVelocityPath_orbit_eq`: the orbit of `z_t` is the reconstruction of the translated
  data.
* `coordinateVelocityPath_translation_contDiff`: regularity of the orbit of `z_t`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanCoordinatePath

open Set ContinuousLinearMap EulerMeanSolenoidal Euler.MeanTimeTranslation Euler.TimeLp
  Euler.TimeH1Reconstruction
open scoped ContDiff

/-- Spatial translation of continuous solenoidal coordinate paths. -/
@[expose] def coordinatePathTranslation (T : ℝ) (a : ℝ^3) :
    C(Icc (0 : ℝ) T,solenoidalSpace) →L[ℝ] C(Icc (0 : ℝ) T,solenoidalSpace) :=
  (solenoidalTranslation a).toContinuousLinearMap.compLeftContinuous ℝ (Icc (0 : ℝ) T)

/-- Evaluation of a translated coordinate path. -/
@[simp] theorem coordinatePathTranslation_apply (T : ℝ) (a : ℝ^3)
    (p : C(Icc (0 : ℝ) T, solenoidalSpace)) (t : Icc (0 : ℝ) T) :
    coordinatePathTranslation T a p t = solenoidalTranslation a (p t) := by rfl

/-- Reconstruction of a path from its L² class and derivative commutes with spatial translation. -/
private theorem reconstruction_translation (T : ℝ) (hT : 0 ≤ T) (a : ℝ^3)
    (p q : TimeLp T solenoidalSpace) :
    coordinatePathTranslation T a (reconstruction T hT (p,q)) =
      reconstruction T hT (timeSolenoidalTranslation T a p, timeSolenoidalTranslation T a q) := by
  apply ContinuousMap.ext
  intro t
  exact (reconstruction_timeLift T hT (solenoidalTranslation a).toContinuousLinearMap p q t).symm

end Euler.MeanCoordinatePath

namespace Euler.MeanVariationalInverse.StrongMeanEvolution

open Set ContinuousLinearMap EulerMeanSolenoidal Euler.MeanTimeTranslation Euler.MeanCoordinatePath
  Euler.TimeLp Euler.TimeH1Reconstruction
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The continuous coordinate velocity is the reconstruction from its L² class and acceleration. -/
private theorem coordinateVelocityPath_eq_reconstruction (hTpos : 0 < T) :
    s.coordinateVelocityPath = reconstruction T hT (s.velocityLp,s.acceleration) := by
  apply ContinuousMap.ext
  intro t
  exact (reconstruction_eq_path T hTpos s.velocityLp s.acceleration s.velocity
    s.velocity_ac s.velocity_ae s.velocity_derivative t).symm

/-- The translation orbit of the coordinate velocity is the reconstruction of the translated
data. -/
theorem coordinateVelocityPath_orbit_eq (hTpos : 0 < T) :
    (fun a : ℝ^3 ↦ coordinatePathTranslation T a s.coordinateVelocityPath) =
      fun a : ℝ^3 ↦ reconstruction T hT
        (timeSolenoidalTranslation T a s.velocityLp, timeSolenoidalTranslation T a
          s.acceleration) := by
  funext a
  exact (congrArg (coordinatePathTranslation T a)
    (s.coordinateVelocityPath_eq_reconstruction hTpos)).trans
    (reconstruction_translation T hT a s.velocityLp s.acceleration)

/-- The continuous coordinate velocity path has a `Cⁿ` translation orbit when its L² class and
acceleration do. -/
theorem coordinateVelocityPath_translation_contDiff (hTpos : 0 < T) {n : ℕ∞ω}
    (hv : ContDiff ℝ n (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a s.velocityLp))
    (ha : ContDiff ℝ n (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a s.acceleration)) :
    ContDiff ℝ n (fun a : ℝ^3 ↦ coordinatePathTranslation T a s.coordinateVelocityPath) :=
  Eq.mpr (congrArg (fun g : ℝ^3 → C(Icc (0 : ℝ) T,solenoidalSpace) ↦ ContDiff ℝ n g)
    (s.coordinateVelocityPath_orbit_eq hTpos))
    (reconstruction_contDiff T hT (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a s.velocityLp)
      (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a s.acceleration) hv ha)

end Euler.MeanVariationalInverse.StrongMeanEvolution

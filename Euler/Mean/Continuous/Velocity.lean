/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Pressure.VelocityPressure
public import Euler.Mean.Translation.Time.Continuous

/-!
# Spatial bounds for the mean velocity

The continuous velocity path is rebuilt from the L² values of `B` and `B_t` by integrating from
the terminal time. Uniqueness of the terminal primitive identifies it with the physical velocity
`B = F z_t` of (3.26). Its spatial orbit is regular at every time, including both endpoints.

## Main definitions

* `continuousVelocity`: the continuous velocity path on `[0, T]`.

## Main results

* `continuousVelocity_eq_physicalPath`: it equals `B = F z_t` at every time.
* `continuousVelocity_translation_contDiff`: smoothness of its translation orbit.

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

open Set MeasureTheory ContinuousLinearMap EulerMeanSolenoidal Euler.MeanTimeTranslation
  Euler.MeanTimeContinuousTranslation Euler.TimeH1Reconstruction Euler.TimeLp
  Euler.VolterraConvolution
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The continuous velocity path on `[0, T]`, reconstructed from the time L² classes of `B` and
`B_t`. -/
@[expose] def continuousVelocity : C(Icc (0 : ℝ) T, L2) :=
  reconstruction T hT (s.velocityField, s.velocityDerivative)

/-- The continuous velocity path equals the physical path `B = F z_t` at every time of `[0, T]`. -/
theorem continuousVelocity_eq_physicalPath (hTpos : 0 < T)
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) : s.continuousVelocity t = s.physicalPath t := by
  have hh := s.physicalPath_h1 hF
  exact reconstruction_eq_path T hTpos s.velocityField s.velocityDerivative s.physicalPath
    hh.1 hh.2.1 hh.2.2 t

/-- If the translation orbits of `B` and `B_t` in the time L² space are `C^n`, so is the translation
orbit of the continuous velocity path. -/
theorem continuousVelocity_translation_contDiff {n : ℕ∞ω}
    (hB : ContDiff ℝ n (fun a : ℝ^3 ↦ timeTranslation T a s.velocityField))
    (hBt : ContDiff ℝ n (fun a : ℝ^3 ↦ timeTranslation T a s.velocityDerivative)) :
    ContDiff ℝ n (fun a : ℝ^3 ↦ pathTranslation T a s.continuousVelocity) :=
  reconstruction_translation_contDiff T hT s.velocityField s.velocityDerivative hB hBt

end Euler.MeanVariationalInverse.StrongMeanEvolution

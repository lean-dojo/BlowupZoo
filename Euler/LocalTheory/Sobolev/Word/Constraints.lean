/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Sobolev.SmoothWords

/-!
# Word derivatives preserve the Helmholtz constraints

A word derivative of a smooth `L²` field is the word derivative of its translation orbit. The
Leray projection commutes with translations, so it commutes with word derivatives. Hence word
derivatives of solenoidal fields are solenoidal and word derivatives of gradients are
gradients. The pressure pairing `⟪∂_w P, ∂_w U⟫` therefore vanishes at every order. This is
why the pressure drops out of the energy identity (5.2) in §5.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field Euler.ParameterWordGevrey EulerMeanSolenoidal
open scoped ContDiff

/-- The `L²` class of `∂_w A` is the word derivative of the translation orbit at the origin. -/
theorem word_toLp_eq_orbit (A : SmoothL2Field ℝ^3) {n : ℕ} (w : Fin n → Fin 3) :
    (wordField A w).toLp = wordDerivative basisVector
      (fun a : ℝ^3 ↦ EulerLpTranslation.translation a A.toLp) w 0 := by
  apply Lp.ext
  filter_upwards [(wordField A w).toLp_ae, A.iteratedFDeriv_translation_ae n 0 (basisVector ∘ w)]
    with x ha hb
  rw [ha, wordField_field]
  simpa only [wordDerivative, Function.comp_def, add_zero] using hb.symm

/-- The Leray projection of `∂_w A` is the word derivative of the projected orbit. -/
theorem projection_word (A : SmoothL2Field ℝ^3) {n : ℕ} (w : Fin n → Fin 3) :
    solenoidalProjection (wordField A w).toLp = wordDerivative basisVector
      (fun a : ℝ^3 ↦ EulerLpTranslation.translation a (solenoidalProjection A.toLp)) w 0 := by
  rw [word_toLp_eq_orbit,
      ← wordDerivative_comp_clm basisVector solenoidalProjection _ A.translation_contDiff]
  congr 2
  funext a
  exact (solenoidalProjection_translation a A.toLp).symm

/-- Word derivatives of solenoidal fields are solenoidal. -/
theorem word_solenoidal (A : SmoothL2Field ℝ^3) (hA : A.toLp ∈ solenoidalSpace)
    {n : ℕ} (w : Fin n → Fin 3) : (wordField A w).toLp ∈ solenoidalSpace := by
  apply solenoidalSpace.starProjection_eq_self_iff.mp
  change solenoidalProjection (wordField A w).toLp = _
  rw [projection_word]
  have he : solenoidalProjection A.toLp = A.toLp :=
      solenoidalSpace.starProjection_eq_self_iff.mpr hA
  rw [he, word_toLp_eq_orbit]

/-- Word derivatives of gradients are gradients. -/
private theorem word_gradient (A : SmoothL2Field ℝ^3) (hA : A.toLp ∈ gradientSpace)
    {n : ℕ} (w : Fin n → Fin 3) : (wordField A w).toLp ∈ gradientSpace := by
  apply (solenoidalProjection_eq_zero_iff _).mp
  rw [projection_word, (solenoidalProjection_eq_zero_iff _).mpr hA]
  simp only [map_zero]
  change (iteratedFDeriv ℝ n (0 : ℝ^3 → L2) 0) (fun j ↦ basisVector (w j)) = 0
  rw [iteratedFDeriv_zero]
  rfl

/-- `⟪∂_w P, ∂_w U⟫ = 0` for a gradient `P` and a solenoidal `U`. -/
theorem word_pressure_pairing_zero (P U : SmoothL2Field ℝ^3)
    (hP : P.toLp ∈ gradientSpace) (hU : U.toLp ∈ solenoidalSpace)
    {n : ℕ} (w : Fin n → Fin 3) :
    ⟪(wordField P w).toLp, (wordField U w).toLp⟫_ℝ=0 :=
  pressure_pairing_zero (word_gradient P hP w) (word_solenoidal U hU w)

end EulerOrdinarySobolev

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Words.Blocks
import Euler.Analysis.Heat.DivergenceFree

/-!
# Constraints preserved by derivative words

The operators `Dᵢ` in §3.6 have constant coefficients, so they commute with the gradient projection
`P_G`. The projection `P_G` lifts to the complete Sobolev scale, coordinate by coordinate. Every
derivative word of a field with `div_D v = 0` is again divergence-free, and every word of a pressure
gradient stays in the closed gradient space.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevWordConstraints

open Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.DivergenceFreeHeat

variable (period : ℝ) [Fact (0 < period)]

/-- The orthogonal lifted gradient projection acting on the complete Sobolev scale. -/
def sobolevGradientProjection (q : ℕ) (κ : ℝ) (m : ℝ^3) :
    SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  liftOperator period q (gradientProjection period κ m)
    (fun a f ↦ (gradientProjection_translation period κ m a f).symm)

/-- Its zeroth coordinate is the `L²` orthogonal projection. -/
private theorem sobolevGradientProjection_value {q : ℕ} (κ : ℝ) (m : ℝ^3)
    (u : SobolevSpace period q) :
    value period (sobolevGradientProjection period q κ m u) =
      gradientProjection period κ m (value period u) := rfl

/-- The Sobolev gradient projection acts on each derivative coordinate. -/
private theorem sobolevGradientProjection_word {q n : ℕ} (hn : n ≤ q) (κ : ℝ) (m : ℝ^3)
    (u : SobolevSpace period q) (w : Fin n → Fin 4) :
    word period (sobolevGradientProjection period q κ m u) hn w =
      gradientProjection period κ m (word period u hn w) := rfl

/-- A divergence-free Sobolev field has zero Sobolev gradient projection, including all
derivatives. -/
private theorem sobolevGradientProjection_zero {q : ℕ} (κ : ℝ) (m : ℝ^3) (u : SobolevSpace period q)
    (hu : value period u ∈ divergenceFreeSpace period κ m) :
    sobolevGradientProjection period q κ m u = 0 := by
  apply value_injective period
  rw [sobolevGradientProjection_value]
  exact (gradientEvaluation_zero_iff period κ m u).mpr hu

/-- Every derivative word of a divergence-free field remains divergence-free. -/
theorem word_divergenceFree {q n : ℕ} (hn : n ≤ q) (κ : ℝ) (m : ℝ^3)
    (u : SobolevSpace period q) (hu : value period u ∈ divergenceFreeSpace period κ m)
    (w : Fin n → Fin 4) : word period u hn w ∈ divergenceFreeSpace period κ m := by
  apply (gradientSpace period κ m).orthogonalProjectionOnto_eq_zero_iff.mp
  apply Subtype.ext
  change gradientProjection period κ m (word period u hn w) = 0
  rw [← sobolevGradientProjection_word period hn κ m u w,
    sobolevGradientProjection_zero period κ m u hu]
  rfl

/-- A gradient field is fixed by the Sobolev gradient projection. -/
private theorem sobolevGradientProjection_self {q : ℕ} (κ : ℝ) (m : ℝ^3) (u : SobolevSpace period q)
    (hu : value period u ∈ gradientSpace period κ m) :
    sobolevGradientProjection period q κ m u = u := by
  apply value_injective period
  rw [sobolevGradientProjection_value]
  exact (gradientSpace period κ m).starProjection_eq_self_iff.mpr hu

/-- Every derivative word of a lifted pressure gradient remains in the lifted gradient space. -/
theorem word_gradient {q n : ℕ} (hn : n ≤ q) (κ : ℝ) (m : ℝ^3)
    (u : SobolevSpace period q) (hu : value period u ∈ gradientSpace period κ m)
    (w : Fin n → Fin 4) : word period u hn w ∈ gradientSpace period κ m := by
  apply (gradientSpace period κ m).starProjection_eq_self_iff.mp
  change gradientProjection period κ m (word period u hn w) = word period u hn w
  rw [← sobolevGradientProjection_word period hn κ m u w,
    sobolevGradientProjection_self period κ m u hu]

end Euler.SobolevWordConstraints

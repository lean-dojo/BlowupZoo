/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Transport.Commutator.ExternalTransportCommutator

/-!
# Cylinder velocities from bounded vector functionals

Four bounded functionals `Lᵢ` on three-vectors assemble into a bounded linear map `velocityMap L`
from three-vectors to four-component cylinder velocities.
When every `‖Lᵢ‖ ≤ 1` the map has norm at most `2`, so composing with `velocityMap L` costs at
most a factor `2` in every external-word Sobolev norm.

## Main definitions

* `velocityMap`: the bounded linear map `z ↦ (L₀ z, L₁ z, L₂ z, L₃ z)` into four-component cylinder
  velocities

## Main results

* `velocityMap_norm_le_two`: four contractive coordinate functionals assemble into a map of norm at
  most two, since `‖(Lᵢ z)ᵢ‖ ≤ √(4 ‖z‖²)`
* `velocityMap_word_bound`: if every `‖Lᵢ‖ ≤ 1`, the external-word Sobolev norm of
  `velocityMap L ∘ f` is at most `2` times that of `f`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.FunctionalVelocity

open MeasureTheory Euler.LiftedGradientSpace Euler.MetricTransport Euler.CylinderSobolev
  Euler.H6Nonlinear
open scoped ContDiff ENNReal Topology

/-- The bounded linear map `z ↦ (L₀ z, L₁ z, L₂ z, L₃ z)` into four-component cylinder
velocities. -/
@[expose] def velocityMap (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) : ℝ^3 →L[ℝ] ℝ^4 :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 4)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi L)

/-- The `i`-th component of the velocity map at `z` is `L i z`. -/
@[simp] theorem velocityMap_apply (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (z : ℝ^3) (i : Fin 4) :
    velocityMap L z i = L i z := by rfl

/-- Four contractive coordinate functionals assemble into a map of norm at most two, since
`‖(Lᵢ z)ᵢ‖ ≤ √(4 ‖z‖²)`. -/
theorem velocityMap_norm_le_two (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    ‖velocityMap L‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  have hz := norm_nonneg z
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 2*‖z‖)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : Fin 4, ‖z‖^2 := Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (((L i).le_opNorm z).trans (by simpa using mul_le_mul_of_nonneg_right (hL i) hz)) 2
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

variable (period : ℝ) [Fact (0 < period)]

/-- If every `‖Lᵢ‖ ≤ 1`, the external-word Sobolev norm of `velocityMap L ∘ f` is at most `2`
times that of `f`. -/
theorem velocityMap_word_bound (q n : ℕ)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (f : LiftDomain period → ℝ^3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2
      (liftMeasure period)) :
    wordSobolevNorm period q n (velocityMap L ∘ f) ≤ 2 * wordSobolevNorm period q n f :=
  wordSobolevNorm_postcomp_le_mul period q n (velocityMap L) (velocityMap_norm_le_two L hL) f hf hfL

end Euler.FunctionalVelocity

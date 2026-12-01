/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Sobolev.Orbit
import Euler.Analysis.Parameters.NestedWordSum

/-!
# Sobolev path norms and external word sums

The sup norm of a continuous Sobolev path is equivalent to the sum of its coordinate path norms,
with constants depending only on the fixed order. The Sobolev orbit of a smooth L² path has
coordinates given by word derivatives, so its external word sum at order `n` is bounded by the
mixed-word block of the L² orbit with no tensor norm conversion or alphabet factor.

## Main definitions

* `pathWordOperator`: projection of a continuous Sobolev path to one word coordinate

## Main results

* `path_norm_le_sum_words`: the path norm is at most the sum of the coordinate path norms
* `pathWordOperator_sobolevOrbit`: the word coordinates of the Sobolev orbit are word derivatives of
  the L² orbit
* `sobolevOrbit_word_coordinate`: a word derivative of the Sobolev orbit has coordinates given by
  concatenated word derivatives
* `sum_sobolev_word_levels`: summing external word sums over the Sobolev coordinates gives the
  levels of the L² block
* `sobolevOrbit_wordSum_le_block`: the external word sum of the Sobolev orbit is bounded by the L²
  block, with no external-order factor
* `block_le_card_sobolevOrbit_wordSum`: returning to the source derivative sum costs only the fixed
  Hq array size

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap Finset Euler.LiftedGradientSpace
  Euler.CylinderSobolevSpace Euler.LpCylinderTranslation Euler.ParameterWordGevrey
  Euler.CylinderSobolev
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Projection of a continuous Sobolev path to one word coordinate. -/
def pathWordOperator {q : ℕ} (w : SobolevWord q) :
    C(K,SobolevSpace P q) →L[ℝ] C(K,LiftL2 P) :=
  (wordOperator P w).compLeftContinuous ℝ K

/-- Each word coordinate of a path has norm at most the path norm. -/
private theorem pathWordOperator_norm_le {q : ℕ} (w : SobolevWord q) (u : C(K, SobolevSpace P q)) :
    ‖pathWordOperator P w u‖ ≤ ‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
  intro t
  exact (word_norm_le P (u t) w).trans (u.norm_coe_le_norm t)

/-- The path norm is at most the sum of the coordinate path norms. -/
private theorem path_norm_le_sum_words {q : ℕ} (u : C(K, SobolevSpace P q)) :
    ‖u‖ ≤ ∑ w : SobolevWord q, ‖pathWordOperator P w u‖ := by
  apply (ContinuousMap.norm_le _ (sum_nonneg (fun _ _ ↦ norm_nonneg _))).mpr
  intro t
  apply (norm_le_sumNorm P (u t)).trans
  exact sum_le_sum (fun w _ ↦ (pathWordOperator P w u).norm_coe_le_norm t)

variable (q : ℕ) (p : C(K, LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))

/-- The word coordinates of the Sobolev orbit are word derivatives of the L² orbit. -/
private theorem pathWordOperator_sobolevOrbit (w : SobolevWord q) :
    pathWordOperator P w ∘ sobolevOrbit P q p hp =
      wordDerivative standardDirection (fun a : LiftTangent ↦ pathTranslate P a p) w.2 := by
  funext a
  apply ContinuousMap.ext
  intro t
  exact sobolevOrbit_coordinate P q p hp a t w

/-- A word derivative of the Sobolev orbit has coordinates given by concatenated word derivatives.
-/
private theorem sobolevOrbit_word_coordinate {n : ℕ} (v : Fin n → Fin 4)
    (w : SobolevWord q) (a : LiftTangent) :
    pathWordOperator P w (wordDerivative standardDirection (sobolevOrbit P q p hp) v a) =
      wordDerivative standardDirection
        (wordDerivative standardDirection (fun b : LiftTangent ↦ pathTranslate P b p) w.2) v
          a := by
  have h := wordDerivative_comp_clm standardDirection (pathWordOperator P w)
    (sobolevOrbit P q p hp) (sobolevOrbit_contDiff P q p hp) v a
  rw [pathWordOperator_sobolevOrbit P q p hp w] at h
  exact h.symm

include hp in
/-- Summing external word sums over the Sobolev coordinates gives the levels of the L² block. -/
private theorem sum_sobolev_word_levels (n : ℕ) (a : LiftTangent) :
    (∑ w : SobolevWord q,
      wordSum standardDirection
        (wordDerivative standardDirection (fun b : LiftTangent ↦ pathTranslate P b p) w.2) n a) =
      block standardDirection q (fun b : LiftTangent ↦ pathTranslate P b p) n a := by
  simp only [Fintype.sum_sigma]
  simp_rw [sum_wordSum_wordDerivative standardDirection _ hp]
  rw [block_eq_sum_levels standardDirection q _ hp]
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦
    wordSum standardDirection (fun b : LiftTangent ↦ pathTranslate P b p) (n+k) a) (q+1)]
  exact sum_congr rfl (fun k _ ↦ by rw [Nat.add_comm k.val n])

/-- The external word sum of the Sobolev orbit is bounded by the L² block, with no external-order
factor. -/
theorem sobolevOrbit_wordSum_le_block (n : ℕ) (a : LiftTangent) :
    wordSum standardDirection (sobolevOrbit P q p hp) n a ≤
      block standardDirection q (fun b : LiftTangent ↦ pathTranslate P b p) n a := by
  rw [← sum_sobolev_word_levels P q p hp n a]
  unfold wordSum
  calc
    _ ≤ ∑ v : Fin n → Fin 4, ∑ w : SobolevWord q,
        ‖pathWordOperator P w (wordDerivative standardDirection (sobolevOrbit P q p hp) v a)‖ :=
      sum_le_sum (fun v _ ↦ path_norm_le_sum_words P _)
    _ = _ := by
      rw [sum_comm]
      simp_rw [sobolevOrbit_word_coordinate P q p hp]

/-- Returning to the source derivative sum costs only the fixed Hq array size. -/
theorem block_le_card_sobolevOrbit_wordSum (n : ℕ) (a : LiftTangent) :
    block standardDirection q (fun b : LiftTangent ↦ pathTranslate P b p) n a ≤
      (Fintype.card (SobolevWord q) : ℝ)*wordSum standardDirection (sobolevOrbit P q p hp) n a := by
  rw [← sum_sobolev_word_levels P q p hp n a]
  calc
    _ ≤ ∑ _w : SobolevWord q, wordSum standardDirection (sobolevOrbit P q p hp) n a := by
      apply sum_le_sum
      intro w _
      unfold wordSum
      apply sum_le_sum
      intro v _
      rw [← sobolevOrbit_word_coordinate P q p hp v w a]
      exact pathWordOperator_norm_le P w _
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]

end Euler.CylinderSmoothOrbit

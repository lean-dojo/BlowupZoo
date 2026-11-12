/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Heat.DivergenceFree

public import Euler.Original.Correction.Regularized.TopBlocks
import Euler.Analysis.Sobolev.Words.Constraints

/-!
# Differentiated equations for the regularized solution

For every derivative word `J` up to the energy order of §3.6, the word derivative
`∂^J` of the heat-regularized mild solution satisfies its differentiated equation in `L²`.
The word derivative also stays in the lifted divergence-free space. This is the smooth
version of `∂^λ ∂^J e^ν ∈ L²(I; H¹)` used to justify the energy estimate.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.RegularizedWordEquation

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.SobolevHeat
  Euler.SobolevHeatGenerator Euler.MildWordEquation Euler.MildTopWord Euler.RegularizedTopBlocks
  Euler.HeatRegularizedPaths Euler.VolterraConvolution Euler.MetricHeatEnergy
  Euler.SobolevWordConstraints Euler.DivergenceFreeHeat Euler.GaussianCylinderHeat
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A regularized derivative word as a bounded map from the source Sobolev space into H². -/
@[expose] def regularizedWordBlock {q m : ℕ} (hm : m ≤ q + 1) (n : ℕ) (w : Fin m → Fin 4) :
    SobolevSpace period q →L[ℝ] SobolevSpace period 2 :=
  (boundedWordBlock period 2 m (by omega : 2 + m ≤ q + 3) w).comp (heatRegularizer period q n)

/-- Every concrete regularized word block commutes with the heat semigroup. -/
private theorem regularizedWordBlock_heat {q m : ℕ} (hm : m ≤ q + 1) (n : ℕ) (w : Fin m → Fin 4)
    (v : NNReal) (u : SobolevSpace period q) :
    regularizedWordBlock period hm n w (heatOperator period q v u) =
      heatOperator period 2 v (regularizedWordBlock period hm n w u) := by
  change boundedWordBlock period 2 m (by omega) w
      (heatRegularizer period q n (heatOperator period q v u)) = _
  rw [heatRegularizer_heat, boundedWordBlock_heat]
  rfl

/-- Its underlying field is exactly heat applied to the energy-order derivative of the unregularized
state. -/
theorem regularizedWordBlock_value {q m : ℕ} (hm : m ≤ q + 1) (n : ℕ) (w : Fin m → Fin 4)
    (u : SobolevSpace period (q + 1)) :
    value period (regularizedWordBlock period hm n w (truncateOperator period q u)) =
      cylinderHeat period (regularizerVariance n) (word period u hm w) := by
  change value period (boundedWordBlock period 2 m (by omega) w
    (heatRegularizer period q n (truncateOperator period q u))) = _
  rw [boundedWordBlock_value, heatRegularizer_truncate]
  exact heatRegularizer_word period n hm w u

/-- The regularized energy-order word path. -/
@[expose] def regularizedWordPath {q m : ℕ} (hm : m ≤ q + 1) (n : ℕ) (w : Fin m → Fin 4)
    (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) :
    C(Icc (0 : ℝ) T, SobolevSpace period 2) :=
  mapPath period T ((regularizedWordBlock period hm n w).comp (truncateOperator period q)) u

/-- At depth two the Laplacian evaluation is exactly the original jet Laplacian. -/
private theorem laplacianEvaluation_two (u : SobolevSpace period 2) :
    laplacianEvaluation period 2 (le_refl 2) u = jetLaplacian period (toJet period u) := by
  rw [laplacianEvaluation_apply, jetLaplacian]
  exact Finset.sum_congr rfl
      (fun i _ ↦ (toJet_word period u (le_refl 2) (fun _ : Fin 2 ↦ i)).symm)

/-- Every regularized word at the full solution energy order satisfies the time PDE, with no
top-order differentiability premise. -/
theorem regularized_word_hasDerivAt {q m : ℕ} (hm : m ≤ q + 1) (n : ℕ) (w : Fin m → Fin 4)
    (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q + 1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q + 1) (2 * ν * t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val - r)))
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r ↦ value period (extendPath T hT (regularizedWordPath period hm n w T u) r))
      (ν •
          jetLaplacian period
          (toJet period (regularizedWordPath period hm n w T u ⟨t, ht.1.le, ht.2.le⟩)) +
        value period (regularizedWordBlock period hm n w (f ⟨t, ht.1.le, ht.2.le⟩))) t := by
  have h := viscous_mild_block_hasDerivAt period (le_refl 2)
    (regularizedWordBlock period hm n w) (regularizedWordBlock_heat period hm n w)
    ν hν T hT u₀ (fun t _ ↦ f t) (f.continuous.comp continuous_fst) u hsol t ht
  rw [laplacianEvaluation_two] at h
  exact h

/-- Energy-order word regularization preserves lifted divergence-freeness. -/
theorem regularized_word_divergenceFree {q m : ℕ} (hm : m ≤ q + 1) (n : ℕ) (w : Fin m → Fin 4)
    (κ : ℝ) (m₀ : ℝ^3) (u : SobolevSpace period (q + 1))
    (hu : value period u ∈ divergenceFreeSpace period κ m₀) :
    value period (regularizedWordBlock period hm n w (truncateOperator period q u)) ∈
      divergenceFreeSpace period κ m₀ := by
  rw [regularizedWordBlock_value]
  apply (gradientSpace period κ m₀).orthogonalProjectionOnto_eq_zero_iff.mp
  apply Subtype.ext
  change gradientProjection period κ m₀
      (cylinderHeat period (regularizerVariance n) (word period u hm w)) = 0
  rw [gradientProjection_cylinderHeat]
  have hz : gradientProjection period κ m₀ (word period u hm w) = 0 := by
    have h := (gradientSpace period κ m₀).orthogonalProjectionOnto_eq_zero_iff.mpr
      (word_divergenceFree period hm κ m₀ u hu w)
    exact congrArg Subtype.val h
  rw [hz, map_zero]

end Euler.RegularizedWordEquation

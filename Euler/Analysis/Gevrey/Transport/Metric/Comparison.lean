/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Gevrey.Operators
public import Euler.Analysis.Finite.WordMetric
public import Euler.Analysis.Energy.Weighted.CylinderEnergy

/-!
# Weighted Sobolev sums and metric energies

The metric energy of §3.6 is `E_I² = ∑_{|λ|≤s} ⟨K ∂^λ ∂ᴵ e, ∂^λ ∂ᴵ e⟩`, a sum over the base words of
length at most `s = 6`. There are `5461 = ∑_{k≤6} 4ᵏ` such words in the four directions `(y, θ)`.
Each external Sobolev block is a sum over these words, and the weighted Sobolev sum is bounded by
the metric energies with no constant depending on the external cutoff.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.GevreyMetricComparison

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.SpatialSobolevInverse Euler.H6Pressure Euler.PacketWeights Euler.SobolevGevreyOperators
  Euler.BaseWordMetric Euler.WeightedCylinderEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Base derivatives of each external word of an Sobolev field. -/
@[expose] def energyValues {s : ℕ} (q N : ℕ) (hN : N + q ≤ s) (u : SobolevSpace period s) :
    SobolevWord N → BaseWord q → LiftL2 period := fun I ↦
  baseWordValues period
      (Euler.H6Pressure.SpatialJet.derivativeJet (q := q) (toJet period u) I.2
      (by have := I.1.isLt; omega))

/-- Exact rewriting of a valid external Sobolev block as the base-word derivative sums. -/
theorem blockNorm_baseWords {s q n : ℕ} (u : SobolevSpace period s) (h : n + q ≤ s) :
    blockNorm period (toJet period u) q n =
      ∑ w :
          Fin n → Fin 4,
          (Euler.H6Pressure.SpatialJet.derivativeJet (q := q)
            (toJet period u) w h).sobolevNorm := by
  rw [blockNorm_eq_word_sizes (toJet period u) h]
  apply Finset.sum_congr rfl
  intro w _
  exact sobolevSize_eq period
      (Euler.H6Pressure.SpatialJet.derivativeJet (q := q) (toJet period u) w h)

/-- The lower comparison at one external order uses only the fixed number of base Sobolev words. -/
theorem blockNorm_metric_lower {s q n : ℕ} (u : SobolevSpace period s) (h : n + q ≤ s)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (c : ℝ) (hc : 0 < c)
    (hK : ∀ v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪K v, v⟫_ℝ) :
    blockNorm period (toJet period u) q n ≤
      (Real.sqrt (Fintype.card (BaseWord q) : ℝ) / c) *
        ∑ w : Fin n → Fin 4, baseWordMetricNorm period K
          (Euler.H6Pressure.SpatialJet.derivativeJet (q := q) (toJet period u) w h) := by
  rw [blockNorm_baseWords period u h, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ ↦ sobolevNorm_le_baseWordMetric period K _ c hc hK

/-- The metric-weighted energy is exactly the external-word sum of fixed-base metric roots. -/
private theorem metricSum_eq {s : ℕ} (q N : ℕ) (hN : N + q ≤ s) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) :
    weightedMetricSum ρ (fun I : SobolevWord N ↦ I.1.val) K (energyValues period q N hN u) =
      ∑ n : Fin (N + 1), weight ρ n.val * ∑ w : Fin n.val → Fin 4,
        baseWordMetricNorm period K
            (Euler.H6Pressure.SpatialJet.derivativeJet (q := q) (toJet period u) w
          (by have := n.isLt; omega)) := by
  simp only [weightedMetricSum, Fintype.sum_sigma, Finset.mul_sum, energyValues, baseWordMetricNorm]

/-- The weighted Sobolev sum is controlled by metric roots with no external-cutoff constant. -/
theorem weightedNorm_metric_lower {s : ℕ} (q N : ℕ) (hN : N + q ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) (c : ℝ) (hc : 0 < c)
    (hK : ∀ v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪K v, v⟫_ℝ) :
    weightedNorm period q N ρ u ≤ (Real.sqrt (Fintype.card (BaseWord q) : ℝ) / c) *
      weightedMetricSum ρ (fun I : SobolevWord N ↦ I.1.val) K (energyValues period q N hN u) := by
  rw [metricSum_eq, weightedNorm, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have h :=
      mul_le_mul_of_nonneg_left
      (blockNorm_metric_lower period (q := q) (n := n.val) u (by have := n.isLt; omega) K c hc hK)
    (weight_pos hρ n.val).le
  exact h.trans_eq (by ring)

/-- At the fixed base index six the comparison uses exactly 5461 base words. -/
theorem card_baseWord_six : Fintype.card (BaseWord 6) = 5461 := by
  rw [card_baseWord]
  norm_num [Finset.sum_range_succ]

end Euler.GevreyMetricComparison

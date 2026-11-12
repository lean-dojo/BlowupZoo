/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Sobolev.Energy.L2Stability

public import Euler.Correction.Stability.Constants
public import Euler.Analysis.Sobolev.Heat.Generator
public import Euler.Analysis.Sobolev.Transport.Metric

/-!
# Metric energy of a difference of viscous corrections

Uniqueness at `q = s` in the existence argument of Lemma 3.3 (§3.6) compares two viscous solutions
of (3.51). The energy estimate for their difference `h = u - v` with the metric `K` uses two pairing
bounds. For the transport term with velocity `b = z + u`, `difference_transport_bound` gives
`|⟨K h, b · ∇h⟩| ≤ K_x V ‖h‖²`, where `K_x` bounds `∇K` and `V = velocityBound q Z R` is the
pointwise bound on `b` from `‖z‖ ≤ Z` and `‖u‖ ≤ R`. For the heat term, `difference_heat_bound`
gives `⟨K u, Δu⟩ ≤ (2 K_x² / c²) ‖u‖²` when `c² ‖a‖² ≤ ⟨K a, a⟩`, by integration by parts.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6: Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevDifferenceEnergy

open MeasureTheory Set InnerProductSpace Euler.LiftedGradientSpace Euler.SpatialSobolevInverse
  Euler.CylinderSobolevSpace Euler.CorrectionOperators Euler.CorrectionStabilityConstants
  Euler.SobolevTransport Euler.SobolevMetricTransport Euler.SobolevHeatGenerator
  Euler.MetricHeatEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- `H^q` transport has the uniform variable-metric pairing bound used for viscosity
differences. -/
theorem difference_transport_bound {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T) (K : SmoothCoefficient period)
    (u v : SobolevSpace period (q + 1)) (Kx Z R : ℝ)
    (hKx : (K.firstBound : ℝ) ≤ Kx) (hZ : ‖D.approximation t‖ ≤ Z) (hu : ‖u‖ ≤ R)
    (hsym : ∀ x a b, ⟪K.coefficient x a, b⟫_ℝ = ⟪a, K.coefficient x b⟫_ℝ)
    (hz : value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction)
    (hud : value period u ∈ divergenceFreeSpace period D.κ D.direction) :
    |⟪K.operator (value period (u-v)),value period (transportBilinear period hq
      (velocityComponents D.κ D.direction)
        (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
      (D.approximation t+u) (u-v))⟫_ℝ| ≤ Kx*velocityBound period q Z R*‖value period (u-v)‖^2 := by
  have hz0 := (norm_nonneg (D.approximation t)).trans hZ
  have hr0 := (norm_nonneg u).trans hu
  have hV := velocityBound_nonneg period q Z R hz0 hr0
  let z := truncateOperator period q (D.approximation t+u)
  have hzB : ∀ᵐ x ∂liftMeasure period, ‖value period z x‖ ≤
      (velocityBound period q Z R).toNNReal := by
    filter_upwards [value_ae_bound period (by omega : 3 ≤ q) z] with x hx
    rw [Real.coe_toNNReal _ hV]
    apply hx.trans
    unfold velocityBound
    apply mul_le_mul_of_nonneg_left _ (sobolevEmbeddingConstant_nonneg period q)
    exact (truncateOperator_bound period (D.approximation t + u)).trans
        ((norm_add_le _ _).trans (add_le_add hZ hu))
  have hzd : value period z ∈ divergenceFreeSpace period D.κ D.direction := by
    change value period (D.approximation t)+value period u ∈ _
    exact (divergenceFreeSpace period D.κ D.direction).add_mem hz hud
  have h := metric_transport_bound period (by omega : 3 ≤ q) D.κ D.direction K z
    (restrictOperator period (by omega : 1 ≤ q + 1) (u-v)) hsym hzd
        (velocityBound period q Z R).toNNReal hzB
  rw [transportBilinear_eq_transportOperator period hq D.κ D.direction
        D.scale_bound D.direction_bound]
  apply h.trans
  rw [Real.coe_toNNReal _ hV]
  have hKx0 := K.firstBound.coe_nonneg.trans hKx
  have hd := add_le_add D.scale_bound D.direction_bound
  have hprod := mul_le_mul hKx hd (add_nonneg (abs_nonneg _) (norm_nonneg _)) hKx0
  have hβ : (1/2 : ℝ)*K.firstBound*((|D.κ|+‖D.direction‖)*velocityBound period q Z R) ≤
      Kx*velocityBound period q Z R := by
    have hh := mul_le_mul_of_nonneg_right hprod hV
    nlinarith
  exact mul_le_mul_of_nonneg_right hβ (sq_nonneg _)

/-- The Sobolev Laplacian has the fixed metric heat bound obtained by integration by parts. -/
theorem difference_heat_bound {q : ℕ} (hq : 2 ≤ q) (K : SmoothCoefficient period)
    (u : SobolevSpace period q) (c Kx : ℝ) (hc : 0 < c)
    (hKx : (K.firstBound : ℝ) ≤ Kx)
    (hpos : ∀ x a, c ^ 2 * ‖a‖ ^ 2 ≤ ⟪K.coefficient x a, a⟫_ℝ) :
    ⟪K.operator (value period u),laplacianEvaluation period q hq u⟫_ℝ ≤
      (2*Kx^2/c^2)*‖value period u‖^2 := by
  rw [laplacianEvaluation_eq_jet]
  have h := metric_heat_bound period K (value period u)
    (Euler.H6Pressure.SpatialJet.restrict (toJet period u) 2 hq) c hc hpos
  have hd : 0 ≤
      ∑ i : Fin 4,
      ‖(Euler.H6Pressure.SpatialJet.restrict (toJet period u) 2 hq).word
          (fun _ : Fin 1 ↦ i)‖ ^ 2 :=
    Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)
  have hsq : (K.firstBound : ℝ)^2 ≤ Kx^2 := by nlinarith [K.firstBound.coe_nonneg]
  have hcoef :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2))
      (sq_nonneg c)
  have hprod := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖value period u‖)
  nlinarith [sq_nonneg c]

end Euler.SobolevDifferenceEnergy

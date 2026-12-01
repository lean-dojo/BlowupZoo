/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Heat.Kernel.Basic
public import Euler.Analysis.Cylinder.Heat.Laplacian
public import Euler.Analysis.Pressure.H6.Basic

/-!
# The heat generator on cylinder Sobolev spaces

The viscous equation (3.51) in §3.6 adds `ν Δ_{y,θ} e`. The Laplacian, the sum of the four pure
second derivative coordinates, is a bounded map `H^q → L²` for `q ≥ 2`; it agrees with the
strong-jet Laplacian and commutes with the Gaussian heat flow. The viscous heat flow `heatFlow` on
the complete Sobolev space is differentiable in `L²` with derivative `ν Δ`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevHeatGenerator

open MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.GaussianCylinderHeat
  Euler.MetricHeatEnergy Euler.SobolevHeat
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The spatial Laplacian evaluated as a bounded map from `H^q` to `L²`, for `q ≥ 2`. -/
@[expose]
def laplacianEvaluation (q : ℕ) (hq : 2 ≤ q) : SobolevSpace period q →L[ℝ] LiftL2 period :=
  ∑ i : Fin 4, wordOperator period (⟨⟨2, Nat.lt_succ_of_le hq⟩, fun _ : Fin 2 ↦ i⟩ : SobolevWord q)

/-- The Laplacian evaluation is the sum of the four second derivative coordinates. -/
theorem laplacianEvaluation_apply {q : ℕ} (hq : 2 ≤ q) (u : SobolevSpace period q) :
    laplacianEvaluation period q hq u =
      ∑ i : Fin 4, word period u hq (fun _ : Fin 2 ↦ i) := by rfl

/-- The Laplacian is bounded by four times the complete Sobolev norm. -/
theorem laplacianEvaluation_bound {q : ℕ} (hq : 2 ≤ q) (u : SobolevSpace period q) :
    ‖laplacianEvaluation period q hq u‖ ≤ 4 * ‖u‖ := by
  rw [laplacianEvaluation_apply]
  have h := norm_sum_le (Finset.univ : Finset (Fin 4))
    (fun i ↦ word period u hq (fun _ : Fin 2 ↦ i))
  apply h.trans
  calc
    _ ≤ ∑ _i : Fin 4, ‖u‖ := Finset.sum_le_sum fun i _ ↦
      word_norm_le period u ⟨⟨2, Nat.lt_succ_of_le hq⟩, fun _ : Fin 2 ↦ i⟩
    _ = _ := by simp

/-- Bounded Laplacian evaluation agrees with the strong-jet Laplacian. -/
theorem laplacianEvaluation_eq_jet {q : ℕ} (hq : 2 ≤ q) (u : SobolevSpace period q) :
    laplacianEvaluation period q hq u =
      jetLaplacian period (Euler.H6Pressure.SpatialJet.restrict (toJet period u) 2 hq) := by
  rw [laplacianEvaluation_apply, jetLaplacian]
  apply Finset.sum_congr rfl
  intro i _
  rw [Euler.PressureJetIdentities.SpatialJet.word_eq_of_eq
    (Euler.H6Pressure.SpatialJet.restrict (toJet period u) 2 hq) (toJet period u) rfl le_rfl hq]
  exact (toJet_word period u hq _).symm

/-- The Laplacian evaluation commutes with Gaussian heat. -/
private theorem laplacianEvaluation_heat {q : ℕ} (hq : 2 ≤ q) (v : ℝ≥0)
    (u : SobolevSpace period q) :
    laplacianEvaluation period q hq (heatOperator period q v u) =
      cylinderHeat period v (laplacianEvaluation period q hq u) := by
  rw [laplacianEvaluation_apply, laplacianEvaluation_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rfl

/-- Viscous heat on the complete Sobolev space, extended constantly to negative physical time. -/
@[expose] def heatFlow (q : ℕ) (ν t : ℝ) : SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  heatOperator period q (2 * ν * t).toNNReal

/-- The Sobolev flow has the `L²` viscous heat value. -/
@[simp]
theorem heatFlow_value {q : ℕ} (ν t : ℝ) (u : SobolevSpace period q) :
    value period (heatFlow period q ν t u) = viscousCylinderHeat period ν t (value period u) := by
  rfl

/-- Positive-time heat is differentiable in L² with the bounded Laplacian evaluation. -/
theorem heatFlow_value_hasDerivAt {q : ℕ} (hq : 2 ≤ q) (ν : ℝ) (hν : 0 < ν)
    (u : SobolevSpace period q) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s ↦ value period (heatFlow period q ν s u))
      (ν • laplacianEvaluation period q hq (heatFlow period q ν t u)) t := by
  have h :=
      viscousCylinderHeat_equation period
      (Euler.H6Pressure.SpatialJet.restrict (toJet period u) 2 hq) hν ht
  rw [cylinderHeatJet_laplacian, ← laplacianEvaluation_eq_jet period hq u] at h
  change HasDerivAt (fun s ↦ viscousCylinderHeat period ν s (value period u))
    (ν • laplacianEvaluation period q hq (heatOperator period q (2 * ν * t).toNNReal u)) t
  rw [laplacianEvaluation_heat]
  exact h

/-- The L² heat orbit has the half-Laplacian derivative on the nonnegative variance half-line. -/
theorem realHeat_value_hasDerivWithinAt {q : ℕ} (hq : 2 ≤ q) (u : SobolevSpace period q)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ realCylinderHeat period s (value period u))
      ((1 / 2 : ℝ) • realCylinderHeat period t (laplacianEvaluation period q hq u)) (Set.Ici 0) t :=
        by
  let J := Euler.H6Pressure.SpatialJet.restrict (toJet period u) 2 hq
  by_cases hzero : t = 0
  · subst t
    have h := realCylinderHeat_generator_zero period J
    rw [← laplacianEvaluation_eq_jet period hq u] at h
    simpa only [realCylinderHeat, Real.toNNReal_zero, cylinderHeat_zero] using h
  · have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
    have h := (realCylinderHeat_generator_pos period J hp).hasDerivWithinAt (s := Set.Ici 0)
    rw [← laplacianEvaluation_eq_jet period hq u] at h
    exact h

end Euler.SobolevHeatGenerator

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.Norms.Restrictions.Restriction
public import Euler.Analysis.Gevrey.Transport.Metric.Estimate
import Euler.Correction.Metric.PathConvergence
import Euler.Analysis.Gevrey.Weights

/-!
# Energy bounds pass to strong limits

The finite Gevrey metric energy is continuous in its Sobolev field and increases with the external
derivative cutoff. A strong lower-order limit of a path therefore keeps every metric-energy bound
whose cutoff is retained.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

section

namespace Euler.GevreyEnergyLimit

open Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.GevreyMetricComparison
  Euler.GevreyDifferentiatedEquation Euler.GevreyMetricEstimate Euler.GevreyRestriction
  Euler.MetricPathConvergence Euler.WeightedCylinderEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Energy coordinates depend continuously on the Sobolev field. -/
private theorem energyValues_continuous {s : ℕ} (q N : ℕ) (hN : N + q ≤ s) :
    Continuous (energyValues period q N hN) := by
  apply continuous_pi
  intro I
  apply continuous_pi
  intro a
  exact (energyWordOperator period q N hN I a).continuous.congr
    (fun u ↦ energyWordOperator_apply period q N hN I a u)

/-- The finite Gevrey metric energy is continuous in its Sobolev field, including zero energy. -/
private theorem energyNorm_continuous {s : ℕ} (N : ℕ) (hN : N + 6 ≤ s) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) :
    Continuous (energyNorm period N hN ρ K) := by
  unfold energyNorm weightedMetricSum
  apply continuous_finsetSum
  intro I _
  apply Continuous.const_mul
  exact familyMetricNorm_continuous.comp
    (continuous_const.prodMk ((continuous_apply I).comp (energyValues_continuous period 6 N hN)))

/-- Restriction preserving the derivative cutoff leaves the Gevrey energy unchanged. -/
private theorem energyNorm_restrict {p q : ℕ} (hqp : q ≤ p) (N : ℕ) (hN : N + 6 ≤ q) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period p) :
    energyNorm period N hN ρ K (restrictOperator period hqp u) =
      energyNorm period N (hN.trans hqp) ρ K u := by
  unfold energyNorm
  rw [energyValues_restrict]

/-- A strong lower-order limit retains every finite metric-energy bound whose derivative cutoff is
retained. -/
private theorem energyNorm_limit_bound {p q : ℕ} (hqp : q ≤ p) (N : ℕ) (hN : N + 6 ≤ q) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : ℕ → SobolevSpace period p)
    (e : SobolevSpace period q)
    (h : Filter.Tendsto (fun n ↦ restrictOperator period hqp (u n)) Filter.atTop (𝓝 e))
    (M : ℝ) (hb : ∀ n, energyNorm period N (hN.trans hqp) ρ K (u n) ≤ M) :
    energyNorm period N hN ρ K e ≤ M := by
  apply le_of_tendsto ((energyNorm_continuous period N hN ρ K).continuousAt.tendsto.comp h)
  exact Filter.Eventually.of_forall (fun n ↦ by
    change energyNorm period N hN ρ K (restrictOperator period hqp (u n)) ≤ M
    rw [energyNorm_restrict]
    exact hb n)

end Euler.GevreyEnergyLimit

end

section

/-! Monotonicity of the finite Gevrey metric energy in the external cutoff. -/

namespace Euler.GevreyEnergyCutoff

open Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.GevreyMetricComparison
  Euler.GevreyMetricEstimate Euler.GevreyEnergyLimit Euler.WeightedCylinderEnergy
  Euler.PacketWeights

/-- The inclusion of external words into a larger cutoff. -/
def externalWordInclusion {N M : ℕ} (hNM : N ≤ M) (I : SobolevWord N) : SobolevWord M :=
  ⟨Fin.castLE (Nat.succ_le_succ hNM) I.1, I.2⟩

/-- Increasing the cutoff does not identify distinct derivative words. -/
private theorem externalWordInclusion_injective {N M : ℕ} (hNM : N ≤ M) :
    Function.Injective (externalWordInclusion hNM) := by
  intro I J h
  obtain ⟨i, w⟩ := I
  obtain ⟨j, v⟩ := J
  have h1 := congrArg Sigma.fst h
  have hij : i = j := Fin.castLE_injective (Nat.succ_le_succ hNM) h1
  subst j
  have hw : w = v := by
    have hh := (Sigma.mk.inj h).2
    exact eq_of_heq hh
  subst v
  rfl

variable (period : ℝ) [Fact (0 < period)]

/-- The retained energy coordinates are identical in a larger cutoff. -/
private theorem energyValues_inclusion {s N M q : ℕ} (hNM : N ≤ M) (hM : M + q ≤ s)
    (u : SobolevSpace period s) (I : SobolevWord N) :
    energyValues period q M hM u (externalWordInclusion hNM I) =
      energyValues period q N (by omega) u I := by rfl

/-- The finite Gevrey metric energy increases with its external derivative cutoff. -/
private theorem energyNorm_cutoff_mono {s N M : ℕ} (hNM : N ≤ M) (hM : M + 6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) :
    energyNorm period N (by omega) ρ K u ≤ energyNorm period M hM ρ K u := by
  unfold energyNorm weightedMetricSum
  apply Finset.sum_le_sum_of_injOn (externalWordInclusion hNM)
    (externalWordInclusion_injective hNM).injOn (Finset.subset_univ _)
  · intro I _
    rw [energyValues_inclusion]
    exact le_refl _
  · intro I _ _
    exact mul_nonneg (weight_pos hρ I.1.val).le (Real.sqrt_nonneg _)

end Euler.GevreyEnergyCutoff

end

section

/-! Quantitative finite Gevrey bounds survive the strong time-path limit. -/

namespace Euler.GevreyEnergyPathLimit

open Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.GevreyMetricEstimate
  Euler.GevreyEnergyLimit Euler.GevreyEnergyCutoff
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every retained Gevrey cutoff of the strong path limit keeps the uniform approximation bound. -/
theorem energyNorm_path_limit_bound {p q N : ℕ} (hqp : q ≤ p) (hN : N + 6 ≤ p) (T : ℝ)
    (ρ : Icc (0 : ℝ) T → ℝ) (hρ : ∀ t, 0 < ρ t)
    (K : Icc (0 : ℝ) T → LiftL2 period →L[ℝ] LiftL2 period)
    (u : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period p))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (hconv : Filter.Tendsto
      (fun n ↦ (restrictOperator period hqp).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))
      Filter.atTop (𝓝 e))
    (B : Icc (0 : ℝ) T → ℝ)
    (hb : ∀ n t, energyNorm period N hN (ρ t) (K t) (u n t) ≤ B t)
    (P : ℕ) (hPN : P ≤ N) (hP : P + 6 ≤ q) :
    ∀ t, energyNorm period P hP (ρ t) (K t) (e t) ≤ B t := by
  intro t
  have ht := (ContinuousMap.evalCLM ℝ t).continuous.tendsto e |>.comp hconv
  apply energyNorm_limit_bound period hqp P hP (ρ t) (K t) (fun n ↦ u n t) (e t) ht (B t)
  intro n
  exact (energyNorm_cutoff_mono period hPN hN (ρ t) (hρ t) (K t) (u n t)).trans (hb n t)

end Euler.GevreyEnergyPathLimit

end

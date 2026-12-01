/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Gevrey.Energy.DifferentiatedEquation

/-!
# Restriction of finite Gevrey energies

Finite Gevrey norms, derivative words and metric energies are unchanged by restricting a Sobolev
field to a lower level, as long as the derivative cutoff is retained. The complete-solution
truncation leaves every retained Gevrey norm unchanged as well.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.GevreyRestriction

open Euler.CylinderSobolevSpace Euler.SobolevGevreyOperators Euler.SobolevWordLevel
  Euler.GevreyMetricComparison Euler.GevreyDifferentiatedEquation

variable (period : ℝ) [Fact (0 < period)]

/-- Gevrey norms are identical under every restriction retaining their derivative cutoff. -/
private theorem weightedNorm_restrict {p q : ℕ} (hqp : q ≤ p) (r N : ℕ) (hN : N + r ≤ q) (ρ : ℝ)
    (u : SobolevSpace period p) :
    weightedNorm period r N ρ (restrictOperator period hqp u) = weightedNorm period r N ρ u := by
  apply Finset.sum_congr rfl
  intro n hn
  apply congrArg (fun x : ℝ ↦ Euler.PacketWeights.weight ρ n * x)
  exact blockNorm_unique period (toJet period (restrictOperator period hqp u)) (toJet period u) rfl
    (by have := Finset.mem_range.mp hn; omega) (by have := Finset.mem_range.mp hn; omega)

/-- Derivative words agree after restricting the input to any sufficiently high Sobolev level. -/
private theorem wordAtLevel_restrict {p q r n : ℕ} (hqp : q ≤ p) (w : Fin n → Fin 4)
    (hq : n + r ≤ q) (u : SobolevSpace period p) :
    wordAtLevel period r n w hq (restrictOperator period hqp u) =
      wordAtLevel period r n w (hq.trans hqp) u := by rfl

/-- Every metric-energy derivative is unchanged by a valid Sobolev restriction. -/
theorem energyValues_restrict {p q : ℕ} (hqp : q ≤ p) (r N : ℕ) (hN : N + r ≤ q)
    (u : SobolevSpace period p) :
    energyValues period r N hN (restrictOperator period hqp u) =
      energyValues period r N (hN.trans hqp) u := by
  funext I a
  rw [← energyWordOperator_apply, ← energyWordOperator_apply]
  change value period (wordAtLevel period 0 a.1.val a.2 (by have := a.1.isLt; omega)
    (wordAtLevel period r I.1.val I.2 (by have := I.1.isLt; omega)
        (restrictOperator period hqp u))) = _
  exact congrArg
      (fun x ↦ value period (wordAtLevel period 0 a.1.val a.2 (by have := a.1.isLt; omega) x))
    (wordAtLevel_restrict period hqp I.2 (by have := I.1.isLt; omega) u)

/-- The complete-solution truncation leaves every retained Gevrey norm unchanged. -/
theorem weightedNorm_truncate {s : ℕ} (r N : ℕ) (hN : N + r ≤ s) (ρ : ℝ)
    (u : SobolevSpace period (s + 1)) :
    weightedNorm period r N ρ (truncateOperator period s u) = weightedNorm period r N ρ u :=
  weightedNorm_restrict period (by omega : s ≤ s + 1) r N hN ρ u

end Euler.GevreyRestriction

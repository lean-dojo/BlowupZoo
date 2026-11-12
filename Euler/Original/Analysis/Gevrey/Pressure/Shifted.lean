/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Gevrey.Pressure.Transport

/-!
# The shifted nonlinear pressure estimate

The pressure `p₁ = -T(b · ∇e)` of the transport term carries one derivative of the error. Its
shifted H⁶ sum stops one derivative below the velocity cutoff, so it is bounded by the velocity
energies at the same cutoff. The estimate is proved for smooth representatives and transferred to
the finite-Sobolev fields used by the solver.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.GevreyPressureTransport

open MeasureTheory InnerProductSpace Euler.CylinderSobolevSpace Euler.H6Pressure Euler.PacketWeights
  Euler.SobolevGevreyProduct
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The shifted H⁶ pressure sum stops one derivative below the velocity cutoff. -/
@[expose] def shiftedPressureNorm {s : ℕ} (N : ℕ) (ρ : ℝ) (p : SobolevSpace period s) : ℝ :=
  ∑ n ∈ Finset.range (N + 1),
      ((n + 1 : ℕ) : ℝ) * weight ρ (n + 1) * blockNorm period (toJet period p) 6 n

/-- Continuity on the Sobolev domain of the shifted pressure norm. -/
theorem continuous_shiftedPressureNorm {s : ℕ} (N : ℕ) (hN : N + 6 ≤ s) (ρ : ℝ) :
    Continuous (shiftedPressureNorm period (s := s) N ρ) := by
  apply continuous_finsetSum
  intro n hn
  exact (continuous_blockNorm period
      (by have := Finset.mem_range.mp hn; omega : n + 6 ≤ s)).const_mul _

end Euler.GevreyPressureTransport

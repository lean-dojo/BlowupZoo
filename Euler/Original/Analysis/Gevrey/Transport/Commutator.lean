/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Sobolev.Transport.Commutator

/-!
# The external transport commutator

For an external word `∂ᴵ` of length `n`, a term of the commutator `[∂ᴵ, b · ∇]` with `l ≥ 1`
derivatives on `b` uses `|b|_{l,s}` and `|e|_{n-l+1,s}`. After weighting by `ρⁿ/(n!)²`, the sum is
bounded by `Pᶜ ρ⁻¹ (B₀ + X_m) Y_m`, the radius-loss bound of §3.6. The finite weighted loss norm
`weightedLoss` plays the part of `Y_m`, and the bound uses only derivatives inside the energy
cutoff.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevTransportCommutator

open MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.MetricTransport
  Euler.H6Pressure Euler.PacketWeights Euler.SobolevGevreyOperators Euler.SobolevWordLevel
  Euler.H6Nonlinear Euler.SobolevGevreyProduct
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The finite weighted derivative-loss norm. -/
@[expose] def weightedLoss {s : ℕ} (q N : ℕ) (ρ : ℝ) (u : SobolevSpace period s) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), (n : ℝ) * weight ρ n * blockNorm period (toJet period u) q n

/-- The weighted loss norm is nonnegative. -/
theorem weightedLoss_nonneg {s : ℕ} (q N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (u : SobolevSpace period s) :
    0 ≤ weightedLoss period q N ρ u :=
  Finset.sum_nonneg fun n _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (weight_pos hρ n).le)
      (blockNorm_nonneg _)

/-- Continuity of the finite loss norm. -/
theorem continuous_weightedLoss {s : ℕ} (q N : ℕ) (hN : N + q ≤ s) (ρ : ℝ) :
    Continuous (weightedLoss period (s := s) q N ρ) := by
  apply continuous_finsetSum
  intro n hn
  exact (continuous_blockNorm period
      (by have := Finset.mem_range.mp hn; omega : n + q ≤ s)).const_mul _

/-- Exact identification of weighted complete-Sobolev blocks with classical representative norms. -/
theorem weightedNorm_eq_classical {s : ℕ} (q N : ℕ) (hN : N + q ≤ s) (ρ : ℝ)
    (u : SobolevSpace period s) (f : LiftDomain period → ℝ^3)
    (hu : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    weightedNorm period q N ρ u = ∑ n ∈ Finset.range (N + 1),
      weight ρ n * wordSobolevNorm period q n f := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [blockNorm_eq_classical period (toJet period u) (by have := Finset.mem_range.mp hn; omega)
      f hu hf]

/-- The same exact identification for the derivative-loss norm. -/
theorem weightedLoss_eq_classical {s : ℕ} (q N : ℕ) (hN : N + q ≤ s) (ρ : ℝ)
    (u : SobolevSpace period s) (f : LiftDomain period → ℝ^3)
    (hu : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    weightedLoss period q N ρ u = ∑ n ∈ Finset.range (N + 1),
      (n : ℝ) * weight ρ n * wordSobolevNorm period q n f := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [blockNorm_eq_classical period (toJet period u) (by have := Finset.mem_range.mp hn; omega)
      f hu hf]

/-- Weighted sum of the H⁶ external transport commutators. -/
@[expose] def weightedCommutatorNorm {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N + 6 ≤ s) (ρ : ℝ)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s + 1)) : ℝ :=
  ∑ n : Fin (N + 1), weight ρ n.val * ∑ w : Fin n.val → Fin 4,
    sumNorm period (externalCommutator period hs n.val w (by have := n.isLt; omega) L hL u v)

/-- The weighted commutator expression is continuous in its finite-Sobolev inputs. -/
theorem continuous_weightedCommutatorNorm {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N + 6 ≤ s) (ρ : ℝ)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    Continuous (fun p : SobolevSpace period (s + 1) × SobolevSpace period (s + 1) ↦
      weightedCommutatorNorm period hs N hN ρ L hL p.1 p.2) := by
  apply continuous_finsetSum
  intro n _
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro w _
  exact (continuous_sumNorm period 6).comp
    (externalCommutator period hs n.val w (by have := n.isLt; omega) L hL).continuous₂

end Euler.SobolevTransportCommutator

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Gevrey.Norms.OrderZero
public import Euler.Original.Correction.Equation.Evolution.Euler

/-!
# Splitting the correction source

The nonlinear increment of the correction equation splits into the top transport term `b · ∇e` and
the order-zero source `Z(e) + r_a`, and the pressure splits accordingly into `p₁` and `p₀` as in
§3.6. The splitting is an identity, and the raw source of the solver has exactly this decomposition,
which is the form used by the energy estimate.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.GevreyOrderZero

open MeasureTheory InnerProductSpace Euler.CylinderSobolevSpace Euler.H6Pressure
  Euler.JetProductBounds Euler.SobolevGevreyOperators Euler.SobolevCoefficientPressure
  Euler.CorrectionOperators Euler.SobolevTransport
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Exact splitting of the nonlinear increment into top transport plus the order-zero source. -/
private theorem correction_split_identity {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : SobolevSpace period s →L[ℝ] SobolevSpace period s)
    (C : Fin 3 → SobolevSpace period s →L[ℝ] SobolevSpace period s)
    (background e : SobolevSpace period (s + 1)) (r : SobolevSpace period s) :
    r + linearize (eulerBilinear period hs L hL C)
      (C0.comp (truncateOperator period s)) background e +
      eulerBilinear period hs L hL C e e =
      transportBilinear period hs L hL (background + e) e +
        orderZeroSource period hs L hL C0 C background r (truncateOperator period s e) := by
  have hzero : orderZeroSource period hs L hL C0 C background r (truncateOperator period s e) =
      r + transportBilinear period hs L hL e background + C0 (truncateOperator period s e) +
        algebraicBilinear period hs C background e + algebraicBilinear period hs C e background +
          algebraicBilinear period hs C e e := by rfl
  have halg : r +
      linearize (eulerBilinear period hs L hL C) (C0.comp (truncateOperator period s))
      background e +
      eulerBilinear period hs L hL C e e =
      transportBilinear period hs L hL (background + e) e +
        (r + transportBilinear period hs L hL e background + C0 (truncateOperator period s e) +
          algebraicBilinear period hs C background e + algebraicBilinear period hs C e background +
            algebraicBilinear period hs C e e) := by
    simp only [linearize_apply, eulerBilinear, add_apply, map_add, ContinuousLinearMap.comp_apply]
    abel
  exact halg.trans
      (congrArg (fun a ↦ transportBilinear period hs L hL (background + e) e + a) hzero.symm)

/-- Finite weighted Sobolev norms are invariant under sign. -/
theorem weightedNorm_neg {s : ℕ} (q N : ℕ) (hN : N + q ≤ s) (ρ : ℝ) (u : SobolevSpace period s) :
    weightedNorm period q N ρ (-u) = weightedNorm period q N ρ u := by
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  unfold blockNorm
  apply Finset.sum_congr rfl
  intro r hr
  rw [levelNorm_eq_words, levelNorm_eq_words]
  apply Finset.sum_congr rfl
  intro w _
  have hnr : n + r ≤ s := by have := Finset.mem_range.mp hn; have := Finset.mem_range.mp hr; omega
  rw [toJet_word period (-u) hnr, toJet_word period u hnr]
  change ‖ - u.val ⟨⟨n + r, by omega⟩, w⟩‖ = ‖u.val ⟨⟨n + r, by omega⟩, w⟩‖
  exact norm_neg _

/-- The solver's raw source has exactly the transport/order-zero decomposition used by the energy
estimate. -/
theorem correctionData_rawSource_split {s : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period s T) (hs : 6 ≤ s) (t : T) (e : SobolevSpace period (s + 1)) :
    D.rawSource period hs t e =
      transportBilinear period hs (velocityComponents D.κ D.direction)
        (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
            (D.approximation t + e) e +
      orderZeroSource period hs (velocityComponents D.κ D.direction)
        (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
        (coefficientSobolevOperator period (D.linear.jet t))
        (fun i ↦ coefficientSobolevOperator period ((D.quadratic i).jet t))
        (D.approximation t) (D.residual t) (truncateOperator period s e) :=
  correction_split_identity period hs _ _ _ _ _ _ _

end Euler.GevreyOrderZero

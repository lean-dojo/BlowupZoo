/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Heat.Gradient.Energy

/-!
# Hessian energy equals Laplacian energy

For a Sobolev field whose strong derivatives commute, integration by parts gives
`∑ᵢⱼ ‖∂ᵢ∂ⱼu‖²_{L²} = ‖Δu‖²_{L²}`. So the Laplacian controls the full Hessian in `L²`
with constant one. The heat maximal regularity estimate of §3.6 uses this to pass from
the Laplacian to two full derivatives.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.HeatGradientEnergy

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.SobolevLaplacian Euler.SobolevHeatGenerator

variable (period : ℝ) [Fact (0 < period)]

/-- The sum of all sixteen second-coordinate L² energies. -/
@[expose] def hessianEnergy (u : SobolevSpace period 2) : ℝ :=
  ∑ j : Fin 4, ∑ i : Fin 4, ‖value period (derivativeOperator period 0 i
    (derivativeOperator period 1 j u))‖ ^ 2

/-- One row of the Hessian energy is the corresponding gradient-Laplacian pairing. -/
private theorem hessian_row_identity (u : SobolevSpace period 3) (j : Fin 4) :
    (∑ i : Fin 4,
      ‖value period (derivativeOperator period 1 i (derivativeOperator period 2 j u))‖ ^ 2) =
      -⟪value period (derivativeOperator period 2 j u),
        value period (derivativeOperator period 0 j (laplacianOperator period 1 u))⟫_ℝ := by
  have h := gradient_pairing period (derivativeOperator period 2 j u)
    (truncateOperator period 1 (derivativeOperator period 2 j u))
  have he : laplacianEvaluation period 2 (by norm_num) (derivativeOperator period 2 j u) =
      value period (derivativeOperator period 0 j (laplacianOperator period 1 u)) := by
    rw [← laplacianOperator_value, laplacian_derivative]
  rw [he, value_truncateOperator] at h
  have h' := h.trans (congrArg Neg.neg (real_inner_comm (F := LiftL2 period)
      (value period (derivativeOperator period 2 j u))
      (value period (derivativeOperator period 0 j (laplacianOperator period 1 u)))))
  convert h' using 1
  apply Finset.sum_congr rfl
  intro i _
  exact (real_inner_self_eq_norm_sq (value period (derivativeOperator period 1 i
    (derivativeOperator period 2 j u)))).symm

/-- The sum of the gradient-Laplacian pairings is minus the Laplacian norm squared. -/
private theorem laplacian_gradient_pairing (u : SobolevSpace period 3) :
    (∑ j : Fin 4, ⟪value period (derivativeOperator period 2 j u),
      value period (derivativeOperator period 0 j (laplacianOperator period 1 u))⟫_ℝ) =
      -‖laplacianEvaluation period 3 (by norm_num) u‖ ^ 2 := by
  have hp := gradient_pairing period (truncateOperator period 2 u) (laplacianOperator period 1 u)
  have he : laplacianEvaluation period 2 (by norm_num) (truncateOperator period 2 u) =
      laplacianEvaluation period 3 (by norm_num) u := by rfl
  rw [he, laplacianOperator_value, real_inner_self_eq_norm_sq] at hp
  exact hp

/-- All second-coordinate derivatives are controlled exactly by the Laplacian. -/
theorem hessianEnergy_eq_laplacian (u : SobolevSpace period 3) :
    hessianEnergy period (truncateOperator period 2 u) =
      ‖laplacianEvaluation period 3 (by norm_num) u‖ ^ 2 := by
  calc
    _ = ∑ j : Fin 4, -⟪value period (derivativeOperator period 2 j u),
        value period (derivativeOperator period 0 j (laplacianOperator period 1 u))⟫_ℝ :=
      Finset.sum_congr rfl (fun j _ ↦ hessian_row_identity period u j)
    _ = -(∑ j : Fin 4, ⟪value period (derivativeOperator period 2 j u),
        value period (derivativeOperator period 0 j (laplacianOperator period 1 u))⟫_ℝ) :=
      Finset.sum_neg_distrib _
    _ = _ := by rw [laplacian_gradient_pairing, neg_neg]

end Euler.HeatGradientEnergy

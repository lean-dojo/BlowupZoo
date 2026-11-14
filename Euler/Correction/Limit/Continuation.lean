/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Heat.DivergenceFree

import Euler.Analysis.Bounded.MildContinuation
public import Euler.Correction.Restriction.Time

/-!
# Continuation of the viscous correction

Every partial zero-initial solution of the viscous correction equation keeps the lifted divergence
constraint. With an a priori bound one Sobolev order below the solution, the local solution
continues across the whole prescribed interval, because the quadratic part of the source is tame.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.CorrectionContinuation

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CorrectionOperators Euler.QuadraticSource Euler.DivergenceFreeHeat
  Euler.BoundedMildContinuation
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every partial zero-initial correction solution preserves the lifted divergence
constraint. -/
theorem correction_mild_divergenceFree {q : ℕ} (hq : 6 ≤ q) (ν : ℝ) (hν : 0 < ν)
    {T S : ℝ} (hT : 0 ≤ T) (hTS : T ≤ S)
    (D : CorrectionData period q (Icc (0 : ℝ) S))
    (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t, e t = quadraticDuhamel period ν hν hT hTS (D.coefficients period hq) 0 e t) :
    ∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction := by
  let F := ((D.coefficients period hq).comp (timeInclusion hTS)).apply
  have hF : Continuous (fun p : Icc (0 : ℝ) T × SobolevSpace period (q+1) ↦ F p.1 p.2) :=
    ((D.coefficients period hq).comp (timeInclusion hTS)).continuous
  have hz := mild_solution_preserves_gradient_zero period D.κ D.direction ν hν T hT 0
    (map_zero (gradientEvaluation period (q + 1) D.κ D.direction)) F hF
    (fun t u ↦ D.source_gradient_zero period hq (timeInclusion hTS t) u) e hsol
  intro t
  exact (gradientEvaluation_zero_iff period D.κ D.direction (e t)).mp (hz t)

/-- **Tame continuation.** A bound on the truncation to `H^q` of every partial zero-initial
solution continues the viscous correction in `H^{q+1}` across the prescribed interval. The quadratic
part of the source is bounded by the `H^q` norm of one factor
(`CorrectionData.quadratic_norm_le`), so the `H^{q+1}` norm obeys a linear singular Volterra
inequality. -/
theorem exists_global_correction_of_truncate_bound {q : ℕ} (hq : 6 ≤ q) (ν : ℝ) (hν : 0 < ν)
    (S : ℝ) (hS : 0 < S) (M : ℝ) (hM : 0 ≤ M)
    (D : CorrectionData period q (Icc (0 : ℝ) S))
    (hbound : ∀ (T : ℝ) (hT : 0 ≤ T) (hTS : T ≤ S)
      (e : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))),
      (∀ t, e t = quadraticDuhamel period ν hν hT hTS (D.coefficients period hq) 0 e t) →
        ∀ t, ‖truncateOperator period q (e t)‖ ≤ M) :
    ∃ e : C(Icc (0 : ℝ) S, SobolevSpace period (q + 1)),
      e ⟨0, le_rfl, hS.le⟩ = 0 ∧
      (∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
      ∀ t, e t = quadraticDuhamel period ν hν hS.le le_rfl (D.coefficients period hq) 0 e t := by
  have hβ : 0 ≤ (4 + ∑ i, ‖(D.quadratic i).operatorPath‖) *
      Euler.SobolevL2Product.sobolevProductConstant period q :=
    mul_nonneg (add_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
      (norm_nonneg _).trans ((D.quadratic i).operatorPath.norm_coe_le_norm ⟨0, le_rfl, hS.le⟩)))
      (Euler.SobolevL2Product.sobolevProductConstant_nonneg period q)
  obtain ⟨e, hi, hsol⟩ := exists_global_mild_of_tame_bound period q ν hν S hS 0
    (D.coefficients period hq) (fun u ↦ ‖truncateOperator period q u‖) _ M hβ hM
    (fun t u ↦ D.quadratic_norm_le period hq t u u) hbound
  exact ⟨e, hi, correction_mild_divergenceFree period hq ν hν hS.le le_rfl D e hsol, hsol⟩

end Euler.CorrectionContinuation

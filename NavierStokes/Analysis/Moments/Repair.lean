/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Finite moment repair

The moment repairs of Section A.1 of the paper rest on finite-dimensional
algebra. Nonsingularity is an explicit hypothesis for an arbitrary family of
moment functionals and correction profiles. It is proved separately for a
two-row weighted point-evaluation matrix. No assertion about the existence of
smooth bumps or the conditioning of their moment matrices is implicit here.
The quadratic moment map is (A.2) of Lemma A.2 in the paper.

## Main definitions

* `coefficients`: the coefficients solved with the matrix inverse.
* `correctionIteration`: the fixed-point iteration for `B c + Q c = d`.

## Main results

* `matrix_mul_coefficients`: the solved coefficients reproduce the targets.
* `exists_unique_small_correction`: the quadratic moment adjustment.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma A.2 at a fixed parameter: the contraction of its proof for the system (A.2).
-/

public section

noncomputable section

open scoped BigOperators NNReal

namespace NavierStokes.MomentRepair

section LinearRepair

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module ℝ V]

/-- Coefficients obtained using the matrix inverse. -/
@[expose] def coefficients (B : Matrix ι ι ℝ) (d : ι → ℝ) : ι → ℝ := B⁻¹.mulVec d

/-- For an invertible moment matrix, the solved coefficients reproduce the target moments. -/
theorem matrix_mul_coefficients (B : Matrix ι ι ℝ) (hB : B.det ≠ 0)
    (d : ι → ℝ) : B.mulVec (coefficients B d) = d := by cas

end LinearRepair

section NonlinearRepair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fixed-point iteration used to solve `B c + Q c = d`. -/
private def correctionIteration (B : E ≃L[ℝ] E) (Q : E → E) (d c : E) : E :=
  B.symm (d - Q c)

/--
The existence and local uniqueness part of the quadratic moment adjustment of
Lemma A.2, proved by Banach's fixed-point theorem. The hypotheses are explicit
inverse and quadratic remainder bounds. Smooth dependence on extra parameters
is not asserted.
-/
theorem exists_unique_small_correction [CompleteSpace E]
    (B : E ≃L[ℝ] E) (Q : E → E) (d : E) (β K r : ℝ)
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hB : ∀ x, ‖B.symm x‖ ≤ β * ‖x‖)
    (hQnorm : ∀ x, ‖x‖ ≤ r → ‖Q x‖ ≤ K * ‖x‖ ^ 2)
    (hQdiff : ∀ x, ‖x‖ ≤ r → ∀ y, ‖y‖ ≤ r →
      ‖Q x - Q y‖ ≤ K * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hsmall : 4 * β * K * r ≤ 1) (hd : 2 * β * ‖d‖ ≤ r) :
    ∃! c : E, ‖c‖ ≤ r ∧ B c + Q c = d := by
  let f : E → E := correctionIteration B Q d
  let S : Set E := Metric.closedBall 0 r
  -- As in the proof of Lemma A.2, `hsmall` and `hd` make the ball invariant, and on it `f` has
  -- Lipschitz constant at most `1/2`.
  have hmaps : Set.MapsTo f S S := by
    intro c hc
    have hc : ‖c‖ ≤ r := by simpa only [S, Metric.mem_closedBall, dist_zero_right] using hc
    have hQc : ‖Q c‖ ≤ K * r ^ 2 :=
      (hQnorm c hc).trans (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg c]) hK)
    have hsr := mul_le_mul_of_nonneg_right hsmall hr
    have hf : ‖f c‖ ≤ r := calc
      ‖f c‖ ≤ β * ‖d - Q c‖ := hB _
      _ ≤ β * (‖d‖ + K * r ^ 2) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_right hQc _)) hβ
      _ ≤ r := by nlinarith
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using hf
  have hlip (x y : E) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖f x - f y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    have hcoef : β * (K * (2 * r)) ≤ (1 / 2 : ℝ) := by nlinarith [hsmall]
    calc
      ‖f x - f y‖ = ‖B.symm ((d - Q x) - (d - Q y))‖ := by rw [map_sub]; rfl
      _ ≤ β * ‖Q x - Q y‖ := by rw [sub_sub_sub_cancel_left, norm_sub_rev]; exact hB _
      _ ≤ β * (K * (2 * r) * ‖x - y‖) := by
        refine mul_le_mul_of_nonneg_left ((hQdiff x hx y hy).trans ?_) hβ
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK)
          (norm_nonneg _)
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict f S S) := by
    refine ⟨(div_lt_one (by norm_num : (0 : ℝ≥0) < 2)).mpr (by norm_num),
      LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (f x) (f y) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist (x : E) (y : E)
    simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact hlip x y
      (by simpa only [S, Metric.mem_closedBall, dist_zero_right] using x.property)
      (by simpa only [S, Metric.mem_closedBall, dist_zero_right] using y.property)
  have hcomplete : IsComplete S := Metric.isClosed_closedBall.isComplete
  have hzero : (0 : E) ∈ S := by simpa [S] using hr
  obtain ⟨c, hcS, hfix, _, _⟩ :=
    ContractingWith.exists_fixedPoint' hcomplete hmaps hcontract hzero (edist_ne_top 0 (f 0))
  have hc : ‖c‖ ≤ r := by
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using hcS
  have heq : B c + Q c = d := by
    apply eq_sub_iff_add_eq.mp
    have h := congrArg B hfix
    simpa only [f, correctionIteration, ContinuousLinearEquiv.apply_symm_apply] using h.symm
  refine ⟨c, ⟨hc, heq⟩, ?_⟩
  intro y hy
  have hyfix : correctionIteration B Q d y = y := by
    apply B.injective
    change B (B.symm (d - Q y)) = B y
    rw [B.apply_symm_apply]
    exact (eq_sub_iff_add_eq.mpr hy.2).symm
  have hdist : ‖correctionIteration B Q d y - correctionIteration B Q d c‖ ≤
      (1 / 2 : ℝ) * ‖y - c‖ :=
    hlip y c hy.1 hc
  change correctionIteration B Q d c = c at hfix
  rw [hyfix, hfix] at hdist
  have hnorm : ‖y - c‖ = 0 := by nlinarith [norm_nonneg (y - c)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end NonlinearRepair

end NavierStokes.MomentRepair

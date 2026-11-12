/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Sobolev.H3.Norms

/-!
# Scaling of smooth L² fields

Multiplication of a smooth `L²` field by a real number acts on the field, its `L²` class,
its derivative and every jet in the same way. The tensor norm of order `q` scales by `|c|`,
and does not increase for `0 ≤ c ≤ 1`. These facts are used by the rescaling of Euler
evolutions in the local theory of §5.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set MeasureTheory ContinuousLinearMap EulerLpTranslation EulerLpTranslation.SmoothL2Field
  Finset
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The field `c·A`. -/
@[expose] def scaleField (c : ℝ) (A : SmoothL2Field V) : SmoothL2Field V :=
  mapField (c • ContinuousLinearMap.id ℝ V) A

/-- Pointwise formula for `scaleField`. -/
@[simp] theorem scaleField_field (c : ℝ) (A : SmoothL2Field V) (x : ℝ^3) :
    (scaleField c A).field x = c • A.field x := by rfl

/-- The `L²` class of `c·A` is `c` times the class of `A`. -/
theorem scaleField_toLp (c : ℝ) (A : SmoothL2Field V) :
    (scaleField c A).toLp = c • A.toLp := by rfl

/-- The jets of `c·A` are `c` times the jets of `A`. -/
private theorem scaleField_jetLp (c : ℝ) (A : SmoothL2Field V) (n : ℕ) :
    (scaleField c A).jetLp n = c • A.jetLp n := by
  apply Lp.ext
  filter_upwards [(scaleField c A).jetLp_ae n, A.jetLp_ae n, Lp.coeFn_smul c (A.jetLp n)]
    with x hs ha hc
  rw [hs, hc, Pi.smul_apply, ha]
  change iteratedFDeriv ℝ n (fun x ↦ c • A.field x) x = c • iteratedFDeriv ℝ n A.field x
  exact iteratedFDeriv_const_smul_apply (A.smooth.contDiffAt.of_le (by simp))

/-- The derivative of `c·A` is `c` times the derivative of `A`. -/
theorem scaleField_fderiv (c : ℝ) (A : SmoothL2Field V) (x : ℝ^3) :
    fderiv ℝ (scaleField c A).field x = c • fderiv ℝ A.field x :=
  ((A.smooth.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv

/-- Scaling preserves continuity of jets in time. -/
theorem scaleField_continuous {K : Type*} [TopologicalSpace K]
    (c : ℝ) (A : K → SmoothL2Field V)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) (n : ℕ) :
    Continuous (fun t ↦ (scaleField c (A t)).jetLp n) :=
  continuous_jetLp_mapField _ A hA n

/-- `‖cA‖_q = |c|·‖A‖_q`. -/
private theorem tensorNorm_scaleField (c : ℝ) (A : SmoothL2Field ℝ^3) (q : ℕ) :
    tensorNorm q (scaleField c A)=|c| * tensorNorm q A := by
  simp only [tensorNorm, scaleField_jetLp, norm_smul, Real.norm_eq_abs, Finset.mul_sum]

/-- Scaling by `c ∈ [0,1]` does not increase tensor norms. -/
theorem tensorNorm_scaleField_le (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (A : SmoothL2Field ℝ^3) (q : ℕ) : tensorNorm q (scaleField c A) ≤ tensorNorm q A := by
  rw [tensorNorm_scaleField, abs_of_nonneg hc]
  exact mul_le_of_le_one_left (tensorNorm_nonneg q A) hc1

end EulerOrdinarySobolev

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Source.ForwardCoefficient
public import Euler.Analysis.Smooth.Paths.Coefficient.Map

/-!
# The scalar normal coefficient as a one-column Gram inverse

The column `r ↦ r m` has Gram matrix `‖m‖²`, so its bounded-field left inverse is
`v ↦ ⟪m, v⟫/‖m‖²`. Uniform time-space regularity and factorial multiplier bounds for this
quotient follow from those of the normal field and its positive lower bound.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.SourceNormalCoefficient

open Set ContinuousLinearMap InnerProductSpace Euler.MeanCoefficients Euler.SourceForwardCoefficient
  Euler.TransverseGramInverse Euler.TimeLpGramGevrey Euler.Gevrey
open scoped BoundedContinuousFunction ContDiff

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (m : SmoothTimeField K ℝ^3 E)

/-- The normal vector as a scalar-to-vector coefficient path. -/
@[expose] def normalColumn : SmoothTimeField K ℝ^3 (ℝ →L[ℝ] E) :=
  SmoothTimeField.map
    (ContinuousLinearMap.toSpanSingletonLIE ℝ E).toLinearIsometry.toContinuousLinearMap m

omit [CompleteSpace E] in
/-- The column of `m` sends `r` to `r • m`. -/
@[simp] private theorem normalColumn_apply (t : K) (x : ℝ^3) (r : ℝ) :
    (normalColumn m).field t x r = r • m.field t x := rfl

omit [CompleteSpace E] in
/-- The column `r ↦ r m` inherits the lower bound `c ≤ ‖m‖²`. -/
theorem normalColumn_lower (c : ℝ) (hm : ∀ t x, c ≤ ‖m.field t x‖ ^ 2)
    (t : K) (x : ℝ^3) (r : ℝ) :
    c*‖r‖^2 ≤ ‖(normalColumn m).field t x r‖^2 := by
  rw [normalColumn_apply,norm_smul,mul_pow]
  exact (mul_le_mul_of_nonneg_right (hm t x) (sq_nonneg ‖r‖)).trans_eq (mul_comm _ _)

variable (c : ℝ) (hc : 0 < c) (hm : ∀ t x, c ≤ ‖m.field t x‖ ^ 2)

/-- The scalar coefficient used by the pressure in equation (3.29). -/
@[expose] def normalFunctional : C(K,ℝ^3 →ᵇ E →L[ℝ] ℝ) :=
  sourceForcing (normalColumn m) c hc (normalColumn_lower m c hm)

/-- The Gram left inverse is the normal quotient. -/
theorem normalFunctional_apply (t : K) (x : ℝ^3) (v : E) :
    normalFunctional m c hc hm t x v = ⟪m.field t x,v⟫_ℝ / ‖m.field t x‖^2 := by
  have hn : ‖m.field t x‖^2 ≠ 0 := ne_of_gt (hc.trans_le (hm t x))
  have he := gram_gramInverse_apply ((normalColumn m).field t x) c hc
      (normalColumn_lower m c hm t x)
    (((normalColumn m).field t x).adjoint v)
  change ((normalColumn m).field t x).adjoint
    ((normalColumn m).field t x (normalFunctional m c hc hm t x v)) =
      ((normalColumn m).field t x).adjoint v at he
  have hadj : ((normalColumn m).field t x).adjoint = innerSL ℝ (m.field t x) :=
    adjoint_toSpanSingleton (m.field t x)
  rw [hadj] at he
  change ⟪m.field t x,(normalFunctional m c hc hm t x v) • m.field t x⟫_ℝ =
    ⟪m.field t x,v⟫_ℝ at he
  rw [inner_smul_right,real_inner_self_eq_norm_sq] at he
  exact (eq_div_iff hn).2 he

/-- The pressure coefficient has translated uniform-path regularity. -/
theorem normalFunctional_translation_contDiff :
    ContDiff ℝ ∞ (translateCoefficientPath (normalFunctional m c hc hm)) :=
  sourceForcing_translation_contDiff (normalColumn m) c hc (normalColumn_lower m c hm)

/-- Factorial bound for the translation orbit of `v ↦ ⟪m, v⟫/‖m‖²`. -/
theorem normalFunctional_translation_bound
    (Rc C Ri : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hRi : 2 * gramCost c C 1 * (Rc + 1) ≤ Ri)
    (hbm : ∀ n t x, ‖iteratedFDeriv ℝ n (m.field t : ℝ^3 → E) x‖ ≤ C * majorant Rc 0 n)
    (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (normalFunctional m c hc hm)) a‖ ≤
      (3*Ri*C)*majorant (4*Ri) 0 n := by
  apply sourceForcing_translation_bound (normalColumn m) c hc (normalColumn_lower m c hm)
    Rc C Ri hRc hC hRi _ n a
  intro j t x
  exact SmoothTimeField.map_derivative_bound
    (ContinuousLinearMap.toSpanSingletonLIE ℝ E).toLinearIsometry.toContinuousLinearMap
    (ContinuousLinearMap.toSpanSingletonLIE ℝ E).toLinearIsometry.norm_toContinuousLinearMap_le
    m j (C*majorant Rc 0 j) (hbm j) t x

end Euler.SourceNormalCoefficient

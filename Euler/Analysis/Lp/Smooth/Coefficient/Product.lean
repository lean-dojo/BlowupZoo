/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import Euler.Analysis.Lp.Smooth.Field.Algebra
public import Euler.Analysis.Smooth.Paths.Coefficient.Map
public import Euler.Analysis.Lp.OperatorField.Basic

/-!
# Smooth L² multiplication by bounded smooth coefficients

The coefficient derivatives are uniform-norm jets. The product
derivatives are Fréchet derivatives, proved square integrable by the
Leibniz estimate. The derivative identity remains a function equality.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.LpSmoothCoefficientProduct

open MeasureTheory ContinuousLinearMap EulerLpTranslation EulerLpTranslation.SmoothL2Field Filter
open scoped ContDiff BoundedContinuousFunction

universe u v
variable {K : Type v} [TopologicalSpace K] [CompactSpace K]
  {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- All derivatives of a coefficient product are square integrable. -/
theorem product_memLp (A : SmoothTimeField K ℝ^3 (V →L[ℝ] W)) (t : K)
    (f : SmoothL2Field V) (n : ℕ) :
    MemLp (iteratedFDeriv ℝ n (fun x ↦ A.field t x (f.field x))) 2 volume := by
  let g : ℕ → ℝ^3 → ℝ := fun i x ↦
    ((n.choose i : ℝ) * ‖A.jet i t‖) * ‖iteratedFDeriv ℝ (n - i) f.field x‖
  have hg (i : ℕ) : MemLp (g i) 2 volume :=
    (f.integrable (n - i)).norm.const_mul _
  have hsum : MemLp (∑ i ∈ Finset.range (n + 1), g i) 2 volume :=
    memLp_finsetSum' _ (fun i _ ↦ hg i)
  have hm : AEStronglyMeasurable
      (iteratedFDeriv ℝ n (fun x ↦ A.field t x (f.field x))) volume :=
    (((A.smooth t).clm_apply f.smooth).continuous_iteratedFDeriv (m := n)
        (by simp)).aestronglyMeasurable
  apply hsum.mono' hm
  apply Eventually.of_forall
  intro x
  apply (norm_iteratedFDeriv_clm_apply (A.smooth t) f.smooth x (by simp : (n : ℕ∞ω) ≤ ∞)).trans
  simp only [Finset.sum_apply, g]
  apply Finset.sum_le_sum
  intro i _
  have hA : ‖iteratedFDeriv ℝ i (A.field t : ℝ^3 → V →L[ℝ] W) x‖ ≤ ‖A.jet i t‖ := by
    rw [← A.jet_eq]
    exact (A.jet i t).norm_coe_le_norm x
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _))
      (norm_nonneg _)

/-- The smooth L² field `x ↦ A(t, x) f(x)`. -/
@[expose] def product (A : SmoothTimeField K ℝ^3 (V →L[ℝ] W)) (t : K)
    (f : SmoothL2Field V) : SmoothL2Field W where
  field x := A.field t x (f.field x)
  smooth := (A.smooth t).clm_apply f.smooth
  integrable := product_memLp A t f

/-- The product field at `x` is `A(t, x) f(x)`. -/
@[simp] theorem product_field (A : SmoothTimeField K ℝ^3 (V →L[ℝ] W)) (t : K)
    (f : SmoothL2Field V) (x : ℝ^3) : (product A t f).field x = A.field t x (f.field x) := by rfl

/-- The L² class of the product is the multiplier applied to the L² class. -/
theorem product_toLp (A : SmoothTimeField K ℝ^3 (V →L[ℝ] W)) (t : K)
    (f : SmoothL2Field V) :
    (product A t f).toLp = Euler.LpOperatorField.full volume (A.field t) f.toLp := by
  apply Lp.ext
  filter_upwards [(product A t f).toLp_ae,
    Euler.LpOperatorField.full_ae volume (A.field t) f.toLp, f.toLp_ae] with x h₁ h₂ h₃
  exact h₁.trans ((congrArg (A.field t x) h₃).symm.trans h₂.symm)

/-- The coefficient field of the term of the product rule with the derivative on `A`. -/
def leftDerivative (A : SmoothTimeField K ℝ^3 (V →L[ℝ] W)) :
    SmoothTimeField K ℝ^3 (V →L[ℝ] (ℝ^3 →L[ℝ] W)) :=
  SmoothTimeField.map (flipₗᵢ ℝ ℝ^3 V W).toContinuousLinearEquiv.toContinuousLinearMap
      A.derivative

/-- The coefficient field of the term of the product rule with the derivative on `f`. -/
def rightDerivative (A : SmoothTimeField K ℝ^3 (V →L[ℝ] W)) :
    SmoothTimeField K ℝ^3 ((ℝ^3 →L[ℝ] V) →L[ℝ] (ℝ^3 →L[ℝ] W)) :=
  SmoothTimeField.map (compL ℝ ℝ^3 V W) A

/-- Product rule for the derivative field of a coefficient product. -/
private theorem product_derivative_field (A : SmoothTimeField K ℝ^3 (V →L[ℝ] W)) (t : K)
    (f : SmoothL2Field V) :
    (product A t f).derivative.field =
      (addField (product (rightDerivative A) t f.derivative)
        (product (leftDerivative A) t f)).field := by
  funext x
  have hd := ((A.smooth t).differentiable (by simp) x).hasFDerivAt.clm_apply
    (f.smooth.differentiable (by simp) x).hasFDerivAt
  apply ContinuousLinearMap.ext
  intro w
  have he := congrArg (fun D : ℝ^3 →L[ℝ] W ↦ D w) hd.fderiv
  have hflip (D : ℝ^3 →L[ℝ] V →L[ℝ] W) (v : V) (a : ℝ^3) :
      (flipₗᵢ ℝ ℝ^3 V W).toContinuousLinearEquiv.toContinuousLinearMap D v a = D a v := rfl
  simpa only [product, addField_field, SmoothL2Field.derivative,
    leftDerivative, rightDerivative, SmoothTimeField.map_apply,
    SmoothTimeField.derivative, SmoothTimeField.derivativeField_eq,
    hflip, flip_apply, compL_apply, comp_apply, add_apply] using he

/-- Jets depend only on the underlying field. -/
theorem jetLp_congr (f g : SmoothL2Field V) (h : f.field = g.field) (n : ℕ) :
    f.jetLp n = g.jetLp n := by
  apply Lp.ext
  filter_upwards [f.jetLp_ae n, g.jetLp_ae n] with x h₁ h₂
  rw [h₁, h₂, h]

/-- Product rule for the jets of the derivative of a coefficient product. -/
theorem product_derivative_jetLp (A : SmoothTimeField K ℝ^3 (V →L[ℝ] W)) (t : K)
    (f : SmoothL2Field V) (n : ℕ) :
    (product A t f).derivative.jetLp n =
      (product (rightDerivative A) t f.derivative).jetLp n +
        (product (leftDerivative A) t f).jetLp n :=
  (jetLp_congr _ _ (product_derivative_field A t f) n).trans (jetLp_addField _ _ n)

end Euler.LpSmoothCoefficientProduct

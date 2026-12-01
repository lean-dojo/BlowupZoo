/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Lp.Smooth.Field.Algebra

/-!
# Derivative tensors as smooth L² fields

Every derivative tensor `Dⁿ A` of a smooth L² field is again a smooth L² field, and its jets depend
continuously on a parameter when those of `A` do.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace EulerLpTranslation.SmoothL2Field

open MeasureTheory ContinuousLinearMap
open scoped ContDiff

universe u v

/-- The `n`-th derivative field, defined by recursion on `n` for all value types at once. -/
private def iteratedDerivativeField (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V],
      SmoothL2Field V → SmoothL2Field (ℝ^3 [×n]→L[ℝ] V) :=
  Nat.rec (motive := fun n ↦ ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V],
      SmoothL2Field V → SmoothL2Field (ℝ^3 [×n]→L[ℝ] V))
    (fun V _ _ A ↦ mapField (V := V) (W := ℝ^3 [×0]→L[ℝ] V)
      (continuousMultilinearCurryFin0 ℝ ℝ^3
          V).symm.toContinuousLinearEquiv.toContinuousLinearMap A)
    (fun n ih V _ _ A ↦ mapField
      (V := ℝ^3 [×n]→L[ℝ] (ℝ^3 →L[ℝ] V)) (W := ℝ^3 [×(n + 1)]→L[ℝ] V)
      (continuousMultilinearCurryRightEquiv' ℝ n ℝ^3
          V).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (ih (ℝ^3 →L[ℝ] V) A.derivative)) n

/-- The `n`-th derivative tensor of a smooth L² field, as a smooth L² field. -/
def jetField (n : ℕ) {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : SmoothL2Field V) : SmoothL2Field (ℝ^3 [×n]→L[ℝ] V) := iteratedDerivativeField n V A

@[simp] private theorem jetField_zero {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : SmoothL2Field V) :
    jetField 0 A = mapField (V := V) (W := ℝ^3 [×0]→L[ℝ] V)
      (continuousMultilinearCurryFin0 ℝ ℝ^3 V).symm.toContinuousLinearEquiv.toContinuousLinearMap
          A := rfl

@[simp] private theorem jetField_succ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : SmoothL2Field V) (n : ℕ) :
    jetField (n + 1) A = mapField
      (V := ℝ^3 [×n]→L[ℝ] (ℝ^3 →L[ℝ] V)) (W := ℝ^3 [×(n + 1)]→L[ℝ] V)
      (continuousMultilinearCurryRightEquiv' ℝ n ℝ^3
          V).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (jetField n A.derivative) := rfl

/-- The underlying field of `jetField n A` is the `n`-th iterated Fréchet derivative of
`A.field`. -/
@[simp] theorem jetField_field {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : SmoothL2Field V) (n : ℕ) (x : ℝ^3) :
    (jetField n A).field x = iteratedFDeriv ℝ n A.field x := by
  induction n generalizing V with
  | zero =>
    change (continuousMultilinearCurryFin0 ℝ ℝ^3 V).symm (A.field x) = _
    rw [iteratedFDeriv_zero_eq_comp]
    rfl
  | succ n ih =>
    change (continuousMultilinearCurryRightEquiv' ℝ n ℝ^3 V).symm
      ((jetField n A.derivative).field x) = _
    rw [ih A.derivative, iteratedFDeriv_succ_eq_comp_right]
    rfl

variable {K : Type v} [TopologicalSpace K]

/-- The jets of the derivative fields are continuous along a path. -/
theorem continuous_jetField_jet {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : K → SmoothL2Field V) (hA : ∀ k, Continuous (fun t ↦ (A t).jetLp k)) (n k : ℕ) :
    Continuous (fun t ↦ (jetField n (A t)).jetLp k) := by
  induction n generalizing V k with
  | zero =>
    have he : (fun t ↦ (jetField 0 (A t)).jetLp k) =
        (fun t ↦ (mapField (V := V) (W := ℝ^3 [×0]→L[ℝ] V)
          (continuousMultilinearCurryFin0 ℝ ℝ^3
              V).symm.toContinuousLinearEquiv.toContinuousLinearMap
          (A t)).jetLp k) :=
      funext fun t ↦ congrArg (fun F ↦ F.jetLp k) (jetField_zero (A t))
    rw [he]
    exact continuous_jetLp_mapField (V := V) (W := ℝ^3 [×0]→L[ℝ] V)
      (continuousMultilinearCurryFin0 ℝ ℝ^3
          V).symm.toContinuousLinearEquiv.toContinuousLinearMap A hA k
  | succ n ih =>
    have hd : ∀ j, Continuous (fun t ↦ (A t).derivative.jetLp j) :=
      continuous_jetLp_derivative A hA
    have hr : ∀ j, Continuous (fun t ↦ (jetField n (A t).derivative).jetLp j) :=
      ih (fun t ↦ (A t).derivative) hd
    have he : (fun t ↦ (jetField (n + 1) (A t)).jetLp k) =
        (fun t ↦ (mapField
          (V := ℝ^3 [×n]→L[ℝ] (ℝ^3 →L[ℝ] V)) (W := ℝ^3 [×(n + 1)]→L[ℝ] V)
          (continuousMultilinearCurryRightEquiv' ℝ n ℝ^3
              V).symm.toContinuousLinearEquiv.toContinuousLinearMap
          (jetField n (A t).derivative)).jetLp k) :=
      funext fun t ↦ congrArg (fun F ↦ F.jetLp k) (jetField_succ (A t) n)
    rw [he]
    apply continuous_jetLp_mapField
      (V := ℝ^3 [×n]→L[ℝ] (ℝ^3 →L[ℝ] V)) (W := ℝ^3 [×(n + 1)]→L[ℝ] V)
      (continuousMultilinearCurryRightEquiv' ℝ n ℝ^3
          V).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (fun t ↦ jetField n (A t).derivative) hr

end EulerLpTranslation.SmoothL2Field

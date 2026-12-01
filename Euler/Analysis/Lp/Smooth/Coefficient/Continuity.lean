/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Lp.Smooth.Coefficient.Product

/-!
# Continuity of L² product jets

The ordinary derivative product rule reduces each spatial order to lower
orders with differentiated bounded coefficients. This proves continuity of
the L² jets, including for operator-valued derivatives.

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

/-- The order-zero jet is the value field. -/
private theorem jetLp_zero_from_value (f : SmoothL2Field V) :
    f.jetLp 0 =
      (continuousMultilinearCurryFin0 ℝ ℝ^3
          V).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume f.toLp := by rfl

/-- The jet of order `n + 1` is the order-`n` jet of the derivative field. -/
private theorem jetLp_succ_from_derivative (f : SmoothL2Field V) (n : ℕ) :
    f.jetLp (n + 1) =
      (continuousMultilinearCurryRightEquiv' ℝ n ℝ^3
          V).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume (f.derivative.jetLp n) := by
  let L : (ℝ^3 [×n]→L[ℝ] (ℝ^3 →L[ℝ] V)) →L[ℝ] (ℝ^3 [×(n + 1)]→L[ℝ] V) :=
    (continuousMultilinearCurryRightEquiv' ℝ n ℝ^3
        V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  apply Lp.ext
  filter_upwards [f.jetLp_ae (n + 1),
    ContinuousLinearMap.coeFn_compLpL (𝕜 := ℝ) (𝕜' := ℝ)
      (E := ℝ^3 [×n]→L[ℝ] (ℝ^3 →L[ℝ] V)) (F := ℝ^3 [×(n + 1)]→L[ℝ] V)
      (σ := RingHom.id ℝ) L (f.derivative.jetLp n), f.derivative.jetLp_ae n] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, iteratedFDeriv_succ_eq_comp_right]
  rfl

/-- The value of a coefficient product is continuous in time. -/
private theorem continuous_product_value (A : SmoothTimeField K ℝ^3 (V →L[ℝ] W))
    (f : K → SmoothL2Field V) (hf : Continuous (fun t ↦ (f t).jetLp 0)) :
    Continuous (fun t ↦ (product A t (f t)).toLp) := by
  have hm : Continuous (fun t ↦ Euler.LpOperatorField.full volume (A.field t)) :=
    (Euler.LpOperatorField.fullMap (E := V) (F := W) volume).continuous.comp A.field.continuous
  have he : (fun t ↦ (product A t (f t)).toLp) =
      fun t ↦ Euler.LpOperatorField.full volume (A.field t) (f t).toLp :=
    funext (fun t ↦ product_toLp A t (f t))
  rw [he]
  exact hm.clm_apply (continuous_toLp f hf)

/-- Every product jet is continuous in L², with no product-regularity hypothesis. -/
theorem continuous_product_jet (A : SmoothTimeField K ℝ^3 (V →L[ℝ] W))
    (f : K → SmoothL2Field V) (hf : ∀ n, Continuous (fun t ↦ (f t).jetLp n)) (n : ℕ) :
    Continuous (fun t ↦ (product A t (f t)).jetLp n) := by
  induction n generalizing V W with
  | zero =>
    have he : (fun t ↦ (product A t (f t)).jetLp 0) =
        fun t ↦
            (continuousMultilinearCurryFin0 ℝ ℝ^3
            W).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
          2 volume (product A t (f t)).toLp :=
      funext (fun t ↦ jetLp_zero_from_value (product A t (f t)))
    rw [he]
    exact ContinuousLinearMap.continuous _ |>.comp (continuous_product_value A f (hf 0))
  | succ n ih =>
    have hright := ih (rightDerivative A) (fun t ↦ (f t).derivative)
      (continuous_jetLp_derivative f hf)
    have hleft := ih (leftDerivative A) f hf
    have hd : Continuous (fun t ↦ (product A t (f t)).derivative.jetLp n) := by
      have he : (fun t ↦ (product A t (f t)).derivative.jetLp n) =
          (fun t ↦ (product (rightDerivative A) t (f t).derivative).jetLp n) +
            (fun t ↦ (product (leftDerivative A) t (f t)).jetLp n) :=
        funext (fun t ↦ product_derivative_jetLp A t (f t) n)
      rw [he]
      exact hright.add hleft
    have he : (fun t ↦ (product A t (f t)).jetLp (n + 1)) =
        fun t ↦
            (continuousMultilinearCurryRightEquiv' ℝ n ℝ^3
            W).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
          2 volume ((product A t (f t)).derivative.jetLp n) :=
      funext (fun t ↦ jetLp_succ_from_derivative (product A t (f t)) n)
    rw [he]
    exact ContinuousLinearMap.continuous _ |>.comp hd

end Euler.LpSmoothCoefficientProduct

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Comparison.Setup
import PDE.Parabolic.Heat.Kernel.SpatialDerivatives

/-!
# The three dimensional heat kernel

The Gaussian heat kernel `G_s(z) = (4πs)^{-3/2} e^{-|z|²/4s}` and its explicit coordinate
Hessian `∂ᵢ∂ⱼG_s = (zᵢzⱼ/4s² - δᵢⱼ/2s) G_s`. The Hessian is shown to agree with the
coordinate partial derivatives used in the pressure estimates of Lemma 10.5. At positive
times `G_s` is LeanPDE's `HeatEquation.fundamentalSolutionHeat` with `n = 3`, and its first
derivative and Hessian bound come from there.

## Main definitions

* `heatKernel`: the Gaussian `G_s`.
* `heatKernelSecond`: its explicit Hessian.

## Main results

* `heatKernelSecond_eq_partial`: the explicit Hessian is the iterated coordinate derivative.
* `norm_heatKernelSecond_le`: a radial envelope for the Hessian.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, [doi:10.1090/gsm/019](https://doi.org/10.1090/gsm/019).
  The heat equation.
-/

noncomputable section

open scoped ContDiff

namespace NavierStokesR3.Comparison

open ProblemStatement

/-- The Euclidean heat kernel in three spatial dimensions. -/
def heatKernel (s : ℝ) (z : ℝ^3) : ℝ :=
  (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖z‖ ^ 2) / (4 * s))

/-- The explicit coordinate Hessian of the Euclidean heat kernel. -/
def heatKernelSecond (s : ℝ) (i j : Fin 3) (z : ℝ^3) : ℝ :=
  (z i * z j / (4 * s ^ 2) - (if i = j then 1 else 0) / (2 * s)) *
    heatKernel s z

/-- At positive times the heat kernel is LeanPDE's fundamental solution. -/
private theorem heatKernel_eq_fundamentalSolutionHeat {s : ℝ} (hs : 0 < s) :
    heatKernel s = fun z ↦ HeatEquation.fundamentalSolutionHeat (n := 3) z s := by
  funext z
  simp only [HeatEquation.fundamentalSolutionHeat, not_le.mpr hs, ↓reduceIte, heatKernel,
    neg_div]
  norm_num

/-- The explicit Hessian is LeanPDE's Hessian of the fundamental solution in coordinate
directions. -/
private theorem heatKernelSecond_eq_hessian {s : ℝ} (hs : 0 < s) (i j : Fin 3) (z : ℝ^3) :
    heatKernelSecond s i j z =
      HeatEquation.fundamentalSolutionHeatHessian (n := 3) z s
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [HeatEquation.fundamentalSolutionHeatHessian_apply_apply, heatKernelSecond,
    heatKernel_eq_fundamentalSolutionHeat hs]
  by_cases hij : i = j
  · subst hij
    simp [EuclideanSpace.inner_single_right]
    ring
  · simp [hij, Ne.symm hij, EuclideanSpace.inner_single_right]
    ring

/-- The explicit Gaussian Hessian is the iterated coordinate derivative. -/
theorem heatKernelSecond_eq_partial {s : ℝ} (hs : 0 < s)
    (i j : Fin 3) (z : ℝ^3) :
    heatKernelSecond s i j z = ∂[i] ∂[j] (heatKernel s) z := by
  have hfirst : (∂[j] (heatKernel s)) = fun y ↦
      ((-(1 / (2 * s)) * HeatEquation.fundamentalSolutionHeat (n := 3) y s) • innerSL ℝ y)
        (EuclideanSpace.single j 1) := by
    funext y
    rw [heatKernel_eq_fundamentalSolutionHeat hs]
    exact congrArg (· (EuclideanSpace.single j 1))
      (HeatEquation.hasFDerivAt_fundamentalSolutionHeat_space (n := 3) s hs y).fderiv
  rw [heatKernelSecond_eq_hessian hs, hfirst]
  change _ = fderiv ℝ _ z (EuclideanSpace.single i 1)
  rw [((HeatEquation.hasFDerivAt_fundamentalSolutionHeat_gradient (n := 3) s hs z).clm_apply
    (hasFDerivAt_const (EuclideanSpace.single j 1 : ℝ^3) z)).fderiv]
  simp

/-- A radial envelope for every component of the Gaussian Hessian. -/
theorem norm_heatKernelSecond_le {s : ℝ} (hs : 0 < s)
    (i j : Fin 3) (z : ℝ^3) :
    ‖heatKernelSecond s i j z‖ ≤
      (‖z‖ ^ 2 / (4 * s ^ 2) + 1 / (2 * s)) * heatKernel s z := by
  rw [heatKernelSecond_eq_hessian hs, heatKernel_eq_fundamentalSolutionHeat hs]
  refine ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_).trans
    ((HeatEquation.norm_fundamentalSolutionHeatHessian_le (n := 3) z s hs).trans_eq (by ring))
  simp

end NavierStokesR3.Comparison

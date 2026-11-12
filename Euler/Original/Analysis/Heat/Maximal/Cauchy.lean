/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Heat.Maximal.Estimate
import Euler.Original.Correction.Quadratic.Cauchy

/-!
# Strong `H²` Cauchy convergence for heat solutions

Heat maximal regularity in §3.6 bounds `‖e^ν‖_{L²(I; H^{q+1})}` by the data and the forcing. The
gradient energy estimate applies to the difference of two heat solutions, so Cauchy sequences of
data in `H¹` and forcings in `L²(I; L²)` give solutions that are Cauchy in `L²` in time with values
in `H²`. The limit is then obtained strongly, without weak compactness.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.HeatMaximalCauchy

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.SobolevLaplacian
  Euler.HeatMaximalEstimate Euler.TimeLp Euler.VolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A bounded linear observation preserves the difference form of the forced heat right hand side.
-/
private theorem linear_heat_rhs_sub {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Y →L[ℝ] Z) (A : X →L[ℝ] Y) (ν : ℝ) (u v : X) (f g : Y) :
    L (ν • A (u - v) + (f - g)) = L (ν • A u + f) - L (ν • A v + g) := by
  rw [map_sub A, smul_sub, sub_add_sub_comm, map_sub L]

/-- The difference of two differentiated heat equations is the same linear equation with difference
source. -/
private theorem first_derivative_difference (T : ℝ) (hT : 0 ≤ T) (ν : ℝ)
    (u v : C(Icc (0 : ℝ) T, SobolevSpace period 3))
    (f g : C(Icc (0 : ℝ) T, SobolevSpace period 1)) (t : ℝ) (i : Fin 4)
    (hu : HasDerivAt (fun s ↦ value period (derivativeOperator period 2 i (extendPath T hT u s)))
      (value period (derivativeOperator period 0 i
        (ν • laplacianOperator period 1 (extendPath T hT u t) + extendPath T hT f t))) t)
    (hv : HasDerivAt (fun s ↦ value period (derivativeOperator period 2 i (extendPath T hT v s)))
      (value period (derivativeOperator period 0 i
        (ν • laplacianOperator period 1 (extendPath T hT v t) + extendPath T hT g t))) t) :
    HasDerivAt (fun s ↦ value period (derivativeOperator period 2 i (extendPath T hT (u - v) s)))
      (value period (derivativeOperator period 0 i
        (ν • laplacianOperator period 1 (extendPath T hT (u - v) t) + extendPath T hT (f - g) t)))
            t := by
  have h := hu.fun_sub hv
  have he : (fun s ↦ value period (derivativeOperator period 2 i (extendPath T hT (u - v) s))) =
      fun s ↦ value period (derivativeOperator period 2 i (extendPath T hT u s)) -
        value period (derivativeOperator period 2 i (extendPath T hT v s)) := by rfl
  have hr : value period (derivativeOperator period 0 i
        (ν • laplacianOperator period 1 (extendPath T hT (u - v) t) + extendPath T hT (f - g) t)) =
      value period (derivativeOperator period 0 i
        (ν • laplacianOperator period 1 (extendPath T hT u t) + extendPath T hT f t)) -
      value period (derivativeOperator period 0 i
        (ν • laplacianOperator period 1 (extendPath T hT v t) + extendPath T hT g t)) := by
    exact linear_heat_rhs_sub ((valueOperator period 0).comp (derivativeOperator period 0 i))
      (laplacianOperator period 1) ν (u (projIcc 0 T hT t)) (v (projIcc 0 T hT t))
      (f (projIcc 0 T hT t)) (g (projIcc 0 T hT t))
  rw [he, hr]
  exact h

/-- Restrict a regularized path to its H¹ topology. -/
def lowerPath (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period 3)) :
    C(Icc (0 : ℝ) T, SobolevSpace period 1) :=
  (restrictOperator period (by norm_num : 1 ≤ 3)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u

/-- Embed the H² restriction of a regularized path into L² time. -/
@[expose] def higherTime (T : ℝ) (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, SobolevSpace period 3)) :
    TimeLp T (SobolevSpace period 2) :=
  pathLp T hT ((truncateOperator period 2).compLeftContinuous ℝ (Icc (0 : ℝ) T) u)

/-- Embed the undifferentiated forcing into L² time. -/
def sourceTime (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, SobolevSpace period 1)) :
    TimeLp T (LiftL2 period) :=
  pathLp T hT ((valueOperator period 1).compLeftContinuous ℝ (Icc (0 : ℝ) T) f)

/-- The lower path restriction preserves differences. -/
private theorem lowerPath_sub (T : ℝ) (u v : C(Icc (0 : ℝ) T, SobolevSpace period 3)) :
    lowerPath period T (u - v) = lowerPath period T u - lowerPath period T v :=
  map_sub ((restrictOperator period (by norm_num : 1 ≤ 3)).compLeftContinuous ℝ (Icc (0 : ℝ) T)) u v

/-- The higher time embedding preserves differences. -/
private theorem higherTime_sub (T : ℝ) (hT : 0 ≤ T)
    (u v : C(Icc (0 : ℝ) T, SobolevSpace period 3)) :
    higherTime period T hT (u - v) = higherTime period T hT u - higherTime period T hT v := by rfl

/-- The source time embedding preserves differences. -/
private theorem sourceTime_sub (T : ℝ) (hT : 0 ≤ T)
    (f g : C(Icc (0 : ℝ) T, SobolevSpace period 1)) :
    sourceTime period T hT (f - g) = sourceTime period T hT f - sourceTime period T hT g := by rfl

/-- The linear heat equation controls H² time differences by lower path and source differences.
-/
private theorem heat_H2_difference_bound (T : ℝ) (hT : 0 ≤ T) (ν : ℝ) (hν : 0 < ν)
    (u v : C(Icc (0 : ℝ) T, SobolevSpace period 3))
    (f g : C(Icc (0 : ℝ) T, SobolevSpace period 1))
    (hd : ∀ t ∈ Ioo 0 T, ∀ i : Fin 4,
      HasDerivAt (fun s ↦ value period (derivativeOperator period 2 i (extendPath T hT (u - v) s)))
        (value period (derivativeOperator period 0 i
          (ν • laplacianOperator period 1 (extendPath T hT (u - v) t) +
              extendPath T hT (f - g) t))) t) :
    ‖higherTime period T hT u - higherTime period T hT v‖ ^ 2 ≤
      (T + 4 * ν⁻¹) * ‖lowerPath period T u - lowerPath period T v‖ ^ 2 +
      (ν⁻¹) ^ 2 * ‖sourceTime period T hT f - sourceTime period T hT g‖ ^ 2 := by
  exact Euler.QuadraticCauchy.transport_quadratic_bound (T + 4 * ν⁻¹) ((ν⁻¹) ^ 2)
    (higherTime period T hT (u - v)) (higherTime period T hT u - higherTime period T hT v)
    (lowerPath period T (u - v)) (lowerPath period T u - lowerPath period T v)
    (sourceTime period T hT (f - g)) (sourceTime period T hT f - sourceTime period T hT g)
    (higherTime_sub period T hT u v) (lowerPath_sub period T u v) (sourceTime_sub period T hT f g)
    (heat_time_H2_bound period T hT ν hν (u - v) (f - g) hd)

/-- Regularized heat solutions which converge in H¹ and have Cauchy L² sources converge strongly in
L² time with two full derivatives. -/
theorem heat_H2_cauchy (T : ℝ) (hT : 0 ≤ T) (ν : ℝ) (hν : 0 < ν)
    (u : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period 3))
    (f : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period 1))
    (hd : ∀ n t, t ∈ Ioo 0 T → ∀ i : Fin 4,
      HasDerivAt (fun s ↦ value period (derivativeOperator period 2 i (extendPath T hT (u n) s)))
        (value period (derivativeOperator period 0 i
          (ν • laplacianOperator period 1 (extendPath T hT (u n) t) + extendPath T hT (f n) t))) t)
    (hu : CauchySeq (fun n ↦ (restrictOperator period (by norm_num : 1 ≤ 3)).compLeftContinuous ℝ
      (Icc (0 : ℝ) T) (u n)))
    (hf : CauchySeq (fun n ↦ pathLp T hT ((valueOperator period 1).compLeftContinuous ℝ
      (Icc (0 : ℝ) T) (f n)))) :
    CauchySeq (fun n ↦ pathLp T hT ((truncateOperator period 2).compLeftContinuous ℝ
      (Icc (0 : ℝ) T) (u n))) := by
  change CauchySeq (fun n ↦ higherTime period T hT (u n))
  change CauchySeq (fun n ↦ lowerPath period T (u n)) at hu
  change CauchySeq (fun n ↦ sourceTime period T hT (f n)) at hf
  apply Euler.QuadraticCauchy.cauchy_of_quadratic_bound
    (fun n ↦ lowerPath period T (u n)) (fun n ↦ sourceTime period T hT (f n))
    (fun n ↦ higherTime period T hT (u n)) (T + 4 * ν⁻¹) ((ν⁻¹) ^ 2) hu hf
  intro n m
  apply heat_H2_difference_bound period T hT ν hν (u n) (u m) (f n) (f m)
  intro t ht i
  exact first_derivative_difference period T hT ν (u n) (u m) (f n) (f m) t i
    (hd n t ht i) (hd m t ht i)

end Euler.HeatMaximalCauchy

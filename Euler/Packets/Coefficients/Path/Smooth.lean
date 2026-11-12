/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Normed.Operator.Prod
public import Euler.Packets.Coefficients.Path.Orbit
public import Euler.Analysis.Cylinder.Lp.Rectangular.Basic
public import Euler.Correction.AllOrder.Correction.Data

/-!
# Cylinder coefficients from a coefficient path

A coefficient path `A : K → (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3)` with smooth translation orbit gives, at
each time `t`, a bounded smooth coefficient on the lifted cylinder `LiftDomain P` that ignores the
periodic variable. `smoothCoefficient` records it together with sup bounds on the coefficient and
its first two derivatives, all taken from the orbit derivatives at zero. `coefficientJet` builds the
full derivative tree of height `q` along the four standard directions by recursing on
`orbitDerivativePath`. The resulting operators on `L²` depend continuously on `t`.

## Implementation notes

The `private local instance` declarations speed up instance search for the bounded-function
spaces.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.1 and 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.CoefficientPath

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.MeanCoefficients
  Euler.MetricTransport Euler.TransportDerivatives Euler.SpatialSobolevInverse Euler.CylinderSobolev
  Euler.LpCylinderRectangular
open scoped ContDiff BoundedContinuousFunction

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (ℝ^3 →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ V) := inferInstance

/-- The iterated derivatives of the cylinder lift of `A t` are bounded by the orbit derivative at
zero. -/
private theorem cylinder_norm_iteratedFDeriv_le (P : ℝ) (A : C(K, ℝ^3 →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A))
    (n : ℕ) (t : K) (x : LiftDomain P) (y : LiftTangent) :
    ‖iteratedFDeriv ℝ n (localFieldLift P (fun z : LiftDomain P ↦ A t z.1) x) y‖ ≤
      ‖iteratedFDeriv ℝ n (translateCoefficientPath A) 0‖ := by
  let f : ℝ^3 → V := fun z ↦ A t (x.1+z)
  have hf : ContDiff ℝ ∞ f :=
    (coefficientOrbit_smooth A hA t).comp (contDiff_const.add contDiff_id)
  have he : localFieldLift P (fun z : LiftDomain P ↦ A t z.1) x =
      f ∘ (ContinuousLinearMap.fst ℝ ℝ^3 ℝ) := rfl
  rw [he,(ContinuousLinearMap.fst ℝ ℝ^3 ℝ).iteratedFDeriv_comp_right hf y (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  calc
    _ ≤ ‖iteratedFDeriv ℝ n f y.1‖ * ∏ _i : Fin n, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun _ _ ↦ ContinuousLinearMap.norm_fst_le ℝ ℝ^3 ℝ)
    _ = ‖iteratedFDeriv ℝ n f y.1‖ := by simp only [Finset.prod_const_one,mul_one]
    _ = ‖iteratedFDeriv ℝ n (A t : ℝ^3 → V) (x.1+y.1)‖ := by
      dsimp only [f]
      rw [iteratedFDeriv_comp_add_left]
    _ ≤ _ := coefficientOrbit_norm_iteratedFDeriv_le A hA n t (x.1+y.1)

/-- The cylinder field derivative of the lift of `A t` in direction `v` is the lift of the
derivative path `orbitDerivativePath A v.1` at `t`. -/
theorem cylinder_fieldDerivative (P : ℝ) (A : C(K, ℝ^3 →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A))
    (t : K) (v : LiftTangent) (x : LiftDomain P) :
    fieldDerivative P v (fun z : LiftDomain P ↦ A t z.1) x =
      orbitDerivativePath A v.1 t x.1 := by
  rw [orbitDerivativePath_apply A hA]
  have hi : HasFDerivAt (fun h : LiftTangent ↦ x.1+h.1)
      (ContinuousLinearMap.fst ℝ ℝ^3 ℝ) 0 :=
    (hasFDerivAt_fst : HasFDerivAt (Prod.fst : LiftTangent → ℝ^3)
      (ContinuousLinearMap.fst ℝ ℝ^3 ℝ) 0).const_add x.1
  have hd := ((coefficientOrbit_smooth A hA t).differentiable (by simp)
    (x.1+(0 : LiftTangent).1)).hasFDerivAt.comp (0 : LiftTangent) hi
  have he := congrArg (fun L : LiftTangent →L[ℝ] V ↦ L v) hd.fderiv
  change (fderiv ℝ (fun h : LiftTangent ↦ A t (x.1+h.1)) 0) v = _
  simpa only [Function.comp_def,Prod.fst_zero,add_zero,comp_apply,
    ContinuousLinearMap.coe_fst'] using he

end General

private local instance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) := inferInstance

section Basic

variable (P : ℝ) [Fact (0 < P)]
  (A : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
  (hA : ContDiff ℝ ∞ (translateCoefficientPath A))

/-- The bounded smooth cylinder coefficient `x ↦ A t x.1`, with sup bound `‖A t‖` and first and
second derivative bounds given by the first and second orbit derivatives at zero. -/
@[expose] def smoothCoefficient (t : K) : SmoothCoefficient P where
  coefficient x := A t x.1
  smooth x := (coefficientOrbit_smooth A hA t).comp (contDiff_const.add contDiff_fst)
  bound := ‖A t‖₊
  norm_bound x := (A t).norm_coe_le_norm x.1
  firstBound := ‖iteratedFDeriv ℝ 1 (translateCoefficientPath A) 0‖₊
  norm_first x := by
    rw [← norm_iteratedFDeriv_one]
    exact cylinder_norm_iteratedFDeriv_le P A hA 1 t x 0
  secondBound := ‖iteratedFDeriv ℝ 2 (translateCoefficientPath A) 0‖₊
  norm_second x y := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact cylinder_norm_iteratedFDeriv_le P A hA 2 t x y

omit [Fact (0 < P)] in
/-- Evaluation of `smoothCoefficient`. -/
@[simp] theorem smoothCoefficient_apply (t : K) (x : LiftDomain P) :
    (smoothCoefficient P A hA t).coefficient x = A t x.1 := by rfl

end Basic

/-- The height-`q` derivative tree of `smoothCoefficient P A hA t` along the four standard
directions, built from the derivative paths of `A`. -/
@[expose] def coefficientJet (P : ℝ) [Fact (0 < P)]
    (A : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A)) (q : ℕ) (t : K) :
    CoefficientJet P standardDirection q (smoothCoefficient P A hA t) :=
  match q with
  | 0 => .zero _
  | n+1 => .succ
      (fun i ↦ smoothCoefficient P (orbitDerivativePath A (standardDirection i).1)
        (orbitDerivativePath_orbit A hA (standardDirection i).1) t)
      (fun i ↦ coefficientJet P (orbitDerivativePath A (standardDirection i).1)
        (orbitDerivativePath_orbit A hA (standardDirection i).1) n t)
      (fun i x ↦ (cylinder_fieldDerivative P A hA t (standardDirection i) x).symm)

variable (P : ℝ) [Fact (0 < P)]
  (A : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
  (hA : ContDiff ℝ ∞ (translateCoefficientPath A))

/-- The `L²` multiplication operator of `smoothCoefficient P A hA t` is
`fullOperatorMap P (A t)`. -/
theorem smoothCoefficient_operator (t : K) :
    (smoothCoefficient P A hA t).operator = fullOperatorMap P (A t) := by rfl

/-- The `L²` operator of `smoothCoefficient P A hA t` depends continuously on `t`. -/
theorem smoothCoefficient_operator_continuous :
    Continuous (fun t ↦ (smoothCoefficient P A hA t).operator) := by
  simp_rw [smoothCoefficient_operator]
  exact (fullOperatorMap P).continuous.comp A.continuous

end Euler.CoefficientPath

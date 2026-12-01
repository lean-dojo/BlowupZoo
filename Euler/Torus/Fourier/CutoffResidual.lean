/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/CutoffResidual.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.Piola
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# The divergence of the advection term of a divergence-free field

The advection term `(v·∇)v` of a divergence-free vector field has the divergence `tr((∇v)²)`, which
is where the Poisson equation `Δp = -tr((∇u)²)` for the pressure of a velocity `u` comes from.
`TorusEuler.divergence_advection_eq_trace_square` proves `div((v·∇)v) = tr((∇v)²)` at every point
for `v` of class `C²` on `ℝ³` with `div v = 0` everywhere, and periodicity is not used.
`Euler.Torus.Fourier.PressureHessianMultiplier`,
`Euler.Torus.Fourier.TruncatedParentPoissonPressure`, `Euler.Torus.Induction.TruncatedChildStage`
and `Euler.Torus.Endpoint.MeanPressureHessian` apply it.

## Motivation

Why is the pressure of the truncated velocity the solution of `Δp = -tr((∇u)²)`? The proof of
Proposition 5.11 of the paper uses the divergence identity `div((u·∇)u) = tr((∇u)²)` for a
divergence-free field `u`. With it the residual `R_u = ∂ₜu + (u·∇)u + ∇p` is divergence free exactly
when `p` solves this Poisson equation, and the difference of two pressures solves the equation
displayed in that proof. This module proves the identity.

## The idea

Write the advection term as `(u·∇)u = Du·u`. Its derivative is `D²u(·, u) + Du∘Du`, and the
divergence is the trace of the derivative. The trace of the second term is `tr((Du)²)`. In the trace
of the first term the two derivatives can be exchanged, because second derivatives are symmetric. It
then becomes the derivative of `div u` in the direction `u`, which is zero.

## Main results

* **lemma** `TorusEuler.divergence_advection_eq_trace_square`: for every vector field `v` of class
  `C²` on `ℝ³` with `div v = 0` at every point, `div((v·∇)v) = tr((∇v)²)` at every point.

## Relations

The module uses `divergence_eq_trace_fderiv` of `Euler.Torus.Flow.Piola` and the divergence of the
statement file. The identity gives the Poisson equations of the pressures in
`Euler.Torus.Fourier.PressureHessianMultiplier`,
`Euler.Torus.Fourier.TruncatedParentPoissonPressure`, `Euler.Torus.Induction.TruncatedChildStage`
and `Euler.Torus.Endpoint.MeanPressureHessian`.

## What stays open

The module has this one identity. The formula (5.58) of the paper for the residual of the truncated
velocity is `TorusEuler.closedSlabLerayMomentum_realFourierCutoff` in
`Euler.Torus.Fourier.TruncatedParentProjectedMomentum`, and the pressure with `Δp = -tr((∇u)²)` is
constructed in `Euler.Torus.Fourier.TruncatedParentPoissonPressure`. The field is of class `C²` on
all of `ℝ³`; periodicity is not used.
-/

@[expose] public section

namespace TorusEuler

noncomputable section

private def traceCLM : (Vec3 →L[ℝ] Vec3) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.apply ℝ Vec3 (EuclideanSpace.single i 1))

private theorem traceCLM_apply (D : Vec3 →L[ℝ] Vec3) :
    traceCLM D = LinearMap.trace ℝ Vec3 D.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [traceCLM, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- In a divergence-free field the divergence of advection is exactly the trace of the square of the
spatial velocity gradient: for a vector field `v` of class `C²` on `ℝ³` with `div v = 0` at every
point, `div((v·∇)v) = tr((∇v)²)` at every point. The proof of Proposition 5.11 of the paper uses
this identity: the residual of the truncated velocity is divergence free when its pressure solves
`Δp = -tr((∇u)²)`. The modules on the pressure Hessian and on the Poisson pressure of the truncated
parent apply it. The proof differentiates `Dv·v`; the term with the second derivative has trace
`v·∇(div v) = 0`, by the symmetry of second derivatives. -/
theorem divergence_advection_eq_trace_square {v : Vec3 → Vec3}
    (hv : ContDiff ℝ 2 v) (hdiv : ∀ x, divergence v x = 0) (x : Vec3) :
    divergence (fun y => fderiv ℝ v y (v y)) x =
      LinearMap.trace ℝ Vec3 ((fderiv ℝ v x).comp (fderiv ℝ v x)).toLinearMap := by
  let D := fderiv ℝ v x
  let D₂ := fderiv ℝ (fderiv ℝ v) x
  have hv' : HasFDerivAt v D x := (hv.differentiable (by norm_num) x).hasFDerivAt
  have hD₂ : HasFDerivAt (fderiv ℝ v) D₂ x :=
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  have hsym : IsSymmSndFDerivAt ℝ v x := hv.contDiffAt.isSymmSndFDerivAt (by norm_num)
  -- the trace of `w ↦ D²v (v x) w` is the derivative of `div v` in the direction `v x`, which is
  -- zero
  have hzero : (traceCLM.comp D₂) (v x) = 0 := by
    have hd := (traceCLM.hasFDerivAt.comp x hD₂).fderiv
    have heq : (traceCLM ∘ fderiv ℝ v) = (fun _ : Vec3 => (0 : ℝ)) := by
      funext y
      rw [Function.comp_apply, traceCLM_apply, ← divergence_eq_trace_fderiv, hdiv]
    rw [heq] at hd
    have hz : fderiv ℝ (fun _ : Vec3 => (0 : ℝ)) x = 0 :=
      (hasFDerivAt_const (c := (0 : ℝ)) x).fderiv
    rw [hz] at hd
    rw [← hd, zero_apply]
  have hadv := (hD₂.clm_apply hv').fderiv
  rw [divergence, hadv, ← traceCLM_apply]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, PiLp.add_apply, Finset.sum_add_distrib, traceCLM,
    _root_.sum_apply, ContinuousLinearMap.apply_apply]
  -- exchange the two derivatives: second derivatives are symmetric
  have hess : (∑ i : Fin 3, (D₂ (EuclideanSpace.single i 1) (v x)) i) = 0 := by
    calc
      _ = (∑ i : Fin 3, (D₂ (v x) (EuclideanSpace.single i 1)) i) := by
        exact Finset.sum_congr rfl (fun i _ => congrArg (fun w : Vec3 => w i)
          (hsym (EuclideanSpace.single i 1) (v x)))
      _ = (traceCLM.comp D₂) (v x) := by
        simp [traceCLM]
      _ = 0 := hzero
  simp [hess, D]

variable {F Q : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup Q] [Module ℝ Q]

end

end TorusEuler

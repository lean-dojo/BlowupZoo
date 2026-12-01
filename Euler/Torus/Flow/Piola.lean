/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/Piola.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.Determinant
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The Piola identity for a volume-preserving change of variables

A field written in the labels of a volume-preserving map keeps its divergence when it is pushed
forward to the positions. By the Piola identity `TorusEuler.divergence_piola`, if `F` is the
Jacobian of `X` with `det F = 1` near `a` and `Y` is a differentiable local inverse of `X`, the
divergence of `x ↦ F(Y x) v(Y x)` at `X a` equals the divergence of `v` at `a`.
`Euler.Torus.Hierarchy.ChildFlowDeformation` uses it, and eleven modules use
`TorusEuler.divergence_eq_trace_fderiv`, the divergence as the trace of the derivative.

## Motivation

When is a field that is written in the labels of a flow divergence-free in the positions? In
the proof of Theorem 4.2 of the paper the mean correction is `B = D_aX v`, read at the positions
`x = X(t, a)`, and the Piola identity `div_x (B ∘ X⁻¹) = (div_a v) ∘ X⁻¹` shows that it is
divergence-free because the label field `v` is. This gives the first equation of (4.12). The
bound for the flow of the new velocity in Lemma 5.10 uses the same identity. This module proves
it at one point, for a map of `ℝ³` whose Jacobian has determinant one.

## The idea

Write `F` for the Jacobian of `X`, `G` for its inverse and `Y` for the inverse map, and let
`w(x) = F(Y x) v(Y x)` be the field `v` pushed forward. By the chain rule the derivative of `w`
at `X a` is `(F ∇v + ∇F(·) v) G`. The trace of `F ∇v G` is the trace of `∇v`, by the cyclic
invariance of the trace, and this is `div_a v`. The second derivative of `X` is symmetric, so
the other term is `(∂_v F) G`, the derivative of `F` in the direction `v` times `F⁻¹`. Its trace
is the derivative of `det F` in that direction, by Liouville's formula along the line
`s ↦ a + s v`, and it vanishes because `det F = 1` near `a`.

## Main results

* **lemma** `TorusEuler.divergence_piola`: let `X` have the derivative `F(a)` at `a`, let the
  field `F` of linear maps be differentiable at `a` with a symmetric derivative and satisfy
  `det F = 1` near `a`, let `Y` be differentiable at `X a` with `Y ∘ X = id` near `a`, and let
  `v` be differentiable at `a`. Then the divergence of `x ↦ F(Y x) v(Y x)` at `X a` equals the
  divergence of `v` at `a`.
* **lemma** `TorusEuler.trace_deriv_comp_inverse_eq_zero`: if `F` is differentiable at `a` with
  the derivative `DF`, `G F(a) = id` and `det F = 1` near `a`, then `tr (DF(w) G) = 0` for every
  direction `w`.
* **lemma** `TorusEuler.divergence_eq_trace_fderiv`: the divergence of the statement of the
  theorem, a sum of three partial derivatives, is the trace of the derivative.

## Relations

The trace identity uses Liouville's formula `TorusEuler.hasDerivWithinAt_det_flow`
(`Euler.Torus.Flow.Determinant`). The divergence is `TorusEuler.divergence` of
`Euler.Torus.Statement`. `divergence_piola` is used in `Euler.Torus.Hierarchy.ChildFlowDeformation`
for the field of Lemma 5.10, and `trace_deriv_comp_inverse_eq_zero` in
`Euler.Torus.Endpoint.PhysicalMeanSolve` for the mean correction of Theorem 4.2.
`divergence_eq_trace_fderiv` turns `div U = 0` into the trace condition of Liouville's formula
in `TorusEuler.IsLabelFlowOn.det_labelDerivative` (`Euler.Torus.Flow.LabelFlowGeometry`), and it
is used wherever a divergence is computed from a derivative, in the folders `Amplification`,
`Endpoint`, `Fourier`, `Hierarchy` and `Paper`.

## What stays open

The identity is at one point and for `ℝ³`. Its hypotheses are inputs: the map `X` with its
Jacobian field, the symmetric derivative of that field, the determinant one near the point, and
a differentiable local inverse. For the flow of a divergence-free velocity
`TorusEuler.IsLabelFlowOn.det_labelDerivative` and
`TorusEuler.IsLabelFlowOn.labelDerivative_inverse` supply the determinant and the inverse, and
the modules that apply the identity supply the second derivative of the flow.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace TorusEuler

/-- Divergence in the Euclidean lift is the trace of the spatial derivative. The divergence of
the statement, `divergence v a`, is the sum of the three diagonal partial derivatives. This
links it to Liouville's formula and to the Piola identity, which are statements about traces.
The proof computes the trace in the standard basis. -/
theorem divergence_eq_trace_fderiv (v : Vec3 → Vec3) (a : Vec3) :
    divergence v a = LinearMap.trace ℝ Vec3 (fderiv ℝ v a).toLinearMap := by
  rw [divergence, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- When the determinant is locally one, its directional derivative gives a zero trace. Let
`F` be a field of linear maps of `Vec3` that is differentiable at `a` with the derivative `DF`,
let `G` be a left inverse of `F a`, and let `det F = 1` in a neighborhood of `a`. Then
`DF w ∘ G` has trace zero for every direction `w`. This is the term of the Piola identity that
comes from the variation of the Jacobian, and `divergence_piola` and the mean correction of
`Euler.Torus.Endpoint.PhysicalMeanSolve` use it. The proof restricts `F` to the line
`s ↦ a + s • w`, where it solves `F' = (DF w ∘ G) F` at `s = 0`, and applies Liouville's formula
to the constant determinant. -/
theorem trace_deriv_comp_inverse_eq_zero {F : Vec3 → Vec3 →L[ℝ] Vec3}
    {DF : Vec3 →L[ℝ] Vec3 →L[ℝ] Vec3} {G : Vec3 →L[ℝ] Vec3} {a : Vec3}
    (hF : HasFDerivAt F DF a) (hGF : G.comp (F a) = ContinuousLinearMap.id ℝ Vec3)
    (hdet : ∀ᶠ b in 𝓝 a, LinearMap.det (F b).toLinearMap = 1) (w : Vec3) :
    LinearMap.trace ℝ Vec3 ((DF w).comp G).toLinearMap = 0 := by
  have hline : HasDerivAt (fun s : ℝ => a + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a
  have htend : Tendsto (fun s : ℝ => a + s • w) (𝓝 0) (𝓝 a) := by
    simpa [ContinuousAt] using hline.continuousAt
  have hF₀ : HasFDerivAt F DF (a + (0 : ℝ) • w) := by simpa using hF
  have hpath := hF₀.comp_hasDerivAt 0 hline
  have hcomp : ((DF w).comp G).comp (F a) = DF w := by
    rw [ContinuousLinearMap.comp_assoc, hGF, ContinuousLinearMap.comp_id]
  have hflow : HasDerivWithinAt (fun s : ℝ => F (a + s • w))
      (((DF w).comp G).comp (F (a + (0 : ℝ) • w))) univ 0 := by
    simpa [Function.comp_def, hcomp] using hpath.hasDerivWithinAt (s := univ)
  have hdet' : HasDerivAt (fun s : ℝ => LinearMap.det (F (a + s • w)).toLinearMap)
      (LinearMap.trace ℝ Vec3 ((DF w).comp G).toLinearMap) 0 := by
    have hdet₁ : (fun b => LinearMap.det (F b).toLinearMap) =ᶠ[𝓝 a] (fun _ => 1) := hdet
    simpa [hdet₁.eq_of_nhds] using
      (hasDerivWithinAt_det_flow hflow).hasDerivAt Filter.univ_mem
  exact hdet'.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
    (htend.eventually hdet))

/-- Pointwise Piola identity for a volume-preserving deformation and a differentiable
local left inverse. The derivative of the deformation gradient is symmetric. Precisely, let `X`
have the derivative `F a` at `a`, let the field `F` be differentiable at `a` with a derivative
`DF` such that `DF w z = DF z w`, let `det F = 1` in a neighborhood of `a`, let `Y` be
differentiable at `X a` with `Y ∘ X = id` near `a`, and let `v` be differentiable at `a`. Then
the divergence of `x ↦ F (Y x) (v (Y x))` at `X a` equals the divergence of `v` at `a`. This is
the identity `div_x (B ∘ X⁻¹) = (div_a v) ∘ X⁻¹` for `B = D_aX v` in the proof of Theorem 4.2 of
the paper, and `Euler.Torus.Hierarchy.ChildFlowDeformation` uses it. In the proof the chain rule
gives two terms: the trace of `F ∇v F⁻¹`, which is the trace of `∇v`, and the trace of
`DF (v a) ∘ F⁻¹`, which vanishes by `trace_deriv_comp_inverse_eq_zero`. -/
theorem divergence_piola {X Y v : Vec3 → Vec3} {F : Vec3 → Vec3 →L[ℝ] Vec3}
    {DF : Vec3 →L[ℝ] Vec3 →L[ℝ] Vec3} {G Dv : Vec3 →L[ℝ] Vec3} {a : Vec3}
    (hX : HasFDerivAt X (F a) a) (hF : HasFDerivAt F DF a)
    (hsym : ∀ w z : Vec3, DF w z = DF z w)
    (hY : HasFDerivAt Y G (X a)) (hYX : Y ∘ X =ᶠ[𝓝 a] id)
    (hdet : ∀ᶠ b in 𝓝 a, LinearMap.det (F b).toLinearMap = 1)
    (hv : HasFDerivAt v Dv a) :
    divergence (fun x => F (Y x) (v (Y x))) (X a) = divergence v a := by
  have hYa : Y (X a) = a := hYX.eq_of_nhds
  have hGF : G.comp (F a) = ContinuousLinearMap.id ℝ Vec3 :=
    ((hY.comp a hX).congr_of_eventuallyEq hYX.symm).unique (hasFDerivAt_id a)
  have hFv : HasFDerivAt (fun b => F b (v b)) ((F a).comp Dv + DF.flip (v a)) (Y (X a)) := by
    rw [hYa]
    exact hF.clm_apply hv
  have hpush : HasFDerivAt (fun x => F (Y x) (v (Y x)))
      (((F a).comp Dv + DF.flip (v a)).comp G) (X a) := hFv.comp (X a) hY
  have hflip : DF.flip (v a) = DF (v a) := by
    apply ContinuousLinearMap.ext
    intro z
    exact hsym z (v a)
  rw [divergence_eq_trace_fderiv, divergence_eq_trace_fderiv, hpush.fderiv, hv.fderiv,
    hflip, ContinuousLinearMap.add_comp]
  change LinearMap.trace ℝ Vec3
    ((((F a).comp Dv).comp G).toLinearMap + ((DF (v a)).comp G).toLinearMap) = _
  rw [map_add, trace_deriv_comp_inverse_eq_zero hF hGF hdet, add_zero]
  change LinearMap.trace ℝ Vec3 (((F a).toLinearMap.comp Dv.toLinearMap).comp G.toLinearMap) = _
  rw [LinearMap.trace_comp_cycle']
  change LinearMap.trace ℝ Vec3 ((G.comp (F a)).toLinearMap.comp Dv.toLinearMap) = _
  rw [hGF]
  exact congrArg (LinearMap.trace ℝ Vec3) (LinearMap.id_comp _)

end TorusEuler

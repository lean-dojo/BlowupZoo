/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointMomentum.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.Kinetic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# From the momentum equation in labels to the momentum equation along the flow

In labels, the momentum equation is `Fᵀ` applied to an equation for `B = F v`, where `F` stands for
the deformation gradient, and `Fᵀ` can be removed.
`TorusEuler.eulerianMomentum_of_strongLabelMomentum`: if `F' = M F` at a time `t`, `F(t)` has a
right inverse and `K v' + Fᵀ ∇q = Fᵀ f - 2 Fᵀ M F v` with `K = Fᵀ F`, then `B' + M B + ∇q = f`.
`Euler.Torus.Endpoint.PhysicalMeanSolve` uses it, and `Euler.Torus.Paper.PhysicalMeanStatements`
uses `TorusEuler.hasGradientAt_endpointPressurePullback`, the chain rule `∇(q ∘ X) = Fᵀ ∇q`.

## Motivation

The second part of Theorem 4.2 of the paper passes from the strong equation in labels (4.11),
`K vₜ + ∇ₐ𝗾 = g − 𝒟 v`, to the linearized Euler equation (4.12) for the mean correction
`b = B ∘ X⁻¹`, `B = DₐX v`. In (4.11) every term is pulled back by the transpose of the
deformation gradient. How does one remove this factor and recover the equation for `B`? This
module does the algebra at one label and one time. Its result is the momentum equation of the
mean correction, which the expansion of Section 5 uses at every level.

## The idea

Write `F` for `DₐX` and `M` for the velocity gradient along the path. By the chain rule the
gradient in labels of `𝗾 = q ∘ X` is `Fᵀ (∇q) ∘ X`. The other terms of (4.11) are `K vₜ = Fᵀ F vₜ`,
`g = Fᵀ (f ∘ X)` and `𝒟 v = 2 Fᵀ M F v`. So (4.11) is `Fᵀ` applied to
`F vₜ + 2 M F v + ∇q = f`, and `Fᵀ` is injective because `F` has a right inverse. By the flow
equation `∂ₜF = M F`, the field `B = F v` has the time derivative `Bₜ = M F v + F vₜ` at a fixed
label. Hence `Bₜ + M B + ∇q = f`. At a fixed label `Bₜ` is the material derivative of `b` and
`M B` is `(b·∇)u`, so this is (4.12) along the path.

## Main results

* **lemma** `TorusEuler.hasGradientAt_endpointPressurePullback`: if a map `X` of a real Hilbert
  space has the derivative `F` at `a` and a function `q` has the gradient `∇q` at `X(a)`, then
  `q ∘ X` has the gradient `Fᵀ ∇q` at `a`.
* **lemma** `TorusEuler.eulerianMomentum_of_strongLabelMomentum`: let `F`, `M` be curves of
  bounded operators and `v` a curve of vectors such that, at a time `t` and within a set `I` of
  times, `F` has the derivative `M F` and `v` has a derivative `vₜ`, and let `F(t)` have a right
  inverse. If `K vₜ + Fᵀ ∇q = Fᵀ f − 2 Fᵀ M F v` at `t`, then `B = F v` has a derivative `Bₜ` at
  `t` within `I`, and `Bₜ + M B + ∇q = f`.

## Relations

The coefficient `K = Fᵀ F` is `TorusEuler.kineticForm`. The second lemma is used by
`TorusEuler.exists_endpointPhysicalMeanFromJointVelocity` to obtain the momentum equation of the
mean correction from the equation in labels, and the first by
`TorusEuler.PaperSmoothMeanSolution.eulerian_equation`, the Eulerian form of Theorem 4.2. The
equation in labels itself is derived in `Euler.Torus.Endpoint.PhysicalTimeSolve`, with
`TorusEuler.hasDerivWithinAt_kineticForm`.

## What stays open

The statements are at one label and one time, for given vectors `f` and `∇q`. The flow equation,
the right inverse and the equation in labels are hypotheses. The module does not treat the
divergence condition `div b = 0`, which the paper gets from the Piola identity; that is
`TorusEuler.trace_endpointPhysicalMean_eq_zero_of_volumePreserving`.
-/

@[expose] public section

open ContinuousLinearMap Set MeasureTheory
open scoped InnerProductSpace

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A covector gradient pulls back by the adjoint of the label derivative: if a map `X` of a real
Hilbert space has the Fréchet derivative `F` at `a`, and a real function `q` has the gradient
`gradq` at `X a`, then `q ∘ X` has the gradient `F* gradq` at `a`. With `X` the flow and `q` the
Eulerian pressure this is `∇ₐ(q ∘ X) = (DₐX)ᵀ (∇q) ∘ X`, the pressure term of the equation in
labels; `PaperSmoothMeanSolution.eulerian_equation` uses it. It is the chain rule. -/
theorem hasGradientAt_endpointPressurePullback {X : E → E} {q : E → ℝ}
    {a gradq : E} {F : E →L[ℝ] E} (hX : HasFDerivAt X F a)
    (hq : HasGradientAt q gradq (X a)) :
    HasGradientAt (q ∘ X) (F.adjoint gradq) a := by
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt _ (innerSL ℝ (F.adjoint gradq)) a
  rw [← innerSL_apply_comp]
  exact hq.hasFDerivAt.comp a hX

/-- A right inverse of the deformation allows recovery of the Eulerian momentum from
its pulled-back equation. `dB` differentiates `B = Fv` at fixed label.

Let `F` and `M` be curves of bounded operators on a real Hilbert space and `v` a curve of
vectors. At a time `t`, within a set `I` of times, let `F` have the derivative `M t ∘ F t` and
`v` the derivative `dv`, and let `F t ∘ G = 1` for some operator `G`. If
`K dv + (F t)* gradq = (F t)* f − 2 (F t)* (M t (F t (v t)))` with `K = (F t)* (F t)`, then
`r ↦ F r (v r)` has a derivative `dB` at `t` within `I`, and `dB + M t (F t (v t)) + gradq = f`.
With `F = DₐX`, `M = (∇u) ∘ X` and `B = F v` at a fixed label, the hypothesis is the equation
(4.11) of the paper and the conclusion is the linearized momentum equation (4.12) along the
path. `exists_endpointPhysicalMeanFromJointVelocity` uses it. The proof takes
`dB = M F v + F dv` and cancels the adjoint `(F t)*`, which is injective. -/
theorem eulerianMomentum_of_strongLabelMomentum {F M : ℝ → E →L[ℝ] E}
    {v : ℝ → E} {I : Set ℝ} {t : ℝ} {G : E →L[ℝ] E} {dv f gradq : E}
    (hFG : (F t).comp G = ContinuousLinearMap.id ℝ E)
    (hF : HasDerivWithinAt F ((M t).comp (F t)) I t)
    (hv : HasDerivWithinAt v dv I t)
    (hEq : kineticForm (F t) dv + (F t).adjoint gradq =
        (F t).adjoint f - (2 : ℝ) • (F t).adjoint (M t (F t (v t)))) :
    ∃ dB, HasDerivWithinAt (fun r => F r (v r)) dB I t ∧
      dB + M t (F t (v t)) + gradq = f := by
  refine ⟨M t (F t (v t)) + F t dv, hF.clm_apply hv, ?_⟩
  have hAdj : G.adjoint.comp (F t).adjoint = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.adjoint_comp, hFG, ContinuousLinearMap.adjoint_id]
  have hInv : Function.LeftInverse G.adjoint (F t).adjoint := by
    intro y
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hAdj y
  apply hInv.injective
  simp only [map_add, kineticForm, ContinuousLinearMap.comp_apply] at *
  rw [two_smul] at hEq
  have h' := congrArg (fun x : E => x + ((F t).adjoint (M t (F t (v t))) +
    (F t).adjoint (M t (F t (v t))))) hEq
  convert h' using 1 <;> abel

end TorusEuler

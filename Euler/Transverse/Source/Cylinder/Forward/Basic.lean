/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Transverse.Forward.CoefficientGevrey

public import Euler.Transverse.Source.ForwardCoefficient
public import Euler.Analysis.Cylinder.Lp.Regular.Sobolev

/-!
# The source Gram generator on the cylinder L²

The generator is constructed from the frame and its first
time-derivative field by bounded-field Gram inversion. Its translated
coefficient bounds are derived from the frame jets. The forward solution
has the localized H3 bound and the fixed-Hq mixed external-word estimate
with the same input and output radius.

## Implementation notes

The `private local instance` declarations speed up instance search for the bounded-function
spaces.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.SourceCylinderForward

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.LpCylinderCoefficients Euler.LinearDuhamel
  Euler.LinearFundamentalExistence Euler.SourceForwardCoefficient Euler.Gevrey
  Euler.ParameterWordGevrey Euler.TransverseForwardCoefficientGevrey Euler.TimeLpGramGevrey
open scoped BoundedContinuousFunction ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {U E ι : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
  (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Q.field t x v‖ ^ 2)

private local instance : NormedRing (U →L[ℝ] U) := inferInstance
private local instance : NormedRing (ℝ^3 →ᵇ U →L[ℝ] U) := inferInstance

/-- Homogeneous evolution from the source Gram generator. -/
@[expose] def evolution (S : Set ℝ^3) (hS : MeasurableSet S) :=
  constructedEvolution period S hS T hT (sourceGenerator Q Q₁ c hc hQ)

include hd in
/-- Mixed spatial-angular external words, including a fixed Sobolev base,
obey the same radius for the constructed source solution. -/
theorem source_forward_block_bound
    (Ω K : Set ℝ^3) (hΩ : MeasurableSet Ω) (hK : MeasurableSet K)
    (hKc : IsCompact K) (hΩo : IsOpen Ω) (hsub : K ⊆ Ω)
    (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1 / 2 : ℝ))
    (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t) (hg₀ : g ⟨0, le_rfl, hT⟩ = 1)
    (f : C(Icc (0 : ℝ) T, Supported period U K hK)) (a₀ : Supported period U K hK)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate period a (includePath period K hK f)))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate period a (a₀ : CylinderL2 period U)))
    (C A D Rc C₀ C₁ Ri R : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hRi : 2*gramCost c C₀ 1*(Rc+1) ≤ Ri)
    (hbQ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q.field t : ℝ^3 → U →L[ℝ] E) x‖ ≤ C₀*majorant Rc 0 n)
    (hbQ₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q₁.field t : ℝ^3 → U →L[ℝ] E) x‖ ≤ C₁*majorant Rc 0 n)
    (hR : 2*forwardSobolevCost ι q T C A D (18*Ri*C₀*C₁) (4*Ri)*
      (sobolevCoefficientRadius ι (4*Ri)+1) ≤ R)
    (hH3 : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ∀ x : ℝ^3, ‖x‖ ≤ (1/2 : ℝ) →
      ‖((fundamentalPath (A := ℝ^3 →ᵇ U →L[ℝ] U) T hT
        (sourceGenerator Q Q₁ c hc hQ)).forward t x).comp
        ((fundamentalPath (A := ℝ^3 →ᵇ U →L[ℝ] U) T hT
          (sourceGenerator Q Q₁ c hc hQ)).backward s x)‖ ≤ C*g t/g s)
    (d : ℕ)
    (hforce : ∀ n, block directions q
      (fun a : LiftTangent ↦ pathTranslate period a (includePath period K hK f)) n 0 ≤ D *
      majorant R d n)
    (hinitial : ∀ n,
      block directions q (fun a : LiftTangent ↦ translate period a (a₀ : CylinderL2 period U)) n
      0 ≤
      A*majorant R d n)
    (n : ℕ) :
    block directions q (fun a : LiftTangent ↦ pathTranslate period a (includePath period K hK
      ((evolution period T hT Q Q₁ c hc hQ K hK).weightedSolution g hg f a₀))) n 0 ≤
      majorant R (d+1) n := by
  obtain ⟨hRi₀,-⟩ := inverseRadius_bounds c C₀ Rc Ri hc hRc hRi
  exact Euler.LpCylinderRegularForward.source_forward_block_bound period directions hd q T hT Ω hΩ
    (sourceGenerator Q Q₁ c hc hQ) (sourceGenerator_translation_contDiff Q Q₁ c hc hQ) g hg hg₀
    K hK hKc hΩo hsub hΩball f a₀ hf ha₀ C A D (18*Ri*C₀*C₁) (4*Ri) R
    hC hA hD (by positivity) (by positivity) hR
    (sourceGenerator_translation_bound Q Q₁ c hc hQ Rc C₀ C₁ Ri hRc hC₀ hC₁ hRi hbQ hbQ₁)
    hH3 d hforce hinitial n

end Euler.SourceCylinderForward

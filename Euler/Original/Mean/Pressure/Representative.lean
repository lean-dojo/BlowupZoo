/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Mean.Continuous.Pressure
public import Euler.Mean.Classical.Constraints
public import Euler.Mean.Coefficients.Frame
public import Euler.Analysis.Smooth.Paths.Coefficient.Basic

/-!
# The normalized mean pressure

The pressure force `dq̄ = f - B_t - MB` of (3.26) has `F`-adjoint in the closed gradient space.
Applying the radial integral from the origin to the smooth representative gives a scalar `q̄`
that is smooth in space, vanishes at the origin and satisfies the physical equation (3.19)
pointwise. No scalar potential or time derivative of the pressure is assumed.

## Main definitions

* `pathRepresentative`: the smooth spatial representative of a continuous L² path.
* `pressureScalar`: the normalized mean pressure `q̄`.

## Main results

* `pressureScalar_spec`: smoothness, normalization and gradient of `q̄`.
* `pressureScalar_equation`: the pointwise equation (3.26).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanScalarPressure

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerMeanSolenoidal
  Euler.MeanSmoothRepresentative Euler.MeanCoefficients Euler.MeanTimeContinuousTranslation
  Euler.MeanVariationalInverse Euler.MeanPressure Euler.CanonicalGraphPotential Euler.TimeLp
  Euler.VolterraConvolution
open scoped ContDiff Gradient

/-- The canonical smooth spatial representative of a continuous L² path. -/
@[expose] def pathRepresentative (T : ℝ) (p : C(Icc (0 : ℝ) T, L2))
    (hp : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a p))
    (t : Icc (0 : ℝ) T) : ℝ^3 → ℝ^3 :=
  representative (p t) (pathTranslation_evaluation_contDiff T p hp t)

/-- The representative of a path with smooth orbit is smooth in space at each time. -/
theorem pathRepresentative_smooth (T : ℝ) (p : C(Icc (0 : ℝ) T, L2))
    (hp : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a p)) (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (pathRepresentative T p hp t) := representative_smooth _ _

/-- The representative agrees almost everywhere with the L² value at each time. -/
theorem pathRepresentative_ae (T : ℝ) (p : C(Icc (0 : ℝ) T, L2))
    (hp : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a p)) (t : Icc (0 : ℝ) T) :
    (p t : ℝ^3 → ℝ^3) =ᵐ[volume] pathRepresentative T p hp t := representative_ae _ _

/-- An L² equation between continuous spatial representatives holds everywhere. -/
private theorem representative_equation (B D R f : L2)
    (hB : SmoothOrbit B) (hD : SmoothOrbit D) (hR : SmoothOrbit R) (hf : SmoothOrbit f)
    (M : Field) (heq : D + multiplier M B + R = f) (x : ℝ^3) :
    representative D hD x+M x (representative B hB x)+representative R hR x =
      representative f hf x := by
  have hae : (fun y ↦ representative D hD y+M y (representative B hB y)+representative R hR y)
      =ᵐ[volume] representative f hf := by
    filter_upwards [representative_ae B hB, representative_ae D hD, representative_ae R hR,
      representative_ae f hf, multiplier_ae M B, Lp.coeFn_add D (multiplier M B),
      Lp.coeFn_add (D+multiplier M B) R] with y hby hdy hry hfy hmy hsum hsum2
    have hy := congrArg (fun z : L2 ↦ z y) heq
    rw [hsum2] at hy
    simp only [Pi.add_apply] at hy
    rw [hsum] at hy
    simpa only [Pi.add_apply, hmy, hby, hdy, hry, hfy] using hy
  exact congrFun (Measure.eq_of_ae_eq hae
    (((representative_smooth D hD).continuous.add
      (M.continuous.clm_apply (representative_smooth B hB).continuous)).add
        (representative_smooth R hR).continuous)
    (representative_smooth f hf).continuous) x

/-- A linear identity `D + M B + R = f` between paths holds pointwise for their representatives. -/
theorem pathRepresentative_equation (T : ℝ)
    (B D R f : C(Icc (0 : ℝ) T, L2))
    (hB : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a B))
    (hD : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a D))
    (hR : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a R))
    (hf : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a f))
    (M : C(Icc (0 : ℝ) T,Field))
    (heq : ∀ t, D t+multiplier (M t) (B t)+R t=f t)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    pathRepresentative T D hD t x+M t x (pathRepresentative T B hB t x)+
      pathRepresentative T R hR t x = pathRepresentative T f hf t x :=
  representative_equation (B t) (D t) (R t) (f t)
    (pathTranslation_evaluation_contDiff T B hB t) (pathTranslation_evaluation_contDiff T D hD t)
    (pathTranslation_evaluation_contDiff T R hR t) (pathTranslation_evaluation_contDiff T f hf t)
    (M t) (heq t) x

variable (T : ℝ) (hT : 0 ≤ T)
  (F F₁ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3))
  (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv (operatorPath T F.field) (operatorPath T F₁.field) A L u f)
  (c : ℝ) (hc : 0 < c)
  (hLower : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖solenoidalFrame T (operatorPath T F.field) t v‖ ^ 2)
  (fC : C(Icc (0 : ℝ) T, L2))
  (hR : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a (s.pressurePath c hc hLower fC)))

/-- The normalized mean pressure `q̄`: the radial integral from the origin of `Fᵀ` applied to the
pressure force. -/
@[expose] def pressureScalar (t : Icc (0 : ℝ) T) : ℝ^3 → ℝ :=
  radialPotential (fun x ↦ (F.field t x).adjoint
    (pathRepresentative T (s.pressurePath c hc hLower fC) hR t x))

/-- `q̄` is smooth in space, vanishes at the origin, and its gradient is `Fᵀ` applied to the
pressure force. -/
theorem pressureScalar_spec (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (pressureScalar T hT F F₁ FInv s c hc hLower fC hR t) ∧
    pressureScalar T hT F F₁ FInv s c hc hLower fC hR t 0 = 0 ∧
    ∀ x, ∇ (pressureScalar T hT F F₁ FInv s c hc hLower fC hR t) x =
      (F.field t x).adjoint (pathRepresentative T (s.pressurePath c hc hLower fC) hR t x) := by
  have hAdj : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ (F.field t x).adjoint) :=
    (Euler.TransverseGramInverse.realAdjoint (U := ℝ^3) (E := ℝ^3)).contDiff.comp (F.smooth t)
  exact weighted_pressure_has_potential (F.field t) (adjointField (F.field t)) (fun _ ↦ rfl)
    (s.pressurePath c hc hLower fC t) (s.pressurePath_gradient c hc hLower fC t)
    (pathRepresentative T (s.pressurePath c hc hLower fC) hR t)
    (pathRepresentative_ae T _ hR t) (hAdj.clm_apply (pathRepresentative_smooth T _ hR t))

/-- `F⁻ᵀ ∇q̄` is the pressure force, because the inverse transpose cancels `Fᵀ`. -/
private theorem pressureScalar_physicalGradient
    (Finv : C(Icc (0 : ℝ) T, Field))
    (hFinv : ∀ t x v, F.field t x (Finv t x v) = v)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (Finv t x).adjoint (∇ (pressureScalar T hT F F₁ FInv s c hc hLower fC hR t) x) =
      pathRepresentative T (s.pressurePath c hc hLower fC) hR t x := by
  rw [(pressureScalar_spec T hT F F₁ FInv s c hc hLower fC hR t).2.2 x]
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left, adjoint_inner_left, hFinv]

/-- The constructed pressure gives the pointwise equation (3.26). -/
theorem pressureScalar_equation
    (hTpos : 0 < T)
    (hFTime : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT (operatorPath T F.field))
        (operatorPath T F₁.field t) (Icc (0 : ℝ) T) t)
    (M : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (ℝ^3 →L[ℝ] ℝ^3))
    (hMF : ∀ t x v, F₁.field t x v = M.field t x (F.field t x v))
    (Finv : C(Icc (0 : ℝ) T,Field)) (hFinv : ∀ t x v, F.field t x (Finv t x v) = v)
    (hB : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a s.continuousVelocity))
    (hD : ContDiff ℝ ∞
      (fun a : ℝ^3 ↦ pathTranslation T a (s.classicalPhysicalDerivative c hc hLower fC)))
    (hfC : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation T a fC))
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    pathRepresentative T (s.classicalPhysicalDerivative c hc hLower fC) hD t x+
      M.field t x (pathRepresentative T s.continuousVelocity hB t x)+
      (Finv t x).adjoint (∇ (pressureScalar T hT F F₁ FInv s c hc hLower fC hR t) x) =
        pathRepresentative T fC hfC t x := by
  rw [pressureScalar_physicalGradient T hT F F₁ FInv s c hc hLower fC hR Finv hFinv t x]
  exact pathRepresentative_equation T s.continuousVelocity
    (s.classicalPhysicalDerivative c hc hLower fC) (s.pressurePath c hc hLower fC) fC
    hB hD hR hfC M.field
    (s.pressurePath_equation c hc hLower fC hTpos hFTime (operatorPath T M.field)
      (operatorPath_comp T M.field F.field F₁.field hMF)) t x

end Euler.MeanScalarPressure

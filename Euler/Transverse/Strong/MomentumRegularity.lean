/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Variational.Inverse
public import Euler.Transverse.Frame.Gram.Inverse
public import Euler.Analysis.Time.H1.OperatorProduct

/-!
# Momentum regularity of the variational inverse

For the tests `ζ = FR⊥ b` of (3.27), `ζ_t` is the product derivative of `Q b` with `b = ∫ v`.
The weak equation (3.27) then gives the momentum `Qᵀη_t` a weak derivative, with no second
derivative of the displacement assumed.

## Main definitions

* `momentum`: the transverse momentum `Qᵀu`.
* `momentumForcing`: `Q_tᵀu - QᵀH ∫ u + Qᵀf`, the weak derivative of the momentum.

## Main results

* `momentum_ae`, `momentumForcing_ae`: the pointwise expressions.
* `productDerivative_mem_transverse`: product derivatives of zero-trace coordinates are
  admissible transverse tests.
* `momentum_weak_of_product_tests`: the product-test identity gives the weak momentum equation.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransverseMomentumRegularity

open MeasureTheory Set InnerProductSpace ContinuousLinearMap Euler.TimeLp
  Euler.TerminalTimePrimitive Euler.VolterraConvolution Euler.TransverseVariationalInverse
  Euler.TransverseGramInverse Euler.TimeH1OperatorProduct

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))

/-- The transverse momentum `Qᵀu` as an L² field. -/
@[expose] def momentum (u : TimeLp T E) : TimeLp T U := (timeMultiplier T hT Q).adjoint u

/-- The forcing `Q_tᵀu - QᵀH ∫ u + Qᵀf` of the momentum equation, before using the frame
equation. -/
@[expose] def momentumForcing (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (u f : TimeLp T E) : TimeLp T U :=
  (timeMultiplier T hT Q₁).adjoint u -
    (timeMultiplier T hT Q).adjoint
      (timeMultiplier T hT H (primitiveTimeLp T hT u)) +
    (timeMultiplier T hT Q).adjoint f

/-- The momentum is `Q(t)ᵀ u(t)` almost everywhere. -/
theorem momentum_ae (u : TimeLp T E) :
    (momentum T hT Q u : ℝ → U) =ᵐ[timeMeasure T]
      fun t ↦ (extendPath T hT Q t).adjoint (u t) := by
  unfold momentum
  rw [timeMultiplier_adjoint]
  exact timeMultiplier_ae T hT (adjointPath T Q) u

/-- The momentum forcing is `Q_tᵀu - QᵀH ∫ u + Qᵀf` almost everywhere. -/
theorem momentumForcing_ae (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (u f : TimeLp T E) :
    (momentumForcing T hT Q Q₁ H u f : ℝ → U) =ᵐ[timeMeasure T]
      fun t ↦ (extendPath T hT Q₁ t).adjoint (u t) -
        (extendPath T hT Q t).adjoint
          (extendPath T hT H t (realPrimitive T u t)) +
        (extendPath T hT Q t).adjoint (f t) := by
  change (momentum T hT Q₁ u -
      momentum T hT Q (timeMultiplier T hT H (primitiveTimeLp T hT u)) +
      momentum T hT Q f : TimeLp T U) =ᵐ[timeMeasure T] _
  filter_upwards [Lp.coeFn_add
      (momentum T hT Q₁ u -
        momentum T hT Q (timeMultiplier T hT H (primitiveTimeLp T hT u)))
      (momentum T hT Q f),
    Lp.coeFn_sub (momentum T hT Q₁ u)
      (momentum T hT Q (timeMultiplier T hT H (primitiveTimeLp T hT u))),
    momentum_ae T hT Q₁ u,
    momentum_ae T hT Q (timeMultiplier T hT H (primitiveTimeLp T hT u)),
    momentum_ae T hT Q f,
    timeMultiplier_ae T hT H (primitiveTimeLp T hT u),
    primitiveTimeLp_ae T hT u] with t hadd hsub hq₁ hq hqf hHu hJu
  simp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  rw [hadd, hsub, hq₁, hq, hqf, hHu, hJu]

/-- If `Q` maps into `m⊥` and `v` has zero initial trace, then the product derivative of
`Q ∫ v` is a transverse derivative. -/
theorem productDerivative_mem_transverse
    (hQ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
    (m : Icc (0 : ℝ) T → E)
    (hm : ∀ t x, ⟪m t, Q t x⟫_ℝ = 0)
    (v : TimeLp T U) (hv : initialTrace T hT v = 0) :
    productDerivative T hT Q Q₁ v ∈ transverseDerivatives T hT m := by
  constructor
  · rw [initialTrace_productDerivative T hT Q Q₁ hQ, hv, map_zero]
  · intro t
    rw [terminalPrimitive_productDerivative T hT Q Q₁ hQ]
    exact hm t _

/-- The weak identity tested against product derivatives of `Q ∫ v` gives the weak momentum
equation `⟪Qᵀu, v⟫ = -⟪momentumForcing, ∫ v⟫`. -/
theorem momentum_weak_of_product_tests
    (hQ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (u f : TimeLp T E)
    (v : TimeLp T U)
    (htest : ⟪u, productDerivative T hT Q Q₁ v⟫_ℝ -
      ⟪timeMultiplier T hT H (primitiveTimeLp T hT u),
        primitiveTimeLp T hT (productDerivative T hT Q Q₁ v)⟫_ℝ =
      -⟪f, primitiveTimeLp T hT (productDerivative T hT Q Q₁ v)⟫_ℝ) :
    ⟪momentum T hT Q u, v⟫_ℝ =
      -⟪momentumForcing T hT Q Q₁ H u f, primitiveTimeLp T hT v⟫_ℝ := by
  rw [primitiveTimeLp_productDerivative T hT Q Q₁ hQ] at htest
  simp only [productDerivative, add_apply, comp_apply, inner_add_right] at htest
  simp only [momentum, momentumForcing, inner_add_left, inner_sub_left,
    adjoint_inner_left]
  linarith only [htest]

end Euler.TransverseMomentumRegularity

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Frame.Gram.Path
public import Euler.Transverse.Strong.MomentumRegularity

/-!
# Time-H¹ transverse coordinates

The coordinates `ξ` are obtained by applying the frame left inverse to the physical displacement
`η = FR⊥ξ`. Their time derivative is a Bochner L² field, and differentiating the reconstructed
displacement gives the kinetic identity `η_t = Q_t ξ + Q ξ_t` used in the strong equation
(3.28).

## Main definitions

* `coordinatePrimitive`: the coordinates `ξ = K⁻¹ Qᵀ η` of the displacement `η`.
* `coordinateDerivative`: the L² time derivative of `ξ`.

## Main results

* `coordinatePrimitive_hasDerivAt_ae`: `coordinateDerivative` is the a.e. derivative of `ξ`.
* `coordinatePrimitive_reconstruct_of_range`: `Q ξ = η` when `η` lies in the range of `Q`.
* `coordinateDerivative_reconstruct_ae_of_range`: `η_t = Q_t ξ + Q ξ_t` a.e.
* `coordinateDerivative_reconstruct`: the same identity for transverse derivatives.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransverseCoordinateRegularity

open MeasureTheory Set InnerProductSpace ContinuousLinearMap
  Euler.TimeLp Euler.TerminalTimePrimitive Euler.VolterraConvolution
  Euler.TimeH1OperatorProduct Euler.TransverseVariationalInverse
  Euler.TransverseGramInverse Euler.TransverseGramPath

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c)
  (hQ : ∀ t x, c * ‖x‖ ^ 2 ≤ ‖Q t x‖ ^ 2)

/-- The coordinates `ξ = K⁻¹ Qᵀ η`, where `η` is the terminal primitive of `u`. -/
@[expose] def coordinatePrimitive (u : TimeLp T E) : ℝ → U :=
  productPrimitive T hT (frameLeftInversePath T Q c hc hQ) u

/-- The L² time derivative of the coordinates `ξ`, from the product rule for `K⁻¹ Qᵀ η`. -/
@[expose] def coordinateDerivative (u : TimeLp T E) : TimeLp T U :=
  productDerivative T hT (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ) u

variable (hd : ∀ t : Icc (0 : ℝ) T,
  HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)

include hd in
/-- The coordinates `ξ` are absolutely continuous on `[0, T]`. -/
theorem coordinatePrimitive_absolutelyContinuous (u : TimeLp T E) :
    AbsolutelyContinuousOnInterval (coordinatePrimitive T hT Q c hc hQ u) 0 T :=
  productPrimitive_absolutelyContinuous T hT (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ)
    (frameLeftInversePath_hasDerivWithinAt T Q Q₁ c hc hQ hT hd) u

include hd in
/-- `coordinateDerivative` is the a.e. derivative of the coordinates `ξ`. -/
theorem coordinatePrimitive_hasDerivAt_ae (u : TimeLp T E) :
    ∀ᵐ t ∂timeMeasure T,
      HasDerivAt (coordinatePrimitive T hT Q c hc hQ u)
        (coordinateDerivative T hT Q Q₁ c hc hQ u t) t :=
  productPrimitive_hasDerivAt_ae T hT (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ)
    (frameLeftInversePath_hasDerivWithinAt T Q Q₁ c hc hQ hT hd) u

include hd in
/-- The terminal primitive of the coordinate derivative is `ξ`. -/
private theorem terminalPrimitive_coordinateDerivative (u : TimeLp T E) (t : Icc (0 : ℝ) T) :
    terminalPrimitive T hT (coordinateDerivative T hT Q Q₁ c hc hQ u) t =
      coordinatePrimitive T hT Q c hc hQ u t := by
  exact (productPrimitive_eq_realPrimitive T hT (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ)
    (frameLeftInversePath_hasDerivWithinAt T Q Q₁ c hc hQ hT hd) u t t.property).symm

/-- The coordinates vanish at the terminal time: `ξ(T) = 0`. -/
theorem coordinatePrimitive_terminal (u : TimeLp T E) :
    coordinatePrimitive T hT Q c hc hQ u T = 0 :=
  productPrimitive_terminal T hT (frameLeftInversePath T Q c hc hQ) u

/-- If the displacement `η` lies in the range of `Q`, then `Q ξ = η`. -/
theorem coordinatePrimitive_reconstruct_of_range (u : TimeLp T E)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = realPrimitive T u t)
    (t : Icc (0 : ℝ) T) :
    Q t (coordinatePrimitive T hT Q c hc hQ u t) = realPrimitive T u t := by
  obtain ⟨x, hx⟩ := huRange t
  simp only [coordinatePrimitive, productPrimitive, extendPath, projIcc_of_mem hT t.property]
  rw [← hx]
  change Q t (frameLeftInverse (Q t) c hc (hQ t) (Q t x)) = Q t x
  rw [frameLeftInverse_apply]

include hd in
/-- If `η` lies in the range of `Q`, then the product derivative of `Q ξ` is `u = η_t`. -/
theorem coordinateDerivative_reconstruct_of_range (u : TimeLp T E)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = realPrimitive T u t) :
    productDerivative T hT Q Q₁ (coordinateDerivative T hT Q Q₁ c hc hQ u) = u := by
  apply terminalPrimitive_injective T hT
  apply ContinuousMap.ext
  intro t
  rw [terminalPrimitive_productDerivative T hT Q Q₁ hd,
    terminalPrimitive_coordinateDerivative T hT Q Q₁ c hc hQ hd]
  exact coordinatePrimitive_reconstruct_of_range T hT Q c hc hQ u huRange t

include hd in
/-- The L² primitive of the coordinate derivative is a.e. equal to `ξ`. -/
theorem coordinatePrimitive_ae (u : TimeLp T E) :
    (primitiveTimeLp T hT (coordinateDerivative T hT Q Q₁ c hc hQ u) : ℝ → U) =ᵐ[timeMeasure T]
      coordinatePrimitive T hT Q c hc hQ u := by
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [hmem,
    primitiveTimeLp_ae T hT (coordinateDerivative T hT Q Q₁ c hc hQ u)] with t ht hp
  exact hp.trans (terminalPrimitive_coordinateDerivative T hT Q Q₁ c hc hQ hd u ⟨t, ht⟩)

include hd in
/-- If `η` lies in the range of `Q`, then `η_t = Q_t ξ + Q ξ_t` a.e. -/
theorem coordinateDerivative_reconstruct_ae_of_range (u : TimeLp T E)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = realPrimitive T u t) :
    ∀ᵐ t ∂timeMeasure T,
      u t = extendPath T hT Q₁ t (coordinatePrimitive T hT Q c hc hQ u t) +
        extendPath T hT Q t (coordinateDerivative T hT Q Q₁ c hc hQ u t) := by
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Icc
  have hid := coordinateDerivative_reconstruct_of_range T hT Q Q₁ c hc hQ hd u huRange
  have hprod := productDerivative_ae T hT Q Q₁ (coordinateDerivative T hT Q Q₁ c hc hQ u)
  rw [hid] at hprod
  filter_upwards [hmem, hprod] with t ht hprod
  rw [hprod]
  congr 2
  exact terminalPrimitive_coordinateDerivative T hT Q Q₁ c hc hQ hd u ⟨t, ht⟩

omit [CompleteSpace U] [CompleteSpace E] in
/-- If `m⊥` lies in the range of `Q`, then so does the primitive of a transverse derivative. -/
private theorem transverse_range (m : Icc (0 : ℝ) T → E)
    (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ x : U, Q t x = η)
    (u : transverseDerivatives T hT m) (t : Icc (0 : ℝ) T) :
    ∃ x : U, Q t x = realPrimitive T (u : TimeLp T E) t :=
  hRange t _ (u.property.2 t)

include hd in
/-- A transverse derivative `u` is the product derivative of `Q ξ`. -/
theorem coordinateDerivative_reconstruct (m : Icc (0 : ℝ) T → E)
    (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ x : U, Q t x = η)
    (u : transverseDerivatives T hT m) :
    productDerivative T hT Q Q₁
      (coordinateDerivative T hT Q Q₁ c hc hQ (u : TimeLp T E)) =
      (u : TimeLp T E) :=
  coordinateDerivative_reconstruct_of_range T hT Q Q₁ c hc hQ hd (u : TimeLp T E)
    (transverse_range T hT Q m hRange u)

end Euler.TransverseCoordinateRegularity

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Endpoint.Bounds
import Euler.Transverse.Frame.Initial.Coordinates

/-!
# Left inverse of initial-zero frame differentiation

The map `ξ_t ↦ (Qξ)_t` on initial-zero paths `ξ = ∫₀ᵗ ξ_t` has a bounded left inverse. This
gives polynomial coordinate estimates for paths with nonzero terminal value, and for differences
between frames, without estimating a forward evolution.

## Main definitions

* `initialCoordinateOperator`: the left inverse of `ξ_t ↦ (Qξ)_t`.

## Main results

* `initialCoordinateOperator_product`: the left-inverse identity.
* `initialCoordinateOperator_norm_le`: its norm is at most `transportCost`.
* `norm_le_initialProductDerivative`: `‖ξ_t‖ ≤ transportCost ‖(Qξ)_t‖`.
* `norm_sub_le_initialProductDerivative`: the same bound for two frames.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section


namespace Euler.TransverseInitialInverse

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.TimeLp Euler.InitialTimePrimitive
  Euler.VolterraConvolution Euler.TimeH1FrameTransport Euler.TransverseGramInverse
  Euler.TransverseGramPath Euler.TransverseInitialCoordinates Euler.TransverseStrongEstimates
  Euler.TransverseEndpointBounds

open scoped Topology

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖Q t v‖ ^ 2)
  (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)

/-- The left inverse of `ξ_t ↦ (Qξ)_t` on initial-zero paths, the product derivative of
`K⁻¹ Qᵀ`. -/
@[expose] def initialCoordinateOperator : TimeLp T E →L[ℝ] TimeLp T U :=
  initialProductDerivative T hT (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ)

include hd in
/-- The coordinates of `(Q ∫₀ᵗ u)_t` are `∫₀ᵗ u`. -/
private theorem initialCoordinates_product (u : TimeLp T U) (t : Icc (0 : ℝ) T) :
    initialCoordinates T hT Q c hc hQ (initialProductDerivative T hT Q Q₁ u) t =
      initialRealPrimitive T u t := by
  have he := initialPrimitive_initialProductDerivative T hT Q Q₁ hd u t
  change initialRealPrimitive T (initialProductDerivative T hT Q Q₁ u) t =
    Q t (initialRealPrimitive T u t) at he
  simp only [initialCoordinates, extendPath, projIcc_of_mem hT t.property, he]
  exact frameLeftInverse_apply (Q t) c hc (hQ t) _

include hd in
/-- `initialCoordinateOperator` is a left inverse of `u ↦ (Q ∫₀ᵗ u)_t`. -/
theorem initialCoordinateOperator_product (u : TimeLp T U) :
    initialCoordinateOperator T hT Q Q₁ c hc hQ (initialProductDerivative T hT Q Q₁ u) = u := by
  apply Lp.ext
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0 : ℝ) T := by
    change ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), t ∈ Ioo (0 : ℝ) T
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem,
    (initialCoordinates_h1 T hT Q Q₁ c hc hQ hd (initialProductDerivative T hT Q Q₁ u)).2.2,
    initialRealPrimitive_hasDerivAt_ae T u] with t ht hcoord hu
  have he : initialCoordinates T hT Q c hc hQ (initialProductDerivative T hT Q Q₁ u) =ᶠ[𝓝 t]
      initialRealPrimitive T u := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact initialCoordinates_product T hT Q Q₁ c hc hQ hd u ⟨s, hs⟩
  exact hcoord.unique (hu.congr_of_eventuallyEq he)

/-- The left inverse has norm at most the transport cost. -/
private theorem initialCoordinateOperator_norm_le :
    ‖initialCoordinateOperator T hT Q Q₁ c hc hQ‖ ≤ transportCost T Q Q₁ c := by
  have hb := product_norm_le T hT (initialPrimitiveTimeLp T hT)
    (initialPrimitive_norm_le_time T hT) (frameLeftInversePath T Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q₁ c hc hQ)
  have hpath := add_le_add
    (mul_le_mul_of_nonneg_left (frameLeftInverseDerivativePath_norm T Q Q₁ c hc hQ) hT)
    (frameLeftInversePath_norm T Q c hc hQ)
  change ‖initialCoordinateOperator T hT Q Q₁ c hc hQ‖ ≤ _ at hb
  apply hb.trans (hpath.trans _)
  unfold transportCost
  linarith

include hd hc hQ in
/-- `‖u‖ ≤ transportCost ‖(Q ∫₀ᵗ u)_t‖`. -/
theorem norm_le_initialProductDerivative (u : TimeLp T U) :
    ‖u‖ ≤ transportCost T Q Q₁ c * ‖initialProductDerivative T hT Q Q₁ u‖ := by
  calc
    ‖u‖ = ‖initialCoordinateOperator T hT Q Q₁ c hc hQ (initialProductDerivative T hT Q Q₁ u)‖ := by
      rw [initialCoordinateOperator_product T hT Q Q₁ c hc hQ hd]
    _ ≤ ‖initialCoordinateOperator T hT Q Q₁ c hc hQ‖ *
        ‖initialProductDerivative T hT Q Q₁ u‖ := le_opNorm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (initialCoordinateOperator_norm_le T hT Q Q₁ c hc hQ)
      (norm_nonneg _)

include hd hc hQ in
/-- For two frames `Q` and `P`, `‖u - v‖` is bounded by `transportCost` times the difference of
the product derivatives plus `(T ‖Q₁ - P₁‖ + ‖Q - P‖) ‖v‖`. -/
theorem norm_sub_le_initialProductDerivative
    (P P₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E)) (u v : TimeLp T U) :
    ‖u - v‖ ≤ transportCost T Q Q₁ c *
      (‖initialProductDerivative T hT Q Q₁ u - initialProductDerivative T hT P P₁ v‖ +
        (T * ‖Q₁ - P₁‖ + ‖Q - P‖) * ‖v‖) := by
  apply (norm_le_initialProductDerivative T hT Q Q₁ c hc hQ hd (u-v)).trans
  apply mul_le_mul_of_nonneg_left _ (transportCost_pos T hT Q Q₁ c hc).le
  have he : initialProductDerivative T hT Q Q₁ (u-v) =
      (initialProductDerivative T hT Q Q₁ u - initialProductDerivative T hT P P₁ v) -
        (initialProductDerivative T hT Q Q₁ - initialProductDerivative T hT P P₁) v := by norm_num
  rw [he]
  apply (norm_sub_le _ _).trans (add_le_add (le_refl _) _)
  exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (product_sub_norm_le T hT _ (initialPrimitive_norm_le_time T hT) Q Q₁ P P₁) (norm_nonneg v))

end Euler.TransverseInitialInverse

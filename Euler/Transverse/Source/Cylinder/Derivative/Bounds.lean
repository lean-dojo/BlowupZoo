/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Transverse.Forward.CoefficientGevrey

public import Euler.Transverse.Source.Cylinder.TimeBounds
public import Euler.Transverse.Source.Cylinder.Weight
import Euler.Packets.Grades.MajorantShift

/-!
# Forward coordinate and time-derivative bounds at one radius

The time derivative of the physical velocity, divided by the profile `g`, is computed from the
equation rather than by differentiating `A/g`. It obeys the same fixed-Hq external-word radius
as the forcing, and the solve costs one shift. The propagator bound is used on the support
half-ball.

## Main definitions

* `Euler.SourceCylinderEquation.normalizedVelocityDerivative`

## Main results

* `Euler.SourceCylinderEquation.normalized_full_velocityDerivative_eq`
* `Euler.SourceCylinderForwardSobolev.coordinate_forward_block_bound`
* `Euler.SourceCylinderForwardSobolev.derivative_forward_block_bound`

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

namespace Euler.SourceCylinderEquation

open Set ContinuousLinearMap Euler.LpCylinderTranslation Euler.LpCylinderPaths
  Euler.LpCylinderRectangular Euler.SourceCylinderTimeBounds Euler.SourceCylinderForwardSobolev
  Euler.ContinuousTimeWeight
open scoped BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (S : Set ℝ^3) (hS : MeasurableSet S) (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Q.field t x v‖ ^ 2)
  (f : C(Icc (0 : ℝ) T, Supported P E S hS)) (a₀ : Supported P U S hS)

/-- The velocity derivative is the physical right side evaluated along the coordinates. -/
private theorem velocityDerivative_eq_physicalRhs :
    velocityDerivative P S hS T hT Q Q₁ c hc hQ f a₀ =
      physicalRhs P S hS Q Q₁ c hc hQ f (coordinates P S hS T hT Q Q₁ c hc hQ f a₀) := rfl

variable (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)

/-- The time derivative `A_t/g` of the normalized velocity, from the equation. -/
def normalizedVelocityDerivative : C(Icc (0 : ℝ) T,Supported P E S hS) :=
  physicalRhs P S hS Q Q₁ c hc hQ f
    (normalizedCoordinates P T hT S hS Q Q₁ c hc hQ g hg f a₀)

/-- With weighted forcing the velocity derivative is the weight times the normalized
velocity derivative. -/
private theorem velocityDerivative_weight_eq :
    velocityDerivative P S hS T hT Q Q₁ c hc hQ (weight g f) a₀ =
      weight g (normalizedVelocityDerivative P S hS T hT Q Q₁ c hc hQ f a₀ g hg) := by
  rw [velocityDerivative_eq_physicalRhs,coordinates_weight_eq]
  exact physicalRhs_weight P S hS Q Q₁ c hc hQ f _ g

/-- Normalizing the weighted velocity derivative recovers the normalized velocity
derivative. -/
theorem normalized_full_velocityDerivative_eq :
    normalize g hg (includePath P S hS
      (velocityDerivative P S hS T hT Q Q₁ c hc hQ (weight g f) a₀)) =
      includePath P S hS (normalizedVelocityDerivative P S hS T hT Q Q₁ c hc hQ f a₀ g hg) := by
  rw [velocityDerivative_weight_eq,include_weight,normalize_weight]

end Euler.SourceCylinderEquation

end

/-! ### Block bounds at one radius -/

noncomputable section

namespace Euler.SourceCylinderForwardSobolev

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderPaths Euler.SourceCylinderForward Euler.SourceCylinderForcing
  Euler.SourceForwardCoefficient Euler.SourceCylinderEquation Euler.SourceCylinderTimeBounds
  Euler.Gevrey Euler.ParameterWordGevrey Euler.LinearDuhamel Euler.LinearFundamentalExistence
  Euler.TimeLpGramGevrey
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]
  {U E ι : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
  (T : ℝ) (hT : 0 ≤ T) (S : Set ℝ^3) (hS : MeasurableSet S)
  (Q Q₁ : SmoothTimeField (Icc (0 : ℝ) T) ℝ^3 (U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x v, c * ‖v‖ ^ 2 ≤ ‖Q.field t x v‖ ^ 2)
  (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
  (f : C(Icc (0 : ℝ) T, Supported P E S hS)) (a₀ : Supported P U S hS)

private local instance : NormedRing (U →L[ℝ] U) := inferInstance
private local instance : NormedRing (ℝ^3 →ᵇ U →L[ℝ] U) := inferInstance

/-- The normalized coordinates have a smooth translation orbit. -/
private theorem normalizedCoordinates_contDiff (hSc : IsCompact S)
    (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (includePath P S hS f)))
    (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate P a (a₀ : CylinderL2 P U))) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (includePath P S hS
      (normalizedCoordinates P T hT S hS Q Q₁ c hc hQ g hg f a₀))) :=
  Euler.LpCylinderRegularForward.source_solution_contDiff P T hT univ MeasurableSet.univ
    (sourceGenerator Q Q₁ c hc hQ) (sourceGenerator_translation_contDiff Q Q₁ c hc hQ)
    S hS hSc isOpen_univ (subset_univ _) g hg (projectedForcing P S hS Q c hc hQ f) a₀
    (projectedForcing_contDiff P S hS Q c hc hQ f hf) ha₀

variable (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (Ω : Set ℝ^3) (hΩ : MeasurableSet Ω) (hSc : IsCompact S) (hΩo : IsOpen Ω) (hsub : S ⊆ Ω)
  (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1 / 2 : ℝ))
  (hg₀ : g ⟨0, le_rfl, hT⟩ = 1)
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (includePath P S hS f)))
  (ha₀ : ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate P a (a₀ : CylinderL2 P U)))
  (C A D Rc C₀ C₁ Ri R : ℝ)
  (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
  (hRi : 2 * gramCost c C₀ 1 * (Rc + 1) ≤ Ri)
  (hbQ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q.field t : ℝ^3 → U →L[ℝ] E) x‖ ≤ C₀ * majorant Rc 0 n)
  (hbQ₁ : ∀ n t x, ‖iteratedFDeriv ℝ n (Q₁.field t : ℝ^3 → U →L[ℝ] E) x‖ ≤ C₁ * majorant Rc 0 n)
  (hRforcing : sobolevCoefficientRadius ι (4 * Ri) ≤ R)
  (hR : 2 * forwardSobolevCost ι q T C A (forcingCost ι q Ri C₀ * D) (18 * Ri * C₀ * C₁) (4 * Ri) *
    (sobolevCoefficientRadius ι (4 * Ri) + 1) ≤ R)
  (hH3 : ∀ t s : Icc (0 : ℝ) T, s ≤ t → ∀ x : ℝ^3, ‖x‖ ≤ (1 / 2 : ℝ) →
    ‖((fundamentalPath (A := ℝ^3 →ᵇ U →L[ℝ] U) T hT
      (sourceGenerator Q Q₁ c hc hQ)).forward t x).comp
      ((fundamentalPath (A := ℝ^3 →ᵇ U →L[ℝ] U) T hT
        (sourceGenerator Q Q₁ c hc hQ)).backward s x)‖ ≤ C * g t / g s)
  (d : ℕ)
  (hforce : ∀ n, block directions q
    (fun a : LiftTangent ↦ pathTranslate P a (includePath P S hS f)) n 0 ≤ D * majorant R d n)
  (hinitial : ∀ n, block directions q
    (fun a : LiftTangent ↦ translate P a (a₀ : CylinderL2 P U)) n 0 ≤ A * majorant R d n)

include hd hΩ hSc hΩo hsub hΩball hg₀ hf ha₀ hC hA hD hRc hC₀ hC₁ hRi hbQ hbQ₁ hRforcing
    hR hH3 hforce hinitial

/-- The normalized coordinates satisfy the factorial block bound `majorant R (d+1)`. -/
private theorem coordinate_forward_block_bound (n : ℕ) :
    block directions q (fun a : LiftTangent ↦ pathTranslate P a (includePath P S hS
      (normalizedCoordinates P T hT S hS Q Q₁ c hc hQ g hg f a₀))) n 0 ≤ majorant R (d+1) n := by
  obtain ⟨hi, -⟩ :=
      Euler.TransverseForwardCoefficientGevrey.inverseRadius_bounds c C₀ Rc Ri hc hRc hRi
  have hcost : 0 ≤ forcingCost ι q Ri C₀ := mul_nonneg (by norm_num)
    (sobolevCoefficientAmplitude_nonneg q (4*Ri) (3*Ri*C₀) (by positivity) (by positivity))
  exact source_forward_block_bound P directions hd q T hT Q Q₁ c hc hQ Ω S hΩ hS hSc hΩo hsub hΩball
    g hg hg₀ (projectedForcing P S hS Q c hc hQ f) a₀
    (projectedForcing_contDiff P S hS Q c hc hQ f hf) ha₀
    C A (forcingCost ι q Ri C₀*D) Rc C₀ C₁ Ri R hC hA (mul_nonneg hcost hD) hRc hC₀ hC₁ hRi
    hbQ hbQ₁ hR hH3 d
    (projectedForcing_block_bound P S hS Q c hc hQ directions hd q f hf Rc C₀ Ri R D
      hRc hC₀ hD hRi hRforcing hbQ d hforce) hinitial n

/-- The time derivative divided by `g` has the block bound `majorant R (d + 1)`, by
`Euler.SourceCylinderEquation.normalized_full_velocityDerivative_eq`. -/
theorem derivative_forward_block_bound (hRone : 1 ≤ R) (n : ℕ) :
    block directions q (fun a : LiftTangent ↦ pathTranslate P a (includePath P S hS
      (normalizedVelocityDerivative P S hS T hT Q Q₁ c hc hQ f a₀ g hg))) n 0 ≤
      physicalCost ι q Ri C₀ C₁ D 1*majorant R (d+1) n := by
  have hub := coordinate_forward_block_bound P T hT S hS Q Q₁ c hc hQ g hg f a₀
    directions hd q Ω hΩ hSc hΩo hsub hΩball hg₀ hf ha₀ C A D Rc C₀ C₁ Ri R
    hC hA hD hRc hC₀ hC₁ hRi hbQ hbQ₁ hRforcing hR hH3 d hforce hinitial
  have hforce' (j : ℕ) : block directions q
      (fun a : LiftTangent ↦ pathTranslate P a (includePath P S hS f)) j 0 ≤ D *
          majorant R (d + 1) j :=
    (hforce j).trans (mul_le_mul_of_nonneg_left
      (majorant_mono_shift R hRone d (d+1) j (by omega)) hD)
  exact physicalRhs_block_bound P S hS Q Q₁ c hc hQ f
    (normalizedCoordinates P T hT S hS Q Q₁ c hc hQ g hg f a₀) directions hd q hf
    (normalizedCoordinates_contDiff P T hT S hS Q Q₁ c hc hQ g hg f a₀ hSc hf ha₀)
    Rc C₀ C₁ Ri R D 1 hRc hC₀ hC₁ hD zero_le_one hRi hRforcing hbQ hbQ₁
    (d+1) hforce' (fun j ↦ by simpa only [one_mul] using hub j) n

end Euler.SourceCylinderForwardSobolev

end

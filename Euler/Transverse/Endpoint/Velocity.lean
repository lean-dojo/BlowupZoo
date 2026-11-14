/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public import Euler.Transverse.Endpoint.Equation.Green
public import Euler.Transverse.Strong.Algebra

/-!
# Continuous velocity of the endpoint solution

The momentum and the Gram inverse define a continuous physical velocity for the endpoint
solution. It represents the variational derivative and is the derivative of the displacement at
every time, with one-sided derivatives at the endpoints. The endpoint map is therefore the
projected terminal velocity, `Λ Y = proj η_t^Y(t0)` in §4.2.

## Main definitions

* `coordinateVelocityPath`: the coordinate velocity `K⁻¹ (p - Qᵀ Q_t ξ)` recovered from the
  momentum `p`.
* `physicalVelocityPath`: the physical velocity `Q_t ξ + Q ξ_t`.

## Main results

* `physicalVelocityPath_ae`: the physical velocity represents the variational derivative.
* `stationary_displacement_hasDerivWithinAt`: it is the derivative of the displacement at every
  time.
* `dirichletToNeumann_eq_terminal_velocity`: the endpoint map is the projected terminal velocity.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 6.2.
-/

public section

noncomputable section


namespace Euler.TransverseEndpointVelocity

open MeasureTheory Set InnerProductSpace ContinuousLinearMap Euler.TimeLp
  Euler.TerminalTimePrimitive Euler.InitialTimePrimitive Euler.VolterraConvolution
  Euler.TransverseGramInverse Euler.TransverseGramPath Euler.TransverseInitialCoordinates
  Euler.TransverseStrongAlgebra Euler.TransverseMomentumRegularity Euler.TransverseEndpointMomentum
  Euler.TransverseEndpointGreen Euler.TransverseEndpointEnergy

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t x, c * ‖x‖ ^ 2 ≤ ‖Q t x‖ ^ 2)
  (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))

/-- The initial coordinates of an L² derivative are continuous. -/
private theorem initialCoordinates_continuous (u : TimeLp T E) :
    Continuous (initialCoordinates T hT Q c hc hQ u) :=
  (extendPath_continuous T hT (frameLeftInversePath T Q c hc hQ)).clm_apply
    (initialRealPrimitive_continuous T u)

/-- The coordinate velocity `K⁻¹(p - Qᵀ Q_t ξ)` recovered from the momentum `p`. -/
@[expose] def coordinateVelocityPath (u : TimeLp T E) (t : ℝ) : U :=
  extendPath T hT (gramInversePath T Q c hc hQ) t
    (momentumPath T hT Q Q₁ H u t -
      extendPath T hT (mixedPath T Q Q₁) t (initialCoordinates T hT Q c hc hQ u t))

/-- The physical velocity `Q_t ξ + Q ξ_t`. -/
@[expose] def physicalVelocityPath (u : TimeLp T E) (t : ℝ) : E :=
  extendPath T hT Q₁ t (initialCoordinates T hT Q c hc hQ u t) +
    extendPath T hT Q t (coordinateVelocityPath T hT Q Q₁ c hc hQ H u t)

/-- The coordinate velocity path is continuous. -/
theorem coordinateVelocityPath_continuous (u : TimeLp T E) :
    Continuous (coordinateVelocityPath T hT Q Q₁ c hc hQ H u) :=
  (extendPath_continuous T hT (gramInversePath T Q c hc hQ)).clm_apply
    ((momentumPath_continuous T hT Q Q₁ H u).sub
      ((extendPath_continuous T hT (mixedPath T Q Q₁)).clm_apply
        (initialCoordinates_continuous T hT Q c hc hQ u)))

/-- The physical velocity path is continuous. -/
theorem physicalVelocityPath_continuous (u : TimeLp T E) :
    Continuous (physicalVelocityPath T hT Q Q₁ c hc hQ H u) :=
  ((extendPath_continuous T hT Q₁).clm_apply
    (initialCoordinates_continuous T hT Q c hc hQ u)).add
      ((extendPath_continuous T hT Q).clm_apply
        (coordinateVelocityPath_continuous T hT Q Q₁ c hc hQ H u))

/-- The physical velocity has momentum `momentumPath` at every time. -/
private theorem physicalVelocityPath_momentum (u : TimeLp T E) (t : ℝ) :
    (extendPath T hT Q t).adjoint (physicalVelocityPath T hT Q Q₁ c hc hQ H u t) =
      momentumPath T hT Q Q₁ H u t := by
  change (Q (projIcc 0 T hT t)).adjoint
    (Q₁ (projIcc 0 T hT t) (initialCoordinates T hT Q c hc hQ u t) +
      Q (projIcc 0 T hT t)
        (gramInverse (Q (projIcc 0 T hT t)) c hc (hQ (projIcc 0 T hT t))
          (momentumPath T hT Q Q₁ H u t -
            (Q (projIcc 0 T hT t)).adjoint
              (Q₁ (projIcc 0 T hT t) (initialCoordinates T hT Q c hc hQ u t))))) = _
  rw [map_add]
  change _ + gram (Q (projIcc 0 T hT t))
    (gramInverse (Q (projIcc 0 T hT t)) c hc (hQ (projIcc 0 T hT t)) _) = _
  rw [gram_gramInverse_apply, add_sub_cancel]

variable (hd : ∀ t : Icc (0 : ℝ) T,
  HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)

include hd in
/-- For a weak solution, the coordinate derivative agrees almost everywhere with the coordinate
velocity path. -/
theorem coordinateVelocityPath_ae (hTpos : 0 < T) (u : TimeLp T E)
    (hweak : ∀ v : TimeLp T U, initialTrace T hT v = 0 →
      ⟪momentum T hT Q u, v⟫_ℝ =
        -⟪initialMomentumForcing T hT Q Q₁ H u, primitiveTimeLp T hT v⟫_ℝ)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = initialRealPrimitive T u t) :
    (initialCoordinateDerivative T hT Q Q₁ c hc hQ u : ℝ → U) =ᵐ[timeMeasure T]
      coordinateVelocityPath T hT Q Q₁ c hc hQ H u := by
  filter_upwards [momentumPath_ae_of_weak T hT Q Q₁ H hTpos u hweak,
    momentum_ae T hT Q u,
    initialCoordinateDerivative_reconstruct_ae T hT Q Q₁ c hc hQ hd u huRange]
    with t hp hpm hu
  have hp' : momentumPath T hT Q Q₁ H u t = (extendPath T hT Q t).adjoint (u t) :=
    hp.symm.trans hpm
  unfold coordinateVelocityPath
  rw [hp']
  exact (gramInverse_adjoint_sub_eq (Q (projIcc 0 T hT t)) (Q₁ (projIcc 0 T hT t))
    c hc (hQ (projIcc 0 T hT t)) (initialCoordinates T hT Q c hc hQ u t)
    (initialCoordinateDerivative T hT Q Q₁ c hc hQ u t) (u t) hu).symm

include hd in
/-- For a weak solution, the physical velocity path represents the variational derivative `u`. -/
theorem physicalVelocityPath_ae (hTpos : 0 < T) (u : TimeLp T E)
    (hweak : ∀ v : TimeLp T U, initialTrace T hT v = 0 →
      ⟪momentum T hT Q u, v⟫_ℝ =
        -⟪initialMomentumForcing T hT Q Q₁ H u, primitiveTimeLp T hT v⟫_ℝ)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = initialRealPrimitive T u t) :
    (u : ℝ → E) =ᵐ[timeMeasure T] physicalVelocityPath T hT Q Q₁ c hc hQ H u := by
  filter_upwards [initialCoordinateDerivative_reconstruct_ae T hT Q Q₁ c hc hQ hd u huRange,
    coordinateVelocityPath_ae T hT Q Q₁ c hc hQ H hd hTpos u hweak huRange] with t hu hv
  rw [hu, hv]
  rfl

/-- A continuous representative of an L² derivative is the derivative of its initial primitive at
every time, with one-sided derivatives at the endpoints. -/
theorem initialPrimitive_hasDerivWithinAt_of_continuous (u : TimeLp T E)
    (f : ℝ → E) (hf : Continuous f) (hu : (u : ℝ → E) =ᵐ[timeMeasure T] f)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (initialRealPrimitive T u) (f t) (Icc (0 : ℝ) T) t := by
  have he : ∀ s ∈ Icc (0 : ℝ) T, initialRealPrimitive T u s = ∫ r in (0 : ℝ)..s, f r :=
    fun _ hs ↦ initialRealPrimitive_eq_integral_of_ae T u f hu hs
  have hd' : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, f r) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  exact hd'.hasDerivWithinAt.congr_of_mem he t.property

include hd in
/-- For a weak solution, the displacement has the physical velocity as derivative at every time. -/
private theorem stationary_displacement_hasDerivWithinAt (hTpos : 0 < T) (u : TimeLp T E)
    (hweak : ∀ v : TimeLp T U, initialTrace T hT v = 0 →
      ⟪momentum T hT Q u, v⟫_ℝ =
        -⟪initialMomentumForcing T hT Q Q₁ H u, primitiveTimeLp T hT v⟫_ℝ)
    (huRange : ∀ t : Icc (0 : ℝ) T, ∃ x : U, Q t x = initialRealPrimitive T u t)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (initialRealPrimitive T u)
      (physicalVelocityPath T hT Q Q₁ c hc hQ H u t) (Icc (0 : ℝ) T) t :=
  initialPrimitive_hasDerivWithinAt_of_continuous T u _
    (physicalVelocityPath_continuous T hT Q Q₁ c hc hQ H u)
    (physicalVelocityPath_ae T hT Q Q₁ c hc hQ H hd hTpos u hweak huRange) t

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

include hd in
/-- The endpoint map is the terminal physical velocity of the stationary path, pulled back by the
terminal trace map `R` of the trial. -/
theorem dirichletToNeumann_eq_terminal_velocity (hTpos : 0 < T)
    (m : Icc (0 : ℝ) T → E) (hm : ∀ t x, ⟪m t, Q t x⟫_ℝ = 0)
    (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ x : U, Q t x = η)
    (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
    (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)
    (L : V →L[ℝ] TimeLp T E) (R : V →L[ℝ] E)
    (hL : ∀ Y t, ⟪m t, initialPrimitive T hT (L Y) t⟫_ℝ = 0)
    (hLT : ∀ Y, initialPrimitive T hT (L Y) ⟨T, hT, le_rfl⟩ = R Y) (Y : V) :
    dirichletToNeumann T hT m H K hK hH hsmall L Y =
      R.adjoint (physicalVelocityPath T hT Q Q₁ c hc hQ H
        (endpointDerivative T hT m H K hK hH hsmall L Y) T) := by
  rw [dirichletToNeumann_eq_terminalMomentum T hT Q Q₁ c hc hQ H hTpos hd
    m hm hRange K hK hH hsmall L R hL hLT]
  apply ext_inner_right ℝ
  intro Z
  have hR : ⟪m ⟨T, hT, le_rfl⟩, R Z⟫_ℝ = 0 := by
    rw [← hLT Z]
    exact hL Z ⟨T, hT, le_rfl⟩
  obtain ⟨z, hz⟩ := hRange ⟨T, hT, le_rfl⟩ (R Z) hR
  have hrec : Q ⟨T, hT, le_rfl⟩ (terminalCoordinates T hT Q c hc hQ R Z) = R Z := by
    change Q ⟨T, hT, le_rfl⟩
      (frameLeftInverse (Q ⟨T, hT, le_rfl⟩) c hc (hQ ⟨T, hT, le_rfl⟩) (R Z)) = R Z
    rw [← hz, frameLeftInverse_apply]
  rw [adjoint_inner_left, adjoint_inner_left, ← momentumPath_terminal T hT Q Q₁ H,
    ← physicalVelocityPath_momentum T hT Q Q₁ c hc hQ H, adjoint_inner_left]
  congr 1
  simpa only [extendPath, projIcc_of_mem hT (show T ∈ Icc (0 : ℝ) T from ⟨hT, le_rfl⟩)] using hrec

include hd in
omit [CompleteSpace V] in
/-- The stationary path has the physical velocity as derivative at every time. -/
theorem endpointDisplacement_hasDerivWithinAt (hTpos : 0 < T)
    (m : Icc (0 : ℝ) T → E) (hm : ∀ t x, ⟪m t, Q t x⟫_ℝ = 0)
    (hRange : ∀ t η, ⟪m t, η⟫_ℝ = 0 → ∃ x : U, Q t x = η)
    (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
    (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2) (L : V →L[ℝ] TimeLp T E)
    (hL : ∀ Y t, ⟪m t, initialPrimitive T hT (L Y) t⟫_ℝ = 0)
    (Y : V) (t : Icc (0 : ℝ) T) :
    let u := endpointDerivative T hT m H K hK hH hsmall L Y
    HasDerivWithinAt (initialRealPrimitive T u)
      (physicalVelocityPath T hT Q Q₁ c hc hQ H u t) (Icc (0 : ℝ) T) t := by
  apply stationary_displacement_hasDerivWithinAt T hT Q Q₁ c hc hQ H hd hTpos
  · exact initialMomentum_weak T hT Q Q₁ H hd m hm _
      (endpointDerivative_weak T hT m H K hK hH hsmall L Y)
  · intro s
    exact hRange s _ (endpointDisplacement_tangent T hT m H K hK hH hsmall L hL Y s)

end Euler.TransverseEndpointVelocity

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Endpoint.Energy

/-!
# Uniqueness of the nonzero-terminal transverse inverse

Two constructions with equal terminal traces and tangent to the moving plane differ by an
element of the zero-endpoint Hilbert space of (3.27). Coercivity of the energy then shows they
agree, so the solution does not depend on the chosen trial.

## Main results

* `sub_mem_transverse_of_terminal`: tangent initial-zero paths with equal terminal values differ
  by a transverse derivative.
* `endpointDerivative_unique`: every weak endpoint solution is `endpointDerivative`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 6.2.
-/

public section

noncomputable section


namespace Euler.TransverseEndpointUniqueness

open MeasureTheory Set InnerProductSpace ContinuousLinearMap Euler.TimeLp Euler.InitialTimePrimitive
  Euler.TransverseVariationalInverse Euler.TransverseEndpointEnergy

variable {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (T : ℝ) (hT : 0 ≤ T) (m : Icc (0 : ℝ) T → E)

/-- Two tangent initial-zero paths with equal terminal values differ by an element of the
zero-endpoint space `transverseDerivatives`. -/
private theorem sub_mem_transverse_of_terminal (u v : TimeLp T E)
    (hu : ∀ t : Icc (0 : ℝ) T, ⟪m t, initialRealPrimitive T u t⟫_ℝ = 0)
    (hv : ∀ t : Icc (0 : ℝ) T, ⟪m t, initialRealPrimitive T v t⟫_ℝ = 0)
    (hterminal : initialRealPrimitive T u T = initialRealPrimitive T v T) :
    u - v ∈ transverseDerivatives T hT m := by
  apply derivative_mem_of_ac T hT m (u - v)
    (fun t ↦ initialRealPrimitive T u t - initialRealPrimitive T v t)
    ((initialRealPrimitive_absolutelyContinuous T u).sub
      (initialRealPrimitive_absolutelyContinuous T v))
  · filter_upwards [initialRealPrimitive_hasDerivAt_ae T u,
      initialRealPrimitive_hasDerivAt_ae T v, Lp.coeFn_sub u v] with t hud hvd hsub
    rw [hsub]
    exact hud.sub hvd
  · simp only [initialRealPrimitive_initial, sub_self]
  · exact sub_eq_zero.mpr hterminal
  · intro t
    rw [inner_sub_right, hu t, hv t, sub_zero]

variable (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))
  (K : ℝ) (hK : 0 ≤ K)
  (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)

/-- A tangent weak solution of the stationary equation with the terminal value of the trial `L Y`
is `endpointDerivative L Y`. -/
theorem endpointDerivative_unique (L : V →L[ℝ] TimeLp T E) (Y : V)
    (hL : ∀ t : Icc (0 : ℝ) T, ⟪m t, initialRealPrimitive T (L Y) t⟫_ℝ = 0)
    (u : TimeLp T E)
    (hu : ∀ t : Icc (0 : ℝ) T, ⟪m t, initialRealPrimitive T u t⟫_ℝ = 0)
    (hterminal : initialRealPrimitive T u T = initialRealPrimitive T (L Y) T)
    (hweak : ∀ v : transverseDerivatives T hT m,
      ⟪u, (v : TimeLp T E)⟫_ℝ -
        ⟪timeMultiplier T hT H (initialPrimitiveTimeLp T hT u),
          transversePrimitive T hT m v⟫_ℝ = 0) :
    u = endpointDerivative T hT m H K hK hH hsmall L Y := by
  let w := endpointDerivative T hT m H K hK hH hsmall L Y
  have huw : u - w ∈ transverseDerivatives T hT m := by
    have h₁ := sub_mem_transverse_of_terminal T hT m u (L Y) hu hL hterminal
    have h₂ := endpointDerivative_sub_mem T hT m H K hK hH hsmall L Y
    have hh := (transverseDerivatives T hT m).sub_mem h₁ h₂
    have he : (u - L Y) - (w - L Y) = u - w := by abel
    exact he ▸ hh
  let d : transverseDerivatives T hT m := ⟨u - w, huw⟩
  have hdu : ⟪energyOperator T hT H u, (d : TimeLp T E)⟫_ℝ = 0 := by
    rw [energyOperator_inner, initialPrimitiveTimeLp_transverse T hT m d]
    exact hweak d
  have hdw : ⟪energyOperator T hT H w, (d : TimeLp T E)⟫_ℝ = 0 := by
    rw [energyOperator_inner, initialPrimitiveTimeLp_transverse T hT m d]
    exact endpointDerivative_weak T hT m H K hK hH hsmall L Y d
  have hz : ⟪energyOperator T hT H (u - w), u - w⟫_ℝ = 0 := by
    change ⟪energyOperator T hT H (u - w), (d : TimeLp T E)⟫_ℝ = 0
    rw [map_sub, inner_sub_left, hdu, hdw, sub_zero]
  have hc := energyOperator_coercive T hT H K hK hH hsmall (u - w)
  rw [hz] at hc
  have hn : ‖u - w‖ = 0 := by nlinarith only [hc, norm_nonneg (u - w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end Euler.TransverseEndpointUniqueness

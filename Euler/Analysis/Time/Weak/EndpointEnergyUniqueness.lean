/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Primitive.Continuous
import Euler.Analysis.Time.H1.WeakPairing
import Euler.Transverse.Endpoint.Energy

/-!
# Uniqueness from short-time energy coercivity

Let `p` vanish at both endpoints of `[0, T]`, with `p' = u` and `u' = q`, and let `⟨q + H p, p⟩ = 0`
with `⟨H x, x⟩ ≤ K ‖x‖²`. If `K T²/2 ≤ 1/2`, then `p = 0` and `u = 0`. The residual needs only to be
orthogonal to the displacement, as for a constrained frame equation. No inverse or uniqueness
statement is assumed.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.TimeEndpointEnergyUniqueness

open Set MeasureTheory InnerProductSpace Euler.TimeLp Euler.VolterraConvolution
  Euler.InitialTimePrimitive Euler.TerminalTimePrimitive Euler.TimeContinuousPrimitive
  Euler.TimeH1WeakPairing Euler.TransverseEndpointEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A zero-endpoint path satisfying the energy identity on a short interval vanishes, together
with its derivative. -/
theorem zero_of_energy_equation (T : ℝ) (hTpos : 0 < T)
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (K : ℝ) (hK : 0 ≤ K)
    (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
    (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)
    (p u q : C(Icc (0 : ℝ) T, E))
    (hp : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hTpos.le p) (u t) (Icc (0 : ℝ) T) t)
    (hu : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hTpos.le u) (q t) (Icc (0 : ℝ) T) t)
    (hzero : p ⟨0, le_rfl, hTpos.le⟩ = 0) (hterminal : p ⟨T, hTpos.le, le_rfl⟩ = 0)
    (heq : ∀ t, ⟪q t + H t (p t), p t⟫_ℝ = 0) : p = 0 ∧ u = 0 := by
  have hT : 0 ≤ T := hTpos.le
  let pu := pathLp T hT u
  let pp := pathLp T hT p
  let pq := pathLp T hT q
  have htrace : initialTrace T hT pu = 0 :=
    initialTrace_eq_zero T hT p u hp hzero hterminal
  have hprimitive : primitiveTimeLp T hT pu = pp :=
    primitiveTimeLp_eq_pathLp T hT p u hp hzero hterminal
  have hinitial : initialPrimitiveTimeLp T hT pu = pp := by
    change pathLp T hT (initialPrimitive T hT pu) = pp
    rw [primitive_eq_path T hT p u hp hzero]
  have hparts : ⟪pu, pu⟫_ℝ = -⟪pq, pp⟫_ℝ := by
    have hh := pathLp_inner_zero_trace T hT u q hu pu htrace
    rw [hprimitive] at hh
    exact hh
  have horth : ⟪pq + timeMultiplier T hT H pp, pp⟫_ℝ = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_add pq (timeMultiplier T hT H pp),
      pathLp_ae T hT p, pathLp_ae T hT q, timeMultiplier_ae T hT H pp]
      with t hadd hpt hqt hHt
    change ⟪(pq + timeMultiplier T hT H pp) t, pp t⟫_ℝ = 0
    rw [hadd, Pi.add_apply, hHt]
    change ⟪pathLp T hT q t + extendPath T hT H t (pathLp T hT p t),
      pathLp T hT p t⟫_ℝ = 0
    rw [hpt, hqt]
    exact heq (projIcc 0 T hT t)
  have henergy : ⟪energyOperator T hT H pu, pu⟫_ℝ = 0 := by
    rw [energyOperator_inner, hinitial, hparts]
    rw [inner_add_left] at horth
    linarith only [horth]
  have hnorm := energyOperator_coercive T hT H K hK hH hsmall pu
  rw [henergy] at hnorm
  have hpu : pu = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg pu]
  have hpzero : p = 0 := by
    rw [← primitive_eq_path T hT p u hp hzero]
    change initialPrimitive T hT pu = 0
    rw [hpu, map_zero]
  refine ⟨hpzero, ?_⟩
  apply pathLp_injective T hT hTpos
  change pu = pathLp T hT 0
  rw [hpu]
  exact ((pathLpOperator T hT).map_zero).symm

end Euler.TimeEndpointEnergyUniqueness

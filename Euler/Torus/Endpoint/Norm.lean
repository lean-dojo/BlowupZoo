/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointNorm.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.Energy
public import Euler.Torus.Endpoint.TerminalPoincare
public import Mathlib.Tactic.Linarith

/-!
# The label velocity is controlled by the derivative of the displacement

At one label, the velocity `v` of a displacement `z` is bounded in `L²(0, T)` by the derivative
`M F z + F v` of `ξ = F z`. `TorusEuler.integral_endpointLabelVelocity_norm_sq_le` gives
`∫₀ᵀ ‖v‖² ≤ D² (1 + L)² ∫₀ᵀ ‖M F z + F v‖²` when `T ≤ 1`, `F' = M F` for a continuous `M` with
`‖M‖ ≤ L`, a left inverse of `F` has norm at most `D`, `v` is continuous and `z(T) = 0`.
`Euler.Torus.Endpoint.Coercivity` uses it for its lower bound in `v`.

## Motivation

Lemma 4.1 of the paper bounds the form of the endpoint problem from below by `½ ∫ |ξₜ|² dt`,
where `ξ = DₐX z` is the displacement of the particle paths. The inverse of Appendix A needs a
lower bound in terms of the label velocity `zₜ` instead. The link is the estimate (4.6) of
Subsection 4.1: `∫ |zₜ|² dt ≤ D₋² (1 + ‖M‖∞)² ∫ |ξₜ|² dt`. How is the label velocity bounded by
the time derivative of the displacement? This module proves (4.6) at one label. With Lemma 4.1
it gives the coercivity constant `1 / (2 D₋² (1 + ‖M‖∞)²)` in the proof of Theorem 4.2.

## The idea

By (4.4), `zₜ = (DₐX)⁻¹ (ξₜ − M ξ)`. So at each time `|zₜ| ≤ D (|ξₜ| + L |ξ|)`, where `D` bounds
the inverse deformation and `L` the velocity gradient, and therefore
`|zₜ|² ≤ D² (1 + L) (|ξₜ|² + L |ξ|²)`. The displacement vanishes at the final time, so the
Poincaré inequality (4.5) gives `∫ |ξ|² ≤ (T²/2) ∫ |ξₜ|² ≤ ∫ |ξₜ|²` for `T ≤ 1`. Integrating the
pointwise bound gives the factor `D² (1 + L)²`.

## Main results

* **lemma** `TorusEuler.integral_endpointVelocity_norm_sq_le`: let `0 ≤ T ≤ 1` and `D, L ≥ 0`. Let
  `ξ` be a path in a Banach space with a continuous derivative `ξₜ` on `[0, T]` and `ξ(T) = 0`,
  let `G`, `M` be curves of bounded operators with `‖G‖ ≤ D` and `‖M‖ ≤ L` on `[0, T]`, and let
  `v = G (ξₜ − M ξ)` be continuous. Then `∫₀ᵀ |v|² ≤ D² (1 + L)² ∫₀ᵀ |ξₜ|²`.
* **lemma** `TorusEuler.integral_endpointLabelVelocity_norm_sq_le`: the same for `ξ = F z`, when
  `F` satisfies `∂ₜF = M F`, `G F = 1`, `z` has the continuous derivative `v` and `z(T) = 0`. Then
  `∫₀ᵀ |v|² ≤ D² (1 + L)² ∫₀ᵀ |M F z + F v|²`. This is (4.6) for paths with a continuous
  derivative.

## Relations

The Poincaré inequality is `TorusEuler.terminal_poincare_integral`
(`Euler.Torus.Endpoint.TerminalPoincare`). The derivative of the displacement is
`TorusEuler.endpointDisplacementDerivative`, with `TorusEuler.hasDerivWithinAt_endpointDisplacement`
(`Euler.Torus.Endpoint.Energy`). The second lemma is a corollary of the first. It is used by
`TorusEuler.endpointLabelEnergy_coercive_velocity`, which turns the lower bound in `ξₜ` into the
lower bound in `zₜ`.

## What stays open

The statements are for paths with a continuous derivative at one label. The extension to all
velocities in `L²(0, T)` with integral zero is in `Euler.Torus.Endpoint.L2Coercivity`, for the
coercivity itself. Only the end condition at the time `T` is used here.
-/

@[expose] public section

open MeasureTheory Set

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

section NormedSpace

variable [NormedSpace ℝ E]

/-- The squared velocity estimate in (4.6) for a displacement that vanishes at the
terminal time. The constants bound the inverse deformation and the velocity gradient.

Let `0 ≤ T ≤ 1` and `D, L ≥ 0`. Let `ξ` be a path in a Banach space with `ξ T = 0` whose
derivative `dξ` on `[0, T]` is continuous, let `G` and `M` be curves of bounded operators with
`‖G t‖ ≤ D` and `‖M t‖ ≤ L` on `[0, T]`, and let `v` be continuous on `[0, T]` with
`v t = G t (dξ t − M t (ξ t))`. Then `∫₀ᵀ ‖v‖² ≤ D² (1 + L)² ∫₀ᵀ ‖dξ‖²`. Here `G` stands for the
inverse of `DₐX` and `v` for the label velocity `zₜ`. `integral_endpointLabelVelocity_norm_sq_le`
is the case `ξ = F z`. The proof bounds `‖v‖²` by `D² (1 + L) (‖dξ‖² + L ‖ξ‖²)` at each time and
uses the Poincaré inequality `terminal_poincare_integral` for `ξ`. -/
theorem integral_endpointVelocity_norm_sq_le
    {T D L : ℝ} {G M : ℝ → E →L[ℝ] E} {ξ dξ v : ℝ → E}
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hξT : ξ T = 0) (hdξ : ContinuousOn dξ (Icc 0 T))
    (hv : ContinuousOn v (Icc 0 T))
    (hξ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ξ (dξ t) (Icc 0 T) t)
    (hG : ∀ t ∈ Icc 0 T, ‖G t‖ ≤ D)
    (hM : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ L)
    (hvelocity : ∀ t ∈ Icc 0 T, v t = G t (dξ t - M t (ξ t))) :
    (∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2) ≤
      D ^ 2 * (1 + L) ^ 2 * (∫ t in (0 : ℝ)..T, ‖dξ t‖ ^ 2) := by
  have hpointwise (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖v t‖ ^ 2 ≤ (D ^ 2 * (1 + L)) * (‖dξ t‖ ^ 2 + L * ‖ξ t‖ ^ 2) := by
    -- the bound at one time, from `v = G (dξ − M ξ)`
    have hnormM : ‖M t (ξ t)‖ ≤ L * ‖ξ t‖ :=
      ((M t).le_opNorm (ξ t)).trans (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))
    have hnorm : ‖v t‖ ≤ D * (‖dξ t‖ + L * ‖ξ t‖) := by
      rw [hvelocity t ht]
      calc
        ‖G t (dξ t - M t (ξ t))‖ ≤ ‖G t‖ * ‖dξ t - M t (ξ t)‖ := (G t).le_opNorm _
        _ ≤ D * ‖dξ t - M t (ξ t)‖ :=
          mul_le_mul_of_nonneg_right (hG t ht) (norm_nonneg _)
        _ ≤ D * (‖dξ t‖ + L * ‖ξ t‖) := mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add_right hnormM _)) hD
    have hsq : (‖dξ t‖ + L * ‖ξ t‖) ^ 2 ≤ (1 + L) * (‖dξ t‖ ^ 2 + L * ‖ξ t‖ ^ 2) := by
      nlinarith only [mul_nonneg hL (sq_nonneg (‖dξ t‖ - ‖ξ t‖))]
    calc
      ‖v t‖ ^ 2 ≤ (D * (‖dξ t‖ + L * ‖ξ t‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = D ^ 2 * (‖dξ t‖ + L * ‖ξ t‖) ^ 2 := mul_pow _ _ _
      _ ≤ (D ^ 2 * (1 + L)) * (‖dξ t‖ ^ 2 + L * ‖ξ t‖ ^ 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsq (sq_nonneg D)
  have cξ : ContinuousOn ξ (Icc 0 T) := fun t ht => (hξ t ht).continuousWithinAt
  have iξ : IntervalIntegrable (fun t => ‖ξ t‖ ^ 2) volume 0 T :=
    (cξ.norm.pow 2).intervalIntegrable_of_Icc hT
  have idξ : IntervalIntegrable (fun t => ‖dξ t‖ ^ 2) volume 0 T :=
    (hdξ.norm.pow 2).intervalIntegrable_of_Icc hT
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, ‖dξ t‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hT (fun t => sq_nonneg ‖dξ t‖)
  have hcoef : T ^ 2 / 2 ≤ 1 := by
    nlinarith [mul_nonneg hT (sub_nonneg.mpr hT1)]
  -- the Poincaré inequality for the displacement, which vanishes at `T`
  have hξsq : (∫ t in (0 : ℝ)..T, ‖ξ t‖ ^ 2) ≤ ∫ t in (0 : ℝ)..T, ‖dξ t‖ ^ 2 :=
    (terminal_poincare_integral hT hξT hdξ hξ).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef hnonneg)
  -- integrate the bound at each time
  calc
    (∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2) ≤
        ∫ t in (0 : ℝ)..T, (D ^ 2 * (1 + L)) * (‖dξ t‖ ^ 2 + L * ‖ξ t‖ ^ 2) :=
      intervalIntegral.integral_mono_on hT ((hv.norm.pow 2).intervalIntegrable_of_Icc hT)
        ((idξ.add (iξ.const_mul L)).const_mul _) hpointwise
    _ = (D ^ 2 * (1 + L)) *
        ((∫ t in (0 : ℝ)..T, ‖dξ t‖ ^ 2) + L * (∫ t in (0 : ℝ)..T, ‖ξ t‖ ^ 2)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add idξ (iξ.const_mul L),
        intervalIntegral.integral_const_mul]
    _ ≤ (D ^ 2 * (1 + L)) * ((∫ t in (0 : ℝ)..T, ‖dξ t‖ ^ 2) +
        L * (∫ t in (0 : ℝ)..T, ‖dξ t‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hξsq hL) _)
        (mul_nonneg (sq_nonneg D) (add_nonneg zero_le_one hL))
    _ = _ := by ring

end NormedSpace

/-- The one-label `C¹` version of (4.6), using the displacement derivative from (4.4).

Let `0 ≤ T ≤ 1` and `D, L ≥ 0`. Let `F`, `G`, `M` be curves of bounded operators on a real Hilbert
space such that on `[0, T]`: `F` has the derivative `M F`, `M` is continuous, `G F = 1`,
`‖G‖ ≤ D` and `‖M‖ ≤ L`. Let `z` be a path with `z T = 0` whose derivative `v` on `[0, T]` is
continuous. Then `∫₀ᵀ ‖v‖² ≤ D² (1 + L)² ∫₀ᵀ ‖M F z + F v‖²`, and `M F z + F v` is the derivative
of the displacement `ξ = F z`. This is (4.6) of the paper for a displacement with a continuous
derivative; `endpointLabelEnergy_coercive_velocity` uses it to pass from `ξₜ` to `zₜ` in the
coercivity. It is `integral_endpointVelocity_norm_sq_le` for `ξ = F z`. -/
theorem integral_endpointLabelVelocity_norm_sq_le [InnerProductSpace ℝ E]
    {T D L : ℝ} {F G M : ℝ → E →L[ℝ] E} {z v : ℝ → E}
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hF : ∀ t ∈ Icc 0 T, HasDerivWithinAt F ((M t).comp (F t)) (Icc 0 T) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (v t) (Icc 0 T) t)
    (cM : ContinuousOn M (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T)) (hzT : z T = 0)
    (hGF : ∀ t ∈ Icc 0 T, (G t).comp (F t) = ContinuousLinearMap.id ℝ E)
    (hG : ∀ t ∈ Icc 0 T, ‖G t‖ ≤ D)
    (hM : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ L) :
    (∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2) ≤ D ^ 2 * (1 + L) ^ 2 *
      (∫ t in (0 : ℝ)..T, ‖endpointDisplacementDerivative (F t) (M t) (z t) (v t)‖ ^ 2) := by
  let ξ := fun t => F t (z t)
  let dξ := fun t => endpointDisplacementDerivative (F t) (M t) (z t) (v t)
  have cF : ContinuousOn F (Icc 0 T) := fun t ht => (hF t ht).continuousWithinAt
  have cz : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht).continuousWithinAt
  have cdξ : ContinuousOn dξ (Icc 0 T) := (cM.clm_apply (cF.clm_apply cz)).add (cF.clm_apply hv)
  have hξ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ξ (dξ t) (Icc 0 T) t :=
    fun t ht => hasDerivWithinAt_endpointDisplacement (hF t ht) (hz t ht)
  refine integral_endpointVelocity_norm_sq_le hT hT1 hD hL
    (by simp [ξ, hzT]) cdξ hv hξ hG hM ?_
  intro t ht
  have hinv := DFunLike.congr_fun (hGF t ht) (v t)
  simpa only [ξ, dξ, endpointDisplacementDerivative, add_sub_cancel_left,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hinv.symm

end TorusEuler

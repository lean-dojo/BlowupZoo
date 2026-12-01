/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointCoercivity.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.Energy
public import Euler.Torus.Endpoint.Norm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Coercivity of the endpoint energy at one label (Lemma 4.1 for smooth paths)

At one label, the endpoint energy of a displacement `z` with `z(0) = z(T) = 0` and continuous
velocity `v` controls `∫₀ᵀ ‖v‖²`. `TorusEuler.endpointLabelEnergy_coercive_velocity` gives the
constant `1 / (2 D² (1 + L)²)` when `T ≤ 1`, the operators `F`, `M` of the energy satisfy `F' = M F`
and `‖M‖ ≤ L`, a left inverse of `F` has norm at most `D ≥ 1`, and `⟨-(M' + M²) x, x⟩ ≤ ‖x‖²`.
`Euler.Torus.Endpoint.L2Coercivity` extends it to velocities in `L²` of time.

## Motivation

Why can the endpoint problem of Section 4 of the paper be solved with a bound that does not see
the growth of the flow? Because the quadratic form `∫₀ᵀ (K z_t·z_t + Ω z_t·z) dt` of a label
displacement `z` with `z(0) = z(T) = 0` controls `∫₀ᵀ |z_t|² dt`. This module proves it at one
label, for paths with a continuous derivative: the estimate (4.8) of Lemma 4.1, and the constant
`1 / (2 D² (1 + L)²)` with which the proof of Theorem 4.2 applies Theorem A.1. Theorem 4.2
produces the mean correction at every level of every step of the construction.

## The idea

Let `F` stand for the label gradient `D_a X` of the flow at the label, with `F' = M F`, and write
`ξ = F z` for the displacement. By the identity (4.7) the form equals `∫ (|ξ_t|² - H ξ·ξ) dt` with
`H = -(M_t + M²)`. If `H ≤ Id` as a quadratic form, then `∫ H ξ·ξ ≤ ∫ |ξ|²`. Since `ξ(T) = 0`,
the Poincaré inequality (4.5) gives `∫ |ξ|² ≤ (T²/2) ∫ |ξ_t|²`. So the form is at least
`(1 - T²/2) ∫ |ξ_t|²`, and this is at least `(1/2) ∫ |ξ_t|²` when `T ≤ 1`. Only a bound from above
for `H` is used, and `H` need not be symmetric. To return to `z`, write
`z_t = F⁻¹ (ξ_t - M ξ)`: a bound `D` for `F⁻¹` and a bound `L` for `M` give
`∫ |z_t|² ≤ D² (1 + L)² ∫ |ξ_t|²`, which is (4.6).

## Main results

* **lemma** `TorusEuler.endpointDisplacementEnergy_coercive`: let `T ≥ 0`, let `ξ` be a path in
  a real Hilbert space with a continuous derivative on `[0, T]` and `ξ(T) = 0`, and let `H` be a
  continuous curve of bounded operators with `⟨H(t) x, x⟩ ≤ ‖x‖²` on `[0, T]`. Then
  `(1 - T²/2) ∫₀ᵀ ‖ξ_t‖² ≤ ∫₀ᵀ (‖ξ_t‖² - ⟨H ξ, ξ⟩)`.
* **lemma** `TorusEuler.endpointLabelEnergy_coercive`: the estimate (4.8) at one label. Let
  `0 ≤ T ≤ 1`, let `F`, `M` be curves of operators with `F' = M F` and `M' = M_t` on `[0, T]`,
  `M_t` continuous, and let `z` have a continuous derivative `v` with `z(0) = z(T) = 0`. If
  `⟨H x, x⟩ ≤ ‖x‖²` for `H = -(M_t + M²)`, then `(1/2) ∫₀ᵀ ‖ξ_t‖² ≤ ∫₀ᵀ (K v·v + Ω v·z)`,
  where `ξ = F z`, `K = Fᵀ F` and `Ω = Fᵀ (Mᵀ - M) F`.
* **lemma** `TorusEuler.endpointLabelEnergy_coercive_velocity`: under the same hypotheses, if
  `G(t) F(t) = 1`, `‖G(t)‖ ≤ D` with `D ≥ 1`, and `‖M(t)‖ ≤ L`, then
  `(1 / (2 D² (1 + L)²)) ∫₀ᵀ ‖v‖² ≤ ∫₀ᵀ (K v·v + Ω v·z)`.

## Relations

The module uses the Poincaré inequality `TorusEuler.terminal_poincare_integral`
(`Euler.Torus.Endpoint.TerminalPoincare`), the identity (4.7)
`TorusEuler.integral_endpointLabelEnergy_eq` (`Euler.Torus.Endpoint.Energy`) and the comparison
(4.6) `TorusEuler.integral_endpointLabelVelocity_norm_sq_le` (`Euler.Torus.Endpoint.Norm`).
`endpointLabelEnergy_coercive` is `endpointDisplacementEnergy_coercive` for `ξ = F z` together
with (4.7), and `endpointLabelEnergy_coercive_velocity` is its corollary by (4.6).
`TorusEuler.paper_mean_hardy` (`Euler.Torus.Paper.MeanStatements`), the statement of Lemma 4.1,
extends `endpointLabelEnergy_coercive` by density to every displacement with a square integrable
derivative. `TorusEuler.endpointL2Energy_coercive` (`Euler.Torus.Endpoint.L2Coercivity`) extends
`endpointLabelEnergy_coercive_velocity` in the same way.

## What stays open

The statements are about one label and about paths with a continuous derivative, in any real
Hilbert space. The passage to velocities in `L²` of time is made in
`Euler.Torus.Endpoint.L2Coercivity`, and the form for the path operator at every label of the
torus in `Euler.Torus.Endpoint.MixedConcreteOperator`. The bound `H ≤ Id` is a hypothesis. For a
parent of the construction it follows from the identity (4.3),
`TorusEuler.endpointHessian_eq_pressureHessian_sub_residualGradient`
(`Euler.Torus.Endpoint.ResidualGradient`), and from the bound for the pressure Hessian and the
gradient of the residual that the induction maintains.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The quadratic-form upper bound and terminal Poincaré give Lemma 4.1 in displacement
coordinates, with the sharper factor before using `T ≤ 1`. Precisely: let `T ≥ 0`, let `ξ` have
the continuous derivative `dξ` on `[0, T]` with `ξ T = 0`, and let `H` be a continuous curve of
operators with `⟪H t x, x⟫ ≤ ‖x‖ ^ 2` on `[0, T]`. Then
`(1 - T ^ 2 / 2) ∫₀ᵀ ‖dξ‖² ≤ ∫₀ᵀ (‖dξ‖² - ⟪H ξ, ξ⟫)`. No condition at time zero is needed, and
`H` need not be symmetric. `endpointLabelEnergy_coercive` applies it to `ξ = F z`. The proof
bounds `∫ ⟪H ξ, ξ⟫` by `∫ ‖ξ‖²` and this by `(T ^ 2 / 2) ∫ ‖dξ‖²` with
`terminal_poincare_integral`. -/
theorem endpointDisplacementEnergy_coercive
    {T : ℝ} {H : ℝ → E →L[ℝ] E} {ξ dξ : ℝ → E}
    (hT : 0 ≤ T) (hξT : ξ T = 0)
    (hdξ : ContinuousOn dξ (Icc 0 T))
    (hξ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ξ (dξ t) (Icc 0 T) t)
    (hH : ContinuousOn H (Icc 0 T))
    (hupper : ∀ t ∈ Icc 0 T, ∀ x : E, ⟪H t x, x⟫_ℝ ≤ ‖x‖ ^ 2) :
    (1 - T ^ 2 / 2) * (∫ t in (0 : ℝ)..T, ‖dξ t‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..T, ‖dξ t‖ ^ 2 - ⟪H t (ξ t), ξ t⟫_ℝ := by
  have cξ : ContinuousOn ξ (Icc 0 T) := fun t ht => (hξ t ht).continuousWithinAt
  rw [← uIcc_of_le hT] at cξ hdξ hH
  have iH : IntervalIntegrable (fun t => ⟪H t (ξ t), ξ t⟫_ℝ) volume 0 T :=
    ((hH.clm_apply cξ).inner cξ).intervalIntegrable
  have idξ : IntervalIntegrable (fun t => ‖dξ t‖ ^ 2) volume 0 T :=
    (hdξ.norm.pow 2).intervalIntegrable
  have iξ : IntervalIntegrable (fun t => ‖ξ t‖ ^ 2) volume 0 T :=
    (cξ.norm.pow 2).intervalIntegrable
  have ibound := intervalIntegral.integral_mono_on hT iH iξ (fun t ht => hupper t ht (ξ t))
  have hp := terminal_poincare_integral hT hξT (by rwa [uIcc_of_le hT] at hdξ) hξ
  rw [intervalIntegral.integral_sub idξ iH, sub_mul, one_mul]
  exact sub_le_sub_left (ibound.trans hp) _

/-- The one-label `C¹` version of the estimate (4.8) in Lemma 4.1. Let `0 ≤ T ≤ 1`. Let `F`, `M`
be curves of operators on a real Hilbert space with `F' = M F` and `M' = Mt` on `[0, T]`, `Mt`
continuous, and let `z` have the continuous derivative `v` with `z 0 = z T = 0`. If the operator
`endpointHessian (M t) (Mt t)`, which is `-(Mt + M²)`, satisfies `⟪H x, x⟫ ≤ ‖x‖ ^ 2` on `[0, T]`,
then one half of `∫₀ᵀ ‖ξ_t‖²`, for the displacement `ξ = F z`, is at most the integral of
`endpointLabelEnergy`, the form `K v·v + Ω v·z` of the paper. `Euler.Torus.Paper.MeanStatements`
extends this by density to Lemma 4.1 (`paper_mean_hardy`). The proof rewrites the form with the
identity (4.7), `integral_endpointLabelEnergy_eq`, applies
`endpointDisplacementEnergy_coercive`, and uses `1/2 ≤ 1 - T²/2`. -/
theorem endpointLabelEnergy_coercive {T : ℝ} {F M Mt : ℝ → E →L[ℝ] E} {z v : ℝ → E}
    (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (hF : ∀ t ∈ Icc 0 T, HasDerivWithinAt F ((M t).comp (F t)) (Icc 0 T) t)
    (hM : ∀ t ∈ Icc 0 T, HasDerivWithinAt M (Mt t) (Icc 0 T) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (v t) (Icc 0 T) t)
    (hMt : ContinuousOn Mt (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hz0 : z 0 = 0) (hzT : z T = 0)
    (hupper : ∀ t ∈ Icc 0 T, ∀ x : E, ⟪endpointHessian (M t) (Mt t) x, x⟫_ℝ ≤ ‖x‖ ^ 2) :
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖endpointDisplacementDerivative (F t) (M t) (z t) (v t)‖ ^ 2)
      ≤ ∫ t in (0 : ℝ)..T, endpointLabelEnergy (F t) (M t) (z t) (v t) := by
  let ξ := fun t => F t (z t)
  let dξ := fun t => endpointDisplacementDerivative (F t) (M t) (z t) (v t)
  have cF : ContinuousOn F (Icc 0 T) := fun t ht => (hF t ht).continuousWithinAt
  have cM : ContinuousOn M (Icc 0 T) := fun t ht => (hM t ht).continuousWithinAt
  have cz : ContinuousOn z (Icc 0 T) := fun t ht => (hz t ht).continuousWithinAt
  have cdξ : ContinuousOn dξ (Icc 0 T) := (cM.clm_apply (cF.clm_apply cz)).add (cF.clm_apply hv)
  have cH : ContinuousOn (fun t => endpointHessian (M t) (Mt t)) (Icc 0 T) :=
    (hMt.add (cM.clm_comp cM)).neg
  have hξ : ∀ t ∈ Icc 0 T, HasDerivWithinAt ξ (dξ t) (Icc 0 T) t :=
    fun t ht => hasDerivWithinAt_endpointDisplacement (hF t ht) (hz t ht)
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, ‖dξ t‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hT (fun t => sq_nonneg ‖dξ t‖)
  have hcoef : (1 / 2 : ℝ) ≤ 1 - T ^ 2 / 2 := by
    nlinarith [mul_nonneg hT (sub_nonneg.mpr hT1)]
  calc
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖dξ t‖ ^ 2)
        ≤ (1 - T ^ 2 / 2) * (∫ t in (0 : ℝ)..T, ‖dξ t‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hcoef hnonneg
    _ ≤ ∫ t in (0 : ℝ)..T, ‖dξ t‖ ^ 2 - ⟪endpointHessian (M t) (Mt t) (ξ t), ξ t⟫_ℝ :=
      endpointDisplacementEnergy_coercive hT (by simp [ξ, hzT]) cdξ hξ cH hupper
    _ = ∫ t in (0 : ℝ)..T, endpointLabelEnergy (F t) (M t) (z t) (v t) :=
      (integral_endpointLabelEnergy_eq hT hF hM hz hMt hv hz0 hzT).symm

/-- The one-label coercivity constant used at the start of Theorem 4.2, for continuously
differentiable displacement paths. Under the hypotheses of `endpointLabelEnergy_coercive`, let
`G t` be a left inverse of `F t` with `‖G t‖ ≤ D`, `D ≥ 1`, and let `‖M t‖ ≤ L` on `[0, T]`. Then
`(1 / (2 D² (1 + L)²)) ∫₀ᵀ ‖v‖²` is at most the integral of `endpointLabelEnergy`. This is the
coercivity constant `μ` with which the proof of Theorem 4.2 applies Theorem A.1, with `D` for the
bound `D₋` of the inverse of the label gradient and `L` for the bound of `M`;
`Euler.Torus.Endpoint.L2Coercivity` extends it to all velocities in `L²` with time integral
zero. The proof combines `endpointLabelEnergy_coercive` with the comparison (4.6),
`integral_endpointLabelVelocity_norm_sq_le`. -/
theorem endpointLabelEnergy_coercive_velocity {T D L : ℝ}
    {F G M Mt : ℝ → E →L[ℝ] E} {z v : ℝ → E}
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (hD : 1 ≤ D) (hL : 0 ≤ L)
    (hF : ∀ t ∈ Icc 0 T, HasDerivWithinAt F ((M t).comp (F t)) (Icc 0 T) t)
    (hM : ∀ t ∈ Icc 0 T, HasDerivWithinAt M (Mt t) (Icc 0 T) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (v t) (Icc 0 T) t)
    (hMt : ContinuousOn Mt (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hz0 : z 0 = 0) (hzT : z T = 0)
    (hGF : ∀ t ∈ Icc 0 T, (G t).comp (F t) = ContinuousLinearMap.id ℝ E)
    (hGbound : ∀ t ∈ Icc 0 T, ‖G t‖ ≤ D) (hMbound : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ L)
    (hupper : ∀ t ∈ Icc 0 T, ∀ x : E, ⟪endpointHessian (M t) (Mt t) x, x⟫_ℝ ≤ ‖x‖ ^ 2) :
    (1 / (2 * D ^ 2 * (1 + L) ^ 2)) * (∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..T, endpointLabelEnergy (F t) (M t) (z t) (v t) := by
  let dξ := fun t => endpointDisplacementDerivative (F t) (M t) (z t) (v t)
  have cM : ContinuousOn M (Icc 0 T) := fun t ht => (hM t ht).continuousWithinAt
  have hnorm := integral_endpointLabelVelocity_norm_sq_le hT hT1 (zero_le_one.trans hD) hL
    hF hz cM hv hzT hGF hGbound hMbound
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hdenom : 0 < 2 * D ^ 2 * (1 + L) ^ 2 := by positivity
  have hscaled : (1 / (2 * D ^ 2 * (1 + L) ^ 2)) * (∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖dξ t‖ ^ 2) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hdenom]
    calc
      (∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2) ≤
          D ^ 2 * (1 + L) ^ 2 * (∫ t in (0 : ℝ)..T, ‖dξ t‖ ^ 2) := hnorm
      _ = _ := by ring
  exact hscaled.trans (endpointLabelEnergy_coercive hT hT1 hF hM hz hMt hv hz0 hzT hupper)

end TorusEuler

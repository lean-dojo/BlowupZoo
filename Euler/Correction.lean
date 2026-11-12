/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.Weights
public import Euler.Correction.Drift.GevreyInviscidEnergyCompactness
import Euler.Correction.Limit.Equation
import Euler.Correction.Inviscid.SobolevEvolution

/-!
# The correction: §3.6 and Lemma 3.3

Section 3.6 of the paper corrects the truncated expansion `(W^a, q^a)` of (3.34) to an exact Euler
solution. It works on the cylinder `ℝ³_y × 𝕋_θ`, with `s = 6`, `κ = k⁻¹` and the notation (3.46),
`D_i = κ ∂_{y_i} + (m₀)_i ∂_θ`, `G = F⁻¹ F⁻ᵀ`, `K = G⁻¹ = Fᵀ F`.
The lifted velocity `z^a = κ⁻¹ F⁻¹ W^a` satisfies `div_D z^a = 0`, the transport coefficient
`b^a = (κ z^a, m₀ · z^a)` has weighted norm at most `B₀ ≤ k^{-1/2}` by (3.44), and the normalized
residual `r^a` has weighted `H^s` norm at most `R_k = exp(-0.7 k^ϑ log k)` by (3.45). Lemma 3.3
gives, with `Δ_k = exp(-k^{ϑ/2})`, a smooth correction `e` and a vector pressure `p_e` on
`[0, S] × ℝ³ × 𝕋` with `e(0) = 0`, `div_D e = 0` and `D × p_e = 0`, with `e`, `e_t` and `p_e`
bounded by `P^c Δ_k` at the radius `ρ* = P^{-c}`, and a scalar `q_e` with
`∇_y q_e = κ p_e(t, y, k m₀ · y)`. The velocity and pressure (3.47)–(3.48),
`u_new(t, X(t, ℓy)) = u(t, X(t, ℓy)) + ℓ [W^a + κ F e](t, y, k m₀ · y)` and
`p_new(t, X(t, ℓy)) = p(t, X(t, ℓy)) + ℓ² [q^a(t, y, k m₀ · y) + q_e(t, y)]`,
then solve Euler's equations on `[0, S]`; `u_new` is smooth and odd, and its initial increment is
`ℓ W^a(0, y, k m₀ · y)`.

## How it works

Along the physical graph `θ = k m₀ · y` every derivative costs a factor `k`, so we solve for the
correction on the cylinder, where the transport coefficient is small, and restrict to the graph at
the end. Subtracting the approximate equation from the lifted equation (3.50) gives the transport
equation (3.51) for `e`, forced by the residual `r^a`; we add a small viscosity `ν` and recover the
pressure with the pressure inverse on the closure of the fields `Dφ`, whose bounds are (3.49). The
estimate is a Gevrey energy with weights `ρⁿ / (n!)²` whose radius decreases at a rate set by the
transport field, and since that field is small the radius stays above half its initial value on
`[0, S]`. Under the bootstrap assumption that the energy is at most `Δ_k`, the bracket in the energy
inequality (3.55) is nonpositive, and Gronwall's inequality keeps the energy below `Δ_k / 2`: the
residual `R_k` is far smaller than the room `Δ_k` we allow the correction. A heat contraction and
continuation give the viscous solution on `[0, S]`, and because no constant depends on the
derivative cutoff or on `ν`, the bounds pass to the limit `ν → 0`. Finally `D × p_e = 0` gives a
scalar pressure on the graph, and `W = W^a + κ F e` is exactly divergence free.

## Main definitions

* `Euler.AllOrderDriftCorrection.Budget.commonPath`: the correction `e`, common to all Sobolev
  orders.
* `Euler.AllOrderDriftCorrection.Budget.normalizedGraphPotential`: the scalar pressure `q_e` on
  the graph.

## Main results

* `Euler.DriftGlobalInviscidGevrey.exists_inviscid_correction`: the existence part of Lemma 3.3 at
  one finite Sobolev order `q ≥ 6`: `e` in `H^{q+1}` with `e(0) = 0`, `div_D e = 0`, the bounds
  `X_m ≤ 2 R_k exp(3 C t)` and `X_m ≤ Δ / 2` for every cutoff `m` with `m + 6 ≤ q + 1`, and
  (3.51) with `ν = 0` in `H^q`.
* `Euler.AllOrderDriftCorrection.finite_exists`: the corrections at every finite order from one
  budget.
* `Euler.AllOrderDriftCorrection.Budget.commonPath_initial`,
  `Euler.AllOrderDriftCorrection.Budget.commonPath_divergence`,
  `Euler.AllOrderDriftCorrection.Budget.pointField_smooth`,
  `Euler.AllOrderDriftCorrection.Budget.commonPath_odd`: `e(0) = 0`, `div_D e = 0`, a smooth
  representative, and odd parity.
* `Euler.AllOrderDriftCorrection.Budget.normalizedGraphPotential_gradient`:
  `∇_y q_e = κ p_e(t, y, k m₀ · y)`.
* `Euler.AllOrderDriftCorrection.Budget.pressureTower_reducedNorm_delta`,
  `Euler.AllOrderDriftCorrection.Budget.timeDerivativeTower_reducedNorm_delta`: the bounds for
  `p_e` and `e_t` at the reduced radius `ρ*`.
* `Euler.AllOrderDriftCorrection.Budget.correctedFieldTower_hasDerivAt`: `z^a + e` solves (3.50)
  with the total pressure.

## Layout

* `Equation/`: the data of (3.51): its coefficients and operators, the source
  `b · ∇e + Z(e) + r^a` and the pressure `p_e`, constant data, parity, mild solutions of the
  viscous equation, and the cancellation of `r^a` when the approximate and correction equations
  are added.
* `Restriction/`: the data on shorter time intervals and along time maps, and the source and the
  viscous mild solutions across Sobolev orders.
* `Energy/`: the budgets of the energy estimate, continuous majorants and the constant of (3.55),
  the scalar form of (3.55), and the shrinking-radius bootstrap for mild solutions.
* `Metric/`: convergence of the energies `X_m` along paths, and the removal of the regularized
  root `√(X + δ²)` used at zeros of the energies.
* `Drift/`: the estimate with the drift `B₀` kept separate: the budget, the forcing of (3.51) and
  the bounds behind (3.52)–(3.55), the bootstrap with `ρ' = -C P^c (B₀ + Δ_k)`, the global viscous
  corrections, and the limit `ν → 0` with the energy bounds.
* `Duhamel/`: the heat semigroup, the Duhamel integral and its heat equation, and pasting.
* `Quadratic/`: the projected source and its bounds, including the linear growth of a tame source,
  local existence by contraction, continuation by pasting, and sources on time windows and along
  convergent paths.
* `Gained/`: pasting of mild solutions that gain one derivative from the heat estimate.
* `Mild/`: mild solutions solve the viscous equation, their truncations and differentiated word
  equations, the bounded word blocks, and (3.55) for mild solutions.
* `Regularized/`: heat regularization of the mild solution and of its word equations, which
  justifies (3.55).
* `Stability/`: the equation for the difference of two viscous corrections, and Lipschitz
  dependence on the viscosity.
* `Viscosity/`: Cauchy convergence of the viscous corrections, and `ν Δ e → 0`.
* `Viscous/`: the viscous derivative as a path, and convergence of the terms of (3.51).
* `Limit/`: continuation of the viscous correction from a bound one Sobolev order lower,
  compactness of bounded families, and the limit equation (3.51) with `ν = 0`.
* `Inviscid/`: uniqueness of the inviscid correction, agreement across Sobolev orders, parity,
  and `e ∈ W^{1,∞}_t H^j`.
* `Assembly/`: the common correction of a finite family of orders, its parity, its pressure,
  Sobolev realizations, smooth reconstruction, and source towers.
* `AllOrder/`: the all-order data and drift budgets, the finite-order corrections, the smooth
  correction `e`, the pressure `p_e` and the potential `q_e`, the bounds at the reduced radius,
  the cancellation of the residual, and the correction as a smooth time field.
* `Small/`: the correction of small static data with the identity metric, which
  `Euler/Construction/Static/` rescales into the local solution of §5.1.

## Implementation notes

We prove the lemma at each finite Sobolev order and assemble the orders by uniqueness
(`Assembly/`, `AllOrder/`). The paper justifies the energy identity for the viscous solution by heat
maximal regularity, which gives one more spatial derivative in `L²` in time. We use no maximal
regularity. The viscous equation is solved one Sobolev order above the energy estimate, and the
solution of the lemma is its truncation. This is possible because the source of (3.51) is tame: its
quadratic part is bounded by the lower norm of one factor
(`Euler.CorrectionOperators.eulerBilinear_norm_le`), so the energy bound one order lower and the
singular Grönwall inequality `Euler.VolterraConvolution.mild_norm_le` bound the higher norm, with a
constant that depends on `ν`
(`Euler.CorrectionContinuation.exists_global_correction_of_truncate_bound`). The paper's `B₀` is
the drift bound `Euler.DriftCorrectionBudget.Budget.drift`; the field `B0` of
`Euler.CorrectionEnergyData.SpatialBudget` bounds the full background velocity, which enters only
the polynomial constants. The paper passes to a subsequence `ν_l → 0` by local Sobolev compactness.
We bound instead the distance between two viscous corrections by the difference of their
viscosities (`Stability/`, `Viscosity/`), so the corrections along any sequence `ν_n → 0`
converge, one Sobolev order lower (`Limit/`).

Proposition 3.1 uses the step for its exact solution. The packet data of `Euler/Packets/Source/`
and `Euler/Packets/Correction/`, with the choices of `Δ_k` and `R_k` and the metrics of (3.46),
satisfy the hypotheses of the lemma, and `Euler.PacketPhysicalTransform.exact_source_euler`
proves that (3.47)–(3.48) solve Euler's equations in physical coordinates. The bound `P^c Δ_k`
makes the correction negligible in the errors (3.13)–(3.14) of §3.7 and in the transport field
`b = (κ z, m₀ · z)`, `z = z^a + e`, of §3.8, and `e(0) = 0` makes the initial increment of §3.9
equal to `ℓ W^a(0, y, k m₀ · y)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6: Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1).
  Section 10, the same step in more detail.
-/

public section

noncomputable section

namespace Euler.DriftGlobalInviscidGevrey

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.CorrectionOperators Euler.SobolevCoefficientPressure
  Euler.CorrectionLowerData Euler.CorrectionEnergyData Euler.CorrectionEnergyMajorants
  Euler.GevreyMetricEstimate Euler.PacketWeights Euler.DriftGevreyInviscidEnergyCompactness
  Euler.CorrectionLimitEquation Euler.VolterraConvolution Euler.InviscidSobolevEvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- **Lemma 3.3 at one finite order, the existence of `e` (§3.6).** Let `D` be correction data of
order `q + 2` on `[0, S]`, with `q ≥ 6` and coefficient jets of orders `q + 1` and `q`: the metric
`G`, the coefficients of `Z`, the lifted approximation `z^a` with `div_D z^a = 0` (`hz`), and the
residual `r^a`. Let `B` be a budget at the derivative cutoff `N = q - 4`, with the residual bound
`B.full.residual` (the paper's `R_k`), the coefficient radius `B.full.Rc` (`R₀`) and the drift
bound `B.drift` (`B₀`), and let `K` be a budget for `K = G⁻¹`. Suppose that `C` is at least the
constant of (3.55), that `0 < Δ ≤ 1`, that the radius is `R(t) = ρ0 - 2 C (B₀ + Δ) t` with
`2 C (B₀ + Δ) S ≤ ρ0 / 2`, so that `R ≥ ρ0 / 2`, that `ρ0 R₀ ≤ 1`, and that
`2 R_k exp(3 C S) ≤ Δ / 2`. Then there is a correction `e`, continuous on `[0, S]` with values in
`H^{q+1}`, such that `e(0) = 0` and `div_D e = 0`; the energy at the radius `R(t)` and the metric
`K` is at most `2 R_k exp(3 C t)` and at most `Δ / 2` at every cutoff `m` with `m + 6 ≤ q + 1`;
the norm of `e` is at most `metricAmplification K.c * (Δ / 2) / weight (min (ρ0 / 2) 1) N`; and
`e_t = -(b · ∇e + Z(e) + r^a) - G p_e` in `H^q` on `(0, S)`, with
`p_e = -𝒯(b · ∇e + Z(e) + r^a)`. This is (3.51) with `ν = 0`, and `Δ` plays the role of `Δ_k`
in the bootstrap bound `X_m ≤ P^c S exp(P^c S) R_k < Δ_k / 2`. -/
theorem exists_inviscid_correction {q : ℕ} (hq : 6 ≤ q) (S : ℝ) (hS : 0 < S)
    (D : CorrectionData period ((q + 1) + 1) (Icc (0 : ℝ) S))
    (KG1 : ∀ t, CoefficientJet period standardDirection (q + 1) (D.metric.coefficient t))
    (KL1 : ∀ t, CoefficientJet period standardDirection (q + 1) (D.linear.coefficient t))
    (KQ1 : ∀ i t, CoefficientJet period standardDirection (q + 1) ((D.quadratic i).coefficient t))
    (hG1 : Continuous (fun t ↦ coefficientSobolevOperator period (KG1 t)))
    (hL1 : Continuous (fun t ↦ coefficientSobolevOperator period (KL1 t)))
    (hQ1 : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ1 i t)))
    (KG0 : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL0 : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ0 : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG0 : Continuous (fun t ↦ coefficientSobolevOperator period (KG0 t)))
    (hL0 : Continuous (fun t ↦ coefficientSobolevOperator period (KL0 t)))
    (hQ0 : ∀ i, Continuous (fun t ↦ coefficientSobolevOperator period (KQ0 i t)))
    (hG : Continuous (fun t ↦ (D.metric.coefficient t).operator))
    (N : ℕ) (hN : N + 6 ≤ (q + 1) + 1) (hNfull : (q + 1) + 1 ≤ N + 6) (R : C(Icc (0 : ℝ) S, ℝ))
    (B : Euler.DriftCorrectionBudget.Budget period
      (hq.trans (Nat.le_succ q) |>.trans (Nat.le_succ (q + 1))) D N R)
      (K : MetricBudget period S hS.le D)
    (C Δ ρ0 : ℝ) (hC : combinedConstant period B.full K ≤ C) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hρ0 : 0 < ρ0)
    (hdecay : 2 * C * (B.drift + Δ) * S ≤ ρ0 / 2) (hscale : ρ0 * B.full.Rc ≤ 1)
    (hsmall : 2 * B.full.residual * Real.exp (3 * C * S) ≤ Δ / 2)
    (hR : ∀ t, R t = ρ0 - 2 * C * (B.drift + Δ) * t.val)
    (hz : ∀ t, value period (D.approximation t) ∈ divergenceFreeSpace period D.κ D.direction) :
    let Dlow := lowerData period (lowerData period D KG1 KL1 KQ1 hG1 hL1 hQ1)
      KG0 KL0 KQ0 hG0 hL0 hQ0
    ∃ e : C(Icc (0 : ℝ) S, SobolevSpace period (q + 1)),
      e ⟨0, le_rfl, hS.le⟩ = 0 ∧
      (∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
      ‖e‖ ≤ metricAmplification K.c * (Δ / 2) / weight (min (ρ0 / 2) 1) N ∧
      (∀ (P : ℕ) (_ : P ≤ N) (hP : P + 6 ≤ q + 1) t,
        energyNorm period P hP (R t) (K.operatorPath period t) (e t) ≤
          2 * B.full.residual * Real.exp (3 * C * t.val) ∧
        energyNorm period P hP (R t) (K.operatorPath period t) (e t) ≤ Δ / 2) ∧
      ∀ t (ht : t ∈ Ioo 0 S),
        HasDerivAt (fun r ↦ truncateOperator period q (extendPath S hS.le e r))
          (-Dlow.rawSource period hq ⟨t, ht.1.le, ht.2.le⟩ (e ⟨t, ht.1.le, ht.2.le⟩) -
            coefficientSobolevOperator period (Dlow.metric.jet ⟨t, ht.1.le, ht.2.le⟩)
              (Dlow.pressure period hq ⟨t, ht.1.le, ht.2.le⟩ (e ⟨t, ht.1.le, ht.2.le⟩))) t := by
  obtain ⟨u, e, hu, hconv, hi, hd, hM, hE⟩ :=
      Euler.DriftGevreyInviscidEnergyCompactness.exists_gevrey_inviscid_energy_limit period
      (q := q + 1)
    (hq.trans (Nat.le_succ q)) S hS D KG1 KL1 KQ1 hG1 hL1 hQ1 hG
    N hN hNfull R B K C Δ ρ0 hC hΔ hΔ1 hρ0 hdecay hscale hsmall hR hz
  refine ⟨e, hi, hd, hM, hE, ?_⟩
  apply correction_sobolev_hasDerivAt period hq S hS.le
    (lowerData period (lowerData period D KG1 KL1 KQ1 hG1 hL1 hQ1)
      KG0 KL0 KQ0 hG0 hL0 hQ0) e
  exact correction_limit_equation period hq S hS.le (lowerData period D KG1 KL1 KQ1 hG1 hL1 hQ1)
    KG0 KL0 KQ0 hG0 hL0 hQ0 u e (metricAmplification K.c * (Δ / 2) / weight (min (ρ0 / 2) 1) N)
    (fun n ↦ (hu n).2.2.2) hconv (fun n ↦ (hu n).2.2.1)

end Euler.DriftGlobalInviscidGevrey

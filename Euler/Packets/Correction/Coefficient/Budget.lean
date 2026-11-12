/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Source.Coefficients.Gevrey
public import Euler.Packets.Coefficients.Path.PressureBounds

/-!
# The coefficient budget of the correction

The energy estimate of Lemma 3.3 needs coefficient bounds of the form `P^c R₀ⁿ(n!)²` (§3.6).
One budget collects them for the source correction data. Its constants do not depend on the jet
order, the truncation level or the frequency. The inputs are derivative bounds for the
deformation and its inverse, and every coefficient and pressure estimate is derived from them.

## Main definitions

* `CorrectionCoefficientBudget`: the metric, pressure, linear and quadratic coefficient bounds
  used by the correction energy estimate.
* `correctionCoefficientBudget`: the budget built from derivative bounds on `D.F`, `D.F₁` and
  `D.FInv`.

## Main results

* `CorrectionCoefficientBudget.pressure_bound`: the stored inverse bound controls the pressure
  constant at every order `q ≤ 6`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6: Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketCorrectionCoefficients

open Set Finset Euler.PacketCylinderField Euler.CoefficientPath Euler.ParameterWordGevrey
  Euler.CoefficientJetPressureBounds Euler.Gevrey Euler.JetProductBounds
  Euler.SobolevGevreyOperators
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The coefficient part of the correction energy budget, uniformly at all
orders and all Fourier scales with absolute value at most one. -/
structure CorrectionCoefficientBudget (D : Euler.TransversePacketProvider.Data U)
    (P : ℝ) [Fact (0 < P)] where
  /-- The radius `R_c` in the factorial derivative bound `R_c^l (l!)^2` of the metric. -/
  Rc : ℝ
  /-- The bound on the pressure inverse constant at every order up to six. -/
  M : ℝ
  /-- The bound on the low-order metric coefficient levels, orders at most six. -/
  B : ℝ
  /-- The bound on the weighted norm of the linear coefficient. -/
  A0 : ℝ
  /-- The bound on the summed weighted norms of the three quadratic coefficients. -/
  A2 : ℝ
  /-- The metric derivative radius Rc is nonnegative. -/
  Rc_nonneg : 0 ≤ Rc
  /-- The pressure-inverse bound M is at least one. -/
  M_one_le : 1 ≤ M
  /-- The low-order metric bound B is nonnegative. -/
  B_nonneg : 0 ≤ B
  /-- The weighted linear coefficient bound A₀ is nonnegative. -/
  A0_nonneg : 0 ≤ A0
  /-- The summed weighted quadratic coefficient bound A₂ is nonnegative. -/
  A2_nonneg : 0 ≤ A2
  /-- The top required pressure order controls all lower orders by restriction. -/
  inverse_bound : ∀ s (hs : 6 ≤ s) t,
    (Euler.H6Pressure.CoefficientJet.restrict ((metricTower D P).jet s t) 6 hs).pressureConstant
      D.normalLower ≤ M
  /-- For every jet order, time and l ≥ 1, the base-six metric coefficient block of order l is
  at most Rc^l*(l!)². -/
  metric_derivatives : ∀ s t l, 1 ≤ l →
    Euler.H6Pressure.coefficientBlock P ((metricTower D P).jet s t) 6 l ≤ Rc^l*(l.factorial : ℝ)^2
  /-- Every metric coefficient level r ≤ 6 is bounded by B, at all jet orders and times. -/
  metric_base : ∀ s t r, r ≤ 6 → boundLevel P ((metricTower D P).jet s t) r ≤ B
  /-- For every positive radius ρ with 4MρRc ≤ 1, the base-six weighted linear coefficient is at
  most A₀ at every jet order, truncation and time. -/
  linear : ∀ s N ρ, 0 < ρ → 4*M*(ρ*Rc) ≤ 1 → ∀ t,
    weightedCoefficient P ((linearTower D P).jet s t) 6 N ρ ≤ A0
  /-- For |κ| ≤ 1 and every positive ρ with 4MρRc ≤ 1, the sum of the three base-six weighted
  quadratic coefficients is at most A₂ at every order, truncation and time. -/
  quadratic : ∀ κ, |κ| ≤ 1 → ∀ s N ρ, 0 < ρ → 4*M*(ρ*Rc) ≤ 1 → ∀ t,
    (∑ i : Fin 3, weightedCoefficient P ((quadraticTower D P κ i).jet s t) 6 N ρ) ≤ A2

/-- The stored inverse bound at order six bounds the pressure constant of the restricted jet at
every order `q ≤ 6`. -/
theorem CorrectionCoefficientBudget.pressure_bound
    {D : Euler.TransversePacketProvider.Data U} {P : ℝ} [Fact (0 < P)]
    (K : CorrectionCoefficientBudget D P) (s : ℕ) (hs : 6 ≤ s)
    (q : ℕ) (hq : q ≤ 6) (t : Icc (0 : ℝ) D.T) :
    (Euler.H6Pressure.CoefficientJet.restrict ((metricTower D P).jet s t) q
      (hq.trans hs)).pressureConstant D.normalLower ≤ K.M :=
  (Euler.H6Pressure.CoefficientJet.pressureConstant_restrict_mono
    ((metricTower D P).jet s t) hq hs D.normalLower D.normalLower_pos).trans
      (K.inverse_bound s hs t)

/-- The envelope of the metric coefficient. -/
@[expose] def correctionMetricEnvelope (R CI : ℝ) : ℝ :=
  sobolevCoefficientAmplitude (Fin 4) 6 (4*R) (3*CI*CI)

/-- The envelope of the linear coefficient. -/
@[expose] def correctionLinearEnvelope (R C1 CI : ℝ) : ℝ :=
  2*sobolevCoefficientAmplitude (Fin 4) 6 (4*R) (6*CI*C1)

/-- The envelope of the quadratic coefficient. -/
@[expose] def correctionQuadraticEnvelope (R C0 CI : ℝ) : ℝ :=
  6*sobolevCoefficientAmplitude (Fin 4) 6 (4*R) (3*CI*(C0*R))

/-- The coefficient radius of the correction data. -/
@[expose] def correctionCoefficientRadius (R CI : ℝ) : ℝ :=
  max 1 (max (normalizedCoefficientRadius 6 (4*R) (3*CI*CI))
    (sobolevCoefficientRadius (Fin 4) (4*R)))

/-- The envelope of the pressure inverse at orders five and six. -/
@[expose] def correctionPressureEnvelope (c R CI : ℝ) : ℝ :=
  max 1 (max (pressureCost c (correctionMetricEnvelope R CI) 5)
    (pressureCost c (correctionMetricEnvelope R CI) 6))

/-- The radius guard `4Mρ R_c ≤ 1` gives `ρB ≤ 1/2`. -/
private theorem series_radius_small (ρ Rc M B : ℝ) (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (hBR : B ≤ Rc) (hM : 1 ≤ M) (hg : 4 * M * (ρ * Rc) ≤ 1) : ρ*B ≤ 1/2 := by
  have hR : 0 ≤ Rc := hB.trans hBR
  have hp : 0 ≤ ρ*Rc := mul_nonneg hρ hR
  have hm := mul_le_mul_of_nonneg_right hM hp
  have hb := mul_le_mul_of_nonneg_left hBR hρ
  nlinarith

variable (D : Euler.TransversePacketProvider.Data U) (P : ℝ) [Fact (0 < P)]
  (R C0 C1 CI : ℝ) (hR : 0 ≤ R) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hCI : 0 ≤ CI)
  (hF : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ C0 *
    majorant R 0 n)
  (hF1 : ∀ n t x, ‖iteratedFDeriv ℝ n (D.F₁.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ C1 *
    majorant R 0 n)
  (hFI : ∀ n t x, ‖iteratedFDeriv ℝ n (D.FInv.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤ CI *
    majorant R 0 n)

include hR hC0 hC1 hCI hF hF1 hFI

/-- All coefficient hypotheses of the correction energy estimate, from the source spatial jets. The
radius condition is the one used by the projected inverse. -/
@[expose] def correctionCoefficientBudget : CorrectionCoefficientBudget D P where
  Rc := correctionCoefficientRadius R CI
  M := correctionPressureEnvelope D.normalLower R CI
  B := correctionMetricEnvelope R CI
  A0 := correctionLinearEnvelope R C1 CI
  A2 := correctionQuadraticEnvelope R C0 CI
  Rc_nonneg := zero_le_one.trans (le_max_left _ _)
  M_one_le := le_max_left _ _
  B_nonneg := sobolevCoefficientAmplitude_nonneg 6 (4*R) (3*CI*CI) (by positivity) (by positivity)
  A0_nonneg := mul_nonneg (by norm_num)
    (sobolevCoefficientAmplitude_nonneg 6 (4*R) (6*CI*C1) (by positivity) (by positivity))
  A2_nonneg := mul_nonneg (by norm_num)
    (sobolevCoefficientAmplitude_nonneg 6 (4*R) (3*CI*(C0*R)) (by positivity) (by positivity))
  inverse_bound s hs t := by
    have h := coefficientJet_restrictedPressure_bound P
      (metricCoefficient D).path (metricCoefficient D).orbit
      (4*R) (3*CI*CI) (by positivity) (by positivity)
      (metricCoefficient_bound D R CI hR hCI hFI) s 6 6 hs le_rfl
      D.normalLower D.normalLower_pos t
    exact h.trans ((le_max_right _ _).trans (le_max_right _ _))
  metric_derivatives s t l hl := by
    exact coefficientJet_block_normalized P
      (metricCoefficient D).path (metricCoefficient D).orbit s 6
      (4*R) (3*CI*CI) (by positivity) (by positivity)
      (metricCoefficient_bound D R CI hR hCI hFI)
      (correctionCoefficientRadius R CI) ((le_max_left _ _).trans (le_max_right _ _)) l hl t
  metric_base s t r hr :=
    coefficientJet_base_bound P (metricCoefficient D).path (metricCoefficient D).orbit
      (4*R) (3*CI*CI) (by positivity) (by positivity)
      (metricCoefficient_bound D R CI hR hCI hFI) s 6 r hr t
  linear s N ρ hρ hg t := by
    have hsmall := series_radius_small ρ (correctionCoefficientRadius R CI)
      (correctionPressureEnvelope D.normalLower R CI) (sobolevCoefficientRadius (Fin 4) (4*R))
      hρ.le (sobolevCoefficientRadius_nonneg (4*R) (by positivity))
      ((le_max_right _ _).trans (le_max_right _ _)) (le_max_left _ _) hg
    exact coefficientJet_weighted_bound P
      (linearCoefficient D).path (linearCoefficient D).orbit s 6 N
      (4*R) (6*CI*C1) (by positivity) (by positivity)
      (linearCoefficient_bound D R C1 CI hR hC1 hCI hF1 hFI) ρ hρ hsmall t
  quadratic κ hκ s N ρ hρ hg t := by
    have hsmall := series_radius_small ρ (correctionCoefficientRadius R CI)
      (correctionPressureEnvelope D.normalLower R CI) (sobolevCoefficientRadius (Fin 4) (4*R))
      hρ.le (sobolevCoefficientRadius_nonneg (4*R) (by positivity))
      ((le_max_right _ _).trans (le_max_right _ _)) (le_max_left _ _) hg
    have h : ∀ i : Fin 3,
        weightedCoefficient P ((quadraticTower D P κ i).jet s t) 6 N ρ ≤
          2*sobolevCoefficientAmplitude (Fin 4) 6 (4*R) (3*CI*(C0*R)) := by
      intro i
      exact coefficientJet_weighted_bound P
        (quadraticCoefficient D κ i).path (quadraticCoefficient D κ i).orbit s 6 N
        (4*R) (3*CI*(C0*R)) (by positivity) (by positivity)
        (quadraticCoefficient_bound D R C0 CI hR hC0 hCI hF hFI κ hκ i) ρ hρ hsmall t
    calc
      _ ≤ ∑ i : Fin 3, 2*sobolevCoefficientAmplitude (Fin 4) 6 (4*R) (3*CI*(C0*R)) :=
        sum_le_sum (fun i _ ↦ h i)
      _ = _ :=
          by cas

end Euler.PacketCorrectionCoefficients

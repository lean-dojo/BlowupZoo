/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Source.CorrectionData
import Euler.Packets.Field.Time.Drift
public import Euler.Packets.Correction.Growth
public import Euler.Correction.AllOrder.Drift.Bounds.Budget
public import Euler.Packets.Source.Scales.Frequency

/-!
# All-order budget of the source correction

The source packet field lies in the divergence-free space when the flow has unit Jacobian, and
so does the approximation of the correction data. The word bounds of the normalized field and
residual give the metric, spatial and drift budgets of the correction equation at every finite
order. With explicit frequency guards they assemble into the drift-aware all-order correction
budget of §3.6. No solution or energy estimate is assumed.

## Main definitions

* `Euler.PacketCylinderField.sourceMetricBudget`: the metric budget at every finite order.
* `Euler.PacketCylinderField.sourceDriftBudget`: the spatial and drift budget at every finite
  order.
* `Euler.PacketCylinderField.sourceAllOrderBudget`: the drift-aware all-order correction budget.

## Main results

* `Euler.PacketCylinderField.sourceCorrectionData_divergence`: the approximation is divergence
  free when the flow has unit Jacobian.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketCorrectionConstants

open Euler.PacketCorrectionCoefficients

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) (P : ℝ) [Fact (0 < P)]
  (Kc : CorrectionCoefficientBudget D P)

/-- The growth coefficient of the correction equation from the velocity bounds. -/
@[expose] def growth (R H C : ℝ) : ℝ :=
  growthCoefficient D P Kc (2*velocity R H C) (12*velocity R H C*(4*R))

/-- The growth coefficient is positive. -/
private theorem growth_pos (R H C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) :
    0 < growth D P Kc R H C := by
  have hv := velocity_nonneg R H C hR hC
  exact growthCoefficient_pos D P Kc _ _ (by positivity) (by positivity)

end Euler.PacketCorrectionConstants

namespace Euler.PacketCylinderField

open Set Euler.PacketProfileRecursion Euler.PacketTimeProfile Euler.ParameterWordGevrey
  Euler.PacketCoarseMajorant Euler.PacketCorrectionConstants Euler.PacketCorrectionCoefficients
  Euler.CorrectionEnergyData Euler.PacketCorrectionScalar Euler.PacketSourceFrequency
  Euler.LiftedGradientSpace
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Euler.TransversePacketProvider.Data U} (hTime : M.T = D.T)
  (S : Euler.TransversePacketProvider.Solver P D)
  (A : Euler.TransversePacketProvider.Solution P D 0)

omit [CompleteSpace U] in
/-- The approximation of the source correction data is divergence free when the flow has unit
Jacobian. -/
private theorem sourceCorrectionData_divergence (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (Ξ : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3) (hΞ : ∀ t, ContDiff ℝ ∞ (Ξ t))
    (hF : ∀ t x, fderiv ℝ (Ξ t) x = D.F.field t x)
    (hdet : ∀ t x, (Euler.PacketPiola.operatorMatrix (D.F.field t x)).det = 1)
    (t : Icc (0 : ℝ) D.T) :
    (sourceCorrectionData M hTime S A Ag N hN k hk).approximation.field t ∈
      divergenceFreeSpace P k⁻¹ D.m₀ := by
  let tm : Icc (0 : ℝ) M.T := ⟨t.val, by simpa only [hTime] using t.property⟩
  let G := sourcePacketPullbackField M hTime S A N k⁻¹
  change ((G.smul k).changeTime hTime).path t ∈ divergenceFreeSpace P k⁻¹ D.m₀
  rw [(G.smul k).changeTime_apply hTime tm]
  exact (divergenceFreeSpace P k⁻¹ D.m₀).smul_mem k
    (sourcePacketPullbackField_mem M hTime S A Ag N k⁻¹ tm (Ξ t) (hΞ t) (hF t) (hdet t))

/-- The metric budget of the source correction data at order `q + 1`. -/
@[expose] def sourceMetricBudget (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) (q : ℕ) :
    MetricBudget P D.T D.T_pos.le ((sourceCorrectionData M hTime S A Ag N hN k hk).atOrder P (q+1))
      :=
  sourceMetricBudgetOfFields D P k⁻¹
    (by rw [abs_of_pos (inv_pos.mpr (by linarith : 0 < k))]
        exact inv_le_one_of_one_le₀ (by linarith))
    (sourceNormalizedField M hTime S A N k) (sourceNormalizedResidualField M hTime S A Ag N hN k hk)
      q

variable {g : C(Icc (0 : ℝ) D.T, ℝ)} {hg : ∀ t, 0 < g t} {R : ℝ} (hR : 1 ≤ R)
  (hS : S.GradeBudget g hg R)
  (LM : Euler.MeanPacketProvider.Budget M 6 R)
  (WM : Euler.MeanPacketProvider.Budget.GradeGuards LM)
  (BC : CoefficientBudget (sourceCoefficientData M S hTime))
  (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R) (hcost : BC.termCost ≤ R)
  (K : Scales (Icc (0 : ℝ) M.T)) (α : ℝ) (hα : 0 < α)
  (hgrowth : timeProfileChange K.growth hTime = α • g)
  {H : ProfileRegularity P M.T M.T_pos.le D.support
    (primaryProfile (sourceOperators M S) A.vector A.scalar)}
  (hprimary : ProfileBudget H K R 1)
  (Kc : CorrectionCoefficientBudget D P)

/-- The drift budget of the source correction data at order `(q + 1) + 1`: the spatial budget
from the word bounds of the normalized field and residual, together with the drift of size
`1/k`. -/
@[expose] def sourceDriftBudget (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase R K.H0 BC.termCost N ≤ k ^ (1 / 100 : ℝ))
    (X : ℝ) (hcoef : BC.multiplierCost ≤ k ^ (1 / 100 : ℝ)) (hX : 6 ≤ X) (hNX : X - 1 ≤ (N : ℝ))
    (ρ : C(Icc (0 : ℝ) D.T, ℝ)) (hρ : ∀ t, 0 < ρ t) (hpacket : ∀ t, ρ t * (4 * R) ≤ 1 / 2)
    (hpressure : ∀ t, 4 * Kc.M * (ρ t * Kc.Rc) ≤ 1) (q : ℕ) (hq : 6 ≤ q) :
    Euler.DriftCorrectionBudget.Budget P (by omega : 6 ≤ (q+1)+1)
      ((sourceCorrectionData M hTime S A Ag N hN k hk).atOrder P ((q+1)+1)) (q-4) ρ :=
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hk0 : 0 < k := by linarith
  have hv := velocity_nonneg R K.H0 BC.multiplierCost hR0 BC.multiplierCost_nonneg
  have hz := sourceNormalizedField_bound M hTime S A hR hS LM WM BC hRc hcost K α hα hgrowth
    hprimary N hN k hk hbase
  { full :=
    { Rc := Kc.Rc
      M := Kc.M
      B := Kc.B
      B0 := 2*velocity R K.H0 BC.multiplierCost
      B1 := 12*velocity R K.H0 BC.multiplierCost*(4*R)
      A0 := Kc.A0
      A2 := Kc.A2
      residual := 2*Real.exp (-(7/10)*X*Real.log k)
      Rc_nonneg := Kc.Rc_nonneg
      M_one_le := Kc.M_one_le
      B_nonneg := Kc.B_nonneg
      B0_nonneg := by positivity
      B1_nonneg := by positivity
      A0_nonneg := Kc.A0_nonneg
      A2_nonneg := Kc.A2_nonneg
      residual_pos := mul_pos (by norm_num) (Real.exp_pos _)
      radius_pos := hρ
      inverse_five t := Kc.pressure_bound ((q+1)+1) (by omega) 5 (by omega) t
      inverse_six t := Kc.pressure_bound ((q+1)+1) (by omega) 6 le_rfl t
      radius_small := hpressure
      metric_derivatives t l hl _ := Kc.metric_derivatives ((q+1)+1) t l hl
      metric_base t r hr := Kc.metric_base ((q+1)+1) t r hr
      background t := by
        exact hz.toFieldTower_weightedNorm_le_two (by linarith) hv
          (((q+1)+1)+1) (q-4) (by omega) (ρ t) (hρ t) (hpacket t) t
      background_derivative t := by
        exact hz.toFieldTower_weightedDerivativeNorm_le_twelve (by linarith) hv
          ((q+1)+1) (q-4) (by omega) (ρ t) (hρ t) (hpacket t) t
      linear t := Kc.linear ((q+1)+1) (q-4) (ρ t) (hρ t) (hpressure t) t
      quadratic t := Kc.quadratic k⁻¹ (sourceCorrectionData M hTime S A Ag N hN k hk).scale_bound
        ((q+1)+1) (q-4) (ρ t) (hρ t) (hpressure t) t
      residual_bound t := by
        exact (sourceNormalizedResidualField_bound M hTime S A hR hS LM WM BC hRc hcost
          K α hα hgrowth hprimary Ag N hN k X hk hbase hcoef hX
          hNX).toFieldTower_weightedNorm_le_two
            (by linarith) (Real.exp_pos _).le ((q+1)+1) (q-4) (by omega) (ρ t) (hρ t)
            (hpacket t) t }
    drift := drift R K.H0 BC.multiplierCost/k
    drift_nonneg := div_nonneg
      (drift_nonneg R K.H0 BC.multiplierCost hR0 BC.multiplierCost_nonneg) hk0.le
    drift_bound t := by
      exact (hz.toFieldTower_weightedDrift_le_two k⁻¹ D.m₀
        (sourceNormalizedField_normal_bound M hTime S A hR hS LM WM BC hRc hcost K α hα hgrowth
          hprimary N hN k hk hbase) (by linarith) hv
        (div_nonneg (normal_nonneg R K.H0 BC.multiplierCost hR0 BC.multiplierCost_nonneg) hk0.le)
        (((q+1)+1)+1) (q-4) (by omega) (ρ t) (hρ t) (hpacket t) t).trans_eq
          (drift_div_frequency R K.H0 BC.multiplierCost k hk0) }

local notation "cg" => growth D P Kc R K.H0 BC.multiplierCost
local notation "dg" => drift R K.H0 BC.multiplierCost
local notation "ρg" => initialRadius R Kc.M Kc.Rc

/-- The source packet gives a drift-aware all-order correction budget from the source budgets
and explicit scalar frequency guards. -/
@[expose] def sourceAllOrderBudget (Ag : SourceCoefficientAgreement M D) (k : ℝ) (hk : 4 ≤ k)
    (hX : 64 ≤ expansion k) (hlog : 1 ≤ Real.log k)
    (htail : tailPolynomialConstant R K.H0 BC.termCost ≤ smallPower k)
    (hcoefficient : BC.multiplierCost ≤ smallPower k)
    (hgrowthCost : 12 * cg * D.T ≤ smallPower k)
    (hdriftCost : 8 * cg * D.T * dg / ρg ≤ smallPower k)
    (herrorCost : 8 * cg * D.T / ρg ≤ smallPower k)
    (Ξ : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3) (hΞ : ∀ t, ContDiff ℝ ∞ (Ξ t))
    (hF : ∀ t x, fderiv ℝ (Ξ t) x = D.F.field t x)
    (hdet : ∀ t x, (Euler.PacketPiola.operatorMatrix (D.F.field t x)).det = 1) :
    Euler.AllOrderDriftCorrection.Budget P D.T_pos
      (sourceCorrectionData M hTime S A Ag (truncation k) (truncation_bounds k (by linarith)).1
        k hk) := by
  have hk1 : 1 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  have hn := (truncation_bounds k hk1).1
  have hR0 := zero_le_one.trans hR
  have hM0 := zero_le_one.trans Kc.M_one_le
  have hcg : 0 < cg := (by
    exact growth_pos D P Kc R K.H0 BC.multiplierCost hR0 BC.multiplierCost_nonneg)
  have hdg := drift_nonneg R K.H0 BC.multiplierCost hR0 BC.multiplierCost_nonneg
  have hinit := initialRadius_bounds R Kc.M Kc.Rc hR0 hM0 Kc.Rc_nonneg
  have hscalar := correction_guards cg D.T dg ρg k hk1 hinit.1 hX hlog
    hgrowthCost hdriftCost herrorCost
  let ρ := radius D.T cg dg ρg k (expansion k)
  have hρbounds (t : Icc (0 : ℝ) D.T) : ρg/2 ≤ ρ t ∧ ρ t ≤ ρg :=
    radius_bounds D.T cg dg ρg k (expansion k) hcg.le hdg hk0 hscalar.2 t
  have hρ (t : Icc (0 : ℝ) D.T) : 0 < ρ t := (half_pos hinit.1).trans_le (hρbounds t).1
  have hpacket (t : Icc (0 : ℝ) D.T) : ρ t*(4*R) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (hρbounds t).2 (by positivity)).trans hinit.2.1
  have hpressure (t : Icc (0 : ℝ) D.T) : 4*Kc.M*(ρ t*Kc.Rc) ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hρbounds t).2 Kc.Rc_nonneg) (by positivity)).trans hinit.2.2.1
  exact
    { metric := sourceMetricBudget M hTime S A Ag (truncation k) hn k hk 0
      radius := ρ
      growthCoefficient := cg
      delta := delta (expansion k)
      initialRadius := ρg
      spatial := fun q hq ↦ sourceDriftBudget M hTime S A hR hS LM WM BC hRc hcost K α hα hgrowth
        hprimary Kc Ag (truncation k) hn k hk
        (tailBase_frequency R K.H0 BC.termCost k BC.termCost_nonneg hk1 htail) (expansion k)
        (hcoefficient.trans (smallPower_le_gradeCap k hk1)) (by linarith)
        (truncation_bounds k hk1).2.1 ρ hρ hpacket hpressure q hq
      growth_bound := fun _ _ ↦ le_rfl
      delta_pos := delta_pos (expansion k)
      delta_le_one := delta_le_one (expansion k)
      radius_pos := hinit.1
      decay := fun _ _ ↦ hscalar.2
      scale := fun _ _ ↦ hinit.2.2.2
      small := fun _ _ ↦ hscalar.1
      radius_eq := fun _ _ _ ↦ rfl
      divergence := by
        exact sourceCorrectionData_divergence M hTime S A Ag (truncation k) hn k hk
          Ξ hΞ hF hdet }

end Euler.PacketCylinderField

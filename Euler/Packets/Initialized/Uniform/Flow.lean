/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Initialized.Uniform.OutputCosts
public import Euler.Packets.Graph.Flow.ExplicitBounds
public import Euler.Packets.Exact.PressureError
public import Euler.Packets.Initialized.Profiles.TimeBounds

/-!
# Uniform flow and shear bounds

A single polynomial comparison gives the canonical correction, the physical shear and pressure
errors of (3.13) and (3.14), and the three flow fields. The other hypotheses are numerical
margins on the frequency.

## Main results

* `Euler.PacketTerminalDatum.UniformSourceBudget.flow_and_shear`: the flow, shear and pressure
  bounds of the correction of a uniform source budget.
* `initialized_uniform_flow_and_shear`: the same bounds for the canonical correction.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketTerminalDatum

open Set InnerProductSpace Euler.SpatialCutoffs Euler.TransversePacketProvider
  Euler.PacketCylinderField Euler.PacketTimeProfile Euler.PacketCoarseMajorant
  Euler.PacketCorrectionConstants Euler.PacketCorrectionScalar Euler.PacketSourceFrequency
  Euler.AllOrderDriftCorrection Euler.GraphInvariantFlow Euler.PhysicalGraphFlowBounds
  Euler.PacketInverseFlowGevrey Euler.Gevrey Euler.GraphPressurePotential Euler.PeriodicProfile
  Euler.SobolevGevreyOperators EulerLpTranslation.SmoothL2Field
open scoped ContDiff Gradient

namespace UniformSourceBudget

variable {M : Euler.MeanPacketProvider.Data}
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} {hTime : M.T = D.T} {S : Solver period D} {A : Solution period D 0}
  {α : ℝ} {hα : 0 < α} {W : ℝ} (B : UniformSourceBudget M hTime S A α hα W)
  (Ag : SourceCoefficientAgreement M D)
  (k : ℝ) (hk : 4 ≤ k) (hX : 64 ≤ expansion k) (hlog : 1 ≤ Real.log k)
  (hfrequency : Euler.PacketInitializedOutputCost.uniformConstant *
    W ^ Euler.PacketInitializedOutputCost.uniformPower ≤ smallPower k)
  (hdelta : delta (expansion k) ≤ k ^ (-(3 : ℝ)))
  (hroot : 16 ≤ k ^ (1 / 4 : ℝ))
  (htrace : max 71 (Real.sqrt (2 / period + 2 * period)) ≤ k ^ (1 / 24 : ℝ))
  (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hXs : ∀ t, ContDiff ℝ ∞ (X t))
  (hF : ∀ t x, fderiv ℝ (X t) x = D.F.field t x)
  (hXY : ∀ t x, X t (Y t x) = x) (hY : Continuous (Function.uncurry Y))
  (hdet : ∀ t x, (Euler.PacketPiola.operatorMatrix (D.F.field t x)).det = 1)

local notation "Q" => B.budget Ag k hk hX hlog
  (Euler.PacketInitializedOutputCost.fiveCost_frequency W k B.one_le_bound hfrequency) X hXs hF
  hdet

include hdelta hroot htrace hXY hY in
/-- The flow, shear and pressure bounds of the uniform correction. Given the shear error `Rv`
and the pressure error `Rp` of the primary up to the source costs over `k` and the correction
terms, the exact velocity and pressure errors are at most `k ^ (-1/4)`, and the displacement,
velocity and acceleration fields of the physical graph flow satisfy jet bounds at scale
`ell⁻¹ * k ^ (5/4)`. -/
theorem flow_and_shear (Rv Rp : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3 →L[ℝ] ℝ^3)
    (hv : tailBase B.R B.scales.H0 B.coefficients.termCost (truncation k) ≤ k ^ (1 / 100 : ℝ) →
      ∀ t x, HasFDerivAt (Y t) (D.FInv.field t (Y t x)) x →
      ‖fderiv ℝ (sourceExactPhysicalVelocity M hTime S A Ag _ _ k hk Q t (Y t)) x - Rv t x‖ ≤
        initializedGlobalShearCost B.R B.scales.H0 B.normal.C / k +
          ‖fderiv ℝ (fun y ↦ k⁻¹ • D.F.field t (Y t y)
            ((Q).pointField period t (cylinderGraph period k D.m₀ (Y t y)))) x‖)
    (hp : tailBase B.R B.scales.H0 B.coefficients.termCost (truncation k) ≤ k ^ (1 / 100 : ℝ) →
      ∀ t x,
      ‖fderiv ℝ (∇ (sourceExactPhysicalPressure M hTime S A Ag _ _ k hk Q t (Y t))) x -
          Rp t x‖ ≤
        initializedPressureHessianCost B.normal B.R B.scales.H0 B.frame.Rc B.frame.C₀ / k +
          ‖fderiv ℝ (∇ ((Q).physicalPotential D period k Y t)) x‖) :
    ∃ G : Euler.PhysicalGraphFlowBounds.Data period D.T,
      G.A = (Q).liftedPacketCoefficient period
        (sourceNormalizedField M hTime S A (truncation k) k) ∧
      G.A₁ = (Q).liftedPacketDerivativeCoefficient period
        (sourceNormalizedDerivativeField M hTime S A (truncation k) k) ∧
      (∀ t z, graphConstraint k D.m₀ (G.A.field t z)=0) ∧
      (∀ (t : Icc (0 : ℝ) D.T) (x : ℝ^3),
        ‖fderiv ℝ (sourceExactPhysicalVelocity M hTime S A Ag _ _ k hk Q t (Y t)) x - Rv t x‖ ≤
          k^(-(1/4 : ℝ)) ∧
        ‖fderiv ℝ (∇ (sourceExactPhysicalPressure M hTime S A Ag _ _ k hk Q t (Y t))) x -
          Rp t x‖ ≤ k^(-(1/4 : ℝ))) ∧
      (∀ (ell : ℝ) (hell : 0 < ell), ell ≤ 1 → ∀ t : Icc (0 : ℝ) D.T,
        (G.displacementField k D.m₀ ell hell t).HasJetBound
          (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ)) ∧
        (G.velocityField k D.m₀ ell hell t).HasJetBound
          (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ)) ∧
        (G.accelerationFieldL2 k D.m₀ ell hell t).HasJetBound
          (k^(1/4 : ℝ)) (ell⁻¹*k^(5/4 : ℝ)) ∧
        HasSupBound (G.displacementField k D.m₀ ell hell t).field
          (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ)) ∧
        HasSupBound (G.velocityField k D.m₀ ell hell t).field
          (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ))) := by
  have hW0 := zero_le_one.trans B.one_le_bound
  have hR0 := zero_le_one.trans B.one_le_radius
  have hcomparison :=
    (Euler.PacketInitializedOutputCost.envelope_bound W B.one_le_bound).trans hfrequency
  have hold := (Euler.PacketInitializedOutputCost.envelope_components W hW0).1.trans hcomparison
  have hout := (Euler.PacketInitializedOutputCost.envelope_components W hW0).2.trans hcomparison
  have costs := Euler.PacketInitializedOutputCost.output_costs_of_bounds D B.normal B.correction W
    B.R B.scales.H0 B.coefficients.multiplierCost B.frame.Rc B.frame.C₀ B.one_le_bound hR0
    B.scales.H0_pos.le B.frame.Rc_nonneg B.frame.C₀_nonneg
    B.parameters B.frameRadius_le B.frameAmplitude_le B.normalRadius_le B.normalAmplitude_le
    B.normalInverse_le
  let Cw := Euler.PacketInitializedCost.weightSize W
  let ρ0 := (Q).initialRadius
  have hρ : 0 < ρ0 := (Q).radius_pos
  have hCw : 0 < Cw := Euler.PacketInitializedCost.weightSize_pos W hW0
  have hweighted := B.budget_weighted Ag k hk hX hlog
    (Euler.PacketInitializedOutputCost.fiveCost_frequency W k B.one_le_bound hfrequency) X hXs hF
    hdet
  let R := B.R
  let H0 := B.scales.H0
  let Cm := B.coefficients.multiplierCost
  let C0 := velocity R H0 Cm
  let Cn := Euler.PacketCorrectionConstants.normal R H0 Cm
  let Ch := 6*B.normal.blockAmplitude*
    (fixedVelocityGradeCost R H0 1+fixedVelocityGradeCost R H0 2+1)
  let Rf := physicalInputRadius (4*R) (4*R) (ρ0/4)
  let Av := liftedInputConstant period*(C0+Cn)
  let Ev := 2*liftedInputConstant period*Cw
  let At := 2*liftedInputConstant period*(Ch+Cw)
  let Kerr := weightedPhysicalGradientCost D period B.frame.Rc B.frame.C₀ (ρ0/4) Cw
  let Kv := initializedGlobalShearCost R H0 B.normal.C
  let Kp := initializedPressureHessianCost B.normal R H0 B.frame.Rc B.frame.C₀
  have hRf_k : Rf ≤ smallPower k := costs.2.1.trans hout
  have hAv_k : Av ≤ smallPower k := costs.2.2.1.trans hout
  have hEv_k : Ev ≤ smallPower k := costs.2.2.2.1.trans hout
  have hAt_k : At ≤ smallPower k := costs.2.2.2.2.1.trans hout
  have hKerr_k : Kerr ≤ smallPower k := costs.2.2.2.2.2.1.trans hout
  have hKv_k : Kv ≤ smallPower k := costs.2.2.2.2.2.2.1.trans hout
  have hKp_k : Kp ≤ smallPower k := costs.2.2.2.2.2.2.2.trans hout
  have hk1 : 1 ≤ k := by linarith
  have hn := (truncation_bounds k hk1).1
  have hT_k : D.T ≤ smallPower k := B.total_time.trans
    (Real.one_le_rpow hk1 (by norm_num [theta]))
  have hRv : 0 ≤ 4*R := by linarith [B.one_le_radius]
  have hρ' : 0 < ρ0/4 := by positivity
  have hRf : 0 < Rf := (liftedInputRadius_pos (4*R) (ρ0/4) hRv hρ').trans_le (le_max_left _ _)
  have hC0 : 0 ≤ C0 := velocity_nonneg R H0 Cm hR0 B.coefficients.multiplierCost_nonneg
  have hCn : 0 ≤ Cn := normal_nonneg R H0 Cm hR0 B.coefficients.multiplierCost_nonneg
  have hCh : 0 ≤ Ch := mul_nonneg (mul_nonneg (by norm_num) B.normal.blockAmplitude_nonneg)
    (by linarith [fixedVelocityGradeCost_nonneg R H0 hR0 1,
      fixedVelocityGradeCost_nonneg R H0 hR0 2])
  have hsmall := liftedAmplitude_small_of_costs Av Ev Rf D.T k hk1 hRf.le D.T_pos.le
    hAv_k hEv_k hRf_k hT_k hdelta hroot
  have hbase : tailBase R H0 B.coefficients.termCost (truncation k) ≤ k^(1/100 : ℝ) :=
    tailBase_frequency R H0 B.coefficients.termCost k B.coefficients.termCost_nonneg hk1
      (B.five_costs_bound.1.trans hold)
  let V := sourceNormalizedField M hTime S A (truncation k) k
  let Vt := sourceNormalizedDerivativeField M hTime S A (truncation k) k
  have hv' := sourceNormalizedField_bound M hTime S A B.one_le_radius B.grade B.mean
    B.mean_guards B.coefficients B.coefficientRadius_le B.termCost_le B.scales α hα
    B.scales_growth B.primary (truncation k) hn k hk hbase
  have hnrm := sourceNormalizedField_normal_bound M hTime S A B.one_le_radius B.grade B.mean
    B.mean_guards B.coefficients B.coefficientRadius_le B.termCost_le B.scales α hα
    B.scales_growth B.primary (truncation k) hn k hk hbase
  have hvt := sourceNormalizedDerivativeField_bound M hTime S A B.one_le_radius B.grade B.mean
    B.mean_guards B.coefficients B.coefficientRadius_le B.termCost_le B.scales α hα
    B.scales_growth B.primary B.normal (truncation k) hn k hk hbase
  have he (n : ℕ) (t : Icc (0 : ℝ) D.T) : weightedNorm period 6 n (ρ0/4)
      (((Q).fieldTower period).realization (n+6) t) ≤ Cw*delta (expansion k) :=
    (hweighted (n+6) n le_rfl t).1
  have hpw (n : ℕ) (t : Icc (0 : ℝ) D.T) : weightedNorm period 6 n (ρ0/4)
      (((Q).pressureTower period).realization (n+6) t) ≤ Cw*delta (expansion k) :=
    (hweighted (n+6) n le_rfl t).2.1
  have het (n : ℕ) (t : Icc (0 : ℝ) D.T) : weightedNorm period 6 n (ρ0/4)
      (((Q).timeDerivativeTower period).realization (n+6) t) ≤ Cw :=
    (hweighted (n+6) n le_rfl t).2.2.trans (mul_le_of_le_one_right hCw.le (delta_le_one _))
  have hsize : physicalInputSize period k C0 Cn (Cw*delta (expansion k)) =
      liftedAmplitude Av Ev k := by
    dsimp [physicalInputSize, liftedAmplitude, Av, Ev]
    ring
  let G := (Q).physicalFlowData period V Vt rfl
    (sourceNormalizedField_time M hTime S A (truncation k) k)
    k (4*R) (4*R) (ρ0/4) C0 Cn Ch (Cw*delta (expansion k)) Cw
    hk1 rfl D.m₀_unit.le hRv hRv hρ' hC0 hCn hCh
    (mul_nonneg hCw.le (delta_pos _).le) hCw.le hv' hnrm hvt he het
    ((congrArg (· * Rf * D.T) hsize).trans_le hsmall.2)
  have hGB : G.B ≤ 2*k^(-(1/2 : ℝ)) := hsize.trans_le hsmall.1
  have hflow := data_field_bounds_explicit period D.T G k rfl rfl rfl hk1 htrace hroot
    hGB hRf_k hAt_k hT_k D.m₀ D.m₀_unit
  have hsup := data_sup_bounds_explicit period D.T G k hk1 ((le_max_left _ _).trans htrace)
    hroot hGB hRf_k hT_k D.m₀ D.m₀_unit
  have hXd : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x := fun t x ↦
    hF t x ▸ ((hXs t).differentiable (by simp) x).hasFDerivAt
  have hcorrection (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :=
    (Q).physical_gradient_hessian_of_weighted D period X Y hXd hXY hY hdet
      B.frame.Rc B.frame.C₀ B.frame.Rc_nonneg B.frame.C₀_nonneg B.frame.frame_bound k (ρ0/4) Cw
      (delta (expansion k)) hk1 rfl rfl hρ' hCw.le (delta_pos _).le he hpw t x
  have hroot2 : 2 ≤ k^(1/4 : ℝ) := by linarith
  have hvErr := physical_error_le_inverse_quarter Kv Kerr k hk1 hKv_k hKerr_k hdelta hroot2
  have hpErr := physical_error_le_inverse_quarter Kp Kerr k hk1 hKp_k hKerr_k hdelta hroot2
  refine ⟨G, rfl, rfl, fun t z ↦ graphConstraint_transport k k⁻¹
    (mul_inv_cancel₀ (by linarith : 0 < k).ne') D.m₀ _, fun t x ↦ ⟨?_, ?_⟩,
    fun ell hell hell1 t ↦ ?_⟩
  · exact ((hv hbase t x (continuousInverse_hasFDerivAt D X Y hXd hXY hY t x)).trans
      (add_le_add le_rfl (hcorrection t x).1)).trans hvErr
  · exact ((hp hbase t x).trans (add_le_add le_rfl (hcorrection t x).2)).trans hpErr
  · exact ⟨(hflow ell hell hell1 t).1, (hflow ell hell hell1 t).2.1,
      (hflow ell hell hell1 t).2.2, hsup ell hell hell1 t⟩

end UniformSourceBudget

open Set InnerProductSpace Euler.SpatialCutoffs Euler.TransversePacketProvider
  Euler.PacketCylinderField Euler.PacketTimeProfile Euler.PacketCoarseMajorant
  Euler.PacketCorrectionConstants Euler.PacketCorrectionScalar Euler.PacketSourceFrequency
  Euler.AllOrderDriftCorrection Euler.GraphInvariantFlow Euler.PhysicalGraphFlowBounds
  Euler.PacketPrimaryFactorization Euler.PacketInverseFlowGevrey Euler.Gevrey
  Euler.GraphPressurePotential Euler.PeriodicProfile Euler.SobolevGevreyOperators
  EulerLpTranslation.SmoothL2Field
open scoped ContDiff

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ) (hα : 0 < α)
  (L : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6)
  (NB : Euler.TransversePacketJoin.NormalBudget D 6 L.R)
  {Rm : ℝ} (LM : Euler.MeanPacketProvider.Budget M 6 Rm)
  (Cagree : SourceCoefficientAgreement M D)
  (W : ℝ)
  (hW : Euler.PacketRadiusPolynomial.RadiusPrimitives LM L NB
    (sourceCoefficientBudget M (Solver.joined (P := period) τ hτ hτT B) hTime NB) δ ξ W)
  (hprofile : ∀ t, α * L.fullProfile t ≤ W)
  (k : ℝ) (hk : 4 ≤ k) (hX : 64 ≤ expansion k) (hlog : 1 ≤ Real.log k)
  (hfrequency : Euler.PacketInitializedOutputCost.uniformConstant *
    W ^ Euler.PacketInitializedOutputCost.uniformPower ≤ smallPower k)
  (hdelta : delta (expansion k) ≤ k ^ (-(3 : ℝ)))
  (hroot : 16 ≤ k ^ (1 / 4 : ℝ))
  (htrace : max 71 (Real.sqrt (2 / period + 2 * period)) ≤ k ^ (1 / 24 : ℝ))
  (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hXs : ∀ t, ContDiff ℝ ∞ (X t))
  (hF : ∀ t x, fderiv ℝ (X t) x = D.F.field t x)
  (hXY : ∀ t x, X t (Y t x) = x) (hY : Continuous (Function.uncurry Y))
  (hdet : ∀ t x, (Euler.PacketPiola.operatorMatrix (D.F.field t x)).det = 1)

include hδ1 hα L NB LM hW hprofile hX hlog hfrequency hdelta hroot htrace hXs hF hXY hY hdet

/-- Flow, shear and pressure bounds for the canonical correction. -/
theorem initialized_uniform_flow_and_shear :
    ∃ (hn : 1 ≤ truncation k)
      (Q : Euler.AllOrderDriftCorrection.Budget period D.T_pos
        (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree
          (truncation k) hn k hk))
      (G : Euler.PhysicalGraphFlowBounds.Data period D.T),
      Q.delta=delta (expansion k) ∧
      Q.initialRadius=initialRadius
        (initializedRadius LM L NB
          (sourceCoefficientBudget M (Solver.joined (P := period) τ hτ hτT B) hTime NB) δ ξ)
        (L.correctionCoefficients NB period).M (L.correctionCoefficients NB period).Rc ∧
      G.A = Q.liftedPacketCoefficient period
        (initializedNormalizedField M D hTime τ hτ hτT B δ hδ ξ hs α (truncation k) k) ∧
      G.A₁ = Q.liftedPacketDerivativeCoefficient period
        (initializedNormalizedDerivativeField M D hTime τ hτ hτT B δ hδ ξ hs α (truncation k) k) ∧
      (∀ t z, graphConstraint k D.m₀ (G.A.field t z)=0) ∧
      (∀ (s n : ℕ), n+6 ≤ s → ∀ t : Icc (0 : ℝ) D.T,
        weightedNorm period 6 n (Q.initialRadius/4) ((Q.fieldTower period).realization s t) ≤
          Euler.PacketInitializedCost.weightSize W*delta (expansion k) ∧
        weightedNorm period 6 n (Q.initialRadius/4) ((Q.pressureTower period).realization s t) ≤
          Euler.PacketInitializedCost.weightSize W*delta (expansion k) ∧
        weightedNorm period 6 n (Q.initialRadius/4)
            ((Q.timeDerivativeTower period).realization s t) ≤
          Euler.PacketInitializedCost.weightSize W*delta (expansion k)) ∧
      (∀ (t : Icc (0 : ℝ) D.T) (x : ℝ^3),
        ‖fderiv ℝ (initializedExactPhysicalVelocity M D hTime τ hτ hτT B δ hδ ξ hs α
          Cagree (truncation k) hn k hk Q t (Y t)) x -
          (α*deriv (profile δ) (k*⟪D.m₀, Y t x⟫_ℝ)) •
            rankOne ℝ (canonicalVelocity τ hτ hτT B ξ hs t (Y t x)) (D.normal.field t (Y t x))‖ ≤
          k^(-(1/4 : ℝ)) ∧
        ‖fderiv ℝ (∇ (initializedExactPhysicalPressure M D hTime τ hτ hτT B δ hδ ξ hs α
          Cagree (truncation k) hn k hk Q t (Y t))) x -
          (Euler.PacketPrimaryPressure.coefficient τ hτ hτT B ξ hs α t (Y t x) *
            deriv (profile δ) (k*⟪D.m₀, Y t x⟫_ℝ)) •
          rankOne ℝ (D.normal.field t (Y t x)) (D.normal.field t (Y t x))‖ ≤ k^(-(1/4 : ℝ))) ∧
      (∀ (ell : ℝ) (hell : 0 < ell), ell ≤ 1 → ∀ t : Icc (0 : ℝ) D.T,
        (G.displacementField k D.m₀ ell hell t).HasJetBound
          (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ)) ∧
        (G.velocityField k D.m₀ ell hell t).HasJetBound
          (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ)) ∧
        (G.accelerationFieldL2 k D.m₀ ell hell t).HasJetBound
          (k^(1/4 : ℝ)) (ell⁻¹*k^(5/4 : ℝ)) ∧
        HasSupBound (G.displacementField k D.m₀ ell hell t).field
          (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ)) ∧
        HasSupBound (G.velocityField k D.m₀ ell hell t).field
          (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ))) := by
  let P := initializedCanonicalBudget M D hTime τ hτ hτT B δ hδ1 ξ α hα L NB LM
  have hXd : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x := fun t x ↦
    hF t x ▸ ((hXs t).differentiable (by simp) x).hasFDerivAt
  let Bu := initializedUniformSource M D hTime τ hτ hτT B δ hδ hδ1 ξ hs α hα L NB LM W hW hprofile
  obtain ⟨G, hA, hA1, hgraph, herr, hfields⟩ := Bu.flow_and_shear Cagree k hk hX hlog hfrequency
    hdelta hroot htrace X Y hXs hF hXY hY hdet _ _
    (fun hbase t x hYd ↦ initializedExactPhysicalVelocity_global_gradient_error M D hTime τ hτ hτT
      B δ hδ ξ hs α P Cagree (truncation k) _ k hk _ hbase t (Y t) x hYd)
    (fun hbase t x ↦ initializedExactPhysicalPressure_hessian_error M D hTime τ hτ hτT B δ hδ ξ hs
      α Cagree (truncation k) _ k hk _ X Y hXd hXY hY P hbase hdet t x)
  exact ⟨_, _, G, rfl, rfl, hA, hA1, hgraph, Bu.budget_weighted Cagree k hk hX hlog _ X hXs hF hdet,
    herr, hfields⟩

end Euler.PacketTerminalDatum

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Budgets.BoundTransfer
import Euler.Packets.Field.Bounds.GraphBounds
import Euler.Packets.Profile.CoarseBounds
import Euler.Packets.Source.Remainder

import Euler.Analysis.Cutoffs.Spatial
public import Euler.Packets.Primary.Shear.GlobalShear
public import Euler.Packets.Exact.ShearError
public import Euler.Packets.Physical.Bounds.SourceCosts

/-!
# Pointwise shear of the finite and exact packets

The velocity gradient of the finite and of the exact packet equals the
source shear at every physical point, up to a fixed source constant divided
by the frequency. The slow derivative of the primary term enters through
the Sobolev embedding, and the finite tail through the remainder derivative
cost. In the declaration names, "global" means uniform over all physical
points. These bounds feed the gradient error (3.13) of the paper.

## Main results

* `sourcePrimary_global_bound`, `sourceVelocity_global_gradient_error`: the same bounds for the
  primary and the finite velocity of any source packet.
* `initializedPrimary_global_bound`: an unshifted word bound for the primary velocity.
* `initializedVelocity_global_gradient_error`: the finite velocity gradient is the shear up to the
  shear cost over `k`.
* `initializedExactPhysicalVelocity_global_gradient_error`: the exact velocity gradient is the shear
  up to the shear cost over `k` plus the correction gradient.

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

open Set InnerProductSpace ContinuousLinearMap Euler.SpatialCutoffs Euler.TransversePacketProvider
  Euler.PacketCylinderField Euler.PacketProfileRecursion Euler.PacketTimeProfile
  Euler.ParameterWordGevrey Euler.PacketCoarseMajorant Euler.PacketPrimaryShear
  Euler.PacketPrimaryFactorization Euler.TransversePacketPrimary Euler.GraphPressurePotential
  Euler.AllOrderDriftCorrection Euler.PeriodicProfile Euler.Gevrey
open scoped ContDiff

section Source

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} (hTime : M.T = D.T) (S : Solver period D) (A : Solution period D 0)
  {g : C(Icc (0 : ℝ) D.T, ℝ)} {hg : ∀ t, 0 < g t} {R : ℝ} (hR : 1 ≤ R)
  (hS : S.GradeBudget g hg R)
  (LM : Euler.MeanPacketProvider.Budget M 6 R)
  (WM : Euler.MeanPacketProvider.Budget.GradeGuards LM)
  (BC : CoefficientBudget (sourceCoefficientData M S hTime))
  (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R) (hcost : BC.termCost ≤ R)
  (K : Scales (Icc (0 : ℝ) M.T)) (α : ℝ) (hα : 0 < α)
  (hgrowth : timeProfileChange K.growth hTime = α • g)
  {H : ProfileRegularity period M.T M.T_pos.le D.support
    (primaryProfile (sourceOperators M S) A.vector A.scalar)}
  (hprimary : ProfileBudget H K R 1)

include hR hS WM hRc hcost hα hgrowth hprimary

/-- The primary velocity of the source packet has an unshifted word bound at radius `4R` with the
fixed grade-one cost, for any field with the primary as raw velocity. -/
theorem sourcePrimary_global_bound {raw : VectorField} (F : Field period D.T raw)
    (hraw : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t, (x, θ)) = A.vector (t, (x, θ))) :
    F.WordBound 6 (4*R) (fixedVelocityGradeCost R K.H0 1) 0 := by
  have hG := sourceProfiles_budget M hTime S A hR hS LM WM BC hRc hcost K α hα hgrowth hprimary
    1 le_rfl
  have hb := hG.high.remove_profile M.T_pos.le (K.high 1) (K.high_pos 1)
    (K.H0^(2*1)) (K.high_le_coarse 1 le_rfl)
  simp only [mul_one] at hb
  have ha : K.H0^2 ≤ 3*K.H0^(2*1) := by cas
  have hc := (hb.mono_amplitude (zero_le_one.trans hR) ha).fixed_velocity_grade
    (n := 1) (zero_le_one.trans hR) K.H0_pos.le
  exact (hc.changeTime hTime).of_raw_eq F
    (fun t x θ ↦ by rw [hraw, sourceProfiles_one_high])

/-- If `k⁻¹` times the primary has gradient within `Cp / k` of `Rv` along `Y`, the finite source
velocity has gradient within `(Cp + |c| C) / k` of `Rv`, with `c` the remainder derivative cost and
`C` the bound of the inverse frame. -/
theorem sourceVelocity_global_gradient_error (NB : Euler.TransversePacketJoin.NormalBudget D 6 R)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase R K.H0 BC.termCost N ≤ k ^ (1 / 100 : ℝ))
    (t : Icc (0 : ℝ) D.T) (Y : ℝ^3 → ℝ^3) (x : ℝ^3)
    (hY : HasFDerivAt Y (D.FInv.field t (Y x)) x) (Rv : ℝ^3 →L[ℝ] ℝ^3) (Cp : ℝ)
    (hprim : ‖fderiv ℝ (fun y ↦ k⁻¹ • A.vector (t, (Y y, k * ⟪D.m₀, Y y⟫_ℝ))) x - Rv‖ ≤ Cp / k) :
    ‖fderiv ℝ (fun y ↦ sourceVelocity M S A N k⁻¹ (t, (Y y, k * ⟪D.m₀, Y y⟫_ℝ))) x - Rv‖ ≤
      (Cp + |initializedRemainderDerivativeCost R K.H0| * NB.C) / k := by
  have hk0 : 0 < k := by linarith
  have hinv : ‖D.FInv.field t (Y x)‖ ≤ NB.C := by
    simpa [majorant] using NB.inverse_bound 0 t (Y x)
  have htail := sourcePrimaryRemainder_physical_fderiv M hTime S A hR hS LM WM BC hRc hcost K α hα
    hgrowth hprimary N hN k hk hbase t Y x hY.differentiableAt
  rw [hY.fderiv] at htail
  have htail' : ‖fderiv ℝ (fun y ↦ sourcePrimaryRemainder M S A N k⁻¹
      (t, (Y y, k*⟪D.m₀, Y y⟫_ℝ))) x‖ ≤ |initializedRemainderDerivativeCost R K.H0| *NB.C/k := by
    apply htail.trans
    calc
      _ ≤ (|initializedRemainderDerivativeCost R K.H0|/k)*‖D.FInv.field t (Y x)‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self _) hk0.le)
            (norm_nonneg _)
      _ ≤ (|initializedRemainderDerivativeCost R K.H0|/k)*NB.C :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by ring
  have hp := ((A.vectorField.smul k⁻¹).raw_graph_contDiff
    t k D.m₀).differentiable (by simp) (Y x)
  have hpd : DifferentiableAt ℝ (fun y ↦ k⁻¹ • A.vector (t, (Y y, k*⟪D.m₀, Y y⟫_ℝ))) x := by
    simpa only [Function.comp_def, Pi.smul_apply] using hp.comp x hY.differentiableAt
  have hr := ((sourcePrimaryRemainderField M hTime S A N hN k⁻¹).raw_graph_contDiff
    t k D.m₀).differentiable (by simp) (Y x)
  have hrd : DifferentiableAt ℝ
      (fun y ↦ sourcePrimaryRemainder M S A N k⁻¹ (t, (Y y, k*⟪D.m₀, Y y⟫_ℝ))) x := by
    simpa only [Function.comp_def] using hr.comp x hY.differentiableAt
  have he : (fun y ↦ sourceVelocity M S A N k⁻¹ (t, (Y y, k*⟪D.m₀, Y y⟫_ℝ))) =
      (fun y ↦ k⁻¹ • A.vector (t, (Y y, k*⟪D.m₀, Y y⟫_ℝ))) +
      (fun y ↦ sourcePrimaryRemainder M S A N k⁻¹ (t, (Y y, k*⟪D.m₀, Y y⟫_ℝ))) := by
    funext y
    dsimp only [sourcePrimaryRemainder, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    exact (add_sub_cancel _ _).symm
  rw [he, fderiv_add hpd hrd]
  have ha : ∀ A E R : ℝ^3 →L[ℝ] ℝ^3, A+E-R=(A-R)+E := by intros; abel
  rw [ha]
  exact (norm_add_le_of_le hprim htail').trans_eq (by ring)

end Source

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)
  (P : InitializedPacketBudget M hTime τ hτ hτT B δ ξ α)


/-- The primary velocity of the initialized packet has an unshifted word
bound at radius `4R` with the fixed grade-one cost. -/
private theorem initializedPrimary_global_bound :
    (vectorField τ hτ hτT B (initialData D δ hδ (α • ξ) hs)).WordBound
      6 (4*P.joined.R) (fixedVelocityGradeCost P.joined.R P.scales.H0 1) 0 :=
  sourcePrimary_global_bound M hTime _ _ P.joined.radius_bounds.1
    (P.joined.gradeBudget P.normal P.guards) P.mean P.mean_guards P.coefficients
    P.coefficientRadius_le P.termCost_le P.scales α P.alpha_pos P.growth
    (initializedPrimary_budget M D hTime τ hτ hτT B δ hδ ξ hs α P)
    _ (fun _ _ _ ↦ rfl)

/-- At every point, the gradient of the finite velocity differs from the
shear `α f'(kφ) v nᵀ` by at most the shear cost over `k`. -/
private theorem initializedVelocity_global_gradient_error (N : ℕ) (hN : 1 ≤ N)
    (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase P.joined.R P.scales.H0 P.coefficients.termCost N ≤ k ^ (1 / 100 : ℝ))
    (t : Icc (0 : ℝ) D.T) (Y : ℝ^3 → ℝ^3) (x : ℝ^3)
    (hY : HasFDerivAt Y (D.FInv.field t (Y x)) x) :
    ‖fderiv ℝ (fun y ↦ initializedVelocity M D τ hτ hτT B δ hδ ξ hs α N k⁻¹
      (t, (Y y, k*⟪D.m₀, Y y⟫_ℝ))) x -
      (α*deriv (profile δ) (k*⟪D.m₀, Y x⟫_ℝ)) •
        rankOne ℝ (canonicalVelocity τ hτ hτT B ξ hs t (Y x)) (D.normal.field t (Y x))‖ ≤
      initializedGlobalShearCost P.joined.R P.scales.H0 P.normal.C/k := by
  have hk0 : 0 < k := by linarith
  have hinv : ‖D.FInv.field t (Y x)‖ ≤ P.normal.C := by
    simpa [majorant] using P.normal.inverse_bound 0 t (Y x)
  have hr0 : 0 ≤ P.joined.R := zero_le_one.trans P.joined.radius_bounds.1
  have hc0 := fixedVelocityGradeCost_nonneg P.joined.R P.scales.H0 hr0 1
  exact (sourceVelocity_global_gradient_error M hTime _ _ P.joined.radius_bounds.1
    (P.joined.gradeBudget P.normal P.guards) P.mean P.mean_guards P.coefficients
    P.coefficientRadius_le P.termCost_le P.scales α P.alpha_pos P.growth
    (initializedPrimary_budget M D hTime τ hτ hτT B δ hδ ξ hs α P)
    P.normal N hN k hk hbase t Y x hY _ _
    (scaled_terminal_global_gradient_bound τ hτ hτT B δ hδ ξ hs α k hk0
      (4*P.joined.R) (fixedVelocityGradeCost P.joined.R P.scales.H0 1) P.normal.C
      (by positivity) hc0 (initializedPrimary_global_bound M D hTime τ hτ hτT B δ hδ ξ hs α P)
      t Y x hY hinv)).trans_eq
    (by unfold initializedGlobalShearCost; ring)

/-- At every point, the gradient of the exact velocity differs from the
shear by at most the shear cost over `k` plus the gradient of the correction
term. -/
theorem initializedExactPhysicalVelocity_global_gradient_error
    (Cagree : SourceCoefficientAgreement M D) (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (Q : Budget period D.T_pos
      (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk))
    (hbase : tailBase P.joined.R P.scales.H0 P.coefficients.termCost N ≤ k ^ (1 / 100 : ℝ))
    (t : Icc (0 : ℝ) D.T) (Y : ℝ^3 → ℝ^3) (x : ℝ^3)
    (hY : HasFDerivAt Y (D.FInv.field t (Y x)) x) :
    ‖fderiv ℝ (initializedExactPhysicalVelocity M D hTime τ hτ hτT B δ hδ ξ hs α
      Cagree N hN k hk Q t Y) x -
      (α*deriv (profile δ) (k*⟪D.m₀, Y x⟫_ℝ)) •
        rankOne ℝ (canonicalVelocity τ hτ hτT B ξ hs t (Y x)) (D.normal.field t (Y x))‖ ≤
      initializedGlobalShearCost P.joined.R P.scales.H0 P.normal.C/k +
        ‖fderiv ℝ (fun y ↦ k⁻¹ • D.F.field t (Y y)
          (Q.pointField period t (cylinderGraph period k D.m₀ (Y y)))) x‖ :=
  sourceExactPhysicalVelocity_gradient_error M hTime _ _ Cagree N hN k hk Q t Y x
    hY.differentiableAt _ _
    (initializedVelocity_global_gradient_error M D hTime τ hτ hτT B δ hδ ξ hs α P N hN k hk hbase t
      Y x hY)

end Euler.PacketTerminalDatum

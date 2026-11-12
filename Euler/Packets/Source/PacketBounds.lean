/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Budgets.BoundTransfer

public import Euler.Packets.Source.ProfileBudgets
import Euler.Packets.Source.Fields.Residual.Basic
public import Euler.Packets.Source.Fields.Constraints.Solenoidal
public import Euler.Packets.Profile.Tail.Estimates
public import Euler.Packets.Primary.Bounds.NormalDriftBounds

/-!
# Bounds on the source packet

With every profile budgeted at the radius `R` (`sourceProfiles_budget`), the normalized source
packet is bounded and its normal component is of size `1/k`, as in (3.44), and the truncated
expansion (3.34) leaves a residual (3.45) of size `exp(-(7/10) X log k)`, as `R_k` in §3.6. The
residual is the sum of the uncancelled tail grades `N+1, ..., 2N+2`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Finset Euler.PacketPointJets Euler.PacketProfileRecursion Euler.PacketTimeProfile
  Euler.ParameterWordGevrey Euler.PacketCoarseMajorant

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Euler.TransversePacketProvider.Data U} (hTime : M.T = D.T)
  (S : Euler.TransversePacketProvider.Solver P D)
  (A : Euler.TransversePacketProvider.Solution P D 0)

/-- The tail sum of the recursive grades as a field. -/
@[expose] def sourceTailSumField (N : ℕ) (κ : ℝ) :
    Field P M.T (fun z ↦ ∑ n ∈ Ico (N+1) (2*N+3), κ^n •
      recursiveGrade (sourceOperators M S) N (sourceProfiles M S A) z n) :=
  ProfileRegularity.tailSumField M.T_pos (fun i _ ↦ sourceProfileWitness M hTime S A i)
    (sourceCoefficientData M S hTime) (profiles_zero _ _) κ

/-- The full momentum residual of the source packet as a field. -/
@[expose] def sourceResidualField (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (κ : ℝ) (hκ : κ ≠ 0) :
    Field P M.T (fun z ↦ slicedMomentumResidual (Icc (0 : ℝ) M.T) κ
      ((sourceOperators M S).inverseFrame z) ((sourceOperators M S).strain z)
      ((sourceOperators M S).normal z)
      (fieldSum (N+1) κ (assembledVelocity N (sourceProfiles M S A)))
      (fieldSum (N+1) κ (assembledPressure N (sourceProfiles M S A))) z) :=
  (sourceTailSumField M hTime S A N κ).congr
    (by exact source_residual_tail M hTime S A Ag N hN κ hκ)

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

include hR hS WM hRc hcost hα hgrowth hprimary

/-- The normalized source packet is bounded. -/
theorem sourcePacket_normalized_bound (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase R K.H0 BC.termCost N ≤ k ^ (1 / 100 : ℝ)) :
    ((sourcePacketPullbackField M hTime S A N k⁻¹).smul k).WordBound 6 (4*R)
      (BC.multiplierCost*(fixedVelocityGradeCost R K.H0 1+fixedVelocityGradeCost R K.H0 2+1))
        0 :=
  (ProfileRegularity.normalizedVelocity_bound M.T_pos
    (fun i _ ↦ sourceProfileWitness M hTime S A i)
    (fun i _ hi ↦ sourceProfiles_budget M hTime S A hR hS LM WM BC hRc hcost K α hα hgrowth
      hprimary i hi) hR (profiles_zero _ _) hN BC hRc k hk hbase).of_raw_eq _
    (fun _ _ _ ↦ rfl)

/-- The normal component of the normalized source packet is of size `1/k`. -/
theorem sourcePacket_normal_bound (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase R K.H0 BC.termCost N ≤ k ^ (1 / 100 : ℝ)) :
    (((sourcePacketPullbackField M hTime S A N k⁻¹).smul k).map
      (normalComponentMap D.m₀)).WordBound 6 (4*R)
        (BC.multiplierCost*(fixedVelocityGradeCost R K.H0 2+2)/k) 0 := by
  have ht : ∀ (t : Icc (0 : ℝ) M.T) x θ, inner ℝ D.m₀ ((sourceOperators M S).inverseFrame
      (t, (x, θ)) ((sourceProfiles M S A 1).high (t, (x, θ)))) = 0 := by
    intro t x θ
    have h := source_high_tangent M hTime S A 1 t x θ
    change inner ℝ ((D.FInv.field (D.clamp t) x).adjoint D.m₀) _ = 0 at h
    rwa [ContinuousLinearMap.adjoint_inner_left] at h
  exact (ProfileRegularity.normalizedNormal_bound M.T_pos
    (fun i _ ↦ sourceProfileWitness M hTime S A i)
    (fun i _ hi ↦ sourceProfiles_budget M hTime S A hR hS LM WM BC hRc hcost K α hα hgrowth
      hprimary i hi) hR (profiles_zero _ _)
    (by simp only [sourceProfiles, profiles_one, primaryProfile]) hN BC hRc D.m₀ D.m₀_unit.le ht
    k hk hbase).of_raw_eq _ (fun _ _ _ ↦ rfl)

/-- The normalized residual of the source packet is of size `exp(-(7/10) X log k)`. -/
theorem sourceResidual_normalized_bound (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k X : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase R K.H0 BC.termCost N ≤ k ^ (1 / 100 : ℝ))
    (hcoef : BC.multiplierCost ≤ k ^ (1 / 100 : ℝ)) (hX : 6 ≤ X) (hNX : X - 1 ≤ (N : ℝ)) :
    (((sourceCoefficientData M S hTime).inverse.multiply
      (sourceResidualField M hTime S A Ag N hN k⁻¹ (inv_ne_zero (by linarith)))).smul k).WordBound
        6 (4*R) (Real.exp (-(7/10)*X*Real.log k)) 0 :=
  (ProfileRegularity.normalized_tail_bound M.T_pos
    (fun i _ ↦ sourceProfileWitness M hTime S A i) BC
    (fun i _ hi ↦ sourceProfiles_budget M hTime S A hR hS LM WM BC hRc hcost K α hα hgrowth
      hprimary i hi) hN hR hRc (profiles_zero _ _)
    (by simp only [sourceProfiles, profiles_one, primaryProfile]) k X hk hbase hcoef hX
    hNX).of_path_eq _ rfl

end Euler.PacketCylinderField

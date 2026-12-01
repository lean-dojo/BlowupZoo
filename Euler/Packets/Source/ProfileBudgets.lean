/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.High.PartBounds

public import Euler.Packets.Profile.Step.Budget
import Euler.Packets.Profile.GevreyProfileChoice
public import Euler.Packets.Source.Fields.Regularity.Basic

/-!
# A uniform radius for the source profiles

One radius `R` bounds the profiles of every grade of the source recursion, as in (3.39). The
inputs are the source budgets, the grade budget of the transverse solver and the grade one budget
of the primary; no estimate on a later forcing or solution is assumed. The proof is induction on
the grade with `ProfileBudget.step`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketPointJets Euler.PacketProfileRecursion Euler.PacketTimeProfile
  Euler.ParameterWordGevrey Euler.PacketShiftArithmetic

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Euler.TransversePacketProvider.Data U} (hTime : M.T = D.T)
  (S : Euler.TransversePacketProvider.Solver P D)
  (A : Euler.TransversePacketProvider.Solution P D 0)
  {g : C(Icc (0 : ℝ) D.T, ℝ)} {hg : ∀ t, 0 < g t} {R : ℝ} (hR : 1 ≤ R)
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

/-- Every source profile of grade at least one has a budget at the radius `R`. -/
theorem sourceProfiles_budget (p : ℕ) : 1 ≤ p →
    ProfileBudget (sourceProfileWitness M hTime S A p) K R p := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp
    obtain rfl | hp2 : p = 1 ∨ 2 ≤ p := by omega
    · exact hprimary.transfer M.T_pos _ (by simp only [sourceProfiles, profiles_one])
    let a := sourceProfiles M S A
    let O := sourceOperators M S
    have he : a p = Euler.PacketProfileRecursion.step O p a := profiles_eq_step O _ p hp2
    have hc₀ : (a 0).corrector = 0 := by simp only [a, sourceProfiles, profiles_zero]; rfl
    have hB₁ : (a 1).mean = 0 := by simp only [a, sourceProfiles, profiles_one, primaryProfile]
    exact (ProfileBudget.step M D hTime S g hg R hR hS LM WM (sourceCoefficientData M S hTime) BC
      rfl rfl rfl hRc hcost K hp2 (fun i _ ↦ sourceProfileWitness M hTime S A i)
      (fun i hi hi1 ↦ ih i hi hi1) hc₀ hB₁
      (fun i _ t x θ ↦ source_high_tangent M hTime S A i t x θ) (α*meanScale K.H0 p)
      (K.gradeFactor_pos α hα p) (K.high_timeProfile_eq hTime g α hgrowth p)
      ((sourceProfileWitness M hTime S A p).congr he)).transfer M.T_pos _ he.symm

/-- Every source profile has a pressure budget at the radius `R` when the solver also has the
angular budget and the primary angular pressure has the grade one bound. -/
theorem sourcePressureBudget_exists (hSA : S.AngularBudget g hg R)
    (hA1 : (A.angularField.normalized D.T_pos.le (α • g)
      (fun t ↦ mul_pos hα (hg t))).WordBound 6 R 1 (highShift 1)) (p : ℕ) :
    Nonempty (PressureBudget P M.T M.T_pos.le D.m₀ (sourceProfiles M S A p) K R p) := by
  let a := sourceProfiles M S A
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have ha0 : a 0 = 0 := profiles_zero _ _
  obtain rfl | rfl | hp : p = 0 ∨ p = 1 ∨ 2 ≤ p := by omega
  · have hb : pressureGradient (a 0).meanPressure = 0 := by
      rw [ha0]
      funext z
      simp [pressureGradient, pressureJet_zero]
    have han : (fun z ↦ (pressureJet (a 0).highPressure z).2 angleDirection • D.m₀) = 0 := by
      rw [ha0]
      funext z
      simp [pressureJet_zero]
    let Q := (Field.zero P M.T).congr (fun _ _ _ ↦ congrFun hb _)
    let Z : Field P M.T (fun z ↦ (pressureJet (a 0).highPressure z).2 angleDirection • D.m₀) :=
      (Field.zero P M.T).congr (fun _ _ _ ↦ congrFun han _)
    exact ⟨⟨Q, Z, (Field.wordBound_normalized_of_zero Q (fun _ _ _ ↦ congrFun hb _)
        M.T_pos.le (K.mean 0) (K.mean_pos 0) 6 R (meanShift 0)).mono_amplitude hR0 zero_le_one,
      (Field.wordBound_normalized_of_zero Z (fun _ _ _ ↦ congrFun han _)
        M.T_pos.le (K.high 0) (K.high_pos 0) 6 R (highShift 0)).mono_amplitude hR0 zero_le_one⟩⟩
  · have hb : pressureGradient (a 1).meanPressure = 0 := by
      have h1 : (a 1).meanPressure = 0 := by simp only [a, sourceProfiles, profiles_one]; rfl
      rw [h1]
      funext z
      simp [pressureGradient, pressureJet_zero]
    let Q := (Field.zero P M.T).congr (fun _ _ _ ↦ congrFun hb _)
    have ht : timeProfileChange (α • g) hTime.symm = K.high 1 := by
      rw [← hgrowth, timeProfileChange_roundtrip]
      exact ContinuousMap.ext (fun t ↦ (K.high_one t).symm)
    have he : (a 1).highPressure = A.scalar := by simp only [a, sourceProfiles, profiles_one]; rfl
    let Z : Field P M.T (fun z ↦ (pressureJet (a 1).highPressure z).2 angleDirection • D.m₀) :=
      (A.angularField.changeTime hTime.symm).congr (fun _ _ _ ↦ by rw [he])
    exact ⟨⟨Q, Z, (Field.wordBound_normalized_of_zero Q (fun _ _ _ ↦ congrFun hb _)
        M.T_pos.le (K.mean 1) (K.mean_pos 1) 6 R (meanShift 1)).mono_amplitude hR0 zero_le_one,
      (hA1.normalized_changeTime D.T_pos.le (α • g) (fun t ↦ mul_pos hα (hg t)) hTime.symm
        M.T_pos.le (K.high 1) (K.high_pos 1) ht).of_path_eq _ rfl⟩⟩
  have he : sourceProfiles M S A p =
      Euler.PacketProfileRecursion.step (sourceOperators M S) p (sourceProfiles M S A) :=
    profiles_eq_step _ _ p hp
  have hc₀ : (a 0).corrector = 0 := by rw [ha0]; rfl
  have hB₁ : (a 1).mean = 0 := by simp only [a, sourceProfiles, profiles_one, primaryProfile]
  obtain ⟨B⟩ := ProfileBudget.nonempty_pressureBudget M D hTime S g hg R hR hSA LM WM
    (sourceCoefficientData M S hTime) BC rfl rfl hRc hcost K hp
    (fun i _ ↦ sourceProfileWitness M hTime S A i)
    (fun i _ hi1 ↦ sourceProfiles_budget M hTime S A hR hS LM WM BC hRc hcost K α hα hgrowth
      hprimary i hi1) hc₀ hB₁
    (fun i _ t x θ ↦ source_high_tangent M hTime S A i t x θ) (α*meanScale K.H0 p)
    (K.gradeFactor_pos α hα p) (K.high_timeProfile_eq hTime g α hgrowth p)
  exact ⟨{
    mean := B.mean.congr (fun _ _ _ ↦ by rw [he])
    angular := B.angular.congr (fun _ _ _ ↦ by rw [he])
    mean_bound := B.mean_bound.of_path_eq _ rfl
    angular_bound := B.angular_bound.of_path_eq _ rfl }⟩

end Euler.PacketCylinderField

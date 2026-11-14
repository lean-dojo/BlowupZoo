/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Budgets.BoundTransfer

public import Euler.Packets.Time.BudgetTimeChange
public import Euler.Packets.Grades.Forcing.ForcingBounds
public import Euler.Packets.Grades.Forcing.MeanGradeBounds
public import Euler.Transverse.Packets.Solution

/-!
# One recursion step preserves the budget

One quantitative step of the recursion of §3.5 at grade `p ≥ 2`. The mean solve of (3.37) and a
transverse solver for (3.38) take the budgets of the earlier grades to a budget for grade `p` with
the shifts of (3.39). The only property of the transverse solver used is `Solver.GradeBudget`: a
forcing with a unit bound at the profile `c g` gives a solution whose five fields have unit bounds.
Both the forward solver and the joined solver have it.

## Main definitions

* `Euler.TransversePacketProvider.Solver.GradeBudget`,
  `Euler.TransversePacketProvider.Solver.AngularBudget`: the budget properties of a transverse
  solver.
* `Euler.PacketCylinderField.PressureBudget`: word bounds on the pressures of one grade.

## Main results

* `Euler.PacketCylinderField.ProfileBudget.step`: the budget of grade `p` from those of the lower
  grades.
* `Euler.PacketCylinderField.ProfileBudget.nonempty_pressureBudget`: the pressure budget of grade
  `p`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

open Set Euler.PacketPointJets Euler.PacketProfileRecursion Euler.PacketTimeProfile
  Euler.PacketShiftArithmetic Euler.ParameterWordGevrey Euler.PacketCylinderField

namespace Euler.TransversePacketProvider.Solver

variable {P : ℝ} [Fact (0 < P)] {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U}

/-- The solver `S` has the grade budget at radius `R` for the time profile `g`: a forcing of
grade `p ≥ 2` with a unit bound at the profile `c g` gives a solution whose velocity, its time
derivative, curl corrector, its time derivative and pressure gradient have unit bounds at the
shift of grade `p`. -/
@[expose] def GradeBudget (S : Solver P D) (g : C(Icc (0 : ℝ) D.T, ℝ)) (hg : ∀ t, 0 < g t) (R : ℝ) :
    Prop :=
  ∀ (raw : VectorField) (G : Forcing P D raw) (F : Field P D.T raw) (c : ℝ) (hc : 0 < c)
    (p : ℕ), 2 ≤ p →
    (F.normalized D.T_pos.le (c • g) (fun t ↦ mul_pos hc (hg t))).WordBound
      6 R 1 (highForceShift p) →
    ((S.solve G).vectorField.normalized D.T_pos.le (c • g) (fun t ↦ mul_pos hc (hg t))).WordBound
      6 R 1 (highShift p) ∧
    ((S.solve G).vectorDerivativeField.normalized D.T_pos.le (c • g)
      (fun t ↦ mul_pos hc (hg t))).WordBound 6 R 1 (highShift p) ∧
    ((S.solve G).correctorField.normalized D.T_pos.le (c • g)
      (fun t ↦ mul_pos hc (hg t))).WordBound 6 R 1 (highShift p) ∧
    ((S.solve G).correctorDerivativeField.normalized D.T_pos.le (c • g)
      (fun t ↦ mul_pos hc (hg t))).WordBound 6 R 1 (highShift p) ∧
    ((S.solve G).scalarGradientField.normalized D.T_pos.le (c • g)
      (fun t ↦ mul_pos hc (hg t))).WordBound 6 R 1 (highShift p)

/-- The solver `S` has the angular budget at radius `R` for the time profile `g`: a forcing of
grade `p ≥ 2` with a unit bound at the profile `c g` gives a solution whose angular pressure force
has a unit bound at the shift of grade `p`. -/
@[expose]
def AngularBudget (S : Solver P D) (g : C(Icc (0 : ℝ) D.T, ℝ)) (hg : ∀ t, 0 < g t) (R : ℝ) :
    Prop :=
  ∀ (raw : VectorField) (G : Forcing P D raw) (F : Field P D.T raw) (c : ℝ) (hc : 0 < c)
    (p : ℕ), 2 ≤ p →
    (F.normalized D.T_pos.le (c • g) (fun t ↦ mul_pos hc (hg t))).WordBound
      6 R 1 (highForceShift p) →
    ((S.solve G).angularField.normalized D.T_pos.le (c • g)
      (fun t ↦ mul_pos hc (hg t))).WordBound 6 R 1 (highShift p)

end Euler.TransversePacketProvider.Solver

namespace Euler.PacketCylinderField

/-- Word bounds on the mean and angular pressure at one grade. -/
structure PressureBudget (P T : ℝ) [Fact (0 < P)] (hT : 0 ≤ T) (m : ℝ^3)
    (a : Profile) (S : Scales (Icc (0 : ℝ) T)) (R : ℝ) (p : ℕ) where
  /-- The gradient of the mean pressure `q̄_p` as a packet field. -/
  mean : Field P T (pressureGradient a.meanPressure)
  /-- The angular pressure force `∂θ π_p m` as a packet field. -/
  angular : Field P T (fun z ↦ (pressureJet a.highPressure z).2 angleDirection • m)
  /-- Unit word bound for the mean pressure gradient normalized by the mean time profile. -/
  mean_bound : (mean.normalized hT (S.mean p) (S.mean_pos p)).WordBound 6 R 1 (meanShift p)
  /-- Unit word bound for the angular pressure force normalized by the high time profile. -/
  angular_bound : (angular.normalized hT (S.high p) (S.high_pos p)).WordBound 6 R 1 (highShift p)

end Euler.PacketCylinderField

namespace Euler.PacketCylinderField.ProfileBudget

/-- The two forcings of the grade `p` step from the budgets of the lower grades: the mean forcing
is admissible, its solve is the mean step and its three outputs have unit bounds at the mean
profile; the high forcing is admissible and has a field on `[0, D.T]` with a unit bound at the
profile `c g`. -/
private theorem exists_grade_forcings
    {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (D : Euler.TransversePacketProvider.Data U) (hTime : M.T = D.T)
    (g : C(Icc (0 : ℝ) D.T, ℝ)) (hg : ∀ t, 0 < g t) (R : ℝ) (hR : 1 ≤ R)
    (LM : Euler.MeanPacketProvider.Budget M 6 R)
    (WM : Euler.MeanPacketProvider.Budget.GradeGuards LM)
    {O : Operators} (C : CoefficientData P M.T O) (BC : CoefficientBudget C)
    (hmean : O.meanSolve = Euler.MeanPacketProvider.meanSolve M)
    (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R) (hcost : BC.termCost ≤ R)
    (K : Scales (Icc (0 : ℝ) M.T))
    {p : ℕ} {a : ℕ → Profile} (hp : 2 ≤ p)
    (G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (a i))
    (hG : ∀ i (hi : i < p), 1 ≤ i → ProfileBudget (G i hi) K R i)
    (hc₀ : (a 0).corrector = 0) (hB₁ : (a 1).mean = 0)
    (hA : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) M.T) x θ,
      inner ℝ (O.normal (t, (x, θ))) ((a i).high (t, (x, θ))) = 0)
    (c : ℝ) (hc : 0 < c)
    (hprofile : timeProfileChange (K.high p) hTime = c • g) :
    ∃ GM : Euler.MeanPacketProvider.Forcing M (meanForce O p a),
      O.meanSolve (meanForce O p a) = (GM.vector, GM.scalar) ∧
      (((GM.vectorCylinderField P).normalized M.T_pos.le (K.mean p) (K.mean_pos p)).WordBound
          6 R 1 (meanShift p) ∧
        ((GM.vectorDerivativeCylinderField P).normalized M.T_pos.le (K.mean p)
          (K.mean_pos p)).WordBound 6 R 1 (meanShift p) ∧
        ((GM.pressureGradientCylinderField P).normalized M.T_pos.le (K.mean p)
          (K.mean_pos p)).WordBound 6 R 1 (meanShift p)) ∧
      Nonempty (Euler.TransversePacketProvider.Forcing P D (highForce O p a)) ∧
      ∃ HF : Field P D.T (highForce O p a),
        (HF.normalized D.T_pos.le (c • g) (fun t ↦ mul_pos hc (hg t))).WordBound
          6 R 1 (highForceShift p) := by
  let F := ProfileRegularity.prefixFields G
  let V := G (p-1) (by omega)
  have hV := hG (p-1) (by omega) (by omega)
  have BF : PrefixBound F M.T_pos.le K R := {
    high := fun i hi hi1 ↦ (hG i hi hi1).high
    mean := fun i hi hi2 ↦ (hG i hi (by omega)).mean
    corrector := fun i hi hi1 ↦ (hG i hi hi1).corrector
  }
  have hB : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) M.T) x θ,
      (a i).mean (t, (x, θ)) = (a i).mean (t, (x, 0)) := fun i hi ↦ (G i hi).mean_angle
  let MF := F.meanForce C (by omega) M.T_pos V.correctorDerivative V.corrector_time V.pressure
  have hMF : (MF.normalized M.T_pos.le (K.mean p) (K.mean_pos p)).WordBound
      6 R 1 (meanForceShift p) :=
    BF.meanForce_bound hp M.T_pos V.correctorDerivative V.corrector_time V.pressure BC
      hV.correctorDerivative hV.pressure hR hRc hcost hc₀ hB₁ hA hB
  let hm : Nonempty (Euler.MeanPacketProvider.Forcing M (meanForce O p a)) :=
    ⟨F.meanForcing M C (by omega) V.correctorDerivative V.corrector_time V.pressure⟩
  let GM := Classical.choice hm
  have hMeanSolve : O.meanSolve (meanForce O p a) = (GM.vector, GM.scalar) := by
    rw [hmean, Euler.MeanPacketProvider.meanSolve_of_admissible M _ hm]
  let newMean : Field P M.T (meanResult O p a).1 := (GM.vectorCylinderField P).congr
    (fun t x θ ↦ by change (O.meanSolve (meanForce O p a)).1 _ = _; rw [hMeanSolve])
  have hmBounds := LM.grade_bounds WM K GM MF p hp hMF
  let HF := F.highForce C hp M.T_pos V.correctorDerivative V.corrector_time V.pressure newMean
  have hHF : (HF.normalized M.T_pos.le (K.high p) (K.high_pos p)).WordBound
      6 R 1 (highForceShift p) :=
    BF.highForce_bound hp M.T_pos V.correctorDerivative V.corrector_time V.pressure BC
      hV.correctorDerivative hV.pressure hR hRc hcost hc₀ hB₁ hA hB newMean
      (hmBounds.1.of_path_eq _ rfl)
  refine ⟨GM, hMeanSolve, hmBounds,
    ⟨F.highForcing M D hTime C hp V.correctorDerivative V.corrector_time V.pressure hmean
      (ProfileRegularity.prefixLocality G) V.pressure_zero⟩, HF.changeTime hTime, ?_⟩
  exact hHF.normalized_changeTime M.T_pos.le (K.high p) (K.high_pos p) hTime D.T_pos.le
    (c • g) (fun t ↦ mul_pos hc (hg t)) hprofile

/-- The budget of grade `p` from the budgets of the lower grades. -/
theorem step
    {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (D : Euler.TransversePacketProvider.Data U) (hTime : M.T = D.T)
    (S : Euler.TransversePacketProvider.Solver P D) (g : C(Icc (0 : ℝ) D.T, ℝ))
    (hg : ∀ t, 0 < g t) (R : ℝ) (hR : 1 ≤ R) (hS : S.GradeBudget g hg R)
    (LM : Euler.MeanPacketProvider.Budget M 6 R)
    (WM : Euler.MeanPacketProvider.Budget.GradeGuards LM)
    {O : Operators} (C : CoefficientData P M.T O) (BC : CoefficientBudget C)
    (hmean : O.meanSolve = Euler.MeanPacketProvider.meanSolve M)
    (hhigh : O.highSolve = S.highSolve)
    (hcorrector : O.curlCorrector = D.curlCorrector P)
    (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R) (hcost : BC.termCost ≤ R)
    (K : Scales (Icc (0 : ℝ) M.T))
    {p : ℕ} {a : ℕ → Profile} (hp : 2 ≤ p)
    (G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (a i))
    (hG : ∀ i (hi : i < p), 1 ≤ i → ProfileBudget (G i hi) K R i)
    (hc₀ : (a 0).corrector = 0) (hB₁ : (a 1).mean = 0)
    (hA : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) M.T) x θ,
      inner ℝ (O.normal (t, (x, θ))) ((a i).high (t, (x, θ))) = 0)
    (c : ℝ) (hc : 0 < c)
    (hprofile : timeProfileChange (K.high p) hTime = c • g)
    (H : ProfileRegularity P M.T M.T_pos.le D.support (Euler.PacketProfileRecursion.step O p a)) :
    ProfileBudget H K R p := by
  obtain ⟨GM, hMeanSolve, hmBounds, hh, HF, hHF⟩ := exists_grade_forcings M D hTime g hg R hR
    LM WM C BC hmean hRc hcost K hp G hG hc₀ hB₁ hA c hc hprofile
  let GH := Classical.choice hh
  have hcg : ∀ t, 0 < (c • g) t := fun t ↦ mul_pos hc (hg t)
  have hj := hS _ GH HF c hc p hp hHF
  have hback : timeProfileChange (c • g) hTime.symm = K.high p := by
    rw [← hprofile, timeProfileChange_roundtrip]
  have hv := hj.1.normalized_changeTime D.T_pos.le (c • g) hcg
    hTime.symm M.T_pos.le (K.high p) (K.high_pos p) hback
  have hvt := hj.2.1.normalized_changeTime D.T_pos.le (c • g) hcg
    hTime.symm M.T_pos.le (K.high p) (K.high_pos p) hback
  have hcv := hj.2.2.1.normalized_changeTime D.T_pos.le (c • g) hcg
    hTime.symm M.T_pos.le (K.high p) (K.high_pos p) hback
  have hct := hj.2.2.2.1.normalized_changeTime D.T_pos.le (c • g) hcg
    hTime.symm M.T_pos.le (K.high p) (K.high_pos p) hback
  have hpv := hj.2.2.2.2.normalized_changeTime D.T_pos.le (c • g) hcg
    hTime.symm M.T_pos.le (K.high p) (K.high_pos p) hback
  have hHighSolve : O.highSolve (highForce O p a) =
      ((S.solve GH).vector, (S.solve GH).scalar) := by
    rw [hhigh, S.highSolve_of_admissible hh]
  have hHighVal : (Euler.PacketProfileRecursion.step O p a).high =
      (S.solve GH).vector := congrArg Prod.fst hHighSolve
  have hMeanVal : (Euler.PacketProfileRecursion.step O p a).mean = GM.vector :=
    congrArg Prod.fst hMeanSolve
  have hCorrectorVal : (Euler.PacketProfileRecursion.step O p a).corrector =
      D.curlCorrector P ((S.solve GH).vector) := by
    change O.curlCorrector (O.highSolve (highForce O p a)).1 = _
    rw [hcorrector, hHighSolve]
  have hPressureVal : pressureGradient (Euler.PacketProfileRecursion.step O p a).highPressure =
      pressureGradient ((S.solve GH).scalar) :=
    congrArg pressureGradient (congrArg Prod.snd hHighSolve)
  let highBase : Field P M.T (Euler.PacketProfileRecursion.step O p a).high :=
    (((S.solve GH).vectorField).changeTime hTime.symm).congr
      (fun t x θ ↦ congrFun hHighVal (t, (x, θ)))
  let meanBase : Field P M.T (Euler.PacketProfileRecursion.step O p a).mean :=
    (GM.vectorCylinderField P).congr (fun t x θ ↦ congrFun hMeanVal (t, (x, θ)))
  let correctorBase : Field P M.T (Euler.PacketProfileRecursion.step O p a).corrector :=
    (((S.solve GH).correctorField).changeTime hTime.symm).congr
      (fun t x θ ↦ congrFun hCorrectorVal (t, (x, θ)))
  have hHighTime : TimeDerivative M.T_pos.le highBase
      (((S.solve GH).vectorDerivativeField).changeTime hTime.symm) :=
    ((S.solve GH).vectorField).changeTime_derivative
      ((S.solve GH).vectorDerivativeField) hTime.symm D.T_pos.le M.T_pos.le
      ((S.solve GH).vectorField_time)
  have hMeanTime : TimeDerivative M.T_pos.le meanBase (GM.vectorDerivativeCylinderField P) :=
    GM.vectorCylinderField_time P
  have hCorrectorTime : TimeDerivative M.T_pos.le correctorBase
      (((S.solve GH).correctorDerivativeField).changeTime hTime.symm) :=
    ((S.solve GH).correctorField).changeTime_derivative
      ((S.solve GH).correctorDerivativeField) hTime.symm D.T_pos.le M.T_pos.le
      ((S.solve GH).correctorField_time)
  exact {
    high := hv.normalized_of_raw_eq H.high M.T_pos.le (K.high p) (K.high_pos p)
      (fun t x θ ↦ congrFun hHighVal (t, (x, θ)))
    highDerivative := hvt.normalized_of_raw_eq H.highDerivative M.T_pos.le (K.high p)
      (K.high_pos p) (TimeDerivative.raw_eq (hT := M.T_pos) H.high_time hHighTime)
    mean := hmBounds.1.normalized_of_raw_eq H.mean M.T_pos.le (K.mean p) (K.mean_pos p)
      (fun t x θ ↦ congrFun hMeanVal (t, (x, θ)))
    meanDerivative := hmBounds.2.1.normalized_of_raw_eq H.meanDerivative M.T_pos.le (K.mean p)
      (K.mean_pos p) (TimeDerivative.raw_eq (hT := M.T_pos) H.mean_time hMeanTime)
    corrector := hcv.normalized_of_raw_eq H.corrector M.T_pos.le (K.high p) (K.high_pos p)
      (fun t x θ ↦ congrFun hCorrectorVal (t, (x, θ)))
    correctorDerivative := hct.normalized_of_raw_eq H.correctorDerivative M.T_pos.le
      (K.high p) (K.high_pos p)
      (TimeDerivative.raw_eq (hT := M.T_pos) H.corrector_time hCorrectorTime)
    pressure := hpv.normalized_of_raw_eq H.pressure M.T_pos.le (K.high p) (K.high_pos p)
      (fun t x θ ↦ congrFun hPressureVal (t, (x, θ)))
  }

/-- The pressures of the grade `p` step have a pressure budget when the solver has the
angular budget. -/
theorem nonempty_pressureBudget
    {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (D : Euler.TransversePacketProvider.Data U) (hTime : M.T = D.T)
    (S : Euler.TransversePacketProvider.Solver P D) (g : C(Icc (0 : ℝ) D.T, ℝ))
    (hg : ∀ t, 0 < g t) (R : ℝ) (hR : 1 ≤ R) (hS : S.AngularBudget g hg R)
    (LM : Euler.MeanPacketProvider.Budget M 6 R)
    (WM : Euler.MeanPacketProvider.Budget.GradeGuards LM)
    {O : Operators} (C : CoefficientData P M.T O) (BC : CoefficientBudget C)
    (hmean : O.meanSolve = Euler.MeanPacketProvider.meanSolve M)
    (hhigh : O.highSolve = S.highSolve)
    (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R) (hcost : BC.termCost ≤ R)
    (K : Scales (Icc (0 : ℝ) M.T))
    {p : ℕ} {a : ℕ → Profile} (hp : 2 ≤ p)
    (G : ∀ i, i < p → ProfileRegularity P M.T M.T_pos.le D.support (a i))
    (hG : ∀ i (hi : i < p), 1 ≤ i → ProfileBudget (G i hi) K R i)
    (hc₀ : (a 0).corrector = 0) (hB₁ : (a 1).mean = 0)
    (hA : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) M.T) x θ,
      inner ℝ (O.normal (t, (x, θ))) ((a i).high (t, (x, θ))) = 0)
    (c : ℝ) (hc : 0 < c)
    (hprofile : timeProfileChange (K.high p) hTime = c • g) :
    Nonempty (PressureBudget P M.T M.T_pos.le D.m₀
      (Euler.PacketProfileRecursion.step O p a) K R p) := by
  obtain ⟨GM, hMeanSolve, hmBounds, hh, HF, hHF⟩ := exists_grade_forcings M D hTime g hg R hR
    LM WM C BC hmean hRc hcost K hp G hG hc₀ hB₁ hA c hc hprofile
  let GH := Classical.choice hh
  have hcg : ∀ t, 0 < (c • g) t := fun t ↦ mul_pos hc (hg t)
  have hback : timeProfileChange (c • g) hTime.symm = K.high p := by
    rw [← hprofile, timeProfileChange_roundtrip]
  have hangular := (hS _ GH HF c hc p hp hHF).normalized_changeTime D.T_pos.le (c • g) hcg
    hTime.symm M.T_pos.le (K.high p) (K.high_pos p) hback
  have hHighSolve : O.highSolve (highForce O p a) =
      ((S.solve GH).vector, (S.solve GH).scalar) := by
    rw [hhigh, S.highSolve_of_admissible hh]
  have hhighPressure : (Euler.PacketProfileRecursion.step O p a).highPressure =
      (S.solve GH).scalar := congrArg Prod.snd hHighSolve
  have hmeanPressure : (Euler.PacketProfileRecursion.step O p a).meanPressure = GM.scalar :=
    congrArg Prod.snd hMeanSolve
  exact ⟨{
    mean := (GM.pressureGradientCylinderField P).congr
      (fun t x θ ↦ congrFun (congrArg pressureGradient hmeanPressure) (t, (x, θ)))
    angular := ((S.solve GH).angularField.changeTime hTime.symm).congr
      (fun _ _ _ ↦ by rw [hhighPressure])
    mean_bound := hmBounds.2.2.of_path_eq _ rfl
    angular_bound := hangular.of_path_eq _ rfl }⟩

end Euler.PacketCylinderField.ProfileBudget

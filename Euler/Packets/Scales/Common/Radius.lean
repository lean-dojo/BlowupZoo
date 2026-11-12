/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Joined.GradeBounds

/-!
# A common radius for the packet budgets

The mean packet budget, the joined transverse budget and the nonlinear coefficient budget each come
with their own external radius. Their Gevrey bounds only get weaker as the radius grows, so each
budget can be enlarged to any larger radius while every coefficient, inverse constant and source
solver stays the same (`enlargeRadius`). All the fixed source quantities add up to one threshold
`commonRadius`. Any target radius above it closes the linear grade guards of both budgets and the
coefficient guards of the nonlinear terms at once (`commonRadius_guards`). None of the summands
depends on the new radius, the forcing amplitude or the recursive grade.

## Main definitions

* `Euler.MeanPacketProvider.Budget.enlargeRadius`,
  `Euler.TransversePacketJoin.Budget.enlargeRadius`,
  `Euler.TransversePacketJoin.NormalBudget.enlargeRadius`: the budgets at a larger radius.
* `Euler.PacketCommonRadius.commonRadius`: the sum of the fixed source quantities.

## Main results

* `Euler.PacketCommonRadius.commonRadius_guards`: every radius above `commonRadius` meets the
  grade guards of the enlarged budgets and the coefficient guards.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.MeanPacketProvider.Budget

variable {D : Data} {q : ℕ} {R : ℝ} (M : Budget D q R)

/-- The mean budget at a larger radius `R'`. Only the three upper-radius guards change; every
coefficient, inverse constant and source solver is kept. -/
@[expose] def enlargeRadius (R' : ℝ) (h : R ≤ R') : Budget D q R' where
  toSobolevData := { M.toSobolevData with
    radius_budget := M.radius_budget.trans h
    acceleration_budget := M.acceleration_budget.trans h
    continuous_acceleration_budget := M.continuous_acceleration_budget.trans h }
  forcing_one := M.forcing_one
  forcing_time := M.forcing_time

/-- Enlarging the radius keeps the velocity cost. -/
@[simp] theorem enlargeRadius_velocityCost (R' : ℝ) (h : R ≤ R') :
    (M.enlargeRadius R' h).velocityCost = M.velocityCost := by rfl

/-- Enlarging the radius keeps the derivative cost. -/
@[simp] theorem enlargeRadius_derivativeCost (R' : ℝ) (h : R ≤ R') :
    (M.enlargeRadius R' h).derivativeCost = M.derivativeCost := by rfl

/-- Enlarging the radius keeps the pressure gradient cost. -/
@[simp] theorem enlargeRadius_pressureGradientCost (R' : ℝ) (h : R ≤ R') :
    (M.enlargeRadius R' h).pressureGradientCost = M.pressureGradientCost := by rfl

end Euler.MeanPacketProvider.Budget

namespace Euler.TransversePacketJoin

open Euler.TransversePacketProvider

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T} {ι : Type*} [Fintype ι] {q : ℕ}

/-- The joined budget at a larger radius `R'`. The homogeneous propagator, the time profile and
all source constants are kept; the five external-radius inequalities pass to `R'`. -/
@[expose] def Budget.enlargeRadius (L : Budget D τ hτ hτT ι q) (R' : ℝ) (h : L.R ≤ R') :
    Budget D τ hτ hτT ι q :=
  { L with
    R := R'
    history_weak := L.history_weak.trans h
    history_strong := L.history_strong.trans h
    history_uniform := L.history_uniform.trans h
    forcing_radius := L.forcing_radius.trans h
    forward_radius := L.forward_radius.trans h }

/-- The enlarged budget has the new radius. -/
@[simp] theorem Budget.enlargeRadius_R (L : Budget D τ hτ hτT ι q)
    (R' : ℝ) (h : L.R ≤ R') : (L.enlargeRadius R' h).R = R' := by rfl

/-- Enlarging the radius keeps the full time profile. -/
@[simp] theorem Budget.enlargeRadius_fullProfile (L : Budget D τ hτ hτT ι q)
    (R' : ℝ) (h : L.R ≤ R') : (L.enlargeRadius R' h).fullProfile = L.fullProfile := by rfl

/-- Enlarging the radius keeps the common cost. -/
@[simp] theorem Budget.enlargeRadius_commonCost (L : Budget D τ hτ hτT ι q)
    (R' : ℝ) (h : L.R ≤ R') : (L.enlargeRadius R' h).commonCost = L.commonCost := by rfl

/-- The normal budget at a larger radius `R'`. The normal inverse radius and the inverse frame and
strain jets stay fixed; only the target radius of their multiplier bound is enlarged. -/
@[expose] def NormalBudget.enlargeRadius {R : ℝ} (N : NormalBudget D q R) (R' : ℝ) (h : R ≤ R') :
    NormalBudget D q R' := { N with radius := N.radius.trans h }

variable {P : ℝ}
  (L : Budget D τ hτ hτT (Fin 4) q) (N : NormalBudget D q L.R)

/-- Enlarging both budgets keeps the pressure amplitude. -/
@[simp] theorem Budget.enlargeRadius_pressureAmplitude (R' : ℝ) (h : L.R ≤ R') :
    (L.enlargeRadius R' h).pressureAmplitude (P := P) (N.enlargeRadius R' h) =
      L.pressureAmplitude (P := P) N := by rfl

/-- Enlarging both budgets keeps the corrector amplitude. -/
@[simp] theorem Budget.enlargeRadius_correctorAmplitude (R' : ℝ) (h : L.R ≤ R') :
    (L.enlargeRadius R' h).correctorAmplitude (P := P) (N.enlargeRadius R' h) =
      L.correctorAmplitude (P := P) N := by rfl

/-- Enlarging both budgets keeps the corrector time amplitude. -/
@[simp] theorem Budget.enlargeRadius_correctorTimeAmplitude (R' : ℝ) (h : L.R ≤ R') :
    (L.enlargeRadius R' h).correctorTimeAmplitude (P := P) (N.enlargeRadius R' h) =
      L.correctorTimeAmplitude (P := P) N := by rfl

end Euler.TransversePacketJoin




namespace Euler.PacketCommonRadius

open Euler.PacketCylinderField Euler.PacketProfileRecursion Euler.ParameterWordGevrey

variable {P Tc : ℝ} [Fact (0 < P)] {O : Operators} {C : CoefficientData P Tc O}
  {DM : Euler.MeanPacketProvider.Data} {Rm : ℝ} (M : Euler.MeanPacketProvider.Budget DM 6 Rm)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Euler.TransversePacketProvider.Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  (L : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6)
  (N : Euler.TransversePacketJoin.NormalBudget D 6 L.R) (CB : CoefficientBudget C)

/-- The common radius, the sum of the source radii, the coefficient costs and the mean and joined
amplitudes. No summand depends on the target radius, the forcing amplitude or the grade. -/
@[expose] def commonRadius : ℝ :=
  Rm + L.R + CB.termCost + sobolevCoefficientRadius (Fin 4) CB.Rc +
    M.velocityCost + M.derivativeCost + M.pressureGradientCost +
      L.commonCost + L.correctorAmplitude (P := P) N +
        L.correctorTimeAmplitude (P := P) N + 3*L.pressureAmplitude (P := P) N

/-- The common radius dominates each of its eleven summands. -/
theorem commonRadius_bounds :
    Rm ≤ commonRadius M L N CB ∧
    L.R ≤ commonRadius M L N CB ∧
    CB.termCost ≤ commonRadius M L N CB ∧
    sobolevCoefficientRadius (Fin 4) CB.Rc ≤ commonRadius M L N CB ∧
    M.velocityCost ≤ commonRadius M L N CB ∧
    M.derivativeCost ≤ commonRadius M L N CB ∧
    M.pressureGradientCost ≤ commonRadius M L N CB ∧
    L.commonCost ≤ commonRadius M L N CB ∧
    L.correctorAmplitude (P := P) N ≤ commonRadius M L N CB ∧
    L.correctorTimeAmplitude (P := P) N ≤ commonRadius M L N CB ∧
    3*L.pressureAmplitude (P := P) N ≤ commonRadius M L N CB := by
  have hm : 0 ≤ Rm := zero_le_one.trans M.radius_bounds.1
  have hl : 0 ≤ L.R := zero_le_one.trans L.radius_bounds.1
  have hc := CB.termCost_nonneg
  have hrc := sobolevCoefficientRadius_nonneg (ι := Fin 4) CB.Rc CB.Rc_nonneg
  have hmv := M.costs_nonneg.1
  have hmt := M.costs_nonneg.2.1
  have hmp := M.costs_nonneg.2.2.2
  have hlv := L.commonCost_nonneg
  have hlc := L.correctorAmplitude_nonneg (P := P) N
  have hlct := L.correctorTimeAmplitude_nonneg (P := P) N
  have hlp := L.pressureAmplitude_nonneg (P := P) N
  dsimp only [commonRadius]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Every radius `R' ≥ commonRadius` bounds both source radii, and the budgets enlarged to `R'`
meet their grade guards together with the coefficient guards. -/
theorem commonRadius_guards (R' : ℝ) (h : commonRadius M L N CB ≤ R') :
    ∃ (hM : Rm ≤ R') (hL : L.R ≤ R'),
      Euler.MeanPacketProvider.Budget.GradeGuards (M.enlargeRadius R' hM) ∧
      Euler.TransversePacketJoin.Budget.GradeGuards (P := P)
        (L.enlargeRadius R' hL) (N.enlargeRadius R' hL) ∧
      CB.termCost ≤ R' ∧ sobolevCoefficientRadius (Fin 4) CB.Rc ≤ R' := by
  obtain ⟨hm, hl, hc, hrc, hmv, hmt, hmp, hlv, hlc, hlct, hlp⟩ := commonRadius_bounds M L N CB
  refine ⟨hm.trans h, hl.trans h, ?_, ?_, hc.trans h, hrc.trans h⟩
  · exact ⟨hmv.trans h, hmt.trans h, hmp.trans h⟩
  · exact ⟨hlv.trans h, hlc.trans h, hlct.trans h, hlp.trans h⟩

end Euler.PacketCommonRadius

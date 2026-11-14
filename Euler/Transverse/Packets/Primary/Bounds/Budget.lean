/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Budgets.Basic
public import Euler.Analysis.Cylinder.Endpoint.Bounds.UnitBounds

/-!
# Radius guards for the primary history

The primary coefficient `v` of (3.9) solves the homogeneous equation with prescribed terminal
displacement. These guards come on top of the forced budget and use only the unit terminal-data
cost, never the terminal amplitude or a recursive shift.

## Main definitions

* `Euler.TransversePacketPrimary.Budget`: the radius guards of the primary history and forward
  solve.
* `Euler.TransversePacketPrimary.Budget.endpointBudget`: the endpoint budget for the history
  with given Hessian data.
* `Euler.TransversePacketPrimary.Budget.velocityCost`,
  `Euler.TransversePacketPrimary.Budget.derivativeCost`: the costs of `A/g` and `A_t/g`, which do
  not depend on the Hessian data.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.2 and 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2, 6.2, 7 and 13.1.
-/

public section

noncomputable section

namespace Euler.TransversePacketPrimary

open Set ContinuousLinearMap Euler.TransversePacketProvider Euler.TimeIntervalRestriction
  Euler.Gevrey Euler.ParameterWordGevrey Euler.TransverseFixedSobolev Euler.TimeLpGramSobolev
  Euler.FixedEvolutionSobolev Euler.CylinderDirichlet.Coefficients
  Euler.SourceCylinderForwardSobolev Euler.SourceCylinderTimeBounds Euler.LinearDuhamel
open scoped ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T} {ι : Type*} [Fintype ι] {q : ℕ}
  (L : Euler.TransversePacketJoin.Budget D τ hτ hτT ι q)

/-- The primary history and forward radius guards. The uniform history guard also controls the
`L²` acceleration, as derived by `EndpointBudget.strong_radius`. -/
structure Budget where
  /-- Twice the history block cost using endpointForcingCost, with its Sobolev
  coefficient-radius loss, fits the joined radius R. -/
  history_weak :
    2*blockCost ι q τ L.Rc L.C₀ L.C₁ (D.initial τ hτ hτT.le).frameLower
      (endpointForcingCost ι q τ L.Rc L.C₁)*(sobolevCoefficientRadius ι L.Rc+1) ≤ L.R
  /-- Twice the uniform history Gram block cost using endpoint forcing and traceCost τ fits R
  after the coefficient-radius loss. -/
  history_uniform :
    2*gramBlockCost ι q (D.initial τ hτ hτT.le).frameLower L.Rc L.C₀
      (accelerationBlockAmplitude ι q L.Rc L.C₀ L.C₁
        (endpointForcingCost ι q τ L.Rc L.C₁) (traceCost τ))*
          (sobolevCoefficientRadius ι L.Rc+1) ≤ L.R
  /-- Twice the forward primary cost with trace input τ⁻¹+traceCost τ and zero forcing input
  fits the joined radius R. -/
  forward_radius :
    2*forwardSobolevCost ι q (D.T-τ) L.C (τ⁻¹+traceCost τ)
      (forcingCost ι q L.Ri L.C₀*0)
      (18*L.Ri*L.C₀*L.C₁) (4*L.Ri)*(sobolevCoefficientRadius ι (4*L.Ri)+1) ≤ L.R

namespace Budget

variable {L} (H : Budget L)

/-- The endpoint budget for the primary history with the Hessian data `B`. -/
@[expose] def endpointBudget (B : HistoryData (D.initial τ hτ hτT.le)) :
    EndpointBudget B.coefficients ι q where
  Rc := L.Rc
  C₀ := L.C₀
  C₁ := L.C₁
  R := L.R
  Rc_nonneg := L.Rc_nonneg
  time_le_one := L.history_length
  frame_smooth := (D.initial τ hτ hτT.le).frame.translation_contDiff
  frameDerivative_smooth := (D.initial τ hτ hτT.le).frameDerivative.translation_contDiff
  frame_bound n a := (D.initial τ hτ hτT.le).frame.norm_iteratedFDeriv_translation_le n _
    (mul_nonneg L.C₀_nonneg (majorant_nonneg L.Rc L.Rc_nonneg 0 n))
    ((D.initial τ hτ hτT.le).frame_spatial_bound n _
      (fun t x ↦ L.frame_bound n (initialInclusion D.T τ hτT.le t) x)) a
  frameDerivative_bound n a :=
      (D.initial τ hτ hτT.le).frameDerivative.norm_iteratedFDeriv_translation_le n _
    (mul_nonneg L.C₁_nonneg (majorant_nonneg L.Rc L.Rc_nonneg 0 n))
    ((D.initial τ hτ hτT.le).frameDerivative_spatial_bound n _
      (fun t x ↦ L.frameDerivative_bound n (initialInclusion D.T τ hτT.le t) x)) a
  weak_radius := H.history_weak
  uniform_radius := H.history_uniform

/-- The velocity cost: the endpoint history cost, with the coordinate cost `τ⁻¹ + traceCost τ`,
plus the forward frame cost. It does not depend on the Hessian data (`velocityCost_eq`). -/
@[expose]
def velocityCost (_H : Budget L) : ℝ :=
  3*sobolevCoefficientAmplitude ι q L.Rc L.C₀*(τ⁻¹+traceCost τ)+
    3*sobolevCoefficientAmplitude ι q L.Rc L.C₀

/-- The derivative cost: the endpoint history cost, with the coordinate cost `τ⁻¹ + traceCost τ`,
plus the forward physical cost. It does not depend on the Hessian data (`derivativeCost_eq`). -/
@[expose]
def derivativeCost (_H : Budget L) : ℝ :=
  3*sobolevCoefficientAmplitude ι q L.Rc L.C₁*(τ⁻¹+traceCost τ)+
    3*sobolevCoefficientAmplitude ι q L.Rc L.C₀+physicalCost ι q L.Ri L.C₀ L.C₁ 0 1

/-- For every Hessian data `B`, the velocity cost is the velocity cost of the endpoint budget
plus the forward frame cost. -/
theorem velocityCost_eq (B : HistoryData (D.initial τ hτ hτT.le)) :
    H.velocityCost =
      (H.endpointBudget B).velocityCost+3*sobolevCoefficientAmplitude ι q L.Rc L.C₀ := by rfl

/-- For every Hessian data `B`, the derivative cost is the derivative cost of the endpoint budget
plus the forward physical cost. -/
theorem derivativeCost_eq (B : HistoryData (D.initial τ hτ hτT.le)) :
    H.derivativeCost =
      (H.endpointBudget B).derivativeCost+physicalCost ι q L.Ri L.C₀ L.C₁ 0 1 := by rfl

/-- The velocity cost is nonnegative. -/
theorem velocityCost_nonneg : 0 ≤ H.velocityCost := by
  have hC := sobolevCoefficientAmplitude_nonneg (ι := ι) q L.Rc L.C₀ L.Rc_nonneg L.C₀_nonneg
  have ht := Euler.FixedEvolutionSobolev.traceCost_nonneg τ hτ.le
  unfold velocityCost
  positivity

end Budget
end Euler.TransversePacketPrimary

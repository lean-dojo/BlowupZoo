/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.High.PartBounds

import Euler.Analysis.Cutoffs.Spatial
public import Euler.Transverse.Packets.Primary.Bounds.FullBounds
public import Euler.Packets.Primary.Regularity
public import Euler.Packets.Joined.GradeBounds
public import Euler.Packets.Terminal.Envelope

/-!
# Grade-one bounds for the primary

The primary endpoint data `αχ₁f_δξ_T`, after division by `α`, have derivative norms bounded by a
fixed Gevrey majorant (§3.5, before (3.40)). The guards `GradeGuards` compare the source costs
with the radius `L.R` of the join budget, and only the terminal bound `C` of the undivided datum
enters them. The amplitude `α` is cancelled against the time profile, so the grade-one word
bounds hold at the original radius `L.R`. `primary_profile_budget` specializes this to the
terminal datum of the packet construction.

## Main definitions

* `Euler.TransversePacketPrimary.Budget.GradeGuards`: the guards on the terminal bound `C`.

## Main results

* `Euler.TransversePacketPrimary.Budget.grade_fields`: the normalized primary fields satisfy the
  grade-one word bounds.
* `Euler.TransversePacketPrimary.Budget.profile_budget`: the grade-one profile budget.
* `Euler.PacketTerminalDatum.primary_profile_budget`: the same for the terminal datum
  `αχ₁f_δξ_T`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketPrimary.Budget

open Set Euler.TransversePacketProvider Euler.PacketCylinderField Euler.PacketProfileRecursion
  Euler.PacketShiftArithmetic Euler.ParameterWordGevrey Euler.Gevrey Euler.LpCylinderTranslation
  Euler.PacketTimeProfile Euler.CylinderSobolev

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)}
  {L : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6}
  (H : Budget L) (N : Euler.TransversePacketJoin.NormalBudget D 6 L.R) (C : ℝ)

/-- Guards on the terminal bound `C`: each source cost times `C` is at most the radius. The
amplitude `α` does not appear, and the radius is not enlarged. -/
structure GradeGuards : Prop where
  /-- The terminal bound is nonnegative. -/
  terminal_nonneg : 0 ≤ C
  /-- The common cost of the velocity and its time derivative. -/
  common : H.commonCost*C ≤ L.R
  /-- The cost of the curl corrector. -/
  corrector : H.correctorAmplitude (P := P) N*C ≤ L.R
  /-- The cost of the time derivative of the curl corrector. -/
  corrector_time : H.correctorTimeAmplitude (P := P) N*C ≤ L.R
  /-- The cost of the pressure gradient. -/
  pressure_gradient : 3*H.pressureAmplitude (P := P) N*C ≤ L.R

variable (W : GradeGuards (P := P) H N C) (Y : InitialData P D) (α : ℝ) (hα : 0 < α)
  (hYb : ∀ n, block standardDirection 6 (fun a ↦ translate P a (Y.value : CylinderL2 P U)) n 0 ≤
    (α * C) * majorant L.R 0 n)

include W hYb hα

/-- Under the guards, the velocity, its time derivative, the corrector, its time derivative and
the pressure gradient, normalized by `α • L.fullProfile`, satisfy order-six word bounds with
radius `L.R`, amplitude one and shift `highShift 1`. -/
private theorem grade_fields :
    ((vectorField τ hτ hτT B Y).normalized D.T_pos.le (α • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα)).WordBound 6 L.R 1 (highShift 1) ∧
    ((vectorDerivativeField τ hτ hτT B Y).normalized D.T_pos.le (α • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα)).WordBound 6 L.R 1 (highShift 1) ∧
    ((correctorField τ hτ hτT B Y).normalized D.T_pos.le (α • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα)).WordBound 6 L.R 1 (highShift 1) ∧
    ((correctorDerivativeField τ hτ hτT B Y).normalized D.T_pos.le (α • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα)).WordBound 6 L.R 1 (highShift 1) ∧
    ((scalarGradientField τ hτ hτT B Y).normalized D.T_pos.le (α • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα)).WordBound 6 L.R 1 (highShift 1) := by
  have ha := mul_nonneg hα.le W.terminal_nonneg
  have hv : ((vectorField τ hτ hτT B Y).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R ((H.commonCost*C)*α) 3 := by
    intro n
    simpa only [Field.normalized_path, vectorField, Nat.zero_add, mul_assoc, mul_left_comm,
        mul_comm] using H.velocity_common_bound Y _ ha 0 hYb n
  have ht : ((vectorDerivativeField τ hτ hτT B Y).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R ((H.commonCost*C)*α) 3 := by
    intro n
    simpa only [Field.normalized_path, vectorDerivativeField, Nat.zero_add, mul_assoc,
        mul_left_comm, mul_comm] using H.derivative_common_bound Y _ ha 0 hYb n
  have hc : ((correctorField τ hτ hτT B Y).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R ((H.correctorAmplitude (P := P) N*C)*α) 4 := by
    intro n
    simpa only [Field.normalized_path, correctorField, Nat.zero_add, mul_assoc, mul_left_comm,
        mul_comm] using H.corrector_bound N Y _ ha 0 hYb n
  have hct : ((correctorDerivativeField τ hτ hτT B Y).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R ((H.correctorTimeAmplitude (P := P) N*C)*α) 4 := by
    intro n
    simpa only [Field.normalized_path, correctorDerivativeField, Nat.zero_add, mul_assoc,
        mul_left_comm, mul_comm] using H.corrector_time_bound N Y _ ha 0 hYb n
  have hp : ((scalarGradientField τ hτ hτT B Y).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R ((3*H.pressureAmplitude (P := P) N*C)*α) 4 := by
    intro n
    simpa only [Field.normalized_path, Nat.zero_add, mul_assoc, mul_left_comm, mul_comm] using
        H.pressure_gradient_bound N Y _ ha 0 hYb n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hv.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos α hα).absorb_amplitude_to
      L.radius_bounds.1 (mul_nonneg H.commonCost_nonneg W.terminal_nonneg) W.common
          (by norm_num [highShift])
  · exact (ht.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos α hα).absorb_amplitude_to
      L.radius_bounds.1 (mul_nonneg H.commonCost_nonneg W.terminal_nonneg) W.common
          (by norm_num [highShift])
  · exact (hc.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos α hα).absorb_amplitude_to
      L.radius_bounds.1 (mul_nonneg (H.correctorAmplitude_nonneg N) W.terminal_nonneg)
      W.corrector (by norm_num [highShift])
  · exact (hct.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos α hα).absorb_amplitude_to
      L.radius_bounds.1 (mul_nonneg (H.correctorTimeAmplitude_nonneg N) W.terminal_nonneg)
      W.corrector_time (by norm_num [highShift])
  · exact (hp.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos α hα).absorb_amplitude_to
      L.radius_bounds.1
          (mul_nonneg (mul_nonneg (by norm_num) (H.pressureAmplitude_nonneg N)) W.terminal_nonneg)
      W.pressure_gradient (by norm_num [highShift])

/-- The guards give the grade-one profile budget for any primary with terminal data bounded by
`αC · majorant`. -/
private theorem profile_budget (O : Operators) (hcorrector : O.curlCorrector = D.curlCorrector P)
    (S : Scales (Icc (0 : ℝ) D.T)) (hgrowth : S.growth = α • L.fullProfile) :
    ProfileBudget (ProfileRegularity.primary (solution τ hτ hτT B Y) O hcorrector) S L.R 1 := by
  obtain ⟨hv, ht, hc, hct, hp⟩ := H.grade_fields N C W Y α hα hYb
  have he : S.high 1 = α • L.fullProfile := by
    apply ContinuousMap.ext
    intro t
    rw [S.high_one, hgrowth]
  have hz := Field.wordBound_normalized_of_zero (Field.zero P D.T)
    (fun _ _ _ ↦ rfl) D.T_pos.le (S.mean 1) (S.mean_pos 1) 6 L.R (meanShift 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Field.normalized_wordBound_congr (vectorField τ hτ hτT B Y) D.T_pos.le
      (S.high 1) (α • L.fullProfile) (S.high_pos 1)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα) he 6 (highShift 1) L.R 1 hv
  · exact Field.normalized_wordBound_congr (vectorDerivativeField τ hτ hτT B Y) D.T_pos.le
      (S.high 1) (α • L.fullProfile) (S.high_pos 1)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα) he 6 (highShift 1) L.R 1 ht
  · exact hz.mono_amplitude (zero_le_one.trans L.radius_bounds.1) zero_le_one
  · exact hz.mono_amplitude (zero_le_one.trans L.radius_bounds.1) zero_le_one
  · exact Field.normalized_wordBound_congr (correctorField τ hτ hτT B Y) D.T_pos.le
      (S.high 1) (α • L.fullProfile) (S.high_pos 1)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα) he 6 (highShift 1) L.R 1 hc
  · exact Field.normalized_wordBound_congr (correctorDerivativeField τ hτ hτT B Y) D.T_pos.le
      (S.high 1) (α • L.fullProfile) (S.high_pos 1)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα) he 6 (highShift 1) L.R 1 hct
  · exact Field.normalized_wordBound_congr (scalarGradientField τ hτ hτT B Y) D.T_pos.le
      (S.high 1) (α • L.fullProfile) (S.high_pos 1)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα) he 6 (highShift 1) L.R 1 hp

end Euler.TransversePacketPrimary.Budget

namespace Euler.PacketTerminalDatum

open Set Euler.SpatialCutoffs Euler.TransversePacketProvider Euler.LpCylinderTranslation
  Euler.ParameterWordGevrey Euler.Gevrey Euler.PacketCylinderField Euler.PacketProfileRecursion
  Euler.PacketTimeProfile Euler.CylinderSobolev

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)}
  {L : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6}
  (H : Euler.TransversePacketPrimary.Budget L)
  (N : Euler.TransversePacketJoin.NormalBudget D 6 L.R)
  (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ) (hα : 0 < α)
  (hR : wordRadius (Fin 4) δ ≤ L.R)
  (W : Euler.TransversePacketPrimary.Budget.GradeGuards (P := period) H N
    (wordCost (Fin 4) 6 δ * ‖ξ‖))

include hδ1 hR hα

/-- The terminal datum with amplitude `α` has block norms bounded by `α` times those of the unit
datum. -/
theorem scaled_initialData_bound (n : ℕ) :
    block standardDirection 6 (fun a ↦ translate period a
      ((initialData D δ hδ (α • ξ) hs).value : CylinderL2 period U)) n 0 ≤
      (α*(wordCost (Fin 4) 6 δ*‖ξ‖))*majorant L.R 0 n := by
  have hh := initialData_common_radius D δ hδ (α • ξ) hs standardDirection
    (fun i ↦ by cases i using Fin.cases <;> simp [Prod.norm_def]) 6 hδ1 L.R hR n
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hα, mul_assoc, mul_left_comm,
      mul_comm] using hh

include W in
/-- The terminal datum `αχ₁f_δξ_T` supplies the primary profile budget, with every terminal jet
estimate discharged. -/
theorem primary_profile_budget (O : Operators)
    (hcorrector : O.curlCorrector = D.curlCorrector period)
    (S : Scales (Icc (0 : ℝ) D.T)) (hgrowth : S.growth = α • L.fullProfile) :
    ProfileBudget (ProfileRegularity.primary (Euler.TransversePacketPrimary.solution τ hτ hτT B
      (initialData D δ hδ (α • ξ) hs)) O hcorrector) S L.R 1 :=
  H.profile_budget N _ W (initialData D δ hδ (α • ξ) hs) α hα
    (scaled_initialData_bound (L := L) δ hδ hδ1 ξ hs α hα hR) O hcorrector S hgrowth

end Euler.PacketTerminalDatum

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.Sobolev.Algebra.Scaling
import Euler.Packets.Cylinder.High.PartBounds
import Euler.Packets.Terminal.Envelope

import Euler.Analysis.Cutoffs.Spatial
public import Euler.Packets.Forward.Primary.Basic
public import Euler.Transverse.Packets.Forward.GradeBounds
public import Euler.Packets.Terminal.InitialData

/-!
# Budget of the zero-history primary

The compact initial wave gives the seven-field grade one budget of the primary, for the
zero-history packet construction.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 9 to 13.
-/

public section

noncomputable section

namespace Euler.TransversePacketForward.Budget

open Set Euler.TransversePacketProvider Euler.PacketCylinderField Euler.PacketProfileRecursion
  Euler.PacketShiftArithmetic Euler.ContinuousTimeWeight Euler.ParameterWordGevrey Euler.Gevrey
  Euler.LpCylinderTranslation Euler.PacketTimeProfile Euler.CylinderSobolev

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (L : Budget D (Fin 4) 6)
  (N : Euler.TransversePacketJoin.NormalBudget D 6 L.R)
  (C : ℝ) (W : GradeGuards (P := P) L N C) (Y : InitialData P D)
  (α : ℝ) (hα : 0 < α)
  (hYb : ∀ n, block standardDirection 6
    (fun a ↦ translate P a (Y.value : CylinderL2 P U)) n 0 ≤ (α * C) * majorant L.R 0 n)

include W hα hYb

/-- The grade one budget of the primary with growth `α g`. -/
private theorem primary_profile_budget (O : Operators)
    (hcorrector : O.curlCorrector = D.curlCorrector P)
    (S : Scales (Icc (0 : ℝ) D.T)) (hgrowth : S.growth = α • L.g) :
    ProfileBudget (ProfileRegularity.primary (Euler.PacketForwardPrimary.solution D Y) O hcorrector)
      S L.R 1 := by
  let G := Euler.PacketForwardPrimary.forcing (P := P) D
  have hf (n : ℕ) : block standardDirection 6 (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (HistoryData.forcingPath G))) n 0 ≤ (α*C)*majorant L.R 0 n := by
    have hh : HistoryData.forcingPath G = 0 := by rfl
    simpa only [hh, map_zero, block_zero_function] using
      mul_nonneg (mul_nonneg hα.le W.data_nonneg)
        (majorant_nonneg L.R (zero_le_one.trans L.radius_one) 0 n)
  obtain ⟨hv, ht, hc, hct, hp⟩ := L.grade_fields N C W G Y α hα 0 (highShift 1)
    (by norm_num [highShift]) hf hYb
  have he : S.high 1 = α • L.g := by
    apply ContinuousMap.ext
    intro t
    rw [S.high_one, hgrowth]
  have hz := Field.wordBound_normalized_of_zero (Field.zero P D.T)
    (fun _ _ _ ↦ rfl) D.T_pos.le (S.mean 1) (S.mean_pos 1) 6 L.R (meanShift 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Field.normalized_wordBound_congr (G.vectorField Y) D.T_pos.le
      (S.high 1) (α • L.g) (S.high_pos 1)
      (smul_profile_pos L.g L.positive α hα) he 6 (highShift 1) L.R 1 hv
  · exact Field.normalized_wordBound_congr (G.vectorDerivativeField Y) D.T_pos.le
      (S.high 1) (α • L.g) (S.high_pos 1)
      (smul_profile_pos L.g L.positive α hα) he 6 (highShift 1) L.R 1 ht
  · exact hz.mono_amplitude (zero_le_one.trans L.radius_one) zero_le_one
  · exact hz.mono_amplitude (zero_le_one.trans L.radius_one) zero_le_one
  · exact Field.normalized_wordBound_congr (G.curlCorrectorField Y) D.T_pos.le
      (S.high 1) (α • L.g) (S.high_pos 1)
      (smul_profile_pos L.g L.positive α hα) he 6 (highShift 1) L.R 1 hc
  · exact Field.normalized_wordBound_congr (G.correctorDerivativeField Y) D.T_pos.le
      (S.high 1) (α • L.g) (S.high_pos 1)
      (smul_profile_pos L.g L.positive α hα) he 6 (highShift 1) L.R 1 hct
  · exact Field.normalized_wordBound_congr (G.scalarGradientField Y) D.T_pos.le
      (S.high 1) (α • L.g) (S.high_pos 1)
      (smul_profile_pos L.g L.positive α hα) he 6 (highShift 1) L.R 1 hp

end Euler.TransversePacketForward.Budget

namespace Euler.PacketTerminalDatum

open Set Euler.SpatialCutoffs Euler.TransversePacketProvider Euler.LpCylinderTranslation
  Euler.ParameterWordGevrey Euler.Gevrey Euler.PacketCylinderField Euler.PacketProfileRecursion
  Euler.PacketTimeProfile Euler.CylinderSobolev

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (L : Euler.TransversePacketForward.Budget D (Fin 4) 6)
  (N : Euler.TransversePacketJoin.NormalBudget D 6 L.R)
  (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ) (hα : 0 < α)
  (hR : wordRadius (Fin 4) δ ≤ L.R)
  (W : Euler.TransversePacketForward.Budget.GradeGuards (P := period) L N
    (wordCost (Fin 4) 6 δ * ‖ξ‖))

include hδ1 hR hα W

/-- The grade one budget of the forward primary. -/
theorem forwardPrimary_profile_budget (O : Operators)
    (hcorrector : O.curlCorrector = D.curlCorrector period)
    (S : Scales (Icc (0 : ℝ) D.T)) (hgrowth : S.growth = α • L.g) :
    ProfileBudget (ProfileRegularity.primary
      (Euler.PacketForwardPrimary.solution D (initialData D δ hδ (α • ξ) hs)) O hcorrector)
        S L.R 1 := by
  apply L.primary_profile_budget N _ W (initialData D δ hδ (α • ξ) hs) α hα _ O hcorrector S hgrowth
  intro n
  have hh := initialData_common_radius D δ hδ (α • ξ) hs standardDirection
    (fun i ↦ by cases i using Fin.cases <;> simp [Prod.norm_def]) 6 hδ1 L.R hR n
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hα, mul_assoc, mul_left_comm,
      mul_comm] using hh

end Euler.PacketTerminalDatum

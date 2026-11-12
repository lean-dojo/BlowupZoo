/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Forward.FullBounds
public import Euler.Packets.Joined.GradeBounds

/-!
# Grade bounds for the forward packet

Fixed source costs close the grade bounds of the forward packet. The positive scalar factor of
the profile cancels, and one spare shift pays the fixed operator costs without changing the
external radius.

## Main definitions

* `Budget.GradeGuards`: the radius guards for a fixed data cost.

## Main results

* `Budget.grade_fields`: the five forward packet fields satisfy the grade word bound.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketForward.Budget

open Set Euler.TransversePacketProvider Euler.PacketCylinderField Euler.PacketProfileRecursion
  Euler.ContinuousTimeWeight Euler.ParameterWordGevrey Euler.Gevrey Euler.SourceNormalResidualBounds
  Euler.LpCylinderTranslation Euler.CylinderSobolev

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (L : Budget D (Fin 4) 6)
  (N : Euler.TransversePacketJoin.NormalBudget D 6 L.R)

/-- The pressure amplitude is nonnegative. -/
theorem pressureAmplitude_nonneg : 0 ≤ L.pressureAmplitude (P := P) N := by
  have hi := N.Ri_nonneg
  have hc := N.C_nonneg
  have hl := L.commonCost_nonneg
  have hp := (Fact.out : 0 < P).le
  have hm := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) 6 (4*N.Ri) (3*N.Ri*N.C)
    (by positivity) (by positivity)
  have hM := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) 6 (4*N.Ri) N.C
    (by positivity) hc
  unfold pressureAmplitude pressureCost
  positivity

/-- The corrector amplitude is nonnegative. -/
theorem correctorAmplitude_nonneg : 0 ≤ L.correctorAmplitude (P := P) N := by
  have hl := L.commonCost_nonneg
  have hp := (Fact.out : 0 < P).le
  unfold correctorAmplitude
  positivity

/-- The corrector time amplitude is nonnegative. -/
theorem correctorTimeAmplitude_nonneg : 0 ≤ L.correctorTimeAmplitude (P := P) N := by
  have hl := L.commonCost_nonneg
  have hp := (Fact.out : 0 < P).le
  unfold correctorTimeAmplitude
  positivity

/-- The radius guards for a data cost `C`: every output amplitude times `C` is at most the budget
radius. The cost `C` is fixed before the positive amplitude and the grade; it is `1` for forced
profiles and the compact-wave cost for the primary. -/
structure GradeGuards (C : ℝ) : Prop where
  /-- The forcing or datum grade amplitude C is nonnegative. -/
  data_nonneg : 0 ≤ C
  /-- The forward common grade cost times the datum amplitude C fits R. -/
  common : L.commonCost*C ≤ L.R
  /-- The forward corrector amplitude at truncation N, multiplied by C, fits R. -/
  corrector : L.correctorAmplitude (P := P) N*C ≤ L.R
  /-- The forward corrector time-derivative amplitude at truncation N, multiplied by C, fits R. -/
  corrector_time : L.correctorTimeAmplitude (P := P) N*C ≤ L.R
  /-- Three times the forward pressure amplitude at truncation N, multiplied by C, fits R. -/
  pressure_gradient : 3*L.pressureAmplitude (P := P) N*C ≤ L.R

variable (C : ℝ) (W : GradeGuards (P := P) L N C)
  {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)
  (c : ℝ) (hc : 0 < c) (d e : ℕ) (hroom : d + 3 ≤ e)
  (hforce : ∀ n, block standardDirection 6 (fun a ↦ pathTranslate P a
    (normalize L.g L.positive (HistoryData.forcingPath G))) n 0 ≤ (c * C) * majorant L.R d n)
  (hinitial : ∀ n, block standardDirection 6
    (fun a ↦ translate P a (I.value : CylinderL2 P U)) n 0 ≤ (c * C) * majorant L.R d n)

include W hc hroom hforce hinitial

/-- The velocity, its time derivative, the curl correction, its time derivative and the pressure
gradient of the forward packet, divided by `c • g`, satisfy the grade word bound. -/
theorem grade_fields :
    ((G.vectorField I).normalized D.T_pos.le (c • L.g)
      (smul_profile_pos L.g L.positive c hc)).WordBound 6 L.R 1 e ∧
    ((G.vectorDerivativeField I).normalized D.T_pos.le (c • L.g)
      (smul_profile_pos L.g L.positive c hc)).WordBound 6 L.R 1 e ∧
    ((G.curlCorrectorField I).normalized D.T_pos.le (c • L.g)
      (smul_profile_pos L.g L.positive c hc)).WordBound 6 L.R 1 e ∧
    ((G.correctorDerivativeField I).normalized D.T_pos.le (c • L.g)
      (smul_profile_pos L.g L.positive c hc)).WordBound 6 L.R 1 e ∧
    ((G.scalarGradientField I).normalized D.T_pos.le (c • L.g)
      (smul_profile_pos L.g L.positive c hc)).WordBound 6 L.R 1 e := by
  have ha := mul_nonneg hc.le W.data_nonneg
  have hv : ((G.vectorField I).normalized D.T_pos.le L.g L.positive).WordBound
      6 L.R ((L.commonCost*C)*c) (d+1) := by
    intro n
    simpa only [Field.normalized_path,Forcing.vectorField,mul_assoc,mul_left_comm,mul_comm] using
      L.velocity_common_bound G I standardDirection standardDirection_norm_le (c*C) ha d hforce
        hinitial n
  have ht : ((G.vectorDerivativeField I).normalized D.T_pos.le L.g L.positive).WordBound
      6 L.R ((L.commonCost*C)*c) (d+1) := by
    intro n
    simpa only [Field.normalized_path, Forcing.vectorDerivativeField, mul_assoc,
          mul_left_comm, mul_comm] using
      L.derivative_common_bound G I standardDirection standardDirection_norm_le (c*C) ha d hforce
        hinitial n
  have hC : ((G.curlCorrectorField I).normalized D.T_pos.le L.g L.positive).WordBound
      6 L.R ((L.correctorAmplitude (P := P) N*C)*c) (d+2) := by
    intro n
    simpa only [Field.normalized_path, Forcing.curlCorrectorField, mul_assoc,
          mul_left_comm, mul_comm] using
      L.corrector_bound N G I (c*C) ha d hforce hinitial n
  have hCt : ((G.correctorDerivativeField I).normalized D.T_pos.le L.g L.positive).WordBound
      6 L.R ((L.correctorTimeAmplitude (P := P) N*C)*c) (d+2) := by
    intro n
    simpa only [Field.normalized_path, Forcing.correctorDerivativeField, mul_assoc,
          mul_left_comm, mul_comm] using
      L.corrector_time_bound N G I (c*C) ha d hforce hinitial n
  have hπ : ((G.scalarGradientField I).normalized D.T_pos.le L.g L.positive).WordBound
      6 L.R ((3*L.pressureAmplitude (P := P) N*C)*c) (d+2) := by
    intro n
    simpa only [Field.normalized_path,mul_assoc,mul_left_comm,mul_comm] using
      L.pressure_gradient_bound N G I (c*C) ha d hforce hinitial n
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (hv.scale_profile D.T_pos.le L.g L.positive c hc).absorb_amplitude_to
      L.radius_one (mul_nonneg L.commonCost_nonneg W.data_nonneg) W.common (by omega)
  · exact (ht.scale_profile D.T_pos.le L.g L.positive c hc).absorb_amplitude_to
      L.radius_one (mul_nonneg L.commonCost_nonneg W.data_nonneg) W.common (by omega)
  · exact (hC.scale_profile D.T_pos.le L.g L.positive c hc).absorb_amplitude_to
      L.radius_one (mul_nonneg (L.correctorAmplitude_nonneg N) W.data_nonneg) W.corrector (by omega)
  · exact (hCt.scale_profile D.T_pos.le L.g L.positive c hc).absorb_amplitude_to
      L.radius_one (mul_nonneg (L.correctorTimeAmplitude_nonneg N) W.data_nonneg)
          W.corrector_time (by omega)
  · exact (hπ.scale_profile D.T_pos.le L.g L.positive c hc).absorb_amplitude_to
      L.radius_one
          (mul_nonneg (mul_nonneg (by norm_num) (L.pressureAmplitude_nonneg N)) W.data_nonneg)
      W.pressure_gradient (by omega)

end Euler.TransversePacketForward.Budget

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.Sobolev.Algebra.Scaling
import Euler.Transverse.Packets.Parity

import Euler.Packets.Pressure.Scalar.PressureGrade
public import Euler.Packets.Forward.Primary.Bounds

/-!
# Scalar pressure grades of the zero-history solve

Grade bounds for the scalar pressure and the angular pressure gradient of the zero-history solve.
Forced grades have zero initial data, and the primary keeps the amplitude of the compact initial
data. All bounds use the same radius.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 9 to 13.
-/

public section

noncomputable section

namespace Euler.TransversePacketForward

open Set Euler.TransversePacketProvider Euler.PacketCylinderField Euler.PacketProfileRecursion
  Euler.ContinuousTimeWeight Euler.ParameterWordGevrey Euler.Gevrey Euler.LpCylinderTranslation
  Euler.CylinderSobolev Euler.PacketShiftArithmetic Euler.CylinderScalarPrimitive
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField}

/-- The scalar pressure of a forcing as a field. -/
def scalarField (G : Forcing P D raw) (I : InitialData P D) :
    Field P D.T (fun z ↦ scalarEmbed (G.scalar I z)) :=
  scalarEmbeddingField (G.scalar I) (G.pressurePath I)
    (G.pressurePath_orbit I) (G.scalar_eq_pointField I)

/-- The angular pressure gradient of a forcing as a field. -/
@[expose] def angularField (G : Forcing P D raw) (I : InitialData P D) :
    Field P D.T (fun z ↦ (Euler.PacketPointJets.pressureJet (G.scalar I) z).2
      Euler.PacketPointJets.angleDirection • D.m₀) :=
  Euler.PacketPressure.angularGradientField P (G.scalar I) (G.pressurePath I)
    (G.pressurePath_orbit I) (G.scalar_eq_pointField I) D.m₀

namespace Budget

variable (L : Budget D (Fin 4) 6)
  (N : Euler.TransversePacketJoin.NormalBudget D 6 L.R)

/-- Grade bound for the scalar pressure at shift `e - 1`. -/
private theorem scalar_grade_bound_pred (C : ℝ) (W : GradeGuards (P := P) L N C)
    (G : Forcing P D raw) (I : InitialData P D)
    (c : ℝ) (hc : 0 < c) (d e : ℕ) (hroom : d + 3 ≤ e)
    (hforce : ∀ n, block standardDirection 6 (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (HistoryData.forcingPath G))) n 0 ≤ (c * C) * majorant L.R d n)
    (hinitial : ∀ n, block standardDirection 6
      (fun a ↦ translate P a (I.value : CylinderL2 P U)) n 0 ≤ (c * C) * majorant L.R d n) :
    ((scalarField G I).normalized D.T_pos.le (c • L.g)
      (smul_profile_pos L.g L.positive c hc)).WordBound 6 L.R 1 (e-1) := by
  have hb : ((scalarField G I).normalized D.T_pos.le L.g L.positive).WordBound
      6 L.R ((L.pressureAmplitude (P := P) N*C)*c) (d+1) := by
    apply scalarEmbeddingField_normalized_bound _ _ _ _ D.T_pos.le L.g L.positive
    intro n
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      L.pressure_bound N G I (c*C) (mul_nonneg hc.le W.data_nonneg) d hforce hinitial n
  have hnonneg := mul_nonneg (L.pressureAmplitude_nonneg (P := P) N) W.data_nonneg
  have hcost : L.pressureAmplitude (P := P) N*C ≤ L.R := by
    linarith [W.pressure_gradient]
  exact (hb.scale_profile D.T_pos.le L.g L.positive c hc).absorb_amplitude_to
    L.radius_one hnonneg hcost (by omega)

/-- Grade bound for the angular pressure gradient. -/
private theorem angular_grade_bound (C : ℝ) (W : GradeGuards (P := P) L N C)
    (G : Forcing P D raw) (I : InitialData P D)
    (c : ℝ) (hc : 0 < c) (d e : ℕ) (hroom : d + 3 ≤ e)
    (hforce : ∀ n, block standardDirection 6 (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (HistoryData.forcingPath G))) n 0 ≤ (c * C) * majorant L.R d n)
    (hinitial : ∀ n, block standardDirection 6
      (fun a ↦ translate P a (I.value : CylinderL2 P U)) n 0 ≤ (c * C) * majorant L.R d n) :
    ((angularField G I).normalized D.T_pos.le (c • L.g)
      (smul_profile_pos L.g L.positive c hc)).WordBound 6 L.R 1 e := by
  have hh := angularGradientField_normalized_bound _ _ _ _ D.T_pos.le
    (c • L.g) (smul_profile_pos L.g L.positive c hc)
    D.m₀ D.m₀_unit.le (zero_le_one.trans L.radius_one) zero_le_one
    (L.scalar_grade_bound_pred N C W G I c hc d e hroom hforce hinitial)
  simpa only [angularField, Field.WordBound, Field.normalized_path,
    show e-1+1=e by omega] using hh

/-- Grade bound for the scalar pressure. -/
private theorem scalar_grade_bound (C : ℝ) (W : GradeGuards (P := P) L N C)
    (G : Forcing P D raw) (I : InitialData P D)
    (c : ℝ) (hc : 0 < c) (d e : ℕ) (hroom : d + 3 ≤ e)
    (hforce : ∀ n, block standardDirection 6 (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (HistoryData.forcingPath G))) n 0 ≤ (c * C) * majorant L.R d n)
    (hinitial : ∀ n, block standardDirection 6
      (fun a ↦ translate P a (I.value : CylinderL2 P U)) n 0 ≤ (c * C) * majorant L.R d n) :
    ((scalarField G I).normalized D.T_pos.le (c • L.g)
      (smul_profile_pos L.g L.positive c hc)).WordBound 6 L.R 1 e :=
  (L.scalar_grade_bound_pred N C W G I c hc d e hroom hforce hinitial).mono_shift
    L.radius_one zero_le_one (Nat.sub_le _ _)

/-- Scalar and angular grade bounds for a forced grade with zero initial data. -/
theorem forced_scalar_and_angular_grade_bound
    (W : GradeGuards (P := P) L N 1)
    (G : Forcing P D raw) (F : Field P D.T raw) (c : ℝ) (hc : 0 < c)
    (p : ℕ) (hp : 2 ≤ p)
    (hforce : (F.normalized D.T_pos.le (c • L.g)
      (smul_profile_pos L.g L.positive c hc)).WordBound 6 L.R 1 (highForceShift p)) :
    ((scalarField G (InitialData.zero P D)).normalized D.T_pos.le (c • L.g)
      (smul_profile_pos L.g L.positive c hc)).WordBound 6 L.R 1 (highShift p) ∧
    ((angularField G (InitialData.zero P D)).normalized D.T_pos.le (c • L.g)
      (smul_profile_pos L.g L.positive c hc)).WordBound 6 L.R 1 (highShift p) := by
  have hf : (G.forcingField.normalized D.T_pos.le L.g L.positive).WordBound
      6 L.R (c*1) (highForceShift p) :=
    (hforce.unscale_profile D.T_pos.le L.g L.positive c hc).transfer _
  have hi (n : ℕ) : block standardDirection 6
      (fun a ↦ translate P a ((InitialData.zero P D).value : CylinderL2 P U)) n 0 ≤
        (c*1)*majorant L.R (highForceShift p) n := by
    simpa only [InitialData.zero, Submodule.coe_zero, map_zero, block_zero_function, mul_one] using
      mul_nonneg hc.le (majorant_nonneg L.R (zero_le_one.trans L.radius_one) (highForceShift p) n)
  have hroom : highForceShift p+3 ≤ highShift p := by
    simp only [highForceShift, highShift]
    omega
  exact ⟨L.scalar_grade_bound N 1 W G (InitialData.zero P D) c hc _ _ hroom hf hi,
    L.angular_grade_bound N 1 W G (InitialData.zero P D) c hc _ _ hroom hf hi⟩

/-- Scalar and angular grade bounds for the primary with amplitude `α`. -/
theorem primary_scalar_and_angular_grade_bound
    (C : ℝ) (W : GradeGuards (P := P) L N C) (Y : InitialData P D)
    (α : ℝ) (hα : 0 < α)
    (hYb : ∀ n, block standardDirection 6
      (fun a ↦ translate P a (Y.value : CylinderL2 P U)) n 0 ≤ (α * C) * majorant L.R 0 n) :
    ((scalarField (Euler.PacketForwardPrimary.forcing D) Y).normalized D.T_pos.le (α • L.g)
      (smul_profile_pos L.g L.positive α hα)).WordBound 6 L.R 1 (highShift 1) ∧
    ((angularField (Euler.PacketForwardPrimary.forcing D) Y).normalized D.T_pos.le (α • L.g)
      (smul_profile_pos L.g L.positive α hα)).WordBound 6 L.R 1 (highShift 1) := by
  let G := Euler.PacketForwardPrimary.forcing (P := P) D
  have hf (n : ℕ) : block standardDirection 6 (fun a ↦ pathTranslate P a
      (normalize L.g L.positive (HistoryData.forcingPath G))) n 0 ≤ (α*C)*majorant L.R 0 n := by
    have hh : HistoryData.forcingPath G = 0 := by rfl
    simpa only [hh, map_zero, block_zero_function] using
      mul_nonneg (mul_nonneg hα.le W.data_nonneg)
        (majorant_nonneg L.R (zero_le_one.trans L.radius_one) 0 n)
  have hroom : 0+3 ≤ highShift 1 := by norm_num [highShift]
  exact ⟨L.scalar_grade_bound N C W G Y α hα 0 _ hroom hf hYb,
    L.angular_grade_bound N C W G Y α hα 0 _ hroom hf hYb⟩

end Budget

end Euler.TransversePacketForward

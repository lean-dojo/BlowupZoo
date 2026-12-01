/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Algebra.ConstantMapBounds
import Euler.Transverse.Packets.Parity

public import Euler.Packets.Primary.Bounds.GradeBounds

/-!
# Grade bounds of the scalar angular pressure

The scalar pressure enters the word bounds through its norm-one embedding into vectors, which
keeps the radius and the time profile. Its angular gradient costs one shift. These bounds are
proved for the joined forcing pressure and for the primary pressure of the initial data.

## Main definitions

* `Euler.TransversePacketJoin.scalarField`, `Euler.TransversePacketJoin.angularField`: the
  embedded forcing pressure and its angular force as fields.
* `Euler.TransversePacketPrimary.scalarField`, `Euler.TransversePacketPrimary.angularField`: the
  same for the primary pressure.

## Main results

* `Euler.PacketCylinderField.scalarEmbeddingField_normalized_bound`,
  `Euler.PacketCylinderField.angularGradientField_normalized_bound`: the embedding keeps the block
  bound and the angular gradient costs one shift.
* `Euler.TransversePacketJoin.Budget.scalar_grade_bound_pred`,
  `Euler.TransversePacketJoin.Budget.angular_grade_bound`: the grade budgets of the forcing
  pressure.
* `Euler.TransversePacketPrimary.Budget.scalar_grade_bound_pred`,
  `Euler.TransversePacketPrimary.Budget.angular_grade_bound`: the grade budgets of the primary
  pressure.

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

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.CylinderConstantMap Euler.CylinderScalarPrimitive Euler.PacketProfileRecursion
  Euler.ParameterWordGevrey Euler.Gevrey Euler.ContinuousTimeWeight Euler.CylinderSobolev
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (raw : ScalarField)
  (p : C(Icc (0 : ℝ) T, CylinderL2 P ℝ))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
  (he : ∀ (t : Icc (0 : ℝ) T) x θ,
    raw (t, (x, θ)) = scalarPointField P p hp t (x, (θ : AddCircle P)))

/-- The embedded scalar field inherits the block bound of its path. -/
theorem scalarEmbeddingField_normalized_bound (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
    (q : ℕ) (R A : ℝ) (d : ℕ)
    (hb : ∀ n, block standardDirection q
      (fun a ↦ pathTranslate P a (normalize g hg p)) n 0 ≤ A * majorant R d n) :
    ((scalarEmbeddingField raw p hp he).normalized hT g hg).WordBound q R A d := by
  have hc : normalize g hg (pathMap P scalarEmbed p) =
      pathMap P scalarEmbed (normalize g hg p) := by
    apply ContinuousMap.ext
    intro t
    exact ((map P scalarEmbed).map_smul _ _).symm
  intro n
  change block standardDirection q
    (fun a ↦ pathTranslate P a (normalize g hg (pathMap P scalarEmbed p))) n 0 ≤ _
  rw [hc]
  have hh := pathMap_block_bound P standardDirection q scalarEmbed (normalize g hg p)
    (contDiff_pathTranslate_weight p hp (reciprocal g hg)) n 0
  simpa only [scalarEmbed_norm, one_mul] using hh.trans
    (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg scalarEmbed))

/-- The angular gradient field costs one shift. -/
theorem angularGradientField_normalized_bound (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)
    (m : ℝ^3) (hm : ‖m‖ ≤ 1) {q d : ℕ} {R A : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hb : ((scalarEmbeddingField raw p hp he).normalized hT g hg).WordBound q R A d) :
    ((Euler.PacketPressure.angularGradientField P raw p hp he m).normalized hT g hg).WordBound
      q R A (d+1) := by
  let L := (toSpanSingleton ℝ m).comp scalarProject
  have hL : ‖L‖ ≤ 1 := by
    exact (opNorm_comp_le _ _).trans
        (by simpa only [norm_toSpanSingleton, scalarProject_norm, mul_one])
  have hh := (hb.normalized_derivative hT 0).map L
  have hh' := hh.mono_amplitude hR (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hA)
  apply hh'.of_path_eq
  apply ContinuousMap.ext
  intro t
  exact ((map P L).map_smul _ _).symm

end Euler.PacketCylinderField

namespace Euler.TransversePacketJoin

open Set Euler.LiftedGradientSpace Euler.TransversePacketProvider Euler.PacketCylinderField
  Euler.CylinderScalarPrimitive Euler.LpCylinderTranslation Euler.PacketProfileRecursion
  Euler.ParameterWordGevrey Euler.Gevrey Euler.PacketShiftArithmetic
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)}
  {raw : VectorField}

/-- The embedded scalar pressure as a field. -/
def scalarField (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
    (B : HistoryData (D.initial τ hτ hτT.le)) (G : Forcing P D raw) :
    Field P D.T (fun z ↦ scalarEmbed (scalar τ hτ hτT B G z)) :=
  scalarEmbeddingField (scalar τ hτ hτT B G) (pressurePath τ hτ hτT B G)
    (pressurePath_orbit τ hτ hτT B G) (scalar_eq_pointField τ hτ hτT B G)

/-- Grade budget of the scalar pressure with shift one below `highShift`. -/
theorem Budget.scalar_grade_bound_pred (L : Budget D τ hτ hτT (Fin 4) 6)
    (N : NormalBudget D 6 L.R) (W : Budget.GradeGuards (P := P) L N)
    (G : Forcing P D raw) (F : Field P D.T raw) (c : ℝ) (hc : 0 < c)
    (p : ℕ) (hp : 2 ≤ p)
    (hforce : (F.normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound
      6 L.R 1 (highForceShift p)) :
    ((scalarField τ hτ hτT B G).normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound
      6 L.R 1 (highShift p-1) := by
  have hf : (G.forcingField.normalized D.T_pos.le L.fullProfile L.fullProfile_pos).WordBound
      6 L.R c (highForceShift p) := by
    have hh := hforce.unscale_profile D.T_pos.le L.fullProfile L.fullProfile_pos c hc
    have hh' : (F.normalized D.T_pos.le L.fullProfile L.fullProfile_pos).WordBound
        6 L.R c (highForceShift p) := by simpa only [mul_one] using hh
    exact hh'.transfer _
  have hb : ((scalarField τ hτ hτT B G).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R (L.pressureAmplitude (P := P) N*c) (highForceShift p+3) :=
    scalarEmbeddingField_normalized_bound _ _ _ _ D.T_pos.le L.fullProfile L.fullProfile_pos
      6 L.R _ _ (L.pressure_bound N G c hc.le (highForceShift p) hf)
  have hcost : L.pressureAmplitude (P := P) N ≤ L.R := by
    have hn := L.pressureAmplitude_nonneg (P := P) N
    linarith [W.pressure_gradient]
  exact (hb.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos c hc).absorb_amplitude_to
    L.radius_bounds.1 (L.pressureAmplitude_nonneg N) hcost (by
      simp only [highForceShift, highShift]
      omega)

/-- The angular pressure force as a field. -/
@[expose] def angularField (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
    (B : HistoryData (D.initial τ hτ hτT.le)) (G : Forcing P D raw) :
    Field P D.T (fun z ↦ (Euler.PacketPointJets.pressureJet (scalar τ hτ hτT B G) z).2
      Euler.PacketPointJets.angleDirection • D.m₀) :=
  Euler.PacketPressure.angularGradientField P (scalar τ hτ hτT B G) (pressurePath τ hτ hτT B G)
    (pressurePath_orbit τ hτ hτT B G) (scalar_eq_pointField τ hτ hτT B G) D.m₀

/-- Grade budget of the angular pressure force. -/
theorem Budget.angular_grade_bound (L : Budget D τ hτ hτT (Fin 4) 6)
    (N : NormalBudget D 6 L.R) (W : Budget.GradeGuards (P := P) L N)
    (G : Forcing P D raw) (F : Field P D.T raw) (c : ℝ) (hc : 0 < c)
    (p : ℕ) (hp : 2 ≤ p)
    (hforce : (F.normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound
      6 L.R 1 (highForceShift p)) :
    ((angularField τ hτ hτT B G).normalized D.T_pos.le (c • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)).WordBound
      6 L.R 1 (highShift p) := by
  have hh := angularGradientField_normalized_bound _ _ _ _ D.T_pos.le
    (c • L.fullProfile) (smul_profile_pos L.fullProfile L.fullProfile_pos c hc)
    D.m₀ D.m₀_unit.le (zero_le_one.trans L.radius_bounds.1) zero_le_one
    (L.scalar_grade_bound_pred (B := B) N W G F c hc p hp hforce)
  simpa only [angularField, Field.WordBound, Field.normalized_path,
    show highShift p-1+1=highShift p by unfold highShift; omega] using hh

end Euler.TransversePacketJoin

namespace Euler.TransversePacketPrimary

open Set Euler.LiftedGradientSpace Euler.TransversePacketProvider Euler.PacketCylinderField
  Euler.CylinderScalarPrimitive Euler.LpCylinderTranslation Euler.PacketProfileRecursion
  Euler.ParameterWordGevrey Euler.Gevrey Euler.PacketShiftArithmetic Euler.CylinderSobolev
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T}
  {B : HistoryData (D.initial τ hτ hτT.le)}

/-- The embedded primary scalar pressure as a field. -/
def scalarField (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
    (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D) :
    Field P D.T (fun z ↦ scalarEmbed (scalar τ hτ hτT B Y z)) :=
  scalarEmbeddingField (scalar τ hτ hτT B Y) (pressurePath τ hτ hτT B Y)
    (pressurePath_orbit τ hτ hτT B Y) (scalar_eq_pointField τ hτ hτT B Y)

/-- Grade budget of the primary scalar pressure with shift `highShift 1 - 1`. -/
theorem Budget.scalar_grade_bound_pred
    {L : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6}
    (H : Budget L) (N : Euler.TransversePacketJoin.NormalBudget D 6 L.R) (C : ℝ)
    (W : Budget.GradeGuards (P := P) H N C)
    (Y : InitialData P D) (α : ℝ) (hα : 0 < α)
    (hYb : ∀ n, block standardDirection 6
      (fun a ↦ translate P a (Y.value : CylinderL2 P U)) n 0 ≤ (α * C) * majorant L.R 0 n) :
    ((scalarField τ hτ hτT B Y).normalized D.T_pos.le (α • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα)).WordBound 6 L.R 1 (highShift 1-1) :=
        by
  have hb : ((scalarField τ hτ hτT B Y).normalized D.T_pos.le L.fullProfile
      L.fullProfile_pos).WordBound 6 L.R ((H.pressureAmplitude (P := P) N*C)*α) 3 := by
    apply scalarEmbeddingField_normalized_bound _ _ _ _ D.T_pos.le L.fullProfile L.fullProfile_pos
    intro n
    simpa only [Nat.zero_add, mul_assoc, mul_left_comm, mul_comm] using
      H.pressure_bound N Y (α*C) (mul_nonneg hα.le W.terminal_nonneg) 0 hYb n
  have hnonneg := mul_nonneg (H.pressureAmplitude_nonneg (P := P) N) W.terminal_nonneg
  have hcost : H.pressureAmplitude (P := P) N*C ≤ L.R := by
    linarith [W.pressure_gradient]
  exact (hb.scale_profile D.T_pos.le L.fullProfile L.fullProfile_pos α hα).absorb_amplitude_to
    L.radius_bounds.1 hnonneg hcost (by norm_num [highShift])

/-- The primary angular pressure force as a field. -/
@[expose] def angularField (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
    (B : HistoryData (D.initial τ hτ hτT.le)) (Y : InitialData P D) :
    Field P D.T (fun z ↦ (Euler.PacketPointJets.pressureJet (scalar τ hτ hτT B Y) z).2
      Euler.PacketPointJets.angleDirection • D.m₀) :=
  Euler.PacketPressure.angularGradientField P (scalar τ hτ hτT B Y) (pressurePath τ hτ hτT B Y)
    (pressurePath_orbit τ hτ hτT B Y) (scalar_eq_pointField τ hτ hτT B Y) D.m₀

/-- Grade budget of the primary angular pressure force. -/
theorem Budget.angular_grade_bound
    {L : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6}
    (H : Budget L) (N : Euler.TransversePacketJoin.NormalBudget D 6 L.R) (C : ℝ)
    (W : Budget.GradeGuards (P := P) H N C)
    (Y : InitialData P D) (α : ℝ) (hα : 0 < α)
    (hYb : ∀ n, block standardDirection 6
      (fun a ↦ translate P a (Y.value : CylinderL2 P U)) n 0 ≤ (α * C) * majorant L.R 0 n) :
    ((angularField τ hτ hτT B Y).normalized D.T_pos.le (α • L.fullProfile)
      (smul_profile_pos L.fullProfile L.fullProfile_pos α hα)).WordBound 6 L.R 1 (highShift 1) := by
  have hh := angularGradientField_normalized_bound _ _ _ _ D.T_pos.le
    (α • L.fullProfile) (smul_profile_pos L.fullProfile L.fullProfile_pos α hα)
    D.m₀ D.m₀_unit.le (zero_le_one.trans L.radius_bounds.1) zero_le_one
    (H.scalar_grade_bound_pred (B := B) N C W Y α hα hYb)
  exact hh

end Euler.TransversePacketPrimary

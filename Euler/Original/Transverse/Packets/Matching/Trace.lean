/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Packets.Matching.Basic

/-!
# Matching of derivative and pressure at the junction

The time derivative and the normalized pressure also agree at `t0` from both sides.

## Main results

* `Euler.TransversePacketJoin.derivative_match`: the time derivatives agree at the junction.
* `Euler.TransversePacketJoin.pressure_match`: the pressures agree at the junction.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketJoin

open Set MeasureTheory ContinuousLinearMap InnerProductSpace Euler.TimeIntervalRestriction
  Euler.LpCylinderTranslation Euler.LpCylinderPaths Euler.LpCylinderRectangular
  Euler.CylinderScalarPrimitive Euler.SourceNormalCoefficient Euler.PacketProfileRecursion
  Euler.TransversePacketProvider
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

omit [Fact (0 < P)] [CompleteSpace U] in
/-- A coefficient path restricted to the history and forward intervals takes the same value at
the junction. -/
theorem source_coefficient_match {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : SmoothTimeField (Icc (0 : ℝ) D.T) ℝ^3 V) :
    (A.compTime (initialInclusion D.T τ hτT.le)).field ⟨τ,hτ.le,le_rfl⟩ =
      (A.compTime (tailInclusion D.T τ hτ.le)).field ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ := by
  change A.field ⟨τ,hτ.le,hτT.le⟩ = A.field ⟨τ+0,by linarith,by linarith⟩
  simp only [add_zero]

omit [Fact (0 < P)] [CompleteSpace U] in
/-- The normal fields of the history and forward data agree at the junction. -/
theorem normal_match :
    (D.initial τ hτ hτT.le).normal.field ⟨τ,hτ.le,le_rfl⟩ =
      (D.tail τ hτ.le hτT).normal.field ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ :=
  source_coefficient_match τ hτ hτT D.normal

omit [CompleteSpace U] in
/-- The history and forward forcing paths agree at the junction. -/
private theorem forcing_match :
    ((G.initial τ hτ hτT.le).path ⟨τ,hτ.le,le_rfl⟩ : CylinderL2 P ℝ^3) =
      ((G.tail τ hτ.le hτT).path ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ : CylinderL2 P ℝ^3) := by
  change (G.path ⟨τ,hτ.le,hτT.le⟩ : CylinderL2 P ℝ^3) =
    (G.path ⟨τ+0,by linarith,by linarith⟩ : CylinderL2 P ℝ^3)
  simp only [add_zero]

/-- The time derivatives agree at the junction: the same first-order equation determines them
from the matching velocity and forcing. -/
theorem derivative_match : pastDerivative τ hτ hτT B G ⟨τ,hτ.le,le_rfl⟩ =
    futureDerivative τ hτ hτT B G ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ := by
  let Dh := D.initial τ hτ hτT.le
  let Df := D.tail τ hτ.le hτT
  let Gh := G.initial τ hτ hτT.le
  let Gf := G.tail τ hτ.le hτT
  let Bh := B
  let I := forwardInitial τ hτ hτT B G
  let th : Icc (0 : ℝ) τ := ⟨τ,hτ.le,le_rfl⟩
  let tf : Icc (0 : ℝ) (D.T-τ) := ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩
  have hM : Dh.M.field th = Df.M.field tf := source_coefficient_match τ hτ hτT D.M
  have hm : Dh.normal.field th = Df.normal.field tf := normal_match τ hτ hτT
  have hforce : (Gh.path th : CylinderL2 P ℝ^3) = (Gf.path tf : CylinderL2 P ℝ^3) :=
    forcing_match τ hτ hτT G
  have hv := velocity_match τ hτ hτT B G
  simp only [pastVelocity, futureVelocity] at hv
  erw [includePath_apply] at hv
  have hh := Bh.balance_ae Gh th
  have hf := Euler.SourceCylinderEquation.velocity_balance_ae P D.support D.support_measurable
    Df.T Df.T_pos.le Df.frame Df.frameDerivative Df.frameLower Df.frameLower_pos Df.frame_lower
    Gf.path I.value (fun t x ↦ Df.M.field t x) (fun t x ↦ Df.normal.field t x)
    (HistoryData.normal_ne_zero (D := Df)) Df.frame_tangent Df.frame_range Df.frame_strain tf
  apply Lp.ext
  filter_upwards [hh,hf] with x hx hy
  simp only [HistoryData.forcingPath] at hx
  erw [includePath_apply] at hx
  erw [hM,hm,hforce,hv] at hx
  simp only [pastDerivative, futureDerivative]
  erw [includePath_apply]
  have he := hx.trans hy.symm
  have hd := add_right_cancel (add_right_cancel he)
  -- Congruence aligns the interval arguments without expanding the path operators.
  convert! hd using 2

/-- The pressures agree at the junction: the normalized pressure integral has the same scalar
`L²` input on both sides. -/
theorem pressure_match : pastPressure τ hτ hτT B G ⟨τ,hτ.le,le_rfl⟩ =
    futurePressure τ hτ hτT B G ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩ := by
  let Dh := D.initial τ hτ hτT.le
  let Df := D.tail τ hτ.le hτT
  let th : Icc (0 : ℝ) τ := ⟨τ,hτ.le,le_rfl⟩
  let tf : Icc (0 : ℝ) (D.T-τ) := ⟨0,le_rfl,(sub_pos.mpr hτT).le⟩
  have hM : Dh.M.field th = Df.M.field tf := source_coefficient_match τ hτ hτT D.M
  have hm : Dh.normal.field th = Df.normal.field tf := normal_match τ hτ hτT
  have hN : normalFunctional Dh.normal Dh.normalLower Dh.normalLower_pos Dh.normal_lower th =
      normalFunctional Df.normal Df.normalLower Df.normalLower_pos Df.normal_lower tf := by
    apply BoundedContinuousFunction.ext
    intro x
    apply ContinuousLinearMap.ext
    intro v
    erw [normalFunctional_apply,normalFunctional_apply,hm]
  change primitive P (fullOperatorMap P
      (normalFunctional Dh.normal Dh.normalLower Dh.normalLower_pos Dh.normal_lower th)
      (((G.initial τ hτ hτT.le).path th : CylinderL2 P ℝ^3)-(2 : ℝ) •
        fullOperatorMap P (Dh.M.field th) (pastVelocity τ hτ hτT B G th))) =
    primitive P (fullOperatorMap P
      (normalFunctional Df.normal Df.normalLower Df.normalLower_pos Df.normal_lower tf)
      (((G.tail τ hτ.le hτT).path tf : CylinderL2 P ℝ^3)-(2 : ℝ) •
        fullOperatorMap P (Df.M.field tf) (futureVelocity τ hτ hτT B G tf)))
  have hforce : ((G.initial τ hτ hτT.le).path th : CylinderL2 P ℝ^3) =
      ((G.tail τ hτ.le hτT).path tf : CylinderL2 P ℝ^3) := forcing_match τ hτ hτT G
  have hv : pastVelocity τ hτ hτT B G th = futureVelocity τ hτ hτT B G tf :=
    velocity_match τ hτ hτT B G
  rw [hN,hM,hforce,hv]

end Euler.TransversePacketJoin

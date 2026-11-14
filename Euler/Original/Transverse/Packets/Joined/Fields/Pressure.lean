/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Packets.Joined.Fields.Field
import Euler.Transverse.Source.Cylinder.Pressure.Weight
import Euler.Packets.Cylinder.Gradient.Weight
import Euler.Analysis.Time.Gluing.Elapsed.Weight

/-!
# The joined pressure

The two local coercivity constants may differ, but both normal functionals divide by the same
squared normal. The joined pressure is therefore one bounded cylinder operator applied to the
forcing and the velocity, which gives its estimates without a further solve.

## Main results

* `Euler.TransversePacketJoin.pressurePath_eq_source`: the joined pressure is the source pressure.
* `Euler.TransversePacketJoin.source_pressure_bound`: pressure bound from the normalized forcing
  and velocity.
* `Euler.TransversePacketJoin.scalarGradientField_normalized_bound`: word bound for the
  normalized pressure gradient.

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

open Set ContinuousLinearMap InnerProductSpace Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.LpCylinderRectangular Euler.PacketProfileRecursion Euler.TransversePacketProvider
  Euler.TimeIntervalRestriction Euler.SourceNormalCoefficient Euler.SourceNormalResidualBounds
  Euler.CylinderScalarPrimitive Euler.ContinuousTimeWeight Euler.ParameterWordGevrey Euler.Gevrey
  Euler.TimeLpGramGevrey Euler.PacketCylinderField Euler.CylinderSobolev
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

/-- The joined pressure path is the source pressure of the forcing and the joined velocity on
the whole interval, including the junction. -/
private theorem pressurePath_eq_source : pressurePath τ hτ hτT B G =
    sourcePressure P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
      (HistoryData.forcingPath G) (velocityPath τ hτ hτT B G) := by
  apply ContinuousMap.ext
  intro t
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    let Dh := D.initial τ hτ hτT.le
    have hN : normalFunctional Dh.normal Dh.normalLower Dh.normalLower_pos Dh.normal_lower th =
        normalFunctional D.normal D.normalLower D.normalLower_pos D.normal_lower t := by rfl
    rw [pressurePath_left τ hτ hτT B G th]
    change primitive P (fullOperatorMap P
      (normalFunctional Dh.normal Dh.normalLower Dh.normalLower_pos Dh.normal_lower th)
      ((HistoryData.forcingPath (G.initial τ hτ hτT.le)) th-(2 : ℝ) •
        fullOperatorMap P (Dh.M.field th) (pastVelocity τ hτ hτT B G th))) =
      primitive P (fullOperatorMap P
        (normalFunctional D.normal D.normalLower D.normalLower_pos D.normal_lower t)
        ((HistoryData.forcingPath G) t-(2 : ℝ) • fullOperatorMap P (D.M.field t)
          (velocityPath τ hτ hτT B G t)))
    rw [hN,velocityPath_left τ hτ hτT B G th]
    rfl
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    let tf : Icc (0 : ℝ) (D.T-τ) :=
      ⟨(t : ℝ)-τ,sub_nonneg.mpr tr.property.1,sub_le_sub_right t.property.2 τ⟩
    let Df := D.tail τ hτ.le hτT
    have he : tailInclusion D.T τ hτ.le tf = t := by
      apply Subtype.ext
      change τ+((t : ℝ)-τ) = t
      ring
    have hN : normalFunctional Df.normal Df.normalLower Df.normalLower_pos Df.normal_lower tf =
        normalFunctional D.normal D.normalLower D.normalLower_pos D.normal_lower t := by
      apply BoundedContinuousFunction.ext
      intro x
      apply ContinuousLinearMap.ext
      intro v
      erw [normalFunctional_apply,normalFunctional_apply]
      change ⟪D.normal.field (tailInclusion D.T τ hτ.le tf) x,v⟫_ℝ/
        ‖D.normal.field (tailInclusion D.T τ hτ.le tf) x‖^2 = _
      rw [he]
    have hM : Df.M.field tf = D.M.field t := by
      change D.M.field (tailInclusion D.T τ hτ.le tf) = _
      rw [he]
    have hf : (HistoryData.forcingPath (G.tail τ hτ.le hτT)) tf =
        (HistoryData.forcingPath G) t := by
      change (HistoryData.forcingPath G) (tailInclusion D.T τ hτ.le tf) = _
      rw [he]
    rw [pressurePath_right τ hτ hτT B G tr]
    change primitive P (fullOperatorMap P
      (normalFunctional Df.normal Df.normalLower Df.normalLower_pos Df.normal_lower tf)
      ((HistoryData.forcingPath (G.tail τ hτ.le hτT)) tf-(2 : ℝ) •
        fullOperatorMap P (Df.M.field tf) (futureVelocity τ hτ hτT B G tf))) =
      primitive P (fullOperatorMap P
        (normalFunctional D.normal D.normalLower D.normalLower_pos D.normal_lower t)
        ((HistoryData.forcingPath G) t-(2 : ℝ) • fullOperatorMap P (D.M.field t)
          (velocityPath τ hτ hτT B G t)))
    rw [hN,hM,hf,velocityPath_right τ hτ hτT B G tr]

/-- The normalized joined pressure path is the pressure operator applied to the normalized
forcing and velocity. -/
private theorem pressurePath_normalized_eq_source
    (g : C(Icc (0 : ℝ) D.T, ℝ)) (hg : ∀ t, 0 < g t) :
    normalize g hg (pressurePath τ hτ hτT B G) =
      sourcePressure P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
        (normalize g hg (HistoryData.forcingPath G))
        (normalize g hg (velocityPath τ hτ hτT B G)) := by
  rw [pressurePath_eq_source]
  exact (sourcePressure_weight P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    (reciprocal g hg) (HistoryData.forcingPath G) (velocityPath τ hτ hτT B G)).symm

/-- Pressure bound from the normalized forcing and velocity. -/
theorem source_pressure_bound
    (g : C(Icc (0 : ℝ) D.T, ℝ)) (hg : ∀ t, 0 < g t)
    {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (hdir : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (Rc Cm CM Ri R Af Av : ℝ) (hRc : 0 ≤ Rc) (hCm : 0 ≤ Cm) (hCM : 0 ≤ CM)
    (hAf : 0 ≤ Af) (hAv : 0 ≤ Av) (hRi : 2 * gramCost D.normalLower Cm 1 * (Rc + 1) ≤ Ri)
    (hR : sobolevCoefficientRadius ι (4 * Ri) ≤ R)
    (hm : ∀ n t x, ‖iteratedFDeriv ℝ n (D.normal.field t : ℝ^3 → ℝ^3) x‖ ≤ Cm * majorant Rc 0 n)
    (hM : ∀ n t x, ‖iteratedFDeriv ℝ n (D.M.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) x‖ ≤
      CM * majorant Rc 0 n)
    (d : ℕ)
    (hf : ∀ n, block directions q (fun a ↦ pathTranslate P a
      (normalize g hg (HistoryData.forcingPath G))) n 0 ≤ Af * majorant R d n)
    (hv : ∀ n, block directions q (fun a ↦ pathTranslate P a
      (normalize g hg (velocityPath τ hτ hτT B G))) n 0 ≤ Av * majorant R d n) (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a
      (normalize g hg (pressurePath τ hτ hτT B G))) n 0 ≤
        (P*pressureCost ι q Ri Cm CM Af Av)*majorant R d n := by
  rw [pressurePath_normalized_eq_source]
  exact sourcePressure_block_bound P D.M D.normal D.normalLower D.normalLower_pos D.normal_lower
    _ _ directions hdir q
    (normalize_orbit_contDiff P g hg _ G.path_orbit)
    (normalize_orbit_contDiff P g hg _ (velocityPath_orbit τ hτ hτT B G))
    Rc Cm CM Ri R Af Av hRc hCm hCM hAf hAv hRi hR hm hM d hf hv n

/-- Word bound for the normalized joined pressure gradient. -/
theorem scalarGradientField_normalized_bound
    (g : C(Icc (0 : ℝ) D.T, ℝ)) (hg : ∀ t, 0 < g t)
    (q : ℕ) (R A : ℝ) (d : ℕ)
    (hb : ∀ n, block standardDirection q (fun a ↦ pathTranslate P a
      (normalize g hg (pressurePath τ hτ hτT B G))) n 0 ≤ A * majorant R d n) (n : ℕ) :
    block standardDirection q (fun a ↦ pathTranslate P a
      (normalize g hg (scalarGradientField τ hτ hτT B G).path)) n 0 ≤
        (3*A)*majorant R (d+1) n :=
  scalarGradientPath_normalized_majorant (pressurePath τ hτ hτT B G)
    (pressurePath_orbit τ hτ hτT B G) g hg q R A d hb n

end Euler.TransversePacketJoin

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Joined.Fields.Field
import Euler.Transverse.Packets.Jets

/-!
# The joined path solves the packet equation

The joined transverse path satisfies the packet equation (3.29) on the whole closed interval
`[0, T]`.

## Main results

* `Euler.TransversePacketJoin.equation`: the joined field and pressure satisfy (3.29).
* `Euler.TransversePacketJoin.jet_equation`: the sliced-jet form used by the grade recursion.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransversePacketJoin

open Set ContinuousLinearMap Euler.CylinderSmoothOrbit Euler.CylinderScalarPrimitive
  Euler.PacketProfileRecursion Euler.TransversePacketProvider Euler.PacketCylinderField
  Euler.PacketPointJets Euler.TimeIntervalRestriction
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

/-- The pressure `π` is smooth. -/
theorem scalar_smooth (t : ℝ) : ContDiff ℝ ∞ (fun y : ℝ^3 × ℝ ↦ scalar τ hτ hτT B G (t,y)) :=
  coverField_contDiff P _ (scalarPointField_smooth P (pressurePath τ hτ hτT B G)
    (pressurePath_orbit τ hτ hτT B G) (D.clamp t))

/-- The joined high field and normalized pressure satisfy (3.29), including at the junction of
the history and forward intervals. -/
theorem equation (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    vectorDerivative τ hτ hτT B G (t,(x,θ))+
      D.strain (t,(x,θ)) (vector τ hτ hτT B G (t,(x,θ)))+
      deriv (fun s ↦ scalar τ hτ hτT B G (t, (x, s))) θ • D.normalField (t, (x, θ)) =
        raw (t, (x, θ)) := by
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    have hs : (fun s ↦ scalar τ hτ hτT B G (t,(x,s))) =
        fun s : ℝ ↦ B.pressureField (G.initial τ hτ hτT.le) th (x,(s : AddCircle P)) :=
      funext (fun s ↦ scalar_left τ hτ hτT B G th x s)
    have hM : D.strain (t,(x,θ)) = (D.initial τ hτ hτT.le).M.field th x := by
      simp only [Data.strain,Data.clamp_coe]
      rfl
    have hm : D.normalField (t,(x,θ)) = (D.initial τ hτ hτT.le).normal.field th x := by
      simp only [Data.normalField,Data.clamp_coe]
      rfl
    rw [vectorDerivative_left τ hτ hτT B G th x θ,vector_left τ hτ hτT B G th x θ,hs,hM,hm]
    exact B.field_pressure_equation (G.initial τ hτ hτT.le) th x θ
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    let tf : Icc (0 : ℝ) (D.T-τ) :=
      ⟨(t : ℝ)-τ,sub_nonneg.mpr tr.property.1,sub_le_sub_right t.property.2 τ⟩
    have heT : tailInclusion D.T τ hτ.le tf = t := by
      apply Subtype.ext
      change τ+((t : ℝ)-τ) = t
      ring
    have htf : (D.tail τ hτ.le hτT).clamp tf = tf :=
      (D.tail τ hτ.le hτT).clamp_coe tf
    have hs : (fun s ↦ scalar τ hτ hτT B G (t,(x,s))) =
        fun s ↦ (G.tail τ hτ.le hτT).scalar (forwardInitial τ hτ hτT B G) (tf,(x,s)) :=
      funext (fun s ↦ scalar_right τ hτ hτT B G tr x s)
    have hM : D.strain (t,(x,θ)) = (D.tail τ hτ.le hτT).strain (tf,(x,θ)) := by
      simp only [Data.strain,Data.clamp_coe,htf]
      change D.M.field t x = D.M.field (tailInclusion D.T τ hτ.le tf) x
      rw [heT]
    have hm : D.normalField (t,(x,θ)) = (D.tail τ hτ.le hτT).normalField (tf,(x,θ)) := by
      simp only [Data.normalField,Data.clamp_coe,htf]
      change D.normal.field t x = D.normal.field (tailInclusion D.T τ hτ.le tf) x
      rw [heT]
    have hr : shiftedRaw τ raw (tf,(x,θ)) = raw (t,(x,θ)) := by
      change raw (τ+((t : ℝ)-τ),(x,θ)) = raw (t,(x,θ))
      rw [show τ+((t : ℝ)-τ) = t by ring]
    rw [vectorDerivative_right τ hτ hτT B G tr x θ,vector_right τ hτ hτT B G tr x θ,hs,hM,hm,← hr]
    exact (G.tail τ hτ.le hτT).equation (forwardInitial τ hτ hτT B G) tf x θ

/-- The sliced-jet equation consumed by the packet grade recursion. -/
theorem jet_equation (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    linearPart (D.strain (t,(x,θ)))
        (slicedJet (Icc (0 : ℝ) D.T) (vector τ hτ hτT B G) (t,(x,θ)))+
      fastPressure (D.normalField (t, (x, θ))) (pressureJet (scalar τ hτ hτT B G) (t, (x, θ))) =
        raw (t, (x, θ)) := by
  change (slicedJet (Icc (0 : ℝ) D.T) (vector τ hτ hτT B G) (t,(x,θ))).2 timeDirection+
    D.strain (t,(x,θ)) (vector τ hτ hτT B G (t,(x,θ)))+_ = _
  rw [(vectorField τ hτ hτT B G).slicedJet_temporal D.T_pos (vectorDerivativeField τ hτ hτT B G)
    (vectorField_time τ hτ hτT B G),fastPressure_pressureJet _ (scalar τ hτ hτT B G) t x θ
      ((scalar_smooth τ hτ hτT B G t).differentiable (by simp) (x,θ))]
  exact equation τ hτ hτT B G t x θ

end Euler.TransversePacketJoin

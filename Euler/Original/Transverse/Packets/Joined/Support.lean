/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Angle.Average.Time
import Euler.Analysis.Cylinder.Support.Raw

public import Euler.Original.Transverse.Packets.Joined.Fields.Field

/-!
# Support and angular mean of the joined provider

The joined velocity path is supported in the spatial support of the data and has zero angle
mean. The pointwise velocity `A` and pressure `π` of the joined provider vanish outside the
support, and `A` has zero angle mean and is `P`-periodic in the angle.

## Main results

* `Euler.ElapsedTimePathGluing.join_mem`: a joined path stays in any set containing both parts.
* `Euler.TransversePacketJoin.velocityPath_supported`,
  `Euler.TransversePacketJoin.velocityPath_mean_zero`: support and zero mean of the velocity path.
* `Euler.TransversePacketJoin.vector_zero_outside`, `Euler.TransversePacketJoin.vector_mean_zero`,
  `Euler.TransversePacketJoin.vector_periodic`: the pointwise velocity field.
* `Euler.TransversePacketJoin.scalar_zero_outside`: the pointwise pressure field.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider

open Set MeasureTheory Euler.LpCylinderPaths Euler.CylinderSmoothOrbit Euler.PacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

namespace Forcing

variable {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

end Forcing

end Euler.TransversePacketProvider

/-! ## Support and angular mean -/

namespace Euler.ElapsedTimePathGluing

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two paths that agree at the junction join to a path whose values lie in any set containing
both. -/
theorem join_mem (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S)
    (u : C(Icc (0 : ℝ) τ, E)) (v : C(Icc (0 : ℝ) (S - τ), E))
    (hm : u ⟨τ, hτ0, le_rfl⟩ = v ⟨0, le_rfl, sub_nonneg.mpr hτS⟩)
    (J : Set E) (hu : ∀ t, u t ∈ J) (hv : ∀ t, v t ∈ J) (t : Icc (0 : ℝ) S) :
    join S τ hτ0 hτS u v hm t ∈ J := by
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    have he : join S τ hτ0 hτS u v hm t = u th := join_left S τ hτ0 hτS u v hm th
    rw [he]
    exact hu th
  · let tr : Icc τ S := ⟨t,(not_le.mp ht).le,t.property.2⟩
    have he := join_right S τ hτ0 hτS u v hm tr
    change join S τ hτ0 hτS u v hm t = _ at he
    rw [he]
    exact hv _

end Euler.ElapsedTimePathGluing

namespace Euler.TransversePacketJoin

open Set ContinuousLinearMap Euler.CylinderSmoothOrbit Euler.PacketProfileRecursion
  Euler.TransversePacketProvider Euler.LpCylinderPaths Euler.ElapsedTimePathGluing
  Euler.CylinderAngleAverage
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

/-- At each time, the velocity path is supported in the spatial support of the data. -/
theorem velocityPath_supported (t : Icc (0 : ℝ) D.T) :
    velocityPath τ hτ hτT B G t ∈ Supported P ℝ^3 D.support D.support_measurable :=
  join_mem D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B G) _
    (B.velocityPath_supported (G.initial τ hτ hτT.le))
    (fun s ↦ ((G.tail τ hτ.le hτT).velocityPath (forwardInitial τ hτ hτT B G) s).property) t

/-- The velocity path has zero angle mean. -/
theorem velocityPath_mean_zero (t : Icc (0 : ℝ) D.T) : average P (velocityPath τ hτ hτT B G t) =
    0 := by
  apply join_mem D.T τ hτ.le hτT.le _ _ (velocity_match τ hτ hτT B G)
    {u | average P u = 0} _ _ t
  · exact B.velocityPath_mean_zero (G.initial τ hτ hτT.le)
  · intro s
    exact Euler.SourceCylinderEquation.velocity_average_zero P D.support D.support_measurable
      (D.T-τ) (sub_pos.mpr hτT).le (D.tail τ hτ.le hτT).frame (D.tail τ hτ.le hτT).frameDerivative
      (D.tail τ hτ.le hτT).frameLower (D.tail τ hτ.le hτT).frameLower_pos
          (D.tail τ hτ.le hτT).frame_lower
      (G.tail τ hτ.le hτT).path (forwardInitial τ hτ hτT B G).value
      (G.tail τ hτ.le hτT).mean_zero (forwardInitial τ hτ hτT B G).mean_zero s

/-- The velocity field `A` vanishes outside the spatial support of the data. -/
theorem vector_zero_outside (t : ℝ) (x : ℝ^3) (hx : x ∉ D.support) (θ : ℝ) :
    vector τ hτ hτT B G (t,(x,θ)) = 0 := by
  change pointField P (velocityPath τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G)
    (D.clamp t) (x,(θ : AddCircle P)) = 0
  rw [pointField_eq_representative]
  exact representative_zero_outside P D.support D.support_measurable D.support_compact.isClosed
    _ _ (velocityPath_supported τ hτ hτT B G (D.clamp t)) (x,(θ : AddCircle P)) hx

/-- The velocity field `A` has zero angle mean. -/
theorem vector_mean_zero (t : ℝ) (x : ℝ^3) :
    (∫ θ in (0 : ℝ)..P, vector τ hτ hτT B G (t,(x,θ))) = 0 :=
  (pointField_mean_zero_iff P (velocityPath τ hτ hτT B G)
    (velocityPath_orbit τ hτ hτT B G) (D.clamp t)).mp
      (velocityPath_mean_zero τ hτ hτT B G (D.clamp t)) x

/-- The pressure `π` vanishes outside the spatial support of the data. -/
theorem scalar_zero_outside (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (hx : x ∉ D.support) (θ : ℝ) :
    scalar τ hτ hτT B G (t,(x,θ)) = 0 := by
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    rw [scalar_left τ hτ hτT B G th x θ]
    exact B.pressureField_zero_outside (G.initial τ hτ hτT.le) th x hx _
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    rw [scalar_right τ hτ hτT B G tr x θ]
    exact (G.tail τ hτ.le hτT).scalar_zero_outside (forwardInitial τ hτ hτT B G) _ x hx θ

/-- The velocity field `A` is periodic in the angle with period `P`. -/
theorem vector_periodic (t : ℝ)
    (x : ℝ^3) : Function.Periodic (fun θ ↦ vector τ hτ hτT B G (t, (x, θ))) P := by
  intro θ
  simp only [vector,AddCircle.coe_add_period]

end Euler.TransversePacketJoin

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.LocalTheory.Sobolev.StrongTime

import Euler.Analysis.Time.Gluing.Concatenation
public import Euler.LocalTheory.Sobolev.HelmholtzField

/-!
# Concatenating Euler evolutions

Two ordinary Euler evolutions on `[0, T]` and `[0, S]` whose values match at the seam join
to an evolution on `[0, T + S]`. Both time derivatives at the seam equal the projected
right-hand side of the common value, so the joined path is differentiable there. The
scalar pressure is canonical. Continuation in §6.3 extends solutions in this way.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev.Evolution

open Set Filter EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal
  Euler.IntervalConcatenation
open scoped Topology

variable {T S : ℝ} {hT : 0 ≤ T} {hS : 0 ≤ S}
  (U : Evolution T hT) (V : Evolution S hS)

/-- The velocity equal to the first evolution on `[0, T]` and the shifted second one on
`[T, T + S]`. -/
def joinedVelocity (t : Icc (0 : ℝ) (T + S)) : SmoothL2Field ℝ^3 :=
  join T S hT hS U.velocity V.velocity t

/-- The joined velocity has continuous jets when the values match at the seam. -/
theorem joinedVelocity_continuous
    (hmatch : U.velocity ⟨T, hT, le_rfl⟩ = V.velocity ⟨0, le_rfl, hS⟩) (n : ℕ) :
    Continuous (fun t ↦ (U.joinedVelocity V t).jetLp n) := by
  have hc := join_continuous (hT := hT) (hS := hS)
    (fun t ↦ (U.velocity t).jetLp n) (fun t ↦ (V.velocity t).jetLp n)
    (U.velocity_continuous n) (V.velocity_continuous n)
    (congrArg (fun A : SmoothL2Field ℝ^3 ↦ A.jetLp n) hmatch)
  have he : (fun t : Icc (0 : ℝ) (T + S) ↦ (U.joinedVelocity V t).jetLp n) =
      fun t : Icc (0 : ℝ) (T + S) ↦
        join T S hT hS (fun s ↦ (U.velocity s).jetLp n) (fun s ↦ (V.velocity s).jetLp n) t := by
    funext t
    exact map_join U.velocity V.velocity (fun A : SmoothL2Field ℝ^3 ↦ A.jetLp n) t
  rw [he]
  exact hc.comp continuous_subtype_val

/-- On the closed interval the `L²` velocity has derivative the projected right-hand side. -/
theorem velocity_toLp_hasDerivWithinAt_projected (hpos : 0 < T) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun r ↦ (U.velocity (projIcc 0 T hT r)).toLp)
      (projectedRhs (U.velocity t)).toLp (Icc (0 : ℝ) T) t := by
  rw [← U.derivative_toLp_projected hpos t]
  have h := U.velocityPath_hasDerivWithinAt t
  rw [U.velocityPath_extend] at h
  exact h

/-- The joined velocity is differentiable at interior times, including the seam. -/
private theorem joinedVelocity_derivative (hTpos : 0 < T) (hSpos : 0 < S)
    (hmatch : U.velocity ⟨T, hT, le_rfl⟩ = V.velocity ⟨0, le_rfl, hS⟩)
    (t : ℝ) (ht : t ∈ Ioo 0 (T + S)) :
    HasDerivAt (fun r ↦ (U.joinedVelocity V (projIcc 0 (T + S) (add_nonneg hT hS) r)).toLp)
      (projectedRhs (U.joinedVelocity V ⟨t, ht.1.le, ht.2.le⟩)).toLp t := by
  have hd := join_hasDerivAt (fun s ↦ (U.velocity s).toLp) (fun s ↦ (V.velocity s).toLp)
    (fun s ↦ (projectedRhs (U.velocity s)).toLp) (fun s ↦ (projectedRhs (V.velocity s)).toLp)
    hTpos hSpos (congrArg (fun A : SmoothL2Field ℝ^3 ↦ A.toLp) hmatch)
    (U.velocity_toLp_hasDerivWithinAt_projected hTpos)
    (V.velocity_toLp_hasDerivWithinAt_projected hSpos)
    (congrArg (fun A : SmoothL2Field ℝ^3 ↦ (projectedRhs A).toLp) hmatch) t ht
  have hb : join T S hT hS (fun s ↦ (projectedRhs (U.velocity s)).toLp)
      (fun s ↦ (projectedRhs (V.velocity s)).toLp) t =
      (projectedRhs (U.joinedVelocity V ⟨t, ht.1.le, ht.2.le⟩)).toLp :=
    (map_join U.velocity V.velocity (fun A : SmoothL2Field ℝ^3 ↦ (projectedRhs A).toLp) t).symm
  rw [hb] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
  rw [projIcc_of_mem (add_nonneg hT hS) hr]
  exact map_join U.velocity V.velocity (fun A : SmoothL2Field ℝ^3 ↦ A.toLp) r

/-- The joined velocity is solenoidal. -/
theorem joinedVelocity_solenoidal (t : Icc (0 : ℝ) (T + S)) :
    (U.joinedVelocity V t).toLp ∈ solenoidalSpace := by
  unfold joinedVelocity Euler.IntervalConcatenation.join
  split
  · exact U.solenoidal _
  · exact V.solenoidal _

/-- The concatenated evolution on `[0, T + S]`. -/
@[expose] def concatenate (hTpos : 0 < T) (hSpos : 0 < S)
    (hmatch : U.velocity ⟨T, hT, le_rfl⟩ = V.velocity ⟨0, le_rfl, hS⟩) :
    Evolution (T + S) (add_nonneg hT hS) where
  velocity := U.joinedVelocity V
  pressureForce t := pressureField (U.joinedVelocity V t)
  velocity_continuous := U.joinedVelocity_continuous V hmatch
  pressure_continuous := pressureField_continuous (U.joinedVelocity V)
    (U.joinedVelocity_continuous V hmatch)
  solenoidal := U.joinedVelocity_solenoidal V
  gradient t := pressureField_mem_gradient (U.joinedVelocity V t)
  time_law t ht x := by
    have hd := pointwise_derivative_of_l2 (T + S) (add_nonneg hT hS)
      (U.joinedVelocity V) (fun s ↦ projectedRhs (U.joinedVelocity V s))
      (U.joinedVelocity_continuous V hmatch)
      (projectedRhs_continuous (U.joinedVelocity V) (U.joinedVelocity_continuous V hmatch))
      (U.joinedVelocity_derivative V hTpos hSpos hmatch) ⟨t, ht.1.le, ht.2.le⟩ x
    simpa only [projectedRhs_field] using hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- The concatenation starts from the first initial value. -/
theorem concatenate_initial (hTpos : 0 < T) (hSpos : 0 < S)
    (hmatch : U.velocity ⟨T, hT, le_rfl⟩ = V.velocity ⟨0, le_rfl, hS⟩) :
    (U.concatenate V hTpos hSpos hmatch).velocity ⟨0, le_rfl, add_nonneg hT hS⟩ =
      U.velocity ⟨0, le_rfl, hT⟩ := by
  change join T S hT hS U.velocity V.velocity 0 = U.velocity ⟨0, le_rfl, hT⟩
  rw [join_left U.velocity V.velocity hT,
      projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩)]

/-- The concatenation agrees with the first evolution on `[0, T]`. -/
theorem concatenate_left (hTpos : 0 < T) (hSpos : 0 < S)
    (hmatch : U.velocity ⟨T, hT, le_rfl⟩ = V.velocity ⟨0, le_rfl, hS⟩)
    (t : Icc (0 : ℝ) T) :
    (U.concatenate V hTpos hSpos hmatch).velocity
        ⟨t, t.property.1, t.property.2.trans (le_add_of_nonneg_right hS)⟩ = U.velocity t := by
  change join T S hT hS U.velocity V.velocity t = U.velocity t
  rw [join_left U.velocity V.velocity t.property.2, projIcc_of_mem hT t.property]

end EulerOrdinarySobolev.Evolution

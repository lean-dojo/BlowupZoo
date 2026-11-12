/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.LocalTheory.Energy.PressureCancellation
import Euler.LocalTheory.Limits.Euler
import Euler.LocalTheory.Sobolev.StrongTime

public import Euler.LocalTheory.Evolution.Concatenation

/-!
# The smooth Euler class in terms of the velocity

An ordinary Euler evolution records a velocity and a pressure force. The velocity alone determines
the class. A smooth solenoidal path whose `L²` derivative is the projected right-hand side
`-P((u · ∇) u)` comes from a unique evolution. The same holds for the scalar form
`∂ₜu + (u · ∇) u + ∇p = 0`, `div u = 0`. Every solution also has one continuous strong time
derivative in every Sobolev order. This is the solution class of the local theory in §5.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

section

noncomputable section

namespace EulerOrdinarySobolev

open Set EulerSmoothLimit EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal

variable {T : ℝ} {hT : 0 ≤ T}

/-- A path of smooth `L²` fields is a smooth projected Euler solution: its jets are continuous,
it is solenoidal, and its `L²` derivative is the projected right-hand side. -/
def IsSmoothProjectedEuler (A : Icc (0 : ℝ) T → SmoothL2Field ℝ^3) : Prop :=
  (∀ n, Continuous (fun t ↦ (A t).jetLp n)) ∧
  (∀ t, (A t).toLp ∈ solenoidalSpace) ∧
  (∀ t (ht : t ∈ Ioo 0 T),
    HasDerivAt (fun r ↦ (A (projIcc 0 T hT r)).toLp)
      (projectedRhs (A ⟨t, ht.1.le, ht.2.le⟩)).toLp t)

/-- The Euler evolution of a smooth projected Euler solution, with the canonical pressure
force. -/
private def evolutionOfProjectedEquation (A : Icc (0 : ℝ) T → SmoothL2Field ℝ^3)
    (hA : IsSmoothProjectedEuler (hT := hT) A) : Evolution T hT where
  velocity := A
  pressureForce t := pressureField (A t)
  velocity_continuous := hA.1
  pressure_continuous := pressureField_continuous A hA.1
  solenoidal := hA.2.1
  gradient t := pressureField_mem_gradient (A t)
  time_law t ht x := by
    have h := pointwise_derivative_of_l2 T hT A (fun s ↦ projectedRhs (A s)) hA.1
      (projectedRhs_continuous A hA.1) hA.2.2 ⟨t, ht.1.le, ht.2.le⟩ x
    simpa only [projectedRhs_field] using h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- The velocity of an evolution is a smooth projected Euler solution. -/
private theorem Evolution.isSmoothProjectedEuler (U : Evolution T hT) (hpos : 0 < T) :
    IsSmoothProjectedEuler (hT := hT) U.velocity := by
  refine ⟨U.velocity_continuous, U.solenoidal, ?_⟩
  intro t ht
  exact (U.velocity_toLp_hasDerivWithinAt_projected hpos ⟨t, ht.1.le, ht.2.le⟩).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- A velocity path comes from an evolution exactly when it is a smooth projected Euler solution. -/
private theorem exists_evolution_iff_projected (hpos : 0 < T)
    (A : Icc (0 : ℝ) T → SmoothL2Field ℝ^3) :
    (∃ U : Evolution T hT, U.velocity = A) ↔ IsSmoothProjectedEuler (hT := hT) A := by
  constructor
  · rintro ⟨U, rfl⟩
    exact U.isSmoothProjectedEuler hpos
  · intro hA
    exact ⟨evolutionOfProjectedEquation A hA, rfl⟩

end EulerOrdinarySobolev

end

end

section

/-! The reverse bridge from ordinary scalar-pressure Euler to the
projected equation. The only regularity inputs are the velocity and its
strong time derivative in all spatial Sobolev orders.
The scalar pressure may be changed by an arbitrary function of time. -/

noncomputable section

namespace EulerOrdinarySobolev

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerMeanClassical
open scoped ContDiff Gradient

variable {T : ℝ} {hT : 0 ≤ T}

/-- The force `-(B + (A · ∇) A)` of the scalar Euler equation with pressure force `B`. -/
def scalarEulerForce (A B : SmoothL2Field ℝ^3) : SmoothL2Field ℝ^3 :=
  fieldNeg (addField B (advectionField A A))

/-- The pointwise formula for the scalar Euler force. -/
private theorem scalarEulerForce_field (A B : SmoothL2Field ℝ^3) (x : ℝ^3) :
    (scalarEulerForce A B).field x = -((B.field x) + fderiv ℝ A.field x (A.field x)) := by
  simp only [scalarEulerForce, fieldNeg_field, addField_field, advectionField_field]

/-- An ordinary scalar Euler equation implies the projected L² equation.
Spatial differentiability of pressure is used only at interior times. -/
private theorem isSmoothProjectedEuler_of_scalarEuler
    (A B : Icc (0 : ℝ) T → SmoothL2Field ℝ^3)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n))
    (hd : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r ↦ (A (projIcc 0 T hT r)).toLp)
        (B ⟨t, ht.1.le, ht.2.le⟩).toLp t)
    (p : ℝ → ℝ^3 → ℝ)
    (hdiv : ∀ t x, EulerSmoothLimit.divergence (A t).field x = 0)
    (hp : ∀ t ∈ Ioo 0 T, Differentiable ℝ (p t))
    (he : ∀ t (ht : t ∈ Ioo 0 T) x,
      (B ⟨t, ht.1.le, ht.2.le⟩).field x +
        fderiv ℝ (A ⟨t, ht.1.le, ht.2.le⟩).field x
          ((A ⟨t, ht.1.le, ht.2.le⟩).field x) + ∇ (p t) x = 0) :
    IsSmoothProjectedEuler (hT := hT) A := by
  have hs (t : Icc (0 : ℝ) T) : (A t).toLp ∈ solenoidalSpace :=
    smooth_mem_solenoidal (A t).field (A t).smooth (A t).memLp (hdiv t)
  refine ⟨hA, hs, ?_⟩
  intro t ht
  let s : Icc (0 : ℝ) T := ⟨t, ht.1.le, ht.2.le⟩
  let G := scalarEulerForce (A s) (B s)
  have hg (x : ℝ^3) : G.field x = ∇ (p t) x := by
    rw [scalarEulerForce_field]
    exact (eq_neg_of_add_eq_zero_right (he t ht x)).symm
  have hG : G.toLp ∈ EulerMeanSolenoidal.gradientSpace :=
    gradient_mem G (p t) (potential_smooth G (p t) (hp t ht) hg) hg
  have hproj := solenoidalProjection.hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have hfix : (fun r ↦ solenoidalProjection (A (projIcc 0 T hT r)).toLp) =
      (fun r ↦ (A (projIcc 0 T hT r)).toLp) := by
    funext r
    exact solenoidalSpace.starProjection_eq_self_iff.mpr (hs _)
  simp only [Function.comp_def] at hproj
  rw [hfix] at hproj
  have hB : solenoidalProjection (B s).toLp = (B s).toLp := hproj.unique (hd t ht)
  have hzero := (solenoidalProjection_eq_zero_iff G.toLp).mpr hG
  change solenoidalProjection (fieldNeg (addField (B s) (advectionField (A s) (A s)))).toLp =
      0 at hzero
  rw [toLp_fieldNeg, toLp_addField, map_neg, map_add, hB] at hzero
  have hR : (B s).toLp = (projectedRhs (A s)).toLp := by
    rw [projectedRhs_toLp]
    exact eq_neg_of_add_eq_zero_left (neg_eq_zero.mp hzero)
  exact hR ▸ hd t ht

/-- The scalar-pressure form of the smooth ordinary Euler class. The
all-order spatial paths represent `C H^m` for every finite `m`. A single
strong L² time law and the continuous all-order derivative paths imply
the strong time law in every Sobolev order by `sobolev_derivative_of_l2`.
No norm, time regularity, or normalization is imposed on the scalar pressure. -/
def IsSmoothScalarEuler (A : Icc (0 : ℝ) T → SmoothL2Field ℝ^3) : Prop :=
  (∀ n, Continuous (fun t ↦ (A t).jetLp n)) ∧
    ∃ (B : Icc (0 : ℝ) T → SmoothL2Field ℝ^3) (p : ℝ → ℝ^3 → ℝ),
      (∀ n, Continuous (fun t ↦ (B t).jetLp n)) ∧
      (∀ t (ht : t ∈ Ioo 0 T),
        HasDerivAt (fun r ↦ (A (projIcc 0 T hT r)).toLp)
          (B ⟨t, ht.1.le, ht.2.le⟩).toLp t) ∧
      (∀ t x, EulerSmoothLimit.divergence (A t).field x = 0) ∧
      (∀ t ∈ Ioo 0 T, Differentiable ℝ (p t)) ∧
      (∀ t (ht : t ∈ Ioo 0 T) x,
        (B ⟨t, ht.1.le, ht.2.le⟩).field x +
          fderiv ℝ (A ⟨t, ht.1.le, ht.2.le⟩).field x
            ((A ⟨t, ht.1.le, ht.2.le⟩).field x) + ∇ (p t) x = 0)

/-- The scalar and projected forms of the smooth Euler equation are equivalent. -/
theorem scalarEuler_iff_projected (A : Icc (0 : ℝ) T → SmoothL2Field ℝ^3) :
    IsSmoothScalarEuler (hT := hT) A ↔ IsSmoothProjectedEuler (hT := hT) A := by
  constructor
  · rintro ⟨hA, B, p, _hB, hd, hdiv, hp, he⟩
    exact isSmoothProjectedEuler_of_scalarEuler A B hA hd p hdiv hp he
  · intro hA
    let U := evolutionOfProjectedEquation A hA
    refine ⟨hA.1, U.derivative, (fun r ↦ U.scalarPressure (projIcc 0 T hT r)),
      U.derivative_continuous, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have h := U.velocityPath_hasDerivWithinAt ⟨t, ht.1.le, ht.2.le⟩
      rw [U.velocityPath_extend] at h
      exact h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    · intro t x
      exact solenoidal_representative_divergence _ (hA.2.1 t) _ (A t).smooth (A t).toLp_ae x
    · intro t _
      exact (U.scalarPressure_spec (projIcc 0 T hT t)).1.differentiable (by simp)
    · intro t ht x
      dsimp only
      rw [projIcc_of_mem hT ⟨ht.1.le, ht.2.le⟩,
        (U.scalarPressure_spec ⟨t, ht.1.le, ht.2.le⟩).2.2 x, U.derivative_field]
      change (-fderiv ℝ (A ⟨t, ht.1.le, ht.2.le⟩).field x
        ((A ⟨t, ht.1.le, ht.2.le⟩).field x) -
        (U.pressureForce ⟨t, ht.1.le, ht.2.le⟩).field x) + _ + _ = 0
      abel

/-- A velocity path comes from an evolution exactly when it solves the scalar Euler equation. -/
theorem exists_evolution_iff_scalar (hpos : 0 < T)
    (A : Icc (0 : ℝ) T → SmoothL2Field ℝ^3) :
    (∃ U : Evolution T hT, U.velocity = A) ↔ IsSmoothScalarEuler (hT := hT) A :=
  (exists_evolution_iff_projected hpos A).trans (scalarEuler_iff_projected A).symm

end EulerOrdinarySobolev

end

end

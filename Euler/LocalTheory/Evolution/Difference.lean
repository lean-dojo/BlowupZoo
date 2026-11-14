/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Energy.H3.Basic
import Euler.LocalTheory.Sobolev.Word.Time
public import Euler.Analysis.Smooth.Flow.EulerEvolution

/-!
# Euler evolutions and their H³ difference energy

An `Evolution` on `[0,T]` is a smooth solution of the Euler equation in `ℝ³`: a solenoidal
velocity, a gradient pressure force, the classical time law, and continuity of every `L²`
jet. For two evolutions the difference `V - U` solves the linearized difference equation
with right side `differenceRhs`. Its three-word energy has a time derivative bounded by
`3600·h3ProductConstant·(M + √E)·E`, where `M` bounds the four-word norm of `U`. This is
the energy form of (5.2) used for uniqueness and stability in §5.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerMeanClassical
  Euler.VolterraConvolution Finset
open scoped ContDiff

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance

/-- A smooth Euler evolution on `[0,T]`: velocity and pressure force with continuous `L²` jets,
the Helmholtz constraints, and the pointwise Euler time law on `(0,T)`. -/
structure Evolution (T : ℝ) (hT : 0 ≤ T) where
  /-- The velocity field at each time. -/
  velocity : Icc (0 : ℝ) T → SmoothL2Field ℝ^3
  /-- The pressure force `∇p` at each time. -/
  pressureForce : Icc (0 : ℝ) T → SmoothL2Field ℝ^3
  /-- Every `L²` jet of the velocity is continuous in time. -/
  velocity_continuous : ∀ n, Continuous (fun t ↦ (velocity t).jetLp n)
  /-- Every `L²` jet of the pressure force is continuous in time. -/
  pressure_continuous : ∀ n, Continuous (fun t ↦ (pressureForce t).jetLp n)
  /-- The velocity is divergence free. -/
  solenoidal : ∀ t, (velocity t).toLp ∈ solenoidalSpace
  /-- The pressure force is a gradient. -/
  gradient : ∀ t, (pressureForce t).toLp ∈ gradientSpace
  /-- The Euler equation `∂ₜu = -(u · ∇)u - ∇p` holds pointwise on `(0,T)`. -/
  time_law : ∀ t (ht : t ∈ Ioo 0 T) x,
    HasDerivAt (fun r ↦ (velocity (projIcc 0 T hT r)).field x)
      (-fderiv ℝ (velocity ⟨t, ht.1.le, ht.2.le⟩).field x
        ((velocity ⟨t, ht.1.le, ht.2.le⟩).field x) -
          (pressureForce ⟨t, ht.1.le, ht.2.le⟩).field x) t

/-- The jets of a difference of fields are continuous when the jets of both fields are. -/
theorem continuous_jet_fieldSub {K : Type*} [TopologicalSpace K]
    (A B : K → SmoothL2Field ℝ^3)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n))
    (hB : ∀ n, Continuous (fun t ↦ (B t).jetLp n)) (n : ℕ) :
    Continuous (fun t ↦ (fieldSub (A t) (B t)).jetLp n) :=
  continuous_jetLp_addField A (fun t ↦ fieldNeg (B t)) hA
    (continuous_jetLp_mapField _ B hB) n

namespace Evolution

variable {T : ℝ} {hT : 0 ≤ T}

/-- The Euler time derivative `-(u·∇)u - ∇p` of an evolution. -/
@[expose] def derivative (U : Evolution T hT) : Icc (0 : ℝ) T → SmoothL2Field ℝ^3 :=
  Euler.SmoothEvolution.rhs U.velocity U.velocity_continuous U.pressureForce

/-- Pointwise formula for `derivative`. -/
theorem derivative_field (U : Evolution T hT) (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (U.derivative t).field x = -fderiv ℝ (U.velocity t).field x ((U.velocity t).field x) -
      (U.pressureForce t).field x :=
  Euler.SmoothEvolution.rhs_field U.velocity U.velocity_continuous U.pressureForce t x

/-- The jets of the Euler time derivative are continuous in time. -/
theorem derivative_continuous (U : Evolution T hT) (n : ℕ) :
    Continuous (fun t ↦ (U.derivative t).jetLp n) :=
  Euler.SmoothEvolution.rhs_jet_continuous U.velocity U.velocity_continuous
    U.pressureForce U.pressure_continuous n

/-- The velocity difference `V - U`. -/
@[expose] def difference (U V : Evolution T hT) (t : Icc (0 : ℝ) T) : SmoothL2Field ℝ^3 :=
  fieldSub (V.velocity t) (U.velocity t)

/-- The pressure force difference `V - U`. -/
def pressureDifference (U V : Evolution T hT) (t : Icc (0 : ℝ) T) : SmoothL2Field ℝ^3 :=
  fieldSub (V.pressureForce t) (U.pressureForce t)

/-- The time derivative of the velocity difference. -/
@[expose] def differenceDerivative (U V : Evolution T hT) (t : Icc (0 : ℝ) T) : SmoothL2Field ℝ^3 :=
  fieldSub (V.derivative t) (U.derivative t)

/-- The jets of the velocity difference are continuous in time. -/
theorem difference_continuous (U V : Evolution T hT) (n : ℕ) :
    Continuous (fun t ↦ (U.difference V t).jetLp n) :=
  continuous_jet_fieldSub V.velocity U.velocity V.velocity_continuous U.velocity_continuous n

/-- The jets of the difference derivative are continuous in time. -/
theorem differenceDerivative_continuous (U V : Evolution T hT) (n : ℕ) :
    Continuous (fun t ↦ (U.differenceDerivative V t).jetLp n) :=
  continuous_jet_fieldSub V.derivative U.derivative V.derivative_continuous
      U.derivative_continuous n

/-- The sum `U + (V - U)` of the velocity and the velocity difference is divergence free. -/
theorem divergence_add_difference (U V : Evolution T hT) (t : Icc (0 : ℝ) T) :
    ∀ x, EulerSmoothLimit.divergence (addField (U.velocity t) (U.difference V t)).field x = 0 := by
  have he : (addField (U.velocity t) (U.difference V t)).field = (V.velocity t).field := by
    funext x
    simp only [addField_field, difference, fieldSub_field]
    abel
  rw [he]
  exact solenoidal_representative_divergence _ (V.solenoidal t) _ (V.velocity t).smooth
    (V.velocity t).toLp_ae

/-- The velocity difference is divergence free. -/
theorem difference_solenoidal (U V : Evolution T hT) (t : Icc (0 : ℝ) T) :
    (U.difference V t).toLp ∈ solenoidalSpace := by
  rw [difference, toLp_fieldSub]
  exact solenoidalSpace.sub_mem (V.solenoidal t) (U.solenoidal t)

/-- The pressure force difference is a gradient. -/
theorem pressureDifference_gradient (U V : Evolution T hT) (t : Icc (0 : ℝ) T) :
    (U.pressureDifference V t).toLp ∈ gradientSpace := by
  rw [pressureDifference, toLp_fieldSub]
  exact gradientSpace.sub_mem (V.gradient t) (U.gradient t)

/-- The difference derivative is the difference right side evaluated at `U`, `V - U` and the
pressure difference. -/
theorem differenceDerivative_eq (U V : Evolution T hT) (t : Icc (0 : ℝ) T) :
    U.differenceDerivative V t =
      differenceRhs (U.velocity t) (U.difference V t) (U.pressureDifference V t) := by
  apply field_ext
  funext x
  have he : (U.difference V t).field = (V.velocity t).field - (U.velocity t).field :=
    funext (fieldSub_field (V.velocity t) (U.velocity t))
  rw [differenceRhs_field, he, fderiv_sub ((V.velocity t).smooth.differentiable (by simp) x)
    ((U.velocity t).smooth.differentiable (by simp) x)]
  simp only [differenceDerivative, pressureDifference, fieldSub_field,
    derivative_field, Pi.sub_apply, sub_apply, map_sub]
  abel_nf

/-- The velocity difference satisfies its pointwise time law on `(0,T)`. -/
theorem difference_time_law (U V : Evolution T hT) :
    ∀ t (ht : t ∈ Ioo 0 T) x,
      HasDerivAt (fun r ↦ (U.difference V (projIcc 0 T hT r)).field x)
        ((U.differenceDerivative V ⟨t, ht.1.le, ht.2.le⟩).field x) t := by
  intro t ht x
  have h := (V.time_law t ht x).sub (U.time_law t ht x)
  convert! h using 1
  simp only [differenceDerivative, fieldSub_field, derivative_field]

/-- The three-word energy of the velocity difference as a continuous path. -/
@[expose] def energyPath (U V : Evolution T hT) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ wordEnergy 3 (U.difference V t), by
    exact wordEnergy_continuous _ (U.difference_continuous V) 3⟩

/-- The energy production of the difference, the derivative of `energyPath`. -/
def energyDerivative (U V : Evolution T hT) (t : Icc (0 : ℝ) T) : ℝ :=
  integerEnergyProduction 3 (U.difference V t) (U.differenceDerivative V t)

/-- `energyPath` has derivative `energyDerivative` within `[0,T]`. -/
theorem energy_hasDerivWithinAt (U V : Evolution T hT) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (U.energyPath V)) (U.energyDerivative V t)
      (Icc (0 : ℝ) T) t :=
  wordEnergy_hasDerivWithinAt T hT (U.difference V) (U.differenceDerivative V)
    (U.difference_continuous V) (U.differenceDerivative_continuous V) (U.difference_time_law V) 3 t

/-- The difference energy grows at most like `3600·h3ProductConstant·(M + √E)·E`. -/
theorem energyDerivative_bound (U V : Evolution T hT) (M : ℝ)
    (hM : ∀ t, WordBound 4 M (U.velocity t)) (t : Icc (0 : ℝ) T) :
    U.energyDerivative V t ≤
      3600 * h3ProductConstant * (M + Real.sqrt (U.energyPath V t)) * U.energyPath V t := by
  rw [energyDerivative, differenceDerivative_eq]
  exact difference_energy_bound _ _ _ M (hM t) (U.divergence_add_difference V t)
    (U.difference_solenoidal V t) (U.pressureDifference_gradient V t)

end Evolution
end EulerOrdinarySobolev

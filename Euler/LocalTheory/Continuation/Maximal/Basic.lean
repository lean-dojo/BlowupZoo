/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.LocalTheory.Limits.Euler

public import Euler.LocalTheory.Continuation.Lifespan

/-!
# The Euler solution on the maximal interval

Theorem 1.1 speaks of one smooth solution `u` on `[0, T*(u₀))`. It is built from the partial
evolutions of a finite lifespan. At each time `t` the value is taken from the evolution on
`[0, (t + T*)/2]`, and uniqueness shows that every shorter evolution gives the same value. The
resulting velocity is smooth, divergence free and jointly continuous, and its pressure is the radial
potential of the pressure force. No continuation criterion is assumed.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev.FiniteLifespan

open Set Filter MeasureTheory EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerMeanClassical
open scoped Topology ContDiff Gradient

variable {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)

/-- The half-open maximal interval `[0, T*)`. -/
abbrev Time : Type := Ico (0 : ℝ) L.duration

/-- The initial time `0` of the maximal interval. -/
def initialTime : L.Time := ⟨0, le_rfl, L.duration_pos⟩

/-- The horizon `(t + T*)/2`, strictly between `t` and the lifespan. -/
def intermediateHorizon (t : L.Time) : ℝ := ((t : ℝ) + L.duration) / 2

/-- The intermediate horizon is positive. -/
theorem intermediateHorizon_pos (t : L.Time) : 0 < L.intermediateHorizon t := by
  have ht := t.property.1
  have hL := L.duration_pos
  dsimp [intermediateHorizon]
  linarith

/-- Each time is below its intermediate horizon. -/
theorem time_lt_intermediateHorizon (t : L.Time) :
    (t : ℝ) < L.intermediateHorizon t := by
  have ht := t.property.2
  dsimp [intermediateHorizon]
  linarith

/-- The intermediate horizon is below the lifespan. -/
theorem intermediateHorizon_lt (t : L.Time) : L.intermediateHorizon t < L.duration := by
  have ht := t.property.2
  dsimp [intermediateHorizon]
  linarith

/-- A time `t` as a point of `[0, (t + T*)/2]`. -/
def intermediateTime (t : L.Time) : Icc (0 : ℝ) (L.intermediateHorizon t) :=
  ⟨t, t.property.1, (L.time_lt_intermediateHorizon t).le⟩

/-- A point of a shorter interval `[0, S]` as a point of the maximal interval. -/
@[expose] def shorterTime (S : ℝ) (hSL : S < L.duration) (t : Icc (0 : ℝ) S) : L.Time :=
  ⟨t, t.property.1, t.property.2.trans_lt hSL⟩

/-- The velocity at time `t`, taken from the evolution on the intermediate horizon. -/
@[expose] def maximalField (t : L.Time) : SmoothL2Field ℝ^3 :=
  (L.evolution (L.intermediateHorizon t) (L.intermediateHorizon_pos t)
    (L.intermediateHorizon_lt t)).velocity (L.intermediateTime t)

/-- The pressure force at time `t`, taken from the evolution on the intermediate horizon. -/
def maximalPressureField (t : L.Time) : SmoothL2Field ℝ^3 :=
  (L.evolution (L.intermediateHorizon t) (L.intermediateHorizon_pos t)
    (L.intermediateHorizon_lt t)).pressureForce (L.intermediateTime t)

/-- The maximal velocity and pressure force agree with every partial evolution. -/
private theorem maximalFields_eq_evolution (S : ℝ) (hS : 0 < S) (hSL : S < L.duration)
    (t : Icc (0 : ℝ) S) :
    L.maximalField (L.shorterTime S hSL t) = (L.evolution S hS hSL).velocity t ∧
      L.maximalPressureField (L.shorterTime S hSL t) =
        (L.evolution S hS hSL).pressureForce t := by
  let u := L.shorterTime S hSL t
  let M := L.intermediateHorizon u
  by_cases hSM : S ≤ M
  · exact L.evolution_agrees S M hS (L.intermediateHorizon_pos u) hSL
      (L.intermediateHorizon_lt u) hSM t
  · have hMS : M ≤ S := (lt_of_not_ge hSM).le
    have h := L.evolution_agrees M S (L.intermediateHorizon_pos u) hS
      (L.intermediateHorizon_lt u) hSL hMS (L.intermediateTime u)
    exact ⟨h.1.symm, h.2.symm⟩

/-- The maximal velocity agrees with every partial evolution. -/
theorem maximalField_eq_evolution (S : ℝ) (hS : 0 < S) (hSL : S < L.duration)
    (t : Icc (0 : ℝ) S) :
    L.maximalField (L.shorterTime S hSL t) = (L.evolution S hS hSL).velocity t :=
  (L.maximalFields_eq_evolution S hS hSL t).1

/-- The maximal pressure force agrees with every partial evolution. -/
theorem maximalPressureField_eq_evolution (S : ℝ) (hS : 0 < S) (hSL : S < L.duration)
    (t : Icc (0 : ℝ) S) :
    L.maximalPressureField (L.shorterTime S hSL t) = (L.evolution S hS hSL).pressureForce t :=
  (L.maximalFields_eq_evolution S hS hSL t).2

/-- Continuous restrictions on all shorter initial intervals determine a
continuous curve on the half-open lifespan. -/
theorem continuous_of_shorter_restrictions {E : Type*} [TopologicalSpace E]
    (f : L.Time → E)
    (hf : ∀ S (_hS : 0 < S) (hSL : S < L.duration),
      Continuous (fun t : Icc (0 : ℝ) S ↦ f (L.shorterTime S hSL t))) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let M := L.intermediateHorizon t
  have hM : 0 < M := L.intermediateHorizon_pos t
  have hML : M < L.duration := L.intermediateHorizon_lt t
  have hg : Continuous (fun s : L.Time ↦
      f (L.shorterTime M hML (projIcc 0 M hM.le (s : ℝ)))) :=
    (hf M hM hML).comp (continuous_projIcc.comp continuous_subtype_val)
  apply hg.continuousAt.congr_of_eventuallyEq
  have hn : ∀ᶠ s : L.Time in 𝓝 t, (s : ℝ) < M :=
    continuous_subtype_val.continuousAt (Iio_mem_nhds (L.time_lt_intermediateHorizon t))
  filter_upwards [hn] with s hs
  rw [projIcc_of_mem hM.le ⟨s.property.1, hs.le⟩]
  rfl

/-- Every jet of the maximal velocity is continuous in time. -/
theorem maximalField_jet_continuous (n : ℕ) :
    Continuous (fun t : L.Time ↦ (L.maximalField t).jetLp n) := by
  apply L.continuous_of_shorter_restrictions
  intro S hS hSL
  have he : (fun t : Icc (0 : ℝ) S ↦
      (L.maximalField (L.shorterTime S hSL t)).jetLp n) =
      (fun t ↦ ((L.evolution S hS hSL).velocity t).jetLp n) := by
    funext t
    rw [L.maximalField_eq_evolution S hS hSL t]
  rw [he]
  exact (L.evolution S hS hSL).velocity_continuous n

/-- The maximal velocity starts from the datum. -/
private theorem maximalField_initial : L.maximalField L.initialTime = A :=
  L.evolution_initial (L.intermediateHorizon L.initialTime)
    (L.intermediateHorizon_pos L.initialTime) (L.intermediateHorizon_lt L.initialTime)

/-- The maximal velocity is solenoidal in `L²` at every time. -/
private theorem maximalField_solenoidal (t : L.Time) : (L.maximalField t).toLp ∈ solenoidalSpace :=
  (L.evolution (L.intermediateHorizon t) (L.intermediateHorizon_pos t)
    (L.intermediateHorizon_lt t)).solenoidal (L.intermediateTime t)

/-- The maximal velocity as a pointwise field. -/
@[expose] def maximalVelocity (t : L.Time) : ℝ^3 → ℝ^3 := (L.maximalField t).field

/-- The maximal pressure, the radial potential of the pressure force. -/
def maximalPressure (t : L.Time) : ℝ^3 → ℝ :=
  Euler.CanonicalGraphPotential.radialPotential (L.maximalPressureField t).field

/-- The pointwise maximal velocity agrees with every partial evolution. -/
theorem maximalVelocity_eq_evolution (S : ℝ) (hS : 0 < S) (hSL : S < L.duration)
    (t : Icc (0 : ℝ) S) :
    L.maximalVelocity (L.shorterTime S hSL t) = ((L.evolution S hS hSL).velocity t).field := by
  exact congrArg SmoothL2Field.field (L.maximalField_eq_evolution S hS hSL t)

/-- The pointwise maximal velocity starts from the datum. -/
theorem maximalVelocity_initial : L.maximalVelocity L.initialTime = A.field :=
  congrArg SmoothL2Field.field L.maximalField_initial

/-- The maximal velocity is divergence free. -/
theorem maximalVelocity_divergence (t : L.Time) (x : ℝ^3) :
    EulerSmoothLimit.divergence (L.maximalVelocity t) x = 0 :=
  solenoidal_representative_divergence _ (L.maximalField_solenoidal t) _
    (L.maximalField t).smooth (L.maximalField t).toLp_ae x

/-- The maximal pressure is smooth, vanishes at the origin, and has gradient the pressure force. -/
theorem maximalPressure_spec (t : L.Time) :
    ContDiff ℝ ∞ (L.maximalPressure t) ∧ L.maximalPressure t 0 = 0 ∧
      ∀ x, ∇ (L.maximalPressure t) x = (L.maximalPressureField t).field x :=
  (L.evolution (L.intermediateHorizon t) (L.intermediateHorizon_pos t)
    (L.intermediateHorizon_lt t)).scalarPressure_spec (L.intermediateTime t)

end EulerOrdinarySobolev.FiniteLifespan

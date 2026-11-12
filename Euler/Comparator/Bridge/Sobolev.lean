/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Euler.Comparator.Definitions
import Euler.Breakdown.C1Limsup
import Euler.Breakdown.FiniteLifespan
import Euler.LocalTheory.Continuation.BKM.Basic
import Euler.LocalTheory.Continuation.Existence

/-!
# Comparator solutions as smooth L² fields

The Comparator class `Euler.EulerSobolevExistenceAndSmoothnessR3On` is stated for ordinary
functions of position and time, with `L²` classes taken by `Euler.toL2`. The local theory works
with paths of smooth `L²` fields (`EulerOrdinarySobolev.Evolution`). A Sobolev solution on
`[0,T]` gives a scalar-pressure evolution with the same initial field. Conversely an evolution,
extended outside `[0,T]` by clamping time into the interval, gives a Sobolev solution. So
`exists_sobolevSolution_iff` identifies the two existence statements on `[0,T]`.
`Euler.ComparatorBridge.maximal_sobolev_existence_iff` combines it with
`EulerOrdinarySobolev.FiniteLifespan.hasScalarEulerEvolution_iff` into the Comparator form of the
maximality of `T*` in Theorem 1.1: for `T > 0`, a Sobolev solution on `[0,T]` exists exactly when
`T < T*`.

## Main results

* `Euler.ComparatorBridge.sobolevSmoothOn_of_path`: a path of smooth `L²` fields with continuous
  jets is `SobolevSmoothOn`
* `Euler.ComparatorBridge.hasScalarEulerEvolution_of_sobolev`: a Sobolev solution gives a
  scalar-pressure evolution
* `Euler.ComparatorBridge.evolution_sobolevSolution`: an evolution gives a Sobolev solution
* `Euler.ComparatorBridge.exists_sobolevSolution_iff`: the two existence statements agree

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

noncomputable section

open Set Filter MeasureTheory EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerOrdinarySobolev
open scoped Topology ContDiff

namespace Euler.ComparatorBridge

/-- The challenge's `toL2` of a smooth L² field is its L² class. -/
theorem toL2_field (A : SmoothL2Field Space) : Euler.toL2 A.field = A.toLp := by
  simp only [Euler.toL2, dite_eq_left A.memLp, SmoothL2Field.toLp]

/-- The challenge's `toL2` of the `n`th derivative tensor is the `n`th jet class. -/
theorem toL2_jet (A : SmoothL2Field Space) (n : ℕ) :
    Euler.toL2 (iteratedFDeriv ℝ n A.field) = A.jetLp n := by
  simp only [Euler.toL2, dite_eq_left (A.integrable n), SmoothL2Field.jetLp]

/-- A path of smooth L² fields with continuous jets of every order is `SobolevSmoothOn` for
any velocity that agrees with it slice by slice. -/
theorem sobolevSmoothOn_of_path {I : Set ℝ} (A : I → SmoothL2Field Space)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n))
    (v : Space → ℝ → Space) (hv : ∀ t : I, (v · (t : ℝ)) = (A t).field) :
    Euler.SobolevSmoothOn I v := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hv ⟨t, ht⟩]
    exact (A ⟨t, ht⟩).smooth
  · intro t ht
    rw [hv ⟨t, ht⟩]
    exact (A ⟨t, ht⟩).memLp
  · intro n t ht
    rw [hv ⟨t, ht⟩]
    exact (A ⟨t, ht⟩).integrable n
  · apply continuousOn_iff_continuous_domRestrict.mpr
    have he : (fun t : I ↦ Euler.toL2 (v · (t : ℝ))) = fun t ↦ (A t).toLp := by
      funext t
      rw [hv t, toL2_field]
    change Continuous (fun t : I ↦ Euler.toL2 (v · (t : ℝ)))
    rw [he]
    exact continuous_toLp A (hA 0)
  · intro n
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : (fun t : I ↦ Euler.toL2 (iteratedFDeriv ℝ n (v · (t : ℝ)))) =
        fun t ↦ (A t).jetLp n := by
      funext t
      rw [hv t, toL2_jet]
    change Continuous (fun t : I ↦ Euler.toL2 (iteratedFDeriv ℝ n (v · (t : ℝ))))
    rw [he]
    exact hA n

end Euler.ComparatorBridge

namespace Euler.SobolevSmoothOn

variable {I : Set ℝ} {v : Space → ℝ → Space} (h : SobolevSmoothOn I v)

/-- The slice of a `SobolevSmoothOn` path at time `t`, packaged as a smooth L² field. -/
def field (t : I) : SmoothL2Field Space where
  field := (v · (t : ℝ))
  smooth := h.spatial_smooth t t.property
  integrable n := h.jets_integrable n t t.property

/-- The L² class of a packaged slice is the challenge's `toL2` of the velocity. -/
private theorem field_toLp (t : I) : (h.field t).toLp = Euler.toL2 (v · (t : ℝ)) :=
  (ComparatorBridge.toL2_field (h.field t)).symm

/-- The jet classes of a packaged slice are the challenge's `toL2` of the derivative
tensors. -/
private theorem field_jetLp (t : I) (n : ℕ) :
    (h.field t).jetLp n = Euler.toL2 (iteratedFDeriv ℝ n (v · (t : ℝ))) :=
  (ComparatorBridge.toL2_jet (h.field t) n).symm

/-- The packaged slices have continuous jets of every order. -/
private theorem field_continuous (n : ℕ) : Continuous (fun t ↦ (h.field t).jetLp n) := by
  simp only [h.field_jetLp]
  exact (h.jets_continuous n).domRestrict

end Euler.SobolevSmoothOn

namespace Euler.ComparatorBridge

/-- A challenge Sobolev solution on `[0,T]` gives a scalar-pressure Euler evolution of the
same initial field. -/
private theorem hasScalarEulerEvolution_of_sobolev
    {A : SmoothL2Field Space} {T : ℝ} (hT : 0 < T)
    {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : EulerSobolevExistenceAndSmoothnessR3On (Icc 0 T) A.field v p) :
    HasScalarEulerEvolution A T := by
  obtain ⟨w, hw, hd, he⟩ := h.euler
  refine ⟨hT, h.velocity_smooth.field, ?_, ?_⟩
  · refine ⟨h.velocity_smooth.field_continuous, hw.field, (fun t x ↦ p x t),
      hw.field_continuous, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rw [hw.field_toLp]
      apply (hd t (by simpa only [interior_Icc] using ht)).congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      rw [projIcc_of_mem hT.le hs, h.velocity_smooth.field_toLp]
    · intro t x
      exact h.div_free x t t.property
    · intro t ht
      exact h.pressure_differentiable t (by simpa only [interior_Icc] using ht)
    · intro t ht x
      exact add_eq_zero_iff_eq_neg.mpr (he x t (by simpa only [interior_Icc] using ht))
  · apply field_ext
    funext x
    exact h.initial_condition x

/-- The velocity of an evolution on `[0,T]`, extended to all real times by clamping into the
interval. -/
def evolutionVelocity {T : ℝ} {hT : 0 ≤ T} (U : Evolution T hT)
    (x : Space) (t : ℝ) : Space := (U.velocity (projIcc 0 T hT t)).field x

/-- The scalar pressure of an evolution on `[0,T]`, extended to all real times by clamping
into the interval. -/
def evolutionPressure {T : ℝ} {hT : 0 ≤ T} (U : Evolution T hT)
    (x : Space) (t : ℝ) : ℝ := U.scalarPressure (projIcc 0 T hT t) x

/-- An evolution on `[0,T]` starting at `A` is a challenge Sobolev solution with that
initial field. -/
private theorem evolution_sobolevSolution {T : ℝ} {hT : 0 ≤ T}
    (U : Evolution T hT) (A : SmoothL2Field Space)
    (hinit : U.velocity ⟨0, le_rfl, hT⟩ = A) :
    EulerSobolevExistenceAndSmoothnessR3On (Icc 0 T) A.field
      (evolutionVelocity U) (evolutionPressure U) := by
  have hv (t : Icc (0 : ℝ) T) :
      (evolutionVelocity U · (t : ℝ)) = (U.velocity t).field := by
    funext x
    simp only [evolutionVelocity, projIcc_of_mem hT t.property]
  let w : Space → ℝ → Space := fun x t ↦ (U.derivative (projIcc 0 T hT t)).field x
  have hw (t : Icc (0 : ℝ) T) : (w · (t : ℝ)) = (U.derivative t).field := by
    funext x
    simp only [w, projIcc_of_mem hT t.property]
  refine ⟨?_, ?_, sobolevSmoothOn_of_path U.velocity U.velocity_continuous _ hv, ?_,
    w, sobolevSmoothOn_of_path U.derivative U.derivative_continuous w hw, ?_, ?_⟩
  · intro x t ht
    rw [hv ⟨t, ht⟩]
    exact EulerMeanClassical.solenoidal_representative_divergence _ (U.solenoidal ⟨t, ht⟩)
      _ (U.velocity ⟨t, ht⟩).smooth (U.velocity ⟨t, ht⟩).toLp_ae x
  · intro x
    change (U.velocity (projIcc 0 T hT 0)).field x = A.field x
    rw [projIcc_of_mem hT ⟨le_rfl, hT⟩, hinit]
  · intro t _
    exact (U.scalarPressure_spec (projIcc 0 T hT t)).1.differentiable (by simp)
  · intro t ht
    have hi : t ∈ Ioo 0 T := by simpa only [interior_Icc] using ht
    have hd := (U.velocityPath_hasDerivWithinAt ⟨t, hi.1.le, hi.2.le⟩).hasDerivAt
      (Icc_mem_nhds hi.1 hi.2)
    rw [U.velocityPath_extend] at hd
    simpa only [evolutionVelocity, w, toL2_field, projIcc_of_mem hT ⟨hi.1.le, hi.2.le⟩]
      using hd
  · intro x t ht
    have hi : t ∈ Icc 0 T := interior_subset ht
    rw [hv ⟨t, hi⟩]
    change (U.derivative (projIcc 0 T hT t)).field x + _ =
      -gradient (U.scalarPressure (projIcc 0 T hT t)) x
    rw [projIcc_of_mem hT hi, (U.scalarPressure_spec ⟨t, hi⟩).2.2 x,
      U.derivative_field]
    dsimp only [evolutionVelocity]
    rw [projIcc_of_mem hT hi]
    abel

/-- A challenge Sobolev solution on `[0,T]` exists exactly when a scalar-pressure evolution
of `A` exists on `[0,T]`. -/
theorem exists_sobolevSolution_iff (A : SmoothL2Field Space) (T : ℝ) (hT : 0 < T) :
    (∃ v p, EulerSobolevExistenceAndSmoothnessR3On (Icc 0 T) A.field v p) ↔
      HasScalarEulerEvolution A T := by
  constructor
  · rintro ⟨v, p, h⟩
    exact hasScalarEulerEvolution_of_sobolev hT h
  · intro h
    obtain ⟨hpos, U, hinit⟩ := (EulerOrdinarySobolev.hasScalarEulerEvolution_iff A T).mp h
    exact ⟨evolutionVelocity U, evolutionPressure U, evolution_sobolevSolution U A hinit⟩

end Euler.ComparatorBridge

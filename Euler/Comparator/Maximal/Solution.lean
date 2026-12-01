/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Euler.Comparator.Bridge.Sobolev
import Euler.Comparator.Maximal.Fields

/-!
# The maximal solution in the challenge's Sobolev class

The canonical maximal solution in the reference's ordinary-function
Sobolev class. All regularity is inherited from its existing shorter evolutions.
-/

noncomputable section

open Set Filter MeasureTheory EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerOrdinarySobolev
open scoped Topology ContDiff

namespace Euler.ComparatorBridge

variable {A : SmoothL2Field Space} (L : FiniteLifespan A)

/-- The time derivative of the maximal solution, read off from the Euler right-hand side. -/
def maximalDerivativeField (t : L.Time) : SmoothL2Field Space :=
  eulerRhs (L.maximalField t) (L.maximalPressureField t)

/-- On each `[0,S]` with `S < T*` the derivative field is the derivative of the evolution on
that interval. -/
theorem maximalDerivativeField_eq_evolution (S : ℝ) (hS : 0 < S)
    (hSL : S < L.duration) (t : Icc (0 : ℝ) S) :
    maximalDerivativeField L (L.shorterTime S hSL t) =
      (L.evolution S hS hSL).derivative t := by
  rw [maximalDerivativeField, L.maximalField_eq_evolution S hS hSL,
    L.maximalPressureField_eq_evolution S hS hSL, Evolution.derivative_eq_eulerRhs]

/-- Every jet of the derivative field is continuous in time. -/
theorem maximalDerivativeField_jet_continuous (n : ℕ) :
    Continuous (fun t : L.Time ↦ (maximalDerivativeField L t).jetLp n) := by
  apply L.continuous_of_shorter_restrictions
  intro S hS hSL
  simp only [maximalDerivativeField_eq_evolution L S hS hSL]
  exact (L.evolution S hS hSL).derivative_continuous n

/-- The derivative field on all of ℝ³ × ℝ, set to zero outside `[0,T*)`. -/
def maximalDerivativeExtension (x : Space) (t : ℝ) : Space :=
  if ht : t ∈ Ico (0 : ℝ) L.duration then (maximalDerivativeField L ⟨t, ht⟩).field x else 0

/-- On the lifespan the extension is the derivative field. -/
theorem maximalDerivativeExtension_eq (t : L.Time) :
    (maximalDerivativeExtension L · (t : ℝ)) = (maximalDerivativeField L t).field := by
  funext x
  simp only [maximalDerivativeExtension, dite_eq_left t.property]

/-- On each `[0,S]` with `S < T*` the velocity extension is the velocity of the evolution on
that interval. -/
theorem maximalVelocityExtension_eq_evolution (S : ℝ) (hS : 0 < S)
    (hSL : S < L.duration) (t : Icc (0 : ℝ) S) :
    (maximalVelocityExtension L · (t : ℝ)) = ((L.evolution S hS hSL).velocity t).field :=
  (maximalVelocityExtension_eq L (L.shorterTime S hSL t)).trans
    (L.maximalVelocity_eq_evolution S hS hSL t)

/-- The velocity extension is `SobolevSmoothOn` the lifespan. -/
theorem maximalVelocityExtension_sobolevSmooth :
    Euler.SobolevSmoothOn (Ico 0 L.duration) (maximalVelocityExtension L) :=
  sobolevSmoothOn_of_path L.maximalField L.maximalField_jet_continuous _
    (maximalVelocityExtension_eq L)

/-- The derivative extension is `SobolevSmoothOn` the lifespan. -/
theorem maximalDerivativeExtension_sobolevSmooth :
    Euler.SobolevSmoothOn (Ico 0 L.duration) (maximalDerivativeExtension L) :=
  sobolevSmoothOn_of_path (maximalDerivativeField L)
    (maximalDerivativeField_jet_continuous L) _ (maximalDerivativeExtension_eq L)

/-- At interior times the L² class of the velocity extension is differentiable, with the
derivative extension as derivative. -/
theorem maximalVelocityExtension_hasDerivAt (t : ℝ) (ht : t ∈ Ioo 0 L.duration) :
    HasDerivAt (fun s ↦ Euler.toL2 (maximalVelocityExtension L · s))
      (Euler.toL2 (maximalDerivativeExtension L · t)) t := by
  let s : L.Time := ⟨t, ht.1.le, ht.2⟩
  let S := L.intermediateHorizon s
  have hS : 0 < S := L.intermediateHorizon_pos s
  have hSL : S < L.duration := L.intermediateHorizon_lt s
  have htS : t < S := L.time_lt_intermediateHorizon s
  let r : Icc (0 : ℝ) S := ⟨t, ht.1.le, htS.le⟩
  have hd := ((L.evolution S hS hSL).velocityPath_hasDerivWithinAt r).hasDerivAt
    (Icc_mem_nhds ht.1 htS)
  rw [Evolution.velocityPath_extend] at hd
  have he : Euler.toL2 (maximalDerivativeExtension L · t) =
      ((L.evolution S hS hSL).derivative r).toLp := by
    change Euler.toL2 (maximalDerivativeExtension L ·
      (L.shorterTime S hSL r : ℝ)) = _
    rw [maximalDerivativeExtension_eq L (L.shorterTime S hSL r), toL2_field,
      maximalDerivativeField_eq_evolution L S hS hSL]
  rw [he]
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 htS] with u hu
  rw [maximalVelocityExtension_eq_evolution L S hS hSL ⟨u, hu.1.le, hu.2.le⟩,
    toL2_field, projIcc_of_mem hS.le ⟨hu.1.le, hu.2.le⟩]

/-- The maximal solution is a challenge Sobolev solution on `[0,T*)`. -/
theorem maximal_sobolevSolution :
    EulerSobolevExistenceAndSmoothnessR3On (Ico 0 L.duration) A.field
      (maximalVelocityExtension L) (maximalPressureExtension L) := by
  refine ⟨fun x t _ ↦ maximalVelocityExtension_divergence L t x,
    fun x ↦ congrFun (maximalVelocityExtension_initial L) x,
    maximalVelocityExtension_sobolevSmooth L, ?_, maximalDerivativeExtension L,
    maximalDerivativeExtension_sobolevSmooth L, ?_, ?_⟩
  · intro t ht
    have hi : t ∈ Ico 0 L.duration := interior_subset ht
    rw [maximalPressureExtension_eq L ⟨t, hi⟩]
    exact (L.maximalPressure_spec ⟨t, hi⟩).1.differentiable (by simp)
  · intro t ht
    exact maximalVelocityExtension_hasDerivAt L t (by simpa only [interior_Ico] using ht)
  · intro x t ht
    have hi : t ∈ Ico 0 L.duration := interior_subset ht
    have hd := congrFun (maximalDerivativeExtension_eq L ⟨t, hi⟩) x
    have hv := congrFun (maximalVelocityExtension_eq L ⟨t, hi⟩) x
    rw [hd, hv, maximalVelocityExtension_eq L ⟨t, hi⟩,
      maximalPressureExtension_eq L ⟨t, hi⟩, maximalDerivativeField, eulerRhs_field,
      (L.maximalPressure_spec ⟨t, hi⟩).2.2 x]
    change (-fderiv ℝ (L.maximalField ⟨t, hi⟩).field x
      ((L.maximalField ⟨t, hi⟩).field x) - (L.maximalPressureField ⟨t, hi⟩).field x) +
      fderiv ℝ (L.maximalField ⟨t, hi⟩).field x ((L.maximalField ⟨t, hi⟩).field x) = _
    abel

/-- A challenge Sobolev solution from the initial field exists on `[0,T]` exactly when `T <
T*`. -/
theorem maximal_sobolev_existence_iff (T : ℝ) (hT : 0 < T) :
    (∃ v p, EulerSobolevExistenceAndSmoothnessR3On (Icc 0 T) A.field v p) ↔
      T < L.duration := by
  rw [exists_sobolevSolution_iff A T hT, L.hasScalarEulerEvolution_iff]
  exact and_iff_right hT

end Euler.ComparatorBridge

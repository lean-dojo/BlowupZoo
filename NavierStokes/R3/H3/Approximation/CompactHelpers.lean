/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Energy.ViscousBalance

/-!
# Coordinate derivatives of compactly supported fields on a slab

`partialWord` applies an ordered list of coordinate derivatives to a space-time field. For a
field smooth on a closed slab with slices supported in a compact set, every such derivative
stays smooth on the slab and supported in the same set, so its squared norm is integrable
at each time and continuous in time.

## Main definitions

* `partialField`: the spatial coordinate derivative of a space-time field.
* `partialWord`: an ordered word of coordinate derivatives.

## Main results

* `partialWord_contDiffOn`: every such derivative is smooth on the slab.
* `partialWord_support`: every such derivative keeps the support of each slice.
* `partialWord_square_continuousOn`: its `L²` energy is continuous in time.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology BigOperators ContDiff

namespace NavierStokesR3.H3Compact

open ProblemStatement
open NavierStokes.ProblemStatement (coordinateVector)
open NavierStokes.PeriodicUniqueness (slab)

/-- The coordinate derivative `∂ᵢu` of a space-time field, taken in space at each time. -/
def partialField (i : Fin 3) (u : VelocityField) : VelocityField :=
  fun z ↦ ∂[i] (fun y ↦ u (z.1, y)) z.2

/-- A coordinate derivative of a field smooth on a slab is smooth on the slab. -/
private theorem partialField_contDiffOn {a b : ℝ} (hab : a < b) {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab a b)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (partialField i u) (slab a b) := by
  have hs : UniqueDiffOn ℝ (slab a b) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hc := (hu.fderivWithin hs le_rfl).clm_apply
    (show ContDiffOn ℝ ∞ (fun _ : SpaceTime ↦ ((0 : ℝ), coordinateVector i))
      (slab a b) from contDiffOn_const)
  apply hc.congr
  intro z hz
  change NavierStokes.ProblemStatement.spatialDerivative u z.1 z.2 (coordinateVector i) = _
  rw [NavierStokes.PeriodicUniqueness.spatialDerivative_eq_within_comp hu hz.1 z.2]
  rfl

/-- A coordinate derivative keeps the spatial support of each slice. -/
private theorem partialField_support {a b : ℝ} {u : VelocityField} {K : Set ℝ^3}
    (hsupp : ∀ t ∈ Icc a b, tsupport (fun x ↦ u (t, x)) ⊆ K) (i : Fin 3) :
    ∀ t ∈ Icc a b, tsupport (fun x ↦ partialField i u (t, x)) ⊆ K := by
  intro t ht
  change tsupport (fun x ↦ fderiv ℝ (fun y ↦ u (t, y)) x (coordinateVector i)) ⊆ K
  exact (tsupport_fderiv_apply_subset ℝ (coordinateVector i)).trans (hsupp t ht)

/-- An arbitrary ordered word of ordinary coordinate derivatives. -/
def partialWord : List (Fin 3) → VelocityField → VelocityField
  | [], u => u
  | i :: is, u => partialField i (partialWord is u)

/-- Every ordered coordinate derivative of a field smooth on a slab is smooth on the slab. -/
theorem partialWord_contDiffOn {a b : ℝ} (hab : a < b) {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab a b)) (is : List (Fin 3)) :
    ContDiffOn ℝ ∞ (partialWord is u) (slab a b) := by
  induction is with
  | nil => exact hu
  | cons i is ih => exact partialField_contDiffOn hab ih i

/-- Every ordered coordinate derivative keeps the spatial support of each slice. -/
theorem partialWord_support {a b : ℝ} {u : VelocityField} {K : Set ℝ^3}
    (hsupp : ∀ t ∈ Icc a b, tsupport (fun x ↦ u (t, x)) ⊆ K)
    (is : List (Fin 3)) :
    ∀ t ∈ Icc a b, tsupport (fun x ↦ partialWord is u (t, x)) ⊆ K := by
  induction is with
  | nil => exact hsupp
  | cons i is ih => exact partialField_support ih i

/-- The `L²` energy of every ordered coordinate derivative is continuous on the slab. -/
theorem partialWord_square_continuousOn {a b : ℝ} (hab : a < b) {u : VelocityField}
    {K : Set ℝ^3} (hK : IsCompact K) (hu : ContDiffOn ℝ ∞ u (slab a b))
    (hsupp : ∀ t ∈ Icc a b, tsupport (fun x ↦ u (t, x)) ⊆ K)
    (is : List (Fin 3)) :
    ContinuousOn (fun t ↦ ∫ x : ℝ^3, ‖partialWord is u (t, x)‖ ^ 2) (Icc a b) := by
  apply CompactTimeIntegral.continuousOn_integral hK
    ((partialWord_contDiffOn hab hu is).continuousOn.norm.pow 2)
  intro t ht x hx
  change ‖partialWord is u (t, x)‖ ^ 2 = 0
  rw [CompactEnergy.zero_outside (partialWord_support hsupp is t ht) hx]
  simp

end NavierStokesR3.H3Compact

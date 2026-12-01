/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Energy.Coordinates.GraphPullback
public import Euler.Analysis.Curl.Classical.PressureCurl
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Scalar pressure on physical graphs

A smooth representative of an element of the lifted L² gradient space has, on each physical graph, a
smooth scalar potential.

## Main definitions

* `cylinderGraph`: the oscillating physical graph `x ↦ (x, k ⟪m, x⟫)` in the cylinder

## Main results

* `cylinderGraph_continuous`: the physical graph is a continuous map into the cylinder
* `lifted_symmetry_of_coordinates`: coordinate lifted symmetry implies symmetry on arbitrary spatial
  vectors
* `gradientSpace_has_graph_potential`: a smooth representative of a lifted L² gradient has a smooth
  scalar pressure on every physical graph

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.GraphPressurePotential

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.ClassicalPressureCurl Euler.GraphPullback
open scoped ContDiff ENNReal NNReal Topology Gradient

variable (period : ℝ) [Fact (0 < period)]

/-- The oscillating physical graph `x ↦ (x, k ⟪m, x⟫)` in the cylinder. -/
@[expose] def cylinderGraph (k : ℝ) (m : ℝ^3) (x : ℝ^3) : LiftDomain period :=
  (x, (k * ⟪m, x⟫_ℝ : ℝ))

omit [Fact (0 < period)] in
/-- The physical graph is a continuous map into the cylinder. -/
theorem cylinderGraph_continuous (k : ℝ) (m : ℝ^3) :
    Continuous (cylinderGraph period k m) := by
  unfold cylinderGraph
  exact continuous_id.prodMk ((AddCircle.continuous_mk' period).comp
    (continuous_const.mul (continuous_const.inner continuous_id)))

omit [Fact (0 < period)] in
/-- Coordinate lifted symmetry implies symmetry on arbitrary spatial vectors. -/
private theorem lifted_symmetry_of_coordinates (κ : ℝ) (m : ℝ^3)
    (L : LiftTangent →L[ℝ] ℝ^3)
    (hL : ∀ i j, (L (coordinateDirection κ m i)) j = (L (coordinateDirection κ m j)) i)
    (a b : ℝ^3) :
    ⟪L (transportDirection κ m a), b⟫_ℝ = ⟪L (transportDirection κ m b), a⟫_ℝ := by
  rw [← coordinateDirections_sum κ m a, ← coordinateDirections_sum κ m b, map_sum, map_sum]
  simp only [map_smul, sum_inner, real_inner_smul_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Pi.star_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hL i j]
  ring

/-- A smooth representative of a lifted L² gradient has a smooth scalar pressure on every physical
graph. -/
theorem gradientSpace_has_graph_potential (κ k : ℝ) (hκ : k * κ = 1) (m : ℝ^3)
    (p : LiftL2 period) (hp : p ∈ gradientSpace period κ m)
    (g : LiftDomain period → ℝ^3)
    (hrep : (p : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ∃ q : ℝ^3 → ℝ, ContDiff ℝ ∞ q ∧
      ∀ x, ∇ q x = κ • g (cylinderGraph period k m x) := by
  let P : LiftTangent → ℝ^3 := localFieldLift period g 0
  have hclosed : ∀ z a b,
      ⟪fderiv ℝ P z (liftedDirection κ m a), b⟫_ℝ =
        ⟪fderiv ℝ P z (liftedDirection κ m b), a⟫_ℝ := by
    intro z a b
    have hcurl := gradientSpace_classical_curl_zero period κ m p hp g hrep hg (coveringMap period z)
    have hder : fderiv ℝ P z = fderiv ℝ (localFieldLift period g (coveringMap period z)) 0 :=
      (fderiv_localFieldLift_cover period g z).symm
    rw [hder]
    exact lifted_symmetry_of_coordinates κ m _ hcurl a b
  obtain ⟨q, hqs, hq⟩ := exists_graph_potential_of_lifted_closed P (hg 0) k κ hκ m hclosed
  refine ⟨q, hqs, fun x ↦ ?_⟩
  simpa only [P, localFieldLift, Prod.fst_zero, Prod.snd_zero, zero_add,
    graphMap_apply, cylinderGraph] using hq x

end Euler.GraphPressurePotential

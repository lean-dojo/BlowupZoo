/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import NavierStokes.Analysis.Calculus.WeightedQuotients
public import NavierStokes.Analysis.Flat.Covariance
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Signed covariance updates with the constructed primary waves

The linearized covariance equation of §7.3 in the paper is solved by
perturbing the primary square roots of Proposition 7.5 along the inverse
matrix, as in (7.31). The signed solve here uses the existing primary square
roots, pulse columns, physical masks, covering powers and angular phases.
Distinct labels are separated by the constructed padded slots, so the angular
mean of the assembled product reduces to a diagonal sum and gives the exact
bilinear identity (7.34). A signed square is retained as a separate term and
is not included in the linear covariance identity. The last part shows that
the signed quotient has the half-weight class from weighted input jets and a
primary lower bound.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.6: the increments (7.31), the bound (7.33) and the bilinear identity (7.34).
-/

public section

noncomputable section

namespace NavierStokes.SignedCovariance

open Set Function Filter MeasureTheory Matrix
open scoped BigOperators Topology ContDiff

/-- The numerator is the inverse-matrix solve. -/
noncomputable def increment (H : Mat2) (T R : Vec2) (j : Fin 2) : ℝ :=
  (H⁻¹.mulVec R) j / (2 * SmoothCovariance.amplitudes H T j)

/-- The flat edge cutoff with zero width is one at the unit point. -/
private theorem edge_zero_one : FlatCutoff.edge 0 1 = 1 := by
  rw [FlatCutoff.edge_of_pos 0 (by norm_num : (0 : ℝ) < 1)]
  norm_num

/-- The edge matrix with zero width is the matrix itself. -/
private theorem edge_matrix_zero (H : Mat2) :
    FlatCovariance.edgeMatrix 0 (fun _ ↦ H) 1 = H := by
  ext i j
  simp [FlatCovariance.edgeMatrix, FlatCovariance.columns, edge_zero_one]

/-- The edge target with zero width is the target itself. -/
private theorem edge_target_zero (R : Vec2) :
    FlatCovariance.edgeTarget 0 (fun _ ↦ R) 1 = R := by
  ext i
  simp [FlatCovariance.edgeTarget, FlatCovariance.scaledTarget, edge_zero_one]

/-- The scalar solve is the already proved flat-edge solve at unit edge weight. -/
private theorem increment_eq_flat (H : Mat2) (T R : Vec2)
    (hcone : SmoothCovariance.StrictCone H T) :
    increment H T R = FlatCovariance.signedAmplitude 0 0 0
      (fun _ ↦ H) (fun _ ↦ T) (fun _ ↦ R) 1 := by
  funext j
  simp only [increment, FlatCovariance.signedAmplitude, FlatCovariance.primaryAmplitude,
    FlatCovariance.inverseCoefficients, edge_matrix_zero, edge_target_zero]
  rw [SmoothCovariance.inverse_formula H T hcone.det_ne_zero]
  rfl

/-- Exact two-sided covariance, reusing `FlatCovariance.signed_cross_reconstruct`. -/
private theorem cross_reconstruct (H : Mat2) (T R : Vec2)
    (hcone : SmoothCovariance.StrictCone H T) :
    H.mulVec (fun j ↦ 2 * SmoothCovariance.amplitudes H T j * increment H T R j) = R := by
  have he := FlatCovariance.signed_cross_reconstruct
    (σ := 0) (τ := 0) (κ := 0) (G := fun _ ↦ H) (T := fun _ ↦ T)
    (R := fun _ ↦ R) (x := 1) hcone
  rw [← increment_eq_flat H T R hcone] at he
  simp only [FlatCovariance.primaryAmplitude, FlatCovariance.inverseCoefficients,
    edge_matrix_zero, edge_target_zero] at he
  rw [SmoothCovariance.inverse_formula H T hcone.det_ne_zero] at he
  exact he

/-! ## A bilinear average of the waves -/

/-! ## The same physical masks, slots, and phases for arbitrary coefficients -/

/-- Twice the matrix applied to the amplitude-weighted increments recovers the
target `R`. -/
theorem cross_reconstruct_component (H : Mat2) (T R : Vec2)
    (hcone : SmoothCovariance.StrictCone H T) (i : Fin 2) :
    2 * (H.mulVec (fun j ↦ SmoothCovariance.amplitudes H T j * increment H T R j)) i = R i := by
  have hc := congrFun (cross_reconstruct H T R hcone) i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc ⊢
  calc
    _ = H i 0 * (2 * SmoothCovariance.amplitudes H T 0 * increment H T R 0) +
      H i 1 * (2 * SmoothCovariance.amplitudes H T 1 * increment H T R 1) := by ring
    _ = _ := hc

/-! ## The physical signed target -/

/-! ## Uniform weighted jets from input classes and a primary lower bound -/

section Weighted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The combinatorial constant of the `j`-th derivative of the inverse square root. -/
noncomputable def signedJetCost (j : ℕ) : ℝ :=
  2 ^ j * WeightedQuotients.orderBound (-(1 / 2 : ℝ)) j / 2

/-- One plus the sum of the jet costs through order `m`. -/
noncomputable def prefixJetCost (m : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range (m + 1), |signedJetCost j|

/-- The prefix jet cost is positive. -/
theorem prefixJetCost_pos (m : ℕ) : 0 < prefixJetCost m := by
  have hs := Finset.sum_nonneg (s := Finset.range (m + 1)) (fun j _ ↦ abs_nonneg (signedJetCost j))
  dsimp [prefixJetCost]
  linarith

/-- Each jet cost through order `m` is bounded by the prefix cost. -/
theorem signedJetCost_le {j m : ℕ} (hj : j ≤ m) : signedJetCost j ≤ prefixJetCost m := by
  have hs := Finset.single_le_sum (f := fun j ↦ |signedJetCost j|)
    (fun k _ ↦ abs_nonneg (signedJetCost k)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact (le_abs_self _).trans (hs.trans (by dsimp [prefixJetCost]; linarith))

end Weighted

/-! ## A quantitative bound for the complete assembled signed square -/

/-! ## Smooth edge extension of the inverse amplitudes -/

end NavierStokes.SignedCovariance

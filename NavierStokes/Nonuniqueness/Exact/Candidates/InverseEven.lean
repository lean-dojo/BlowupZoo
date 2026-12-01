/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Data.InverseEven
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.CartesianReconstruction
import CAS.Numerics.Tactic

/-!
# The even inverse fields of the November data, and the statements (4.85) and (4.86)

## Motivation

The finite-rank map `G^U` of arXiv:2509.25116v3 ((4.26), p. 34) is built from 18 fields
`φ_j^U` that solve the linearized equation with the right sides `Q ψ̄_j` up to small residuals
((4.13), p. 31). The nonlinear constant `M₃` of (4.33) needs two aggregates of these fields,
bounded in (4.85) and (4.86) (p. 43). Which fields are the `φ_j^U` in Lean, and what do the two
displays say?

## The idea

The authors keep 18 trial fields `Φ_j` in `phi_even/UP_phi_j.mat`, 300 radial by 150 angular
modes, in the basis of the fields that are even in `z` and vanish at the origin (their boundary
set 3, Remark 12). Level 8 has this reading for arrays of any size, as
`FiniteRank.DecayingCoefficients`, with the polar array replaced by the divergence relation. So
the raw fields are that structure filled with the exact values of the stored words, and the
field of the paper is `φ_j^U = -Φ_j`: "The inverse velocities use the opposite sign to the
stored fields" (p. 64).

(4.85) bounds `(∑ᵢⱼ ‖φᵢ · ∇φⱼ‖²_{L²})^{1/2}` by `0.68`. The expression `φᵢ · ∇φⱼ` is the
derivative of `φⱼ` in the direction `φᵢ`, which is quadratic in the fields, so the sign does
not matter: the aggregate of the `φ_j^U` is the aggregate of the stored `Φ_j`
(`interaction_phiEven`). (4.86) bounds `(∑ⱼ ‖∇φⱼ‖²_{L^∞})^{1/2}` by `0.37`, with the Frobenius
norm of the matrix `∇φⱼ` (Section 1.7).

## Main results

* `Data.Field.decaying` (scope: every field file): a file read in the basis of boundary set 3.
* `November.rawInverseEven`, `November.phiEven` (one example, the November data): the stored
  fields `Φ_j` and the fields `φ_j^U = -Φ_j` of the paper.
* `November.rawInverseEven_scale`: their radius is `22 tan β`.
* `November.interaction_phiEven` (scope: all 18 fields): the aggregate of (4.85) does not see
  the sign.
* `November.InteractionAggregateLe`, `November.GradAggregateLe`: the two statements, as
  propositions.

## Relations

`DecayingCoefficients.cartesianVelocity` is the Cartesian field of level 8
(`Profile/FiniteRank/CartesianReconstruction.lean`). Level 8 bounds the same aggregate for its
own 19 fields of March (`FiniteRank.EvenInteraction.storedEvenField_interaction_le`); the
certificate of (4.85) for the November fields is in `ExactCert/Interaction/`.

## What stays open

`GradAggregateLe` is not proved here; it is `Gradient.aggregate_le`
(`ExactCert/Gradient/Final.lean`). The pressures of the fields and the residuals of (4.13) are not
stated here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact

open MeasureTheory CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- A velocity and pressure file of the authors read in the basis of their boundary set 3, the
one of the even inverse fields (Remark 12): the exact values of the stored words of the first
`M` rows and `L` columns as the coefficients of a `DecayingCoefficients`, whose evaluation
replaces the polar array by the divergence relation. -/
def Data.Field.decaying (F : Data.Field) (M L : ℕ) : DecayingCoefficients M L where
  scale := (binary64DyadicValue F.scale : ℚ)
  radial m l := (Data.value F.u1 m l : ℚ)
  storedPolar m l := (Data.value F.u2 m l : ℚ)
  swirl m l := (Data.value F.u3 m l : ℚ)
  pressure m l := (Data.value F.p m l : ℚ)

namespace November

/-- The raw even inverse trial field `Φ_j` of the November data: `phi_even/UP_phi_j.mat` of the
authors, 300 radial by 150 angular modes, as their loader reads it. -/
def rawInverseEven (j : Fin 18) : DecayingCoefficients 300 150 :=
  (Data.InverseEven.field j).decaying 300 150

/-- The radius of every even inverse field is `22 tan β`. -/
theorem rawInverseEven_scale (j : Fin 18) : (rawInverseEven j).scale = 22 := by
  have h : binary64DyadicValue 0x4036000000000000 = 22 := by cega
  simp [rawInverseEven, Data.Field.decaying, (Data.InverseEven.field_shape j).2.2, h]

/-- The even inverse field `φ_j^U = -Φ_j` of the paper ((4.13), p. 31, with the sign of
Section 6.4, p. 64), as a field on `ℝ³`. -/
def phiEven (j : Fin 18) (x : ℝ^3) : ℝ^3 := -(rawInverseEven j).cartesianVelocity x

/-- **The aggregate of (4.85) does not see the sign of the fields**: `φᵢ · ∇φⱼ` is the same for
`φ = -Φ` and for `Φ`, at every point. -/
theorem interaction_phiEven :
    ∑ i, ∑ j, ∫ x, ‖fderiv ℝ (phiEven j) x (phiEven i x)‖ ^ 2 =
      ∑ i, ∑ j, ∫ x, ‖fderiv ℝ (rawInverseEven j).cartesianVelocity x
        ((rawInverseEven i).cartesianVelocity x)‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have h : fderiv ℝ (phiEven j) x (phiEven i x) =
      fderiv ℝ (rawInverseEven j).cartesianVelocity x ((rawInverseEven i).cartesianVelocity x) := by
    change fderiv ℝ (fun y ↦ -(rawInverseEven j).cartesianVelocity y) x
      (-(rawInverseEven i).cartesianVelocity x) = _
    rw [fderiv_fun_neg]
    simp
  simp only [h]

/-- **The statement (4.85), p. 43**: `(∑ᵢⱼ ‖φᵢ^U · ∇φⱼ^U‖²_{L²(ℝ³)})^{1/2} ≤ 0.68`, for the 18
even inverse fields of the November data. -/
def InteractionAggregateLe : Prop :=
  √(∑ i, ∑ j, ∫ x, ‖fderiv ℝ (phiEven j) x (phiEven i x)‖ ^ 2) ≤ 68 / 100

/-- **The statement (4.86), p. 43**: `(∑ⱼ ‖∇φⱼ^U‖²_{L^∞})^{1/2} ≤ 0.37`, with the Frobenius norm
of the matrix `∇φⱼ^U` (Section 1.7, p. 9): there are bounds `ρⱼ` of the Frobenius norms away
from the origin with `(∑ⱼ ρⱼ²)^{1/2} ≤ 0.37`. -/
def GradAggregateLe : Prop :=
  ∃ ρ : Fin 18 → ℝ, (∀ j, ∀ x : ℝ^3, x ≠ 0 →
    √(∑ i : Fin 3, ‖fderiv ℝ (phiEven j) x (EuclideanSpace.single i 1)‖ ^ 2) ≤ ρ j) ∧
      √(∑ j, ρ j ^ 2) ≤ 37 / 100

end November

end NavierStokes.Nonuniqueness.Exact

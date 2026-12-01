/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Regularity.FarField
public import PDE.Analysis.Integration.WeightedEnergy
import PDE.FDeriv.Calculus

/-!
# The forcing `F` and the equation of the near field

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.1: (2.6) and (2.7)
(p. 10), "`F` is globally smooth on `ℝ³` with `|∇ᵏF(ξ)| ≲ (1 + |ξ|)^{-3-k}` for all `k ⩾ 0`,
whence `F ∈ H^∞(ℝ³)`" (p. 10), and (2.17) (p. 13).

## Motivation

Which equation does the near field `U_near = Ũ - U_far` solve, and how large is its right-hand
side? The answer is (2.6): the profile equation with the linear terms of `U_far` moved to the
right, where they form `F = ½ U_far + ½ ξ·∇U_far + ΔU_far`. The whole regularity argument rests
on `F` being small at infinity.

## The idea

The operator `½ + ½ ξ·∇` annihilates fields that are homogeneous of degree `-1`, and `U_far` is
such a field up to `O(|ξ|⁻³)`. The Laplacian of `U_far` is `O(|ξ|⁻³)` too. So `F` is `O(|ξ|⁻³)`,
and each derivative gains one power. In Lean, `F` is the convection term `(U_far·∇)U_far` minus
the stationary operator of `U_far`. Both have symbol decay of order `-3`: the first as a product
of orders `-1` and `-2`, the second by `hasSymbolDecay_stationaryVelocityOperator_farField`.

The equation (2.17) is the strong profile equation of `Ũ = U_near + U_far` with the linear terms
of `U_far` moved to the right. Paired with `U_near` it is the form that the weighted energy
identity takes as input.

## Main results

* `forcing`: `F = ½ b + ½ ξ·∇b + Δb` for a background field `b`, (2.7).
* `forcing_eq` (scope: all fields): `F = (b·∇)b - stationaryVelocityOperator b`.
* `hasSymbolDecay_forcing` (all smooth `b` of order `-1` whose stationary operator has order
  `-3`), `hasSymbolDecay_forcing_farField` (all `Ū` with the profile clauses of Assumption 1):
  `∇ᵏF = O(|ξ|^{-3-k})`.
* `memLp_iteratedFDeriv_forcing_farField`: "`F ∈ H^∞(ℝ³)`".
* `nearField_strong_pressure` (all `C²` fields `u`, `b` and pressures `P` with the strong equation
  of `u + b`): equation (2.17) at every point.
* `similarityPairing_eq_inner`: the same equation paired with `u`.

## Relations

Uses `NavierStokes.stationaryVelocityOperator_add_smul`, the exact quadratic expansion of the
stationary operator, and `PDE.Analysis.similarityPairing`. The weighted estimates of
Proposition 4 start from `similarityPairing_eq_inner`.

## What stays open

Nothing here. This module has the strong form (2.17). The weak form (2.6) for
`U_near ∈ H¹`, before smoothness is known, is `nearField_weak_pressure` (in distributions) and
`nearField_tested` (tested with compactly supported `H¹` fields).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open IncompressibleFlow (DistributionallyDivergenceFree)
open PDE.Analysis (HasSymbolDecay similarityPairing)
open scoped ContDiff Topology InnerProductSpace Gradient

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

/-- **The forcing `F` of (2.7)** (p. 10) for a background field `b`:
`F = ½ b + ½ ξ·∇b + Δb`. The paper takes `b = U_far`. -/
def forcing (b : ℝ^3 → ℝ^3) (ξ : ℝ^3) : ℝ^3 :=
  (1 / 2 : ℝ) • (b ξ + fderiv ℝ b ξ ξ) + PDE.laplacian b ξ

/-- The forcing is the convection term of `b` minus its stationary operator:
`F = (b·∇)b - (-½ b - ½ ξ·∇b + (b·∇)b - Δb)`. -/
theorem forcing_eq (b : ℝ^3 → ℝ^3) (ξ : ℝ^3) :
    forcing b ξ = PDE.advectiveDerivative b b ξ - stationaryVelocityOperator b ξ := by
  simp only [forcing, stationaryVelocityOperator]
  module

/-- "`F` is globally smooth on `ℝ³`" (p. 10). -/
theorem contDiff_forcing {b : ℝ^3 → ℝ^3} (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (forcing b) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ b) := hb.fderiv_right (by simp)
  have h : forcing b = fun ξ ↦ fderiv ℝ b ξ (b ξ) - stationaryVelocityOperator b ξ :=
    funext fun ξ ↦ forcing_eq b ξ
  rw [h]
  exact (hD.clm_apply hb).sub (contDiff_stationaryVelocityOperator hb)

/-- **Equation (2.7), second half** (p. 10): `∇ᵏF(ξ) = O(|ξ|^{-3-k})` for every `k`, for a
background `b` with symbol decay of order `-1` whose stationary operator has order `-3`. -/
theorem hasSymbolDecay_forcing {b : ℝ^3 → ℝ^3} (hb : HasSymbolDecay (-1) b)
    (hS : HasSymbolDecay (-3) (stationaryVelocityOperator b)) :
    HasSymbolDecay (-3) (forcing b) :=
  (((hb.fderiv.clm_apply hb).mono (by norm_num)).sub hS).congr fun ξ _ ↦ (forcing_eq b ξ).symm

section Profile

variable {Ubar A : ℝ^3 → ℝ^3} (hU : ContDiffOn ℝ ∞ Ubar {0}ᶜ)
  (hdiv : DistributionallyDivergenceFree Ubar)
  (hA : ∀ x (c : ℝ), 0 < c → A (c • x) = A x) (hAs : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ A x)
  (hfar : HasSymbolDecay (-3) fun ξ ↦ Ubar ξ - ‖ξ‖⁻¹ • A ξ)
include hU hdiv hA hAs hfar

/-- **Equation (2.7)** (p. 10) for the far field of the paper:
`F := ½ U_far + ½ ξ·∇U_far + ΔU_far` satisfies `∇ᵏF(ξ) = O(|ξ|^{-3-k})` for every `k ⩾ 0`. -/
theorem hasSymbolDecay_forcing_farField : HasSymbolDecay (-3) (forcing (farField Ubar)) :=
  hasSymbolDecay_forcing (hasSymbolDecay_farField hU hdiv hA hAs hfar)
    (hasSymbolDecay_stationaryVelocityOperator_farField hU hdiv hA hAs hfar)

/-- "`F ∈ H^∞(ℝ³)`" (p. 10): every derivative of the forcing is square integrable. -/
theorem memLp_iteratedFDeriv_forcing_farField (k : ℕ) :
    MemLp (iteratedFDeriv ℝ k (forcing (farField Ubar))) 2 volume :=
  (hasSymbolDecay_forcing_farField hU hdiv hA hAs hfar).memLp_iteratedFDeriv
    (contDiff_forcing (contDiff_farField hU)) k (by
      simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofNat]
      push_cast
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])

end Profile

/-- **Equation (2.17)** (p. 13), at one point: if `u` and `b` are `C²` there and `u + b` solves
the profile equation `-½ W - ½ ξ·∇W + W·∇W - ΔW + ∇P = 0` with the pressure `P`, then

`-½ u - ½ ξ·∇u + (u + b)·∇(u + b) + ∇P - Δu = F`,

with `F` the forcing of `b`. This is linearity: the terms of the equation that are linear in `b`
are moved to the right. -/
theorem nearField_strong_pressure {u b : ℝ^3 → ℝ^3} {P : ℝ^3 → ℝ} {ξ : ℝ^3}
    (hu : ContDiffAt ℝ 2 u ξ) (hb : ContDiffAt ℝ 2 b ξ)
    (heq : stationaryVelocityOperator (fun y ↦ u y + b y) ξ + gradient P ξ = 0) :
    (-(1 / 2) : ℝ) • u ξ - (1 / 2 : ℝ) • fderiv ℝ u ξ ξ +
        PDE.advectiveDerivative (fun y ↦ u y + b y) (fun y ↦ u y + b y) ξ + gradient P ξ -
        PDE.laplacian u ξ = forcing b ξ := by
  have hud : DifferentiableAt ℝ u ξ := hu.differentiableAt (by norm_num)
  have hbd : DifferentiableAt ℝ b ξ := hb.differentiableAt (by norm_num)
  have hfun : (fun y ↦ u y + b y) = fun y ↦ b y + (1 : ℝ) • u y := funext fun y ↦ by
    rw [one_smul, add_comm]
  have hexp := stationaryVelocityOperator_add_smul hb hu 1
  rw [← hfun] at hexp
  rw [hexp] at heq
  have hD : fderiv ℝ (fun y ↦ u y + b y) ξ = fderiv ℝ u ξ + fderiv ℝ b ξ := fderiv_fun_add hud hbd
  rw [forcing_eq]
  simp only [stationaryVelocityLinearization, PDE.advectiveDerivative, hD, add_apply, map_add,
    one_smul, one_pow] at heq ⊢
  linear_combination (norm := module) heq

/-- **Equation (2.17) paired with the near field.** Under the hypotheses of
`nearField_strong_pressure`, the pairing of the self-similar operator `-½ u - ½ ξ·∇u + W·∇u - Δu`,
`W = u + b`, with `u` is the pairing of `F - (W·∇)b - ∇P` with `u`. This is the input of the
weighted energy identity in Step 1 of the proof of Proposition 4. -/
theorem similarityPairing_eq_inner {u b : ℝ^3 → ℝ^3} {P : ℝ^3 → ℝ} {ξ : ℝ^3}
    (hu : ContDiffAt ℝ 2 u ξ) (hb : ContDiffAt ℝ 2 b ξ)
    (heq : stationaryVelocityOperator (fun y ↦ u y + b y) ξ + gradient P ξ = 0) :
    similarityPairing (-(1 / 2)) u (fun y ↦ u y + b y) ξ =
      ⟪forcing b ξ - fderiv ℝ b ξ (u ξ + b ξ) - gradient P ξ, u ξ⟫_ℝ := by
  have h := nearField_strong_pressure hu hb heq
  have hud : DifferentiableAt ℝ u ξ := hu.differentiableAt (by norm_num)
  have hbd : DifferentiableAt ℝ b ξ := hb.differentiableAt (by norm_num)
  have hD : fderiv ℝ (fun y ↦ u y + b y) ξ = fderiv ℝ u ξ + fderiv ℝ b ξ := fderiv_fun_add hud hbd
  simp only [PDE.advectiveDerivative, hD, add_apply] at h
  rw [similarityPairing, ← h]
  congr 1
  module

end NavierStokes.Nonuniqueness.Exact

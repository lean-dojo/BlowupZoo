/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Odd.ResidualTable
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.GramRules
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.PeriodOrbits

/-!
# The energy of the residual and the mass of a stored odd field as node sums

## Motivation

The residual of a stored odd eigenpair, with its weight, is a table in `(β, θ)`
(`Exact/Odd/ResidualTable.lean`). Its components have no parity about `β = 0`, so the rule of
level 8 on the nodes of `[0, π/2]` is not exact for its square. On which nodes is the `L²` norm
of the residual a finite sum, with no remainder, and which of these nodes carry new values?

## The idea

A trigonometric polynomial of degree below `N` is integrated over `[0, π/2]` exactly by its
values at the `2N` points `j π / N` of the full period, with the weights `quarterPeriodWeight`
(PDEAtlas, `PeriodRule`). In `θ` the square is even about `0` and `π/2`, so the sine rule on
`P + 1` nodes of `[0, π/2]` is exact. With the change of variables `x = s tan β · ω` this gives
the squared norm of the residual, and in the same way the squared norm of the field, as node
sums.

The `2N` nodes are four reflections of the nodes in `[0, π/2]`: `β`, `π - β`, `π + β`, `2π - β`.
A table with a parity about `0` and about `π/2` takes at the three reflected points its value at
`β` with a sign. The residual table is a sum of three such tables, so the values at all `2N`
nodes are the values `±a ± p + b` of the three parts at the nodes of `[0, π/2]`.

## Main results

* `CandidateCoefficients.rawResidual`, `memLp_rawResidual` (scope: all profiles and stored odd
  fields with positive scales, all `λ`): the residual field `L_A v - λ v - ∇q` and its class.
* `integral_inner_rawResidual_eq_periodRule` (all such pairs with the same scale, all `N`, `P`
  above the degrees): `∫ |E|² = 4π s³ ∑_{j < 2N} ∑_{m ≤ P} W_j ω_m ∑_k T_k(β_j, θ_m)²`.
* `weightedVelocityTrig`, `inner_frame_cartesianVelocity_weighted`,
  `integral_inner_cartesianVelocity_eq_periodRule` (all stored odd fields): the same for the mass
  `∫ |v|²`.

## Relations

The energy rule is `TrigPoly2.integral_integral_sum_mul_mul_sin_eq_periodRule` with
`PDE.CoordinateSystems.Spherical.integral_eq_quadrant_of_compactified`, in the way
`FiniteRank.OddCoefficients.integral_inner_cartesianVelocity_eq_nodes` uses the quarter rule.
The parities of the three parts of the residual table are
`FiniteRank.OddCoefficients.residualTrig_parityAtβ_zero`,
`residualTrig_zero_parityAtβ_pi_div_two`, `pressureGradientTrig_parity` and
`laterResidualTrig_parityAtβ_zero`, `_pi_div_two`. The regrouping of the nodes into orbits and
the values of a table at the reflected points are `PDE.Analysis.sum_periodNodes_eq_orbits` and
`TrigPoly2.eval_pi_sub_of_parity`, `eval_pi_add_of_parity`, `eval_two_pi_sub_of_parity`, staged
in `Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/PeriodOrbits.lean`.

## What stays open

The final row formula is not stated: the energy as a sum over the rows `j ≤ N/2` of
`W_j |a + p + b|² + W_{N-j} |a - p + b|² + W_{N+j} |-a + p + b|² + W_{2N-j} |-a - p + b|²`. It
follows from `sum_periodNodes_eq_orbits` and the three reflection lemmas, applied under the sums
over `θ` and the components. The chain of the certificate does not need it:
`ExactCert/EigenResidual/Chain.lean` bounds the sum over the nodes of the period one node at a
time, with the value at a node read from its row (`eval_rawResidualTrig_node`,
`eval_weightedVelocityTrig_node`). The mass has the same form with the two parts `w v₀` (odd
about `0`, even about `π/2`) and `w v₁` (even about both).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems
  PDE.CoordinateSystems.Spherical CAS.Analysis Set Finset
open NavierStokes.Nonuniqueness.FiniteRank (OddCoefficients velocityParityθ₀ velocityParityθπ)
open NavierStokes.Nonuniqueness.Exact.Numerics (weight weighted_field_frame_of_cos_mul)
open scoped RealInnerProductSpace Topology

variable {M L N K Nβ Nθ : ℕ} (B : CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-! ### The energy of the residual -/

/-- The residual `L_A v - λ v - ∇q` of a stored odd field `v` with its stored pressure `q`, at
the profile `A` and the number `λ` in the place of the eigenvalue. -/
def rawResidual (lam : ℝ) (x : ℝ^3) : ℝ^3 :=
  linearizedVelocityResidual A.cartesianVelocity B.cartesianVelocity lam x -
    _root_.gradient B.firstColumn.cartesianPressure x

/-- The residual of a stored odd field at a profile, both with positive scales, is square
integrable: the velocity part by level 8's `memLp_two_linearizedVelocityResidual`, the pressure
gradient by the pressure of level 8's odd layout. -/
theorem memLp_rawResidual (hs : 0 < B.scale) (hA : 0 < A.scale) (lam : ℝ) :
    MemLp (B.rawResidual A lam) 2 volume := by
  have hp := B.firstColumn.memLp_two_gradient_cartesianPressure hs
  simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at hp
  exact (memLp_two_linearizedVelocityResidual (A.baseFieldBounds hA)
    (B.decayingFieldBounds hs) lam).sub hp

variable {β θ : ℝ}

/-- The weighted square of the residual at a point off the axis is the sum of the squares of
the three table values. -/
theorem weighted_inner_rawResidual_point (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    Real.sin β ^ 2 / Real.cos β ^ 4 * ⟪B.rawResidual A lam (point (B.scale * Real.tan β) θ φ),
      B.rawResidual A lam (point (B.scale * Real.tan β) θ φ)⟫ =
      ∑ k, (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ).eval β θ *
        (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  rw [inner_eq_sum_frame θ φ, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← B.inner_frame_rawResidual A hs hA hβ hθ φ lam h₁ h₂ k, rawResidual]
  ring

/-- **The energy of the residual as a node sum.** For a profile `A` and a stored odd field `B`
of the same positive scale `s`, every `λ`, and every `N`, `P` with `2 Nβ < N` and `Nθ ≤ P`,
where `(Nβ, Nθ)` is a degree of the residual table,
`∫ |L_A v - λ v - ∇q|² = 4π s³ ∑_{j < 2N} ∑_{m ≤ P} W_j ω_m ∑_k T_k(j π/N, m π/(2P))²`, with the
weights `W = quarterPeriodWeight N` and `ω = quarterSinWeight P`. The rule has no remainder. The
proof passes to the compactified quadrant and applies the period rule; in `θ` the table has the
parities of a velocity. -/
theorem integral_inner_rawResidual_eq_periodRule (hs : 0 < B.scale) (hA : A.scale = B.scale)
    (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ)
    {Nn P : ℕ} (hN : Nβ + Nβ < Nn) (hP : 0 < P) (hNP : (Nθ + Nθ) / 2 ≤ P) :
    ∫ x, ⟪B.rawResidual A lam x, B.rawResidual A lam x⟫ =
      4 * Real.pi * B.scale ^ 3 * ∑ j : Fin (2 * Nn), ∑ m : Fin (P + 1),
        quarterPeriodWeight Nn j * quarterSinWeight P m *
          ∑ k, (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ).eval (j * Real.pi / Nn)
              (m * Real.pi / (2 * P)) *
            (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ).eval (j * Real.pi / Nn)
              (m * Real.pi / (2 * P)) := by
  have hA' : 0 < A.scale := hA ▸ hs
  have hR := B.memLp_rawResidual A hs hA' lam
  have hint := integrable_inner_of_memLp_two hR hR
  rw [integral_eq_quadrant_of_compactified hint hs
    (G := fun β θ ↦ ∑ k, (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ).eval β θ *
      (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ).eval β θ)
    (continuous_finsetSum _ fun k _ ↦ ((B.rawResidualTrig A lam k).continuous_eval.mul
      (B.rawResidualTrig A lam k).continuous_eval))
    (fun β hβ θ hθ φ ↦ B.weighted_inner_rawResidual_point A hs hA lam h₁ h₂ hβ hθ φ)
    (fun β θ ↦ sum_eval_mul_eval_pi_sub univ _ _ (fun k _ ↦
      ⟨_, B.rawResidualTrig_parityAtθ_pi_div_two A h₁ h₂ lam k,
        B.rawResidualTrig_parityAtθ_pi_div_two A h₁ h₂ lam k⟩) β θ)]
  rw [integral_integral_sum_mul_mul_sin_eq_periodRule univ _ _ hN hP hNP
    (fun k _ ↦ ⟨_, B.rawResidualTrig_parityAtθ_zero A h₁ h₂ lam k,
      B.rawResidualTrig_parityAtθ_zero A h₁ h₂ lam k⟩)
    (fun k _ ↦ ⟨_, B.rawResidualTrig_parityAtθ_pi_div_two A h₁ h₂ lam k,
      B.rawResidualTrig_parityAtθ_pi_div_two A h₁ h₂ lam k⟩)]

/-! ### The mass -/

/-- The weighted velocity tables of a stored odd field: those of its first column, of level 8,
plus `sin β · (V_k / cos β)` for the tables `V_k` of the later columns. -/
def weightedVelocityTrig (k : Fin 3) : TrigPoly2 (2 * M + 3) (2 * L) ℝ :=
  B.firstColumn.weightedVelocityTrig k + (sinβ.mul (divCosβ (B.laterVelocityTrig k))).resize

/-- **The weighted frame components of a stored odd field are the values of its weighted
tables.** The field is its first column plus `laterVelocity`; the first is level 8's
`inner_frame_cartesianVelocity_weighted`, the second `weighted_field_frame_of_cos_mul`. -/
theorem inner_frame_cartesianVelocity_weighted (hs : 0 < B.scale)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 *
        ⟪frame θ φ k, B.cartesianVelocity (point (B.scale * Real.tan β) θ φ)⟫ =
      (B.weightedVelocityTrig k).eval β θ := by
  have hx := point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ
  have hv := (B.laterVelocity_eventuallyEq hx).eq_of_nhds
  have hsum : B.cartesianVelocity (point (B.scale * Real.tan β) θ φ) =
      B.firstColumn.cartesianVelocity (point (B.scale * Real.tan β) θ φ) +
        B.laterVelocity (point (B.scale * Real.tan β) θ φ) :=
    congrFun B.cartesianVelocity_eq_add _
  have h0 := B.firstColumn.inner_frame_cartesianVelocity_weighted hs hβ θ φ k
  simp only [firstColumn_scale] at h0
  have h1 := weighted_field_frame_of_cos_mul hs hβ hθ φ (V := B.laterVelocityTrig)
    (W := fun k ↦ divCosβ (B.laterVelocityTrig k)) k
    ((eval_divCosβ_mul_cos _ (B.laterVelocityTrig_coeff_of_even k) β θ).symm.trans
      (mul_comm _ _))
  rw [hsum, inner_add_right, mul_add, weightedVelocityTrig, eval_add, ← h0,
    eval_resize (by omega) (by omega), ← h1, weight, hv]

/-- The weighted velocity tables have the velocity parities about `θ = 0`. -/
theorem weightedVelocityTrig_parityAtθ_zero (k : Fin 3) :
    ParityAtθ 0 (velocityParityθ₀ k) (B.weightedVelocityTrig k) := by
  have hD := ParityAtθ.divCosβ (B.laterVelocityTrig_coeff_of_even k)
    (B.laterVelocityTrig_parityAtθ_zero k)
  have h1 : ParityAtθ 0 (velocityParityθ₀ k)
      ((sinβ.mul (divCosβ (B.laterVelocityTrig k))).resize : TrigPoly2 (2 * M + 3) (2 * L) ℝ) := by
    fin_cases k <;> trig_parity
  exact (B.firstColumn.weightedVelocityTrig_parityAtθ_zero k).add h1

/-- The weighted velocity tables have the velocity parities about `θ = π/2`. -/
theorem weightedVelocityTrig_parityAtθ_pi_div_two (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (velocityParityθπ k) (B.weightedVelocityTrig k) := by
  have hD := ParityAtθ.divCosβ (B.laterVelocityTrig_coeff_of_even k)
    (B.laterVelocityTrig_parityAtθ_pi_div_two k)
  have h1 : ParityAtθ (Real.pi / 2) (velocityParityθπ k)
      ((sinβ.mul (divCosβ (B.laterVelocityTrig k))).resize : TrigPoly2 (2 * M + 3) (2 * L) ℝ) := by
    fin_cases k <;> trig_parity
  exact (B.firstColumn.weightedVelocityTrig_parityAtθ_pi_div_two k).add h1

/-- **The mass as a node sum.** For a stored odd field `B` with positive scale `s` and every
`N > 4M + 6`, `P ≥ 2L`,
`∫ |v|² = 4π s³ ∑_{j < 2N} ∑_{m ≤ P} W_j ω_m ∑_k (w v)_k(j π/N, m π/(2P))²`, with the weighted
velocity tables. The proof is that of the energy, with the weighted field in the place of the
weighted residual. -/
theorem integral_inner_cartesianVelocity_eq_periodRule (hs : 0 < B.scale) {Nn P : ℕ}
    (hN : 2 * M + 3 + (2 * M + 3) < Nn) (hP : 0 < P) (hLP : (2 * L + 2 * L) / 2 ≤ P) :
    ∫ x, ⟪B.cartesianVelocity x, B.cartesianVelocity x⟫ =
      4 * Real.pi * B.scale ^ 3 * ∑ j : Fin (2 * Nn), ∑ m : Fin (P + 1),
        quarterPeriodWeight Nn j * quarterSinWeight P m *
          ∑ k, (B.weightedVelocityTrig k).eval (j * Real.pi / Nn) (m * Real.pi / (2 * P)) *
            (B.weightedVelocityTrig k).eval (j * Real.pi / Nn) (m * Real.pi / (2 * P)) := by
  have hv := B.memLp_two_cartesianVelocity hs
  have hint := integrable_inner_of_memLp_two hv hv
  rw [integral_eq_quadrant_of_compactified hint hs
    (G := fun β θ ↦ ∑ k, (B.weightedVelocityTrig k).eval β θ *
      (B.weightedVelocityTrig k).eval β θ)
    (continuous_finsetSum _ fun k _ ↦ ((B.weightedVelocityTrig k).continuous_eval.mul
      (B.weightedVelocityTrig k).continuous_eval))
    (fun β hβ θ hθ φ ↦ by
      rw [inner_eq_sum_frame θ φ, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← B.inner_frame_cartesianVelocity_weighted hs hβ hθ φ k]
      ring)
    (fun β θ ↦ sum_eval_mul_eval_pi_sub univ _ _ (fun k _ ↦
      ⟨_, B.weightedVelocityTrig_parityAtθ_pi_div_two k,
        B.weightedVelocityTrig_parityAtθ_pi_div_two k⟩) β θ)]
  rw [integral_integral_sum_mul_mul_sin_eq_periodRule univ _ _ hN hP hLP
    (fun k _ ↦ ⟨_, B.weightedVelocityTrig_parityAtθ_zero k,
      B.weightedVelocityTrig_parityAtθ_zero k⟩)
    (fun k _ ↦ ⟨_, B.weightedVelocityTrig_parityAtθ_pi_div_two k,
      B.weightedVelocityTrig_parityAtθ_pi_div_two k⟩)]

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

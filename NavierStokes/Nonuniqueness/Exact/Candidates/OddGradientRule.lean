/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGramRule
public import NavierStokes.Nonuniqueness.Exact.Candidates.RawSup
public import NavierStokes.Nonuniqueness.Exact.Trial.WeightedGradient
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.FrobeniusFrame

/-!
# The Gram matrix `D_φ` and the gradient pairings `d`, `d₀` of the odd family as node sums

## Motivation

The test of (4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) reads the
Gram matrix `D i j = ∫ ∑_k ⟨∂_k Φ_i, ∂_k Φ_j⟩` of the gradients of the 25 stored odd inverse
fields and the pairings `d_j = ∫ ∑_k ⟨∂_k Φ_j, ∂_k v̄⟩` and `d₀ = ∫ ∑_k |∂_k v̄|²`, integrals over
`ℝ³` (`Candidates/OddGram.lean`). On which finite sums do these 351 numbers rest, with no
remainder?

## The idea

A stored odd field is the field of level 8 of its first spherical column plus the field of the
tables of its later columns and of its swirl (`Exact/Odd/ColumnSplit.lean`), and away from the
origin its derivative splits in the same way. In the compactified variables
`x = s tan β · ω` the frame matrix of the derivative of the first part, times
`sin β / cos² β`, is level 8's weighted table. The later part is a field of tables with sines
only in `β`, so its frame matrix is the gradient table of the profile layout, in which every
entry carries the factor `cos² β`; the weighted table replaces this factor by `sin β`. The sum
of the two is a table of degree `(2M + 6, 2L + 1)`.

The Frobenius product of two linear maps of `ℝ³` is the same in the standard basis and in the
spherical frame. So the integrand, times `sin² β / cos⁴ β`, is the sum of the nine products of
the weighted tables of the two fields. In `θ` both parts of a table have the parity of the
derivative of an axisymmetric field that is odd in `z`, about `0` and about `π/2`. In `β` the
two parts have different parities, so the rule on the `2N` points of the full period is used,
as for the mass (`Candidates/OddGramRule.lean`).

## Main results

* An `example` (scope: all continuous linear maps of `ℝ³`, all angles): level 8's identity for
  the squared entries of one map follows from the Frobenius identity of two maps, which is
  staged for PDEAtlas.
* `CompactifiedTrig.Supported.weightedGradient_parityAtθ_pi_div_two_of_odd` (all supported
  tables with the parities about `θ = π/2` of a field odd in `z`): the weighted gradient has
  level 8's parities `gradientParityθπ`.
* `Eigenpair.CandidateCoefficients.weightedGradientTrig`, `inner_frame_fderiv_weighted` (all
  stored odd fields of positive scale, all points off the axis): the nine tables are
  `sin β / cos² β` times the frame matrix of the derivative. With
  `weightedGradientTrig_parityAtθ_zero`, `weightedGradientTrig_parityAtθ_pi_div_two` and
  `weighted_sum_inner_fderiv_point` (all stored odd fields; pairs of one positive scale).
* `Eigenpair.CandidateCoefficients.integral_sum_inner_fderiv_pair_eq_periodRule` (all pairs of
  stored odd fields with the same positive scale, all `N > 4M + 12`, `P ≥ 2L + 1`):
  `∫ ∑_k ⟨∂_k v, ∂_k v'⟩ = 4π s³ ∑_{j < 2N} ∑_{m ≤ P} W_j ω_m ∑_{pq} (w ∇v)_pq (w ∇v')_pq` at
  the nodes `(j π/N, m π/(2P))`.
* `November.gramGradRawOdd_eq_periodRule`, `gradPhiVbar_eq_periodRule`,
  `gradVbarSq_eq_periodRule` (one example, the November data): the entries of `D_φ` as this
  sum, the numbers `d_j` as the sum over the norm of the raw eigenfunction and the number `d₀`
  as the sum over its square, for `N > 1212` and `P ≥ 301`.

## Relations

The rule is `TrigPoly2.integral_integral_sum_mul_mul_sin_eq_periodRule` with
`PDE.CoordinateSystems.Spherical.integral_eq_quadrant_of_compactified`. The Frobenius identity
is `PDE.CoordinateSystems.Spherical.sum_inner_apply_single_eq_sum_inner_frame`
(`Upstream/PDEAtlas/CoordinateSystems/Spherical/FrobeniusFrame.lean`, staged). The first column
enters through level 8's `FiniteRank.OddCoefficients.inner_frame_fderiv_weighted`,
`weightedGradientTrig_parityAtθ_zero` and `weightedGradientTrig_parityAtθ_pi_div_two`
(`Profile/FiniteRank/Odd/WeightedTrig.lean`, `WeightedParity.lean`), the later columns through
`CompactifiedTrig.inner_frame_fderiv_field` (`Profile/CompactifiedTrigFrame.lean`),
`CompactifiedTrig.weightedGradient`, `eval_weightedGradient` and
`Supported.weightedGradient_parityAtθ_zero` (`Exact/Trial/WeightedGradient.lean`), and the
split through `cartesianVelocity_eq_add`, `laterVelocity_eventuallyEq` and
`contDiffAt_laterVelocity` (`Exact/Odd/ColumnSplit.lean`). Integrability is
`CandidateCoefficients.decayingFieldBounds` with `DecayingFieldBounds.memLp_two_fderiv_apply`.
The derivative of `v̄` is that of the raw eigenfunction over its norm by `November.fderiv_vbar`
(`Candidates/RawSup.lean`).
Level 8 has the rule for its own odd layout with the quarter rule
(`FiniteRank.OddCoefficients.integral_gradient_cartesianVelocity_eq_nodes`), and the even
inverse fields have it for the quadratic form
(`sum_integral_norm_sq_sum_smul_fderiv_eq_nodes`, `Exact/Trial/GramRules.lean`). The mass
pairings of the same fields are in `Candidates/OddGramRule.lean`. Of the three numbers `d₀` is
bounded by a theorem (`OddMatrix.gradVbarSq_le_two`, `ExactCert/OddMatrix/GradientTest.lean`).
No statement asks for the entries of `D_φ` or for the numbers `d`: (4.82) is proved from an
upper form of `D_φ` (`OddMatrix.grad_amplification_le`).

## What stays open

Nothing is enclosed here. A certificate on this rule needs the values of the nine weighted
tables of the 25 fields and of the raw eigenfunction at the nodes, with their rounding, and the
weights `W_j`; no program computes them. The kernel programs of the gradient rows take another
route, the rule of `Candidates/OddGradientSplit.lean` with the sums over `θ` in closed form
(`Exact/OddFields/GradientRowForm.lean`), and bound the form of `D_φ` from above
(`ExactCert/OddFields/GradientFinal.lean`). The mass pairing splits into the pairing of the first
columns and the pairing of the later parts, each with a rule on the nodes of `[0, π/2]`
(`Candidates/OddGramSplit.lean`); the same split of the gradient pairing, with the rule on
these nodes and the bound of the gradient form from node values, is in
`Candidates/OddGradientSplit.lean`, which uses the regularity, the frame identity and the parity
of this module. `weightedGradient_parityAtθ_pi_div_two_of_odd` is
the twin of `Supported.weightedGradient_parityAtθ_pi_div_two` for fields even in `z`
(`Exact/Trial/WeightedGradient.lean`): the two proofs are one script with the opposite
parities, and no statement covers both; a Boolean for the parity in `z` would. Level 8's
`sum_sq_apply_single_eq_sum_sq_inner_frame` (`Profile/FiniteRank/GradNorms.lean`) keeps its own
proof.
-/

@[expose] public noncomputable section

namespace PDE.CoordinateSystems.Spherical

open Finset
open scoped RealInnerProductSpace

/-- Level 8's identity for the squared entries of one map
(`FiniteRank.sum_sq_apply_single_eq_sum_sq_inner_frame`) is the case `T' = T`. -/
example :
    type_of% @NavierStokes.Nonuniqueness.FiniteRank.sum_sq_apply_single_eq_sum_sq_inner_frame := by
  intro T θ φ
  have h := sum_inner_apply_single_eq_sum_inner_frame T T θ φ
  simp only [← pow_two, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq] at h
  exact Finset.sum_comm.trans h

end PDE.CoordinateSystems.Spherical

namespace NavierStokes.SpectralProfile.CompactifiedTrig.Supported

open PDE.Analysis PDE.Analysis.TrigPoly2
open NavierStokes.Nonuniqueness.FiniteRank (gradientParityθπ)

variable {Mβ Mθ Nβ Nθ : ℕ} {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ}

/-- For supported tables with the parities about `θ = π/2` of an axisymmetric velocity odd in
`z` (radial and swirl odd, polar even), the weighted gradient has the parities
`gradientParityθπ` of level 8. The statement for fields even in `z` is
`weightedGradient_parityAtθ_pi_div_two`. -/
theorem weightedGradient_parityAtθ_pi_div_two_of_odd (hU : Supported U) (s : ℝ)
    (h0 : ParityAtθ (Real.pi / 2) false (U 0)) (h1 : ParityAtθ (Real.pi / 2) true (U 1))
    (h2 : ParityAtθ (Real.pi / 2) false (U 2)) (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ)
    (i j : Fin 3) :
    ParityAtθ (Real.pi / 2) (gradientParityθπ i j)
      (weightedGradient s U i j : TrigPoly2 Nβ Nθ ℝ) := by
  have s0 := hU.coeff_cos_β 0
  have s1 := hU.coeff_cos_β 1
  have s2 := hU.coeff_cos_β 2
  have u1 := hU.divSinβ_polar_coeff_cos_θ
  have u2 := hU.divSinβ_swirl_coeff_cos_θ
  -- The two `θ`-derivatives enter as tables of known parity, as in the statement for `θ = 0`.
  have a0 : ParityAtθ (Real.pi / 2) true (divSinβ (U 0)).dθ := by trig_parity
  have a1 : ParityAtθ (Real.pi / 2) false (divSinβ (U 1)).dθ := by trig_parity
  fin_cases i <;> fin_cases j <;>
    simp only [weightedGradient, polarDivSinβθ, swirlDivSinβθ, gradientParityθπ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals
    set A0 := (divSinβ (U 0)).dθ
    set A1 := (divSinβ (U 1)).dθ
    trig_parity

end NavierStokes.SpectralProfile.CompactifiedTrig.Supported

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems
  PDE.CoordinateSystems.Spherical CAS.Analysis Set Finset
open NavierStokes.SpectralProfile.CompactifiedTrig (weightedGradient eval_weightedGradient
  inner_frame_fderiv_field)
open NavierStokes.Nonuniqueness.FiniteRank (gradientParityθ₀ gradientParityθπ)
open scoped RealInnerProductSpace Topology

variable {M L : ℕ} (B B' : CandidateCoefficients M L) {β θ : ℝ}

/-! ### The weighted tables of the derivative -/

/-- The weighted derivative tables `(sin β / cos² β) ⟪e_i, (Dv) e_j⟫` of a stored odd field, in
the frame order radial, polar, azimuthal: those of its first column, of level 8, plus the
weighted gradient of the tables of the later columns and of the swirl. -/
def weightedGradientTrig (i j : Fin 3) : TrigPoly2 (2 * M + 3 + 3) (2 * L + 1) ℝ :=
  B.firstColumn.weightedGradientTrig i j + weightedGradient B.scale B.laterVelocityTrig i j

/-- **The weighted frame matrix of the derivative of a stored odd field is the value of its
weighted derivative tables**, at every point of compactified radius `β ∈ (0, π/2)` and polar
angle `θ ∈ (0, π)`. The field is its first column plus `laterVelocity`, both differentiable at
the point; the first part is level 8's `inner_frame_fderiv_weighted`, and the second agrees
near the point with the field of its tables, whose frame matrix is the gradient table. -/
theorem inner_frame_fderiv_weighted (hs : 0 < B.scale) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (i j : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ i,
      fderiv ℝ B.cartesianVelocity (point (B.scale * Real.tan β) θ φ) (frame θ φ j)⟫ =
        (B.weightedGradientTrig i j).eval β θ := by
  have hr := mul_tan_pos hs hβ
  have hx := point_notMem_symmetryAxis hr hθ φ
  have hc : Real.cos β ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩).ne'
  have hsum : fderiv ℝ B.cartesianVelocity (point (B.scale * Real.tan β) θ φ) =
      fderiv ℝ B.firstColumn.cartesianVelocity (point (B.scale * Real.tan β) θ φ) +
        fderiv ℝ B.laterVelocity (point (B.scale * Real.tan β) θ φ) := by
    rw [B.cartesianVelocity_eq_add]
    exact fderiv_fun_add (B.firstColumn.differentiable_cartesianVelocity _)
      ((B.contDiffAt_laterVelocity (point_ne_zero hr θ φ)).differentiableAt (by norm_num))
  have h0 := B.firstColumn.inner_frame_fderiv_weighted hs hβ hθ φ i j
  simp only [firstColumn_scale] at h0
  have h1 := inner_frame_fderiv_field (Nβ := 2 * M + 3 + 3) (Nθ := 2 * L + 1) hs hβ hθ φ
    B.laterVelocityTrig_supported le_rfl le_rfl i j
  rw [hsum, _root_.add_apply, inner_add_right, mul_add, h0,
    (B.laterVelocity_eventuallyEq hx).fderiv_eq, h1, weightedGradientTrig, eval_add,
    eval_weightedGradient B.scale B.laterVelocityTrig hc θ le_rfl le_rfl i j]

/-- The weighted derivative tables of a stored odd field have the parities `gradientParityθ₀`
about `θ = 0`: both parts have them. -/
theorem weightedGradientTrig_parityAtθ_zero (i j : Fin 3) :
    ParityAtθ 0 (gradientParityθ₀ i j) (B.weightedGradientTrig i j) := by
  have h0 := B.laterVelocityTrig_parityAtθ_zero 0
  have h1 := B.laterVelocityTrig_parityAtθ_zero 1
  have h2 := B.laterVelocityTrig_parityAtθ_zero 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  exact (B.firstColumn.weightedGradientTrig_parityAtθ_zero i j).add
    (B.laterVelocityTrig_supported.weightedGradient_parityAtθ_zero B.scale h0 h1 h2 le_rfl
      le_rfl i j)

/-- The weighted derivative tables of a stored odd field have the parities `gradientParityθπ`
about `θ = π/2`: both parts have them. -/
theorem weightedGradientTrig_parityAtθ_pi_div_two (i j : Fin 3) :
    ParityAtθ (Real.pi / 2) (gradientParityθπ i j) (B.weightedGradientTrig i j) := by
  have h0 := B.laterVelocityTrig_parityAtθ_pi_div_two 0
  have h1 := B.laterVelocityTrig_parityAtθ_pi_div_two 1
  have h2 := B.laterVelocityTrig_parityAtθ_pi_div_two 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  exact (B.firstColumn.weightedGradientTrig_parityAtθ_pi_div_two i j).add
    (B.laterVelocityTrig_supported.weightedGradient_parityAtθ_pi_div_two_of_odd B.scale h0 h1
      h2 le_rfl le_rfl i j)

/-! ### The rule -/

/-- The weighted Frobenius product of the derivatives of two stored odd fields of one scale is
the sum of the nine products of their weighted derivative tables. -/
theorem weighted_sum_inner_fderiv_point (hs : 0 < B.scale) (hss : B'.scale = B.scale)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    Real.sin β ^ 2 / Real.cos β ^ 4 * ∑ k : Fin 3,
      ⟪fderiv ℝ B.cartesianVelocity (point (B.scale * Real.tan β) θ φ)
          (EuclideanSpace.single k 1),
        fderiv ℝ B'.cartesianVelocity (point (B.scale * Real.tan β) θ φ)
          (EuclideanSpace.single k 1)⟫ =
      ∑ c : Fin 3 × Fin 3, (B.weightedGradientTrig c.1 c.2).eval β θ *
        (B'.weightedGradientTrig c.1 c.2).eval β θ := by
  have hs' : 0 < B'.scale := hss ▸ hs
  rw [sum_inner_apply_single_eq_sum_inner_frame _ _ θ φ, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← B.inner_frame_fderiv_weighted hs hβ hθ φ p q,
    ← B'.inner_frame_fderiv_weighted hs' hβ hθ φ p q, hss]
  ring

/-- **The gradient pairing of two stored odd fields as a node sum.** For stored odd fields
`B`, `B'` with the same positive scale `s` and every `N > 4M + 12`, `P ≥ 2L + 1`,
`∫ ∑_k ⟨∂_k v, ∂_k v'⟩ = 4π s³ ∑_{j < 2N} ∑_{m ≤ P} W_j ω_m ∑_{pq} (w ∇v)_pq (w ∇v')_pq` at the
nodes `(j π/N, m π/(2P))`, with the weighted derivative tables of the two fields and the
weights `W = quarterPeriodWeight N`, `ω = quarterSinWeight P`. The rule has no remainder: the
nine products are trigonometric polynomials of degree at most `4M + 12` in `β`, and in `θ` they
are even about `0` and about `π/2`. -/
theorem integral_sum_inner_fderiv_pair_eq_periodRule (hs : 0 < B.scale)
    (hss : B'.scale = B.scale) {Nn P : ℕ} (hN : 4 * M + 12 < Nn) (hLP : 2 * L + 1 ≤ P) :
    ∫ x, ∑ k : Fin 3, ⟪fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ B'.cartesianVelocity x (EuclideanSpace.single k 1)⟫ =
      4 * Real.pi * B.scale ^ 3 * ∑ j : Fin (2 * Nn), ∑ m : Fin (P + 1),
        quarterPeriodWeight Nn j * quarterSinWeight P m *
          ∑ c : Fin 3 × Fin 3,
            (B.weightedGradientTrig c.1 c.2).eval (j * Real.pi / Nn) (m * Real.pi / (2 * P)) *
              (B'.weightedGradientTrig c.1 c.2).eval (j * Real.pi / Nn)
                (m * Real.pi / (2 * P)) := by
  have hs' : 0 < B'.scale := hss ▸ hs
  have hint : Integrable (fun x ↦ ∑ k : Fin 3,
      ⟪fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ B'.cartesianVelocity x (EuclideanSpace.single k 1)⟫) :=
    integrable_finsetSum _ fun k _ ↦ integrable_inner_of_memLp_two
      ((B.decayingFieldBounds hs).memLp_two_fderiv_apply _)
      ((B'.decayingFieldBounds hs').memLp_two_fderiv_apply _)
  rw [integral_eq_quadrant_of_compactified hint hs
    (G := fun β θ ↦ ∑ c : Fin 3 × Fin 3, (B.weightedGradientTrig c.1 c.2).eval β θ *
      (B'.weightedGradientTrig c.1 c.2).eval β θ)
    (continuous_finsetSum _ fun c _ ↦ ((B.weightedGradientTrig c.1 c.2).continuous_eval.mul
      (B'.weightedGradientTrig c.1 c.2).continuous_eval))
    (fun β hβ θ hθ φ ↦ B.weighted_sum_inner_fderiv_point B' hs hss hβ hθ φ)
    (fun β θ ↦ sum_eval_mul_eval_pi_sub univ
      (fun c : Fin 3 × Fin 3 ↦ B.weightedGradientTrig c.1 c.2)
      (fun c ↦ B'.weightedGradientTrig c.1 c.2) (fun c _ ↦
        ⟨_, B.weightedGradientTrig_parityAtθ_pi_div_two c.1 c.2,
          B'.weightedGradientTrig_parityAtθ_pi_div_two c.1 c.2⟩) β θ)]
  have hN' : 2 * M + 3 + 3 + (2 * M + 3 + 3) < Nn := by omega
  have hP : 0 < P := by omega
  have hLP' : (2 * L + 1 + (2 * L + 1)) / 2 ≤ P := by omega
  rw [integral_integral_sum_mul_mul_sin_eq_periodRule univ
    (fun c : Fin 3 × Fin 3 ↦ B.weightedGradientTrig c.1 c.2)
    (fun c ↦ B'.weightedGradientTrig c.1 c.2) hN' hP hLP'
    (fun c _ ↦ ⟨_, B.weightedGradientTrig_parityAtθ_zero c.1 c.2,
      B'.weightedGradientTrig_parityAtθ_zero c.1 c.2⟩)
    (fun c _ ↦ ⟨_, B.weightedGradientTrig_parityAtθ_pi_div_two c.1 c.2,
      B'.weightedGradientTrig_parityAtθ_pi_div_two c.1 c.2⟩)]

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory PDE.Analysis CAS.Analysis NavierStokes.SpectralProfile Finset
open scoped RealInnerProductSpace

/-- **The entry `D i j` as a node sum**: for `N > 1212` and `P ≥ 301`,
`∫ ∑_k ⟨∂_k Φ_i, ∂_k Φ_j⟩ = 4π · 22³ ∑_{a < 2N} ∑_{m ≤ P} W_a ω_m ∑_{pq} (w ∇Φ_i)_pq (w ∇Φ_j)_pq`
at the nodes `(a π/N, m π/(2P))`, with the weighted derivative tables of the two raw odd
inverse fields. -/
theorem gramGradRawOdd_eq_periodRule (i j : Fin 25) {Nn P : ℕ} (hN : 1212 < Nn)
    (hP : 301 ≤ P) :
    gramGradRawOdd i j =
      4 * Real.pi * 22 ^ 3 * ∑ a : Fin (2 * Nn), ∑ m : Fin (P + 1),
        quarterPeriodWeight Nn a * quarterSinWeight P m *
          ∑ c : Fin 3 × Fin 3,
            ((rawInverseOdd i).weightedGradientTrig c.1 c.2).eval (a * Real.pi / Nn)
                (m * Real.pi / (2 * P)) *
              ((rawInverseOdd j).weightedGradientTrig c.1 c.2).eval (a * Real.pi / Nn)
                (m * Real.pi / (2 * P)) := by
  have h := (rawInverseOdd i).integral_sum_inner_fderiv_pair_eq_periodRule (rawInverseOdd j)
    (by rw [rawInverseOdd_scale]; norm_num)
    (by rw [rawInverseOdd_scale, rawInverseOdd_scale]) (Nn := Nn) (P := P) (by omega)
    (by omega)
  rw [rawInverseOdd_scale] at h
  exact h

/-- **The gradient pairing `d_j` as a node sum**: for `N > 1212` and `P ≥ 301`,
`∫ ∑_k ⟨∂_k Φ_j, ∂_k v̄⟩` is `‖v_raw‖⁻¹ · 4π · 22³ ∑_{a < 2N} ∑_{m ≤ P} W_a ω_m ∑_{pq}
(w ∇Φ_j)_pq (w ∇v_raw)_pq` at the nodes, with the weighted derivative tables of the raw odd
inverse field and of the raw eigenfunction. -/
theorem gradPhiVbar_eq_periodRule (j : Fin 25) {Nn P : ℕ} (hN : 1212 < Nn) (hP : 301 ≤ P) :
    gradPhiVbar j =
      rawNorm⁻¹ * (4 * Real.pi * 22 ^ 3 * ∑ a : Fin (2 * Nn), ∑ m : Fin (P + 1),
        quarterPeriodWeight Nn a * quarterSinWeight P m *
          ∑ c : Fin 3 × Fin 3,
            ((rawInverseOdd j).weightedGradientTrig c.1 c.2).eval (a * Real.pi / Nn)
                (m * Real.pi / (2 * P)) *
              (rawEigenfunction.weightedGradientTrig c.1 c.2).eval (a * Real.pi / Nn)
                (m * Real.pi / (2 * P))) := by
  have h := (rawInverseOdd j).integral_sum_inner_fderiv_pair_eq_periodRule rawEigenfunction
    (by rw [rawInverseOdd_scale]; norm_num)
    (by rw [rawEigenfunction_scale, rawInverseOdd_scale]) (Nn := Nn) (P := P) (by omega)
    (by omega)
  rw [rawInverseOdd_scale] at h
  have hd : gradPhiVbar j = rawNorm⁻¹ * ∫ x, ∑ k : Fin 3,
      ⟪fderiv ℝ (rawInverseOdd j).cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ rawEigenfunction.cartesianVelocity x (EuclideanSpace.single k 1)⟫ := by
    rw [gradPhiVbar, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [fderiv_vbar, _root_.smul_apply, real_inner_smul_right, mul_sum]
  rw [hd, h]

/-- **The number `d₀` as a node sum**: for `N > 1212` and `P ≥ 301`, `∫ ∑_k |∂_k v̄|²` is
`‖v_raw‖⁻² · 4π · 22³ ∑_{a < 2N} ∑_{m ≤ P} W_a ω_m ∑_{pq} (w ∇v_raw)_pq²` at the nodes, with
the weighted derivative tables of the raw eigenfunction. -/
theorem gradVbarSq_eq_periodRule {Nn P : ℕ} (hN : 1212 < Nn) (hP : 301 ≤ P) :
    gradVbarSq =
      rawNorm⁻¹ ^ 2 * (4 * Real.pi * 22 ^ 3 * ∑ a : Fin (2 * Nn), ∑ m : Fin (P + 1),
        quarterPeriodWeight Nn a * quarterSinWeight P m *
          ∑ c : Fin 3 × Fin 3,
            (rawEigenfunction.weightedGradientTrig c.1 c.2).eval (a * Real.pi / Nn)
                (m * Real.pi / (2 * P)) *
              (rawEigenfunction.weightedGradientTrig c.1 c.2).eval (a * Real.pi / Nn)
                (m * Real.pi / (2 * P))) := by
  have h := rawEigenfunction.integral_sum_inner_fderiv_pair_eq_periodRule rawEigenfunction
    rawEigenfunction_scale_pos rfl (Nn := Nn) (P := P) (by omega) (by omega)
  rw [rawEigenfunction_scale] at h
  have hd : gradVbarSq = rawNorm⁻¹ ^ 2 * ∫ x, ∑ k : Fin 3,
      ⟪fderiv ℝ rawEigenfunction.cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ rawEigenfunction.cartesianVelocity x (EuclideanSpace.single k 1)⟫ := by
    rw [gradVbarSq, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [fderiv_vbar, _root_.smul_apply, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq, mul_sum]
  rw [hd, h]

end NavierStokes.Nonuniqueness.Exact.November

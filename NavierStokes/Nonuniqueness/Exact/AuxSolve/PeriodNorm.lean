/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.RowPairing.PeriodPairing

/-!
# An upper bound of the `L²` norm of a field known through tables, from packed rows at nodes

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is
bounded through squared `L²` norms of fields known through tables. A kernel has, at each node
of a period in `β`, three packed rows near the rows of the tables, an upper end of the weight of
the node, and two integers that enclose the form of the rows with themselves. Which sum is an
upper bound of the squared norm?

## The idea

The squared norm is `4π κ³ ∑_a W_a I_a`, where `I_a` is the integral in `θ` of the sum of the
squares of the three tables against `sin θ` at the node `a`
(`IsTableField.integral_inner_eq_sum_integral`). Each `I_a` is nonnegative, and it is within
one radius `e` of the form of the rows over a scale `D`
(`abs_integral_sum_mul_sin_sub_pairForm_le`). The weights have both signs. For a weight with a
nonnegative upper end `wu` the term is at most `wu` times an upper bound of `I_a`; for a
negative upper end it is at most `wu` times a lower bound of `I_a`, cut at zero. So only upper
ends of the weights are needed, and lower bounds of the forms only at the nodes with negative
weights.

## Main results

* `nodeUpper`: the upper term of a node, a real number.
* `mul_le_nodeUpper` (all real numbers): a weight below `wu` times a nonnegative number that
  is at most `fhi / D + e`, and at least `flo / D - e` in the case `wu < 0`, is at most the
  upper term.
* `nodeUpper_mono_radius` (all numbers): the upper term grows with the radius.
* `integral_norm_sq_le_sum_nodeUpper` (scope: all fields known through tables with the
  parities of a velocity, all `N` above twice the degree in `β`, all records with a packed row
  of rounded moments, all packed rows near the rows at the `2N` nodes, all upper ends of the
  weights, all integer upper bounds of the forms and lower bounds at the nodes whose upper end
  is negative): `∫ |F|² ≤ 4π κ³ ∑_a nodeUpper …`.
* `nodeUpperInt`, `nodeUpper_div_eq`, `sum_nodeUpper_le_div` (all integers of weights over one
  positive denominator, all positive scales, all radii `e ≤ E / D` with `E` natural): the sum of
  the upper terms is at most an integer sum, which a kernel can add up, over `Dw D`.

## Relations

`IsTableField.integral_inner_eq_sum_integral` (staged, `TableFieldExterior.lean`),
`RowPairing.abs_integral_sum_mul_sin_sub_pairForm_le` (`RowPairing/NodePairing.lean`), `pairForm`
(`RowPairing/NodePrograms.lean`), `VelocityRowsNear` (`OddPrograms/RowsNear.lean`).
`RowPairing.exists_nodeIntegral_near_pairForm` (`RowPairing/PeriodPairing.lean`) gives, for two
fields, numbers `I a` near the forms with `∫ ⟨F, H⟩ = 4π κ³ ∑ W_a I_a`, and
`sum_mul_mem_of_intervals` (`RowPairing/WeightedSums.lean`) encloses such a sum from both sides
from both ends of the weights and of the forms. Here the field is paired with itself: the
numbers `I a` are the node integrals, which are nonnegative, and that sign is what lets the
bound use only upper ends of the weights. `exists_nodeIntegral_near_pairForm` hides the node
integrals behind an existential, so the sign cannot be read off it, and the rule is applied
again.

## What stays open

No family of nodes is here. The lower bound of a squared norm is not stated.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems.Spherical Finset MeasureTheory
open CAS.Numerics
open scoped RealInnerProductSpace
open NavierStokes.Nonuniqueness.FiniteRank (velocityParityθ₀)
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.OddPrograms
open NavierStokes.Nonuniqueness.Exact.RowPairing

variable {Mβ Mθ : ℕ}

/-- **The upper term of a node**: for an upper end `wu` of the weight, a scale `D`, a radius
`e` and integers `flo ≤ f ≤ fhi` around the form of the rows, `wu (fhi / D + e)` if `0 ≤ wu`
and `wu max(flo / D - e, 0)` otherwise. -/
def nodeUpper (wu D e : ℝ) (flo fhi : ℤ) : ℝ :=
  if 0 ≤ wu then wu * (fhi / D + e) else wu * max (flo / D - e) 0

/-- **A weight with an upper end times a nonnegative number near a form.** If `W ≤ wu`,
`0 ≤ I ≤ fhi / D + e`, and `flo / D - e ≤ I` in the case `wu < 0`, then `W I` is at most the
upper term of the node: `wu (fhi / D + e)` when `0 ≤ wu`, and `wu max(flo / D - e, 0)` when
`wu < 0`. The lower bound is asked only where it is used. -/
theorem mul_le_nodeUpper {W I wu D e : ℝ} {flo fhi : ℤ} (hW : W ≤ wu) (hI : 0 ≤ I)
    (hlo : wu < 0 → (flo : ℝ) / D - e ≤ I) (hhi : I ≤ (fhi : ℝ) / D + e) :
    W * I ≤ nodeUpper wu D e flo fhi := by
  unfold nodeUpper
  split_ifs with h
  · exact (mul_le_mul_of_nonneg_right hW hI).trans (mul_le_mul_of_nonneg_left hhi h)
  · exact (mul_le_mul_of_nonneg_right hW hI).trans
      (mul_le_mul_of_nonpos_left (max_le (hlo (not_le.mp h)) hI) (not_le.mp h).le)

/-- The upper term of a node grows with the radius: for `e ≤ e'` the term at `e` is at most
the term at `e'`, for all weights, scales and integers. -/
theorem nodeUpper_mono_radius (wu D : ℝ) {e e' : ℝ} (h : e ≤ e') (flo fhi : ℤ) :
    nodeUpper wu D e flo fhi ≤ nodeUpper wu D e' flo fhi := by
  unfold nodeUpper
  split_ifs with hw
  · exact mul_le_mul_of_nonneg_left (by linarith) hw
  · exact mul_le_mul_of_nonpos_left (max_le_max (by linarith) le_rfl) (not_le.mp hw).le

/-- **The squared `L²` norm of a field known through tables is at most a sum over the nodes of
a period.** Let `F` be known through the tables `p` of degrees `(Mβ, Mθ)` at a scale `κ > 0`,
with the parities in `θ` of a velocity, and `N > 2 Mβ`. Let the record `Mo` have a packed row
of rounded moments (grid `2^-r₀`, distance `η`), `T ≥ Mθ`, `2T ≤ Tm`. At every node `a π / N`,
`a < 2N`, let `X a` be three packed rows near the rows of `p` (`VelocityRowsNear`: scale `σ`,
distance `ε`, cap `cap` with `cap² 2^r₀ < 2^(W - 1)`), let `wu a` be an upper end of the weight
`quarterPeriodWeight N a`, let the integer `fhi a` be at least the form
`pairForm Mo T T (X a) (X a)`, and let `flo a` be at most the form at the nodes with
`wu a < 0`. Then

`∫ |F|² ≤ 4π κ³ ∑_{a < 2N} nodeUpper (wu a) (σ² 2^r₀) e (flo a) (fhi a)`,

with the radius `e = 3 (2 ε cap/σ + 2 ε² + η (cap/σ)²)`. The rule in `β` is exact; each node
integral is nonnegative and within `e` of the form over `σ² 2^r₀`. -/
theorem integral_norm_sq_le_sum_nodeUpper (Mo : OperatorKernel) {u : ℕ → ℤ} {r₀ : ℕ} {η : ℝ}
    (hW : 0 < Mo.W) (hm : Mo.MomentSpec u r₀ η) {κ : ℝ} {eπ : Fin 3 → Bool} {F : ℝ^3 → ℝ^3}
    {p : Fin 3 → TrigPoly2 Mβ Mθ ℝ} (hF : IsTableField κ velocityParityθ₀ eπ F p) (hκ : 0 < κ)
    {N : ℕ} (hN : Mβ + Mβ < N) {T : ℕ} (hT : Mθ ≤ T) (hTT : T + T ≤ Mo.Tm) {X : ℕ → ℕ → ℤ}
    {σ ε : ℝ} (hσ : 0 < σ) {r : Fin 3 → ℕ} {cap : ℕ}
    (hX : ∀ a < 2 * N,
      VelocityRowsNear Mo.W T σ r cap (fun k ↦ X a k) p (a * Real.pi / N) ε)
    (hfit : (cap : ℤ) * cap * 2 ^ r₀ < 2 ^ (Mo.W - 1)) {wu : ℕ → ℝ}
    (hw : ∀ a < 2 * N, quarterPeriodWeight N a ≤ wu a) {flo fhi : ℕ → ℤ}
    (hf : ∀ a < 2 * N, (wu a < 0 → flo a ≤ pairForm Mo T T (X a) (X a)) ∧
      pairForm Mo T T (X a) (X a) ≤ fhi a) :
    ∫ x, ‖F x‖ ^ 2 ≤ 4 * Real.pi * κ ^ 3 * ∑ a ∈ range (2 * N),
      nodeUpper (wu a) (σ * σ * 2 ^ r₀)
        (3 * (ε * (cap / σ) + cap / σ * ε + 2 * (ε * ε) + η * (cap / σ * (cap / σ))))
        (flo a) (fhi a) := by
  have hD : (0 : ℝ) < σ * σ * 2 ^ r₀ := mul_pos (mul_pos hσ hσ) (by positivity)
  -- the exact rule in `β`, as a sum over a range
  have hrule : ∫ x, ‖F x‖ ^ 2 = 4 * Real.pi * κ ^ 3 * ∑ a ∈ range (2 * N),
      quarterPeriodWeight N a * ∫ θ in (0 : ℝ)..Real.pi / 2,
        (∑ k, (p k).eval (a * Real.pi / N) θ * (p k).eval (a * Real.pi / N) θ) * Real.sin θ := by
    have h := hF.integral_inner_eq_sum_integral hF hκ hN
    simp only [real_inner_self_eq_norm_sq] at h
    rw [h]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun a ↦ quarterPeriodWeight N a *
      ∫ θ in (0 : ℝ)..Real.pi / 2,
        (∑ k, (p k).eval (a * Real.pi / N) θ * (p k).eval (a * Real.pi / N) θ) * Real.sin θ)
      (2 * N)
  rw [hrule]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a ha ↦ ?_) (by positivity)
  have ha' := mem_range.mp ha
  -- the node integral is nonnegative
  have hI0 : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi / 2,
      (∑ k, (p k).eval (a * Real.pi / N) θ * (p k).eval (a * Real.pi / N) θ) * Real.sin θ :=
    intervalIntegral.integral_nonneg (by positivity) fun θ hθ ↦
      mul_nonneg (sum_nonneg fun k _ ↦ mul_self_nonneg _)
        (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos])))
  -- it is within the radius of the form
  have hnode := abs_le.mp (abs_integral_sum_mul_sin_sub_pairForm_le Mo hW hm hF.parityθ₀
    hF.parityθ₀ (fun k ↦ ⟨eπ k, hF.parityθπ k, hF.parityθπ k⟩) hT hT hTT (a * Real.pi / N) hσ hσ
    (hX a ha') (hX a ha') (fun k ↦ by omega) hfit)
  obtain ⟨hlo, hhi⟩ := hf a ha'
  have hlo' : wu a < 0 → ((flo a : ℤ) : ℝ) / (σ * σ * 2 ^ r₀) ≤
      (pairForm Mo T T (X a) (X a) : ℝ) / (σ * σ * 2 ^ r₀) :=
    fun h ↦ div_le_div_of_nonneg_right (by exact_mod_cast hlo h) hD.le
  have hhi' : (pairForm Mo T T (X a) (X a) : ℝ) / (σ * σ * 2 ^ r₀) ≤
      ((fhi a : ℤ) : ℝ) / (σ * σ * 2 ^ r₀) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hhi) hD.le
  exact mul_le_nodeUpper (hw a ha') hI0 (fun h ↦ by linarith [hnode.1, hlo' h])
    (by linarith [hnode.2])

/-! ### The sum of the upper terms as an integer sum -/

/-- **The integer of the upper term of a node.** For the integer `U` of an upper end of the
weight, a natural number `E` (the radius in units of the scale) and the integers `flo`, `fhi`
around the form: `U (fhi + E)` if `0 ≤ U`, and `U max(flo - E, 0)` otherwise. -/
def nodeUpperInt (U : ℤ) (E : ℕ) (flo fhi : ℤ) : ℤ :=
  cond (decide (0 ≤ U)) (Int.mul U (Int.add fhi E)) (Int.mul U (Int.toNat (Int.sub flo E)))

/-- The upper term of a node at the weight `U / Dw` and the radius `E / D` is the integer
`nodeUpperInt U E flo fhi` over `Dw D`, for all integers and all positive `Dw`, `D`. -/
theorem nodeUpper_div_eq {Dw D : ℝ} (hDw : 0 < Dw) (hD : 0 < D) (U : ℤ) (E : ℕ)
    (flo fhi : ℤ) :
    nodeUpper (U / Dw) D (E / D) flo fhi = (nodeUpperInt U E flo fhi : ℤ) / (Dw * D) := by
  unfold nodeUpper nodeUpperInt
  by_cases hU : 0 ≤ U
  · have h : (0 : ℝ) ≤ U / Dw := div_nonneg (by exact_mod_cast hU) hDw.le
    rw [ite_eq_left h, decide_eq_true hU, Bool.cond_true]
    change _ = ((U * (fhi + (E : ℤ)) : ℤ) : ℝ) / (Dw * D)
    push_cast
    field_simp
  · have h : ¬ (0 : ℝ) ≤ U / Dw := by
      rw [not_le]
      exact div_neg_of_neg_of_pos (by exact_mod_cast not_le.mp hU) hDw
    rw [ite_eq_right h, decide_eq_false hU, Bool.cond_false]
    change _ = ((U * ((Int.toNat (flo - (E : ℤ)) : ℕ) : ℤ) : ℤ) : ℝ) / (Dw * D)
    rw [Int.toNat_eq_max]
    have e : max ((flo : ℝ) / D - E / D) 0 = ((max (flo - (E : ℤ)) 0 : ℤ) : ℝ) / D := by
      rw [← sub_div, ← zero_div D, max_div_div_right hD.le]
      push_cast
      rfl
    rw [e]
    push_cast
    field_simp

/-- **The sum of the upper terms is at most an integer sum over the two scales.** For weights
`U a / Dw` with integers `U a` and `Dw > 0`, a scale `D > 0`, a radius `e ≤ E / D` with `E`
natural, and any integers `flo a`, `fhi a`: if the integer sum of `nodeUpperInt` over `a < n`
is at most `B`, the sum of the upper terms is at most `B / (Dw D)`. The integer sum is a
program that a kernel evaluates. -/
theorem sum_nodeUpper_le_div {n : ℕ} {U : ℕ → ℤ} {Dw D e : ℝ} (hDw : 0 < Dw) (hD : 0 < D)
    {E : ℕ} (he : e ≤ E / D) (flo fhi : ℕ → ℤ) {B : ℤ}
    (hB : zSum n (fun a ↦ nodeUpperInt (U a) E (flo a) (fhi a)) ≤ B) :
    ∑ a ∈ range n, nodeUpper (U a / Dw) D e (flo a) (fhi a) ≤ B / (Dw * D) := by
  calc ∑ a ∈ range n, nodeUpper (U a / Dw) D e (flo a) (fhi a)
      ≤ ∑ a ∈ range n, ((nodeUpperInt (U a) E (flo a) (fhi a) : ℤ) : ℝ) / (Dw * D) :=
        sum_le_sum fun a _ ↦ (nodeUpper_mono_radius _ _ he _ _).trans
          (nodeUpper_div_eq hDw hD _ _ _ _).le
    _ = ((zSum n (fun a ↦ nodeUpperInt (U a) E (flo a) (fhi a)) : ℤ) : ℝ) / (Dw * D) := by
        rw [zSum_eq, ← sum_div]
        push_cast
        rfl
    _ ≤ B / (Dw * D) := div_le_div_of_nonneg_right (by exact_mod_cast hB) (mul_pos hDw hD).le

end NavierStokes.Nonuniqueness.Exact.AuxSolve

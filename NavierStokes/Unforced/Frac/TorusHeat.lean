/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusBasic
public import NavierStokes.Unforced.Torus.Basic
public import PDE.Analysis.Complex.Definitions

/-!
# The fractional heat flow on the space of the torus exists and is a contraction semigroup

## Motivation

The heat flow `fracTorusHeat α t` on the space `V` of the torus is defined by choice: some
bounded operator that multiplies the Fourier coefficient at `k` by
`exp(-(2π|k|)^(2α) max(t, 0))` if one exists, and zero otherwise. Does one exist, and which
laws does it satisfy? This module proves the laws, the proposition `FracTorusHeatAlgebra`.
It serves the analogue with fractional dissipation of the setting of the torus chain
(question `unforced`).

## The idea

The factor is positive and at most one, so multiplication by it is a bounded operator of
norm at most one on square summable sequences. The factor is real and even in `k`, so the
operator keeps the two conditions that define `V` inside the sequence space: the symmetry
`a(-k) = conj a(k)` and `k·a(k) = 0`. This gives an explicit operator with the specified
coefficients, and the chosen operator equals it, since an element of `V` is determined by
its coefficients. The laws follow from those of the factor: it is one at `t = 0`, it
multiplies under addition of nonnegative times, it depends on `t` only through `max(t, 0)`,
and it is continuous in `t`; strong continuity of the operator follows.

## Main results

* **all** `Breakdown.Periodic.fracTorusHeatAlgebra`: for every `α` the proposition
  `FracTorusHeatAlgebra α` holds: the coefficient formula, `G(0) = 1`,
  `G(s + t) = G(s) G(t)` for `s, t ≥ 0`, `‖G(t)‖ ≤ 1`, `G(t) = G(max(t, 0))`, and continuity
  of `t ↦ G(t) x` for every `x`.
* **construction** `Breakdown.Periodic.FracTorusHeatInternal.op`: the multiplication by the
  factor as a bounded operator on `V`.
* **all** `Breakdown.Periodic.FracTorusHeatInternal.op_spec`,
  `Breakdown.Periodic.FracTorusHeatInternal.heat_eq`: this operator satisfies
  `FracTorusHeatSpec α t`, and `fracTorusHeat α t` equals it.
* **all** `Breakdown.Periodic.FracTorusHeatInternal.op_continuous`: `t ↦ op α t x` is
  continuous.
* **general lemma** `Breakdown.Periodic.fracLatticeFactor_add` (in
  `NavierStokes.Unforced.Frac.StTorusBasic`), `Breakdown.Periodic.factor_le_one` (in
  `NavierStokes.Unforced.Frac.StTorusBasic`), `Breakdown.Periodic.factor_neg` (in
  `NavierStokes.Unforced.Frac.StTorusBasic`): the factor multiplies under addition of nonnegative
  times, is at most one and is even in `k`.
* and 9 further lemmas on the factor and on the subspace, and one further theorem.

## Relations

The definitions and the statement are in `NavierStokes.Unforced.Frac.StTorusBasic`; the
space `V` and the multiplication of sequences are those of
`NavierStokes.Unforced.Torus.Basic`. The theorem is used by
`NavierStokes.Unforced.Frac.StTorusStep` (the frame of a step),
`NavierStokes.Unforced.Frac.TorusExports`, `NavierStokes.Unforced.Frac.TorusBlowupExports` and
the comparison modules.

## What stays open

Nothing: the laws hold for every real `α`, without hypotheses.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace Breakdown.Periodic

namespace FracTorusHeatInternal

theorem abs_factor_le (α t : ℝ) (k : Lattice) : |fracLatticeFactor α t k| ≤ 1 := by
  rw [abs_of_pos (factor_pos α t k)]
  exact factor_le_one α t k

theorem factor_zero (α : ℝ) (k : Lattice) : fracLatticeFactor α 0 k = 1 := by
  simp [fracLatticeFactor]

theorem factor_max (α t : ℝ) (k : Lattice) :
    fracLatticeFactor α (max t 0) k = fracLatticeFactor α t k := by
  simp only [fracLatticeFactor, max_eq_left (le_max_right t 0)]

theorem mem (α t : ℝ) (a : V) :
    mulSeq (fracLatticeFactor α t) zero_le_one (abs_factor_le α t) (a : Seq) ∈ fieldSpace := by
  have ha2 : (∀ k i, ((a : Seq) (-k)) i = starRingEnd ℂ (((a : Seq) k) i)) ∧
      ∀ k, divPairing k ((a : Seq) k) = 0 := a.2
  obtain ⟨ha, ha'⟩ := ha2
  refine ⟨fun k i => ?_, fun k => ?_⟩
  · show (fracLatticeFactor α t (-k) • (a : Seq) (-k)) i =
      starRingEnd ℂ ((fracLatticeFactor α t k • (a : Seq) k) i)
    rw [factor_neg, PiLp.smul_apply, PiLp.smul_apply, ha k i]
    simp [Complex.real_smul]
  · show divPairing k (fracLatticeFactor α t k • (a : Seq) k) = 0
    rw [Breakdown.Periodic.divPairing_smul, ha' k, mul_zero]

def op (α t : ℝ) : V →L[ℝ] V :=
  ((mulSeq (fracLatticeFactor α t) zero_le_one (abs_factor_le α t)).comp
    fieldSpace.subtypeL).codRestrict fieldSpace (mem α t)

theorem op_apply (α t : ℝ) (x : V) (k : Lattice) :
    ((op α t x : V) : Seq) k = fracLatticeFactor α t k • (x : Seq) k := rfl

theorem op_spec (α t : ℝ) : FracTorusHeatSpec α t (op α t) := by
  intro u k
  rw [coeff, coeff, op_apply]
  exact smul_comm _ _ _

theorem heat_eq (α t : ℝ) : fracTorusHeat α t = op α t := by
  have h : ∃ H, FracTorusHeatSpec α t H := ⟨op α t, op_spec α t⟩
  unfold fracTorusHeat
  rw [dite_eq_left h]
  refine ContinuousLinearMap.ext fun x => coeff_injective fun k => ?_
  rw [h.choose_spec x k, op_spec α t x k]

theorem op_continuous (α : ℝ) (x : V) : Continuous fun t => op α t x := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_subtype_rng]
  apply Internal.tendsto_seq (b := fun k => ‖(x : Seq) k‖) (Internal.summable_sq _)
  · intro k
    simp only [op_apply]
    exact ((continuous_factor α k).tendsto t₀).smul_const _
  · refine Eventually.of_forall fun t k => ?_
    rw [op_apply, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using abs_factor_le α t k)

end FracTorusHeatInternal

open FracTorusHeatInternal

theorem fracTorusHeatAlgebra (α : ℝ) : FracTorusHeatAlgebra α := by
  refine ⟨fun t u k => ?_, ?_, fun s t hs ht => ?_, fun t => ?_, fun t => ?_, fun x => ?_⟩
  · rw [heat_eq]
    exact op_spec α t u k
  · rw [heat_eq]
    ext1 x
    apply Subtype.ext
    apply lp.ext
    funext k
    rw [op_apply, factor_zero, one_smul]
    rfl
  · rw [heat_eq, heat_eq, heat_eq]
    ext1 x
    apply Subtype.ext
    apply lp.ext
    funext k
    rw [ContinuousLinearMap.comp_apply, op_apply, op_apply, op_apply, smul_smul, fracLatticeFactor_add α hs ht]
  · rw [heat_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    show ‖((op α t x : V) : Seq)‖ ≤ ‖(x : Seq)‖
    apply Internal.norm_le_of_le
    intro k
    rw [op_apply, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using abs_factor_le α t k)
  · rw [heat_eq, heat_eq]
    ext1 x
    apply Subtype.ext
    apply lp.ext
    funext k
    rw [op_apply, op_apply, factor_max]
  · have e : (fun t => fracTorusHeat α t x) = fun t => op α t x := funext fun t => by rw [heat_eq]
    rw [e]
    exact op_continuous α x

end Breakdown.Periodic

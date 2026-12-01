/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Transfer.StatementsLocal
public import PDE.Analysis.LinearAlgebra.LinearMap

/-!
# Small data give a mild solution on a unit time interval

## Motivation

The lower bound for the norm of an orbit compares the orbit with the solution from a small
initial value. Does every small initial value have a mild solution on `[0, 1]` that stays
small? (question `unforced`) The module proves this for every frame, for the transfer
theorem.

## The idea

On the space of pieces on `[0, 1]` the mild equation is `v = y + B(v, v)`, where `y` is the
free evolution of the initial value `x` and `B` is the bilinear Duhamel term. The free
evolution has norm at most `‖x‖` and `‖B‖ ≤ 4 CK`. If `8 ‖B‖ ‖y‖ ≤ 1`, the map
`v ↦ y + B(v, v)` sends the ball of radius `2 ‖y‖` into itself and is a contraction there, so
it has a fixed point. The fixed point is a mild solution from `x`.

## Main results

* **all** `Breakdown.smallData_of`: if `VarConstIntegralStatement` and
  `PieceOperatorStatement` hold, then `SmallDataStatement` holds: for every frame there is
  `c > 0` such that every `x` with `‖x‖ ≤ c` has a mild solution `u` on `[0, 1]` with
  `u 0 = x` and `‖u t‖ ≤ 2 ‖x‖` for `0 ≤ t ≤ 1`.

## Relations

The statements are defined in `NavierStokes.Unforced.Transfer.StatementsLocal`.
`NavierStokes.Unforced.Transfer.Exports` closes the hypotheses in `Breakdown.mildSmallData`,
which `Breakdown.orbitNorm_of` uses through `Breakdown.orbitNorm`.

The module uses the shared lemmas `PDE.Analysis.exists_eq_add_bilin_self_of_small`,
`PDE.Analysis.bilin_apply_self_sub_apply_self` and `PDE.Analysis.norm_bilin_self_sub_self_le_mul` of
`PDE.Analysis.LinearAlgebra.LinearMap`.

## What stays open

Nothing beyond the two hypotheses, which the folder proves.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- If `VarConstIntegralStatement` and `PieceOperatorStatement` hold, then `SmallDataStatement`
holds. That is: for every frame (`HeatBilinear`) on a Banach space there is `c > 0` such that every
`x` with `‖x‖ ≤ c` has a mild solution `u` on `[0, 1]` with `u 0 = x` and `‖u t‖ ≤ 2 ‖x‖` for
`0 ≤ t ≤ 1`. -/
theorem smallData_of (h1 : VarConstIntegralStatement) (h2 : PieceOperatorStatement) :
    SmallDataStatement := by
  intro X _ _ _ H
  obtain ⟨hB, -, hΓ, hΓn⟩ := h2 X H 1 one_pos
  set B := H.pieceBil 1 with hBdef
  set Γ := H.pieceFree 1 with hΓdef
  have hBn := norm_nonneg B
  refine ⟨1 / (8 * (‖B‖ + 1)), by positivity, ?_⟩
  intro x hx
  have hx' : ‖x‖ * (8 * (‖B‖ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hx
  have hx0 := norm_nonneg x
  have hy : ‖Γ x‖ ≤ ‖x‖ := (Γ.le_opNorm x).trans (by nlinarith)
  have h8 : 8 * ‖B‖ * ‖Γ x‖ ≤ 1 := by nlinarith [norm_nonneg (Γ x)]
  obtain ⟨v, hv, hfix⟩ := exists_eq_add_bilin_self_of_small B (Γ x) h8
  have hpt : ∀ t : Icc (0 : ℝ) 1, v t = H.G t x +
      ∫ s in (0 : ℝ)..t, H.K (t - s) (extendPiece v s) (extendPiece v s) := by
    intro t
    have := DFunLike.congr_fun hfix t
    rw [ContinuousMap.add_apply, hΓ, hB] at this
    exact this
  have hu : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), extendPiece v t = v ⟨t, ht⟩ := by
    intro t ht
    rw [extendPiece, dite_eq_left zero_le_one, Set.IccExtend_of_mem]
  have hcont : ContinuousOn (extendPiece v) (Icc (0 : ℝ) 1) := by
    have he : extendPiece v = Set.IccExtend (zero_le_one' ℝ) v := by
      funext t
      exact dite_eq_left _
    have : Continuous (extendPiece v) := by
      rw [he]
      exact continuous_IccExtend_iff.2 v.continuous
    exact this.continuousOn
  have hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖extendPiece v s‖ ≤ ‖v‖ := by
    intro s hs
    rw [hu s hs]
    exact v.norm_coe_le_norm _
  have hint := (h1 X H (extendPiece v) (extendPiece v) 0 1 ‖v‖ ‖v‖ zero_le_one hcont hcont
    hbd hbd).1
  have hu0 : extendPiece v 0 = x := by
    rw [hu 0 ⟨le_rfl, zero_le_one⟩, hpt]
    simp [H.G_zero]
  refine ⟨extendPiece v, hu0, ⟨hcont, fun t ht => ⟨hint t ht, ?_⟩⟩, ?_⟩
  · rw [hu t ht, hpt ⟨t, ht⟩, hu0, sub_zero]
  · intro t ht
    calc ‖extendPiece v t‖ ≤ ‖v‖ := hbd t ht
      _ ≤ 2 * ‖Γ x‖ := hv
      _ ≤ 2 * ‖x‖ := by linarith

end Breakdown

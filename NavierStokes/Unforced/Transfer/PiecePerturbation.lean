/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Transfer.StatementsLocal

/-!
# A solution of the perturbation equation on a piece gives a mild solution

## Motivation

The fixed point argument produces a perturbation `v` of a piece of the orbit as a solution of
an equation in the space of pieces. Is the sum of the piece and `v` a mild solution of the
original equation on the step? (question `unforced`) The module proves it, for the transfer
theorem.

## The idea

Let `ub` be a mild solution on `[0, T]` and let `v` satisfy
`v = pieceFree x + 2 pieceBil (ub, v) + pieceBil (v, v)`. At time zero the two Duhamel terms
vanish and the free term is `x`, so `v 0 = x`. Adding the Duhamel formula of `ub` and using
that the kernel is bilinear and symmetric gives the Duhamel formula of `ub + v` with the
initial value `ub 0 + x`. Integrability and continuity come from the estimate of the Duhamel
integral.

## Main results

* **all** `Breakdown.piecePerturbation_of`: if `VarConstIntegralStatement` and
  `PieceOperatorStatement` hold, then `PiecePerturbationStatement` holds: for every frame,
  every `0 < T ≤ 1`, every piece `ub` that is a mild solution on `[0, T]` and every piece `v`
  with the equation above, `v 0 = x` and `ub + v` is a mild solution on `[0, T]`.

And four further lemmas on the extension of a piece to the real line.

## Relations

The statements are defined in `NavierStokes.Unforced.Transfer.StatementsLocal`.
`NavierStokes.Unforced.Transfer.Exports` closes the hypotheses, and
`Breakdown.transferHolds_of` applies the result to every step.

## What stays open

Nothing beyond the two hypotheses, which the folder proves.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

namespace PiecePerturbationInternal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem extendPiece_eq {T : ℝ} (hT : 0 ≤ T) (f : Piece X T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    extendPiece f t = f ⟨t, ht⟩ := by
  unfold extendPiece
  rw [dite_eq_left hT, Set.IccExtend_of_mem hT f ht]

theorem extendPiece_add {T : ℝ} (f g : Piece X T) :
    extendPiece (f + g) = extendPiece f + extendPiece g := by
  funext t
  unfold extendPiece
  by_cases hT : 0 ≤ T
  · simp only [dite_eq_left hT, Pi.add_apply, Set.IccExtend_apply, ContinuousMap.add_apply]
  · simp only [dite_eq_right hT, Pi.add_apply, add_zero]

end PiecePerturbationInternal

open PiecePerturbationInternal in
/-- If `VarConstIntegralStatement` and `PieceOperatorStatement` hold, a piece that solves the
perturbation equation around a mild solution gives a mild solution. Precisely
(`PiecePerturbationStatement`), for a frame `H`, `0 < T ≤ 1`, a piece `ub` that is a mild solution
on `[0, T]` and a piece `v` with `v = H.pieceFree T x + 2 • H.pieceBil T ub v + H.pieceBil T v v`,
`extendPiece v 0 = x` and `ub + v` is a mild solution on `[0, T]`. -/
theorem piecePerturbation_of (h1 : VarConstIntegralStatement) (h2 : PieceOperatorStatement) :
    PiecePerturbationStatement := by
  intro X _ _ _ H T ub v x hT _ hub hv
  obtain ⟨hB, -, hF, -⟩ := h2 X H T hT
  have hT0 : 0 ≤ T := hT.le
  have hvt : ∀ t : Icc (0 : ℝ) T, v t = H.G t x +
      (2 : ℝ) • (∫ s in (0 : ℝ)..t, H.K (t - s) (extendPiece ub s) (extendPiece v s)) +
      ∫ s in (0 : ℝ)..t, H.K (t - s) (extendPiece v s) (extendPiece v s) := by
    intro t
    conv_lhs => rw [hv]
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, hF, hB, hB]
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT0⟩
  have hv0 : extendPiece v 0 = x := by
    rw [extendPiece_eq hT0 v h0mem, hvt]
    simp [H.G_zero]
  refine ⟨hv0, ?_⟩
  rw [extendPiece_add]
  have cU : ContinuousOn (extendPiece ub) (Icc 0 T) := (continuous_extendPiece ub).continuousOn
  have cV : ContinuousOn (extendPiece v) (Icc 0 T) := (continuous_extendPiece v).continuousOn
  have bU : ∀ s ∈ Icc (0 : ℝ) T, ‖extendPiece ub s‖ ≤ ‖ub‖ :=
    fun s _ => norm_extendPiece_le ub s
  have bV : ∀ s ∈ Icc (0 : ℝ) T, ‖extendPiece v s‖ ≤ ‖v‖ :=
    fun s _ => norm_extendPiece_le v s
  have iUU := (h1 X H _ _ 0 T _ _ hT0 cU cU bU bU).1
  have iUV := (h1 X H _ _ 0 T _ _ hT0 cU cV bU bV).1
  have iVV := (h1 X H _ _ 0 T _ _ hT0 cV cV bV bV).1
  refine ⟨cU.add cV, fun t ht => ?_⟩
  have hsplit : (fun s => H.K (t - s) ((extendPiece ub + extendPiece v) s)
      ((extendPiece ub + extendPiece v) s)) = fun s =>
      H.K (t - s) (extendPiece ub s) (extendPiece ub s) +
        H.K (t - s) (extendPiece ub s) (extendPiece v s) +
        H.K (t - s) (extendPiece ub s) (extendPiece v s) +
        H.K (t - s) (extendPiece v s) (extendPiece v s) := by
    funext s
    simp only [Pi.add_apply, map_add, add_apply]
    rw [H.K_symm (t - s) (extendPiece v s) (extendPiece ub s)]
    abel
  have hint : IntervalIntegrable (fun s => H.K (t - s) ((extendPiece ub + extendPiece v) s)
      ((extendPiece ub + extendPiece v) s)) volume 0 t := by
    rw [hsplit]
    exact (((iUU t ht).add (iUV t ht)).add (iUV t ht)).add (iVV t ht)
  refine ⟨hint, ?_⟩
  rw [hsplit, intervalIntegral.integral_add (((iUU t ht).add (iUV t ht)).add (iUV t ht)) (iVV t ht),
    intervalIntegral.integral_add ((iUU t ht).add (iUV t ht)) (iUV t ht),
    intervalIntegral.integral_add (iUU t ht) (iUV t ht)]
  have hU := ((hub.2 t ht).2)
  have hV := hvt ⟨t, ht⟩
  rw [← extendPiece_eq hT0 v ht] at hV
  simp only [Pi.add_apply, sub_zero, map_add, hv0] at hU ⊢
  rw [hU, hV]
  simp only [two_smul]
  abel

end Breakdown

/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Transfer.StatementsDefs

/-!
# Operators on bounded sequences and on pieces, defined by their action

Five operators on bounded sequences and pieces are defined by their action: a diagonal operator, a
weighted shift, a seed, a composition and a convolution in time, each chosen as some bounded
operator with that action, or zero if there is none. The central one is
`Breakdown.Periodic.pieceConv`, with the action `ζ ↦ (s ↦ ∫₀ˢ w(σ) Λ(s - σ) ζ(σ) dσ)`. Three
propositions, `SeqOpSpec`, `PieceCompSpec` and `PieceConvSpec`, say when the operators have their
action and bound their norms. `NavierStokes.Unforced.Torus.SeqOps` proves them, and
`NavierStokes.Unforced.Torus.InverseDefs` builds the linearized operators from the definitions.

## Motivation

The linearized problem of the torus chain (question `unforced`) is written with operators on
bounded sequences of pieces: diagonal operators, a shift, a seed, compositions and
convolutions in time. This module defines them and states what has to be proved about each.
The definitions are shared by the whole-space side and the torus side.

## The idea

Five operators are defined by a description of their action: a diagonal operator on bounded
sequences (`seqOp`), a weighted shift (`seqShift`), a seed that fills the first entry
(`seqSeed`), the composition of a piece with a fixed operator (`pieceComp`), and a convolution
in time with an operator-valued kernel and a scalar weight (`pieceConv`). Each definition
takes some bounded operator with the described action if one exists, and zero otherwise.
Three specifications say when the operator has the action, and bound its norm: for uniformly
bounded entries (`SeqOpSpec`), for every bounded operator (`PieceCompSpec`), and on a step of
length at most one for kernels with `‖Λ(τ)‖ ≤ C τ^(-3/4)` that are strongly continuous on
`(0, ∞)` (`PieceConvSpec`).

## Main results

Apart from the basic lemmas of its last section, the module has only definitions: five operators and
three propositions.

* **definition** `Breakdown.Periodic.seqOp`: the operator `(gₙ) ↦ (Aₙ gₙ)` on bounded
  sequences.
* **definition** `Breakdown.Periodic.seqShift`: the operator with the entries `0` at `n = 0`
  and `Aₙ₋₁ gₙ₋₁` at `n > 0`.
* **definition** `Breakdown.Periodic.seqSeed`: the operator `e ↦ (A e, 0, 0, …)`.
* **definition** `Breakdown.Periodic.pieceComp`: the operator `f ↦ A ∘ f` on pieces.
* **definition** `Breakdown.Periodic.pieceConv`: the operator
  `ζ ↦ (s ↦ ∫₀ˢ w(σ) Λ(s - σ) ζ(σ) dσ)` on pieces.
* **definition** `Breakdown.Periodic.SeqOpSpec`: if `‖Aₙ‖ ≤ C` for all `n`, then `seqOp A`
  and `seqShift A` have the stated action and norm at most `C`; `seqSeed A` has the stated
  action and norm at most `‖A‖`.
* **definition** `Breakdown.Periodic.PieceCompSpec`: for `L ≥ 0`, `pieceComp L A` has the
  stated action and norm at most `‖A‖`.
* **definition** `Breakdown.Periodic.PieceConvSpec`: for `0 < L ≤ 1` and a kernel as above,
  `pieceConv L Λ w` has the stated action and norm at most `4 C L^(1/4) ‖w‖`.
* **general lemma** `Breakdown.Periodic.seqOp_comp`, in the last section of the file: basic facts
  that several modules use. Each has its own docstring.

## Relations

The pieces are `Breakdown.Piece` of `NavierStokes.Unforced.Transfer.StatementsDefs`.
`NavierStokes.Unforced.Torus.SeqOps` proves the three specifications, and
`NavierStokes.Unforced.Torus.InverseDefs` builds the linearized operators from these
definitions. The fractional analogue reuses them (`NavierStokes.Unforced.Frac.StTorusInverse`
and others).

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here: the rest is definitions and
statements. -/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

variable {E Z X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

open Classical in
/-- The diagonal operator `(gₙ) ↦ (Aₙ gₙ)` on bounded sequences, if a bounded operator with this
action exists, and zero otherwise. -/
def seqOp (A : ℕ → E →L[ℝ] X) : lp (fun _ : ℕ => E) ∞ →L[ℝ] lp (fun _ : ℕ => X) ∞ :=
  if h : ∃ T : lp (fun _ : ℕ => E) ∞ →L[ℝ] lp (fun _ : ℕ => X) ∞, ∀ g n, T g n = A n (g n)
  then h.choose else 0

open Classical in
/-- The weighted shift on bounded sequences: the image of `(gₙ)` has the entries `0` at `n = 0` and
`Aₙ₋₁ gₙ₋₁` at `n > 0`. It is some bounded operator with this action if one exists, and zero
otherwise. -/
def seqShift (A : ℕ → X →L[ℝ] X) : lp (fun _ : ℕ => X) ∞ →L[ℝ] lp (fun _ : ℕ => X) ∞ :=
  if h : ∃ T : lp (fun _ : ℕ => X) ∞ →L[ℝ] lp (fun _ : ℕ => X) ∞,
      ∀ g n, T g n = if n = 0 then 0 else A (n - 1) (g (n - 1))
  then h.choose else 0

open Classical in
/-- The seed operator `e ↦ (A e, 0, 0, …)` into bounded sequences, if a bounded operator with this
action exists, and zero otherwise. -/
def seqSeed (A : E →L[ℝ] X) : E →L[ℝ] lp (fun _ : ℕ => X) ∞ :=
  if h : ∃ T : E →L[ℝ] lp (fun _ : ℕ => X) ∞, ∀ e n, T e n = if n = 0 then A e else 0
  then h.choose else 0

open Classical in
/-- The operator `f ↦ A ∘ f` on pieces, the continuous functions on `[0, L]`, if a bounded operator
with this action exists, and zero otherwise. -/
def pieceComp (L : ℝ) (A : E →L[ℝ] X) : Piece E L →L[ℝ] Piece X L :=
  if h : ∃ T : Piece E L →L[ℝ] Piece X L, ∀ f s, T f s = A (f s) then h.choose else 0

open Classical in
/-- The convolution in time `ζ ↦ (s ↦ ∫₀ˢ w(σ) Λ(s - σ) ζ(σ) dσ)` on pieces, the continuous
functions on `[0, L]`. It is some bounded operator with this action if one exists, and zero
otherwise. -/
def pieceConv (L : ℝ) (Λ : ℝ → Z →L[ℝ] X) (w : C(Icc (0 : ℝ) L, ℝ)) : Piece Z L →L[ℝ] Piece X L :=
  if h : ∃ T : Piece Z L →L[ℝ] Piece X L, ∀ ζ (s : Icc (0 : ℝ) L),
      T ζ s = ∫ σ in (0 : ℝ)..s, (extendPiece w σ) • Λ (s - σ) (extendPiece ζ σ)
  then h.choose else 0

/-- The proposition that `seqOp`, `seqShift` and `seqSeed` have the action of their definitions,
with bounds on their norms. If `C ≥ 0` and `‖A n‖ ≤ C` for all `n`, then `seqOp A g n = A n (g n)`
and `‖seqOp A‖ ≤ C`, and for `‖B n‖ ≤ C` the entry of `seqShift B g` is `0` at `n = 0` and
`B (n - 1) (g (n - 1))` at `n > 0`, with `‖seqShift B‖ ≤ C`. The entry of `seqSeed A₀ e` is `A₀ e`
at `n = 0` and `0` at `n > 0`, with `‖seqSeed A₀‖ ≤ ‖A₀‖`. -/
def SeqOpSpec : Prop :=
  ∀ (E X : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (A : ℕ → E →L[ℝ] X) (C : ℝ),
    (∀ n, ‖A n‖ ≤ C) → 0 ≤ C →
      (∀ g n, seqOp A g n = A n (g n)) ∧ ‖seqOp A‖ ≤ C ∧
      (∀ (B : ℕ → X →L[ℝ] X), (∀ n, ‖B n‖ ≤ C) →
        (∀ g n, seqShift B g n = if n = 0 then 0 else B (n - 1) (g (n - 1))) ∧ ‖seqShift B‖ ≤ C) ∧
      (∀ A₀ : E →L[ℝ] X, (∀ e n, seqSeed A₀ e n = if n = 0 then A₀ e else 0) ∧ ‖seqSeed A₀‖ ≤ ‖A₀‖)

/-- The proposition that for `L ≥ 0`, `pieceComp L A f s = A (f s)` for all `f` and `s`, and
`‖pieceComp L A‖ ≤ ‖A‖`. -/
def PieceCompSpec : Prop :=
  ∀ (E X : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (L : ℝ) (A : E →L[ℝ] X),
      0 ≤ L → (∀ f s, pieceComp L A f s = A (f s)) ∧ ‖pieceComp L A‖ ≤ ‖A‖

/-- The proposition that `pieceConv L Λ w` has the action of its definition and norm at most
`4 C L^(1/4) ‖w‖`. The action is `pieceConv L Λ w ζ s = ∫₀ˢ w(σ) Λ(s - σ) ζ(σ) dσ`. It is stated for
`0 < L ≤ 1`, `C ≥ 0` and a kernel `Λ` with `‖Λ τ‖ ≤ C τ^(-3/4)` for `0 < τ ≤ 1` and `τ ↦ Λ τ ζ`
continuous on `(0, ∞)` for every `ζ`. -/
def PieceConvSpec : Prop :=
  ∀ (Z X : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (L : ℝ) (Λ : ℝ → Z →L[ℝ] X) (w : C(Icc (0 : ℝ) L, ℝ)) (C : ℝ), 0 < L → L ≤ 1 → 0 ≤ C →
    (∀ τ, 0 < τ → τ ≤ 1 → ‖Λ τ‖ ≤ C * τ ^ (-(3 / 4 : ℝ))) →
    (∀ ζ, ContinuousOn (fun τ => Λ τ ζ) (Ioi 0)) →
      (∀ ζ (s : Icc (0 : ℝ) L),
        pieceConv L Λ w ζ s = ∫ σ in (0 : ℝ)..s, (extendPiece w σ) • Λ (s - σ) (extendPiece ζ σ)) ∧
      ‖pieceConv L Λ w‖ ≤ 4 * C * L ^ (1 / 4 : ℝ) * ‖w‖

end Breakdown.Periodic

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Periodic

open MeasureTheory Set Real in
open scoped ENNReal ContDiff in
/-- Assume `SeqOpSpec`, and let `A n : Y →L[ℝ] X` and `B n : E →L[ℝ] Y` be bounded operators
between Banach spaces with `‖A n‖ ≤ CA` and `‖B n‖ ≤ CB` for all `n`, where `0 ≤ CA` and
`0 ≤ CB`. Then `(seqOp A).comp (seqOp B) = seqOp fun n => (A n).comp (B n)`. By the
specification the three operators act entry by entry on bounded sequences. -/
theorem seqOp_comp (hS : SeqOpSpec) {E Y X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (A : ℕ → Y →L[ℝ] X) (B : ℕ → E →L[ℝ] Y) (CA CB : ℝ) (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hA : ∀ n, ‖A n‖ ≤ CA) (hB : ∀ n, ‖B n‖ ≤ CB) :
    (seqOp A).comp (seqOp B) = seqOp fun n => (A n).comp (B n) := by
  have hAB : ∀ n, ‖(A n).comp (B n)‖ ≤ CA * CB := fun n =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hA n) (hB n) (norm_nonneg _) hCA)
  have e1 := (hS _ _ A CA hA hCA).1
  have e2 := (hS _ _ B CB hB hCB).1
  have e3 := (hS _ _ _ (CA * CB) hAB (mul_nonneg hCA hCB)).1
  refine ContinuousLinearMap.ext fun g => lp.ext (funext fun n => ?_)
  rw [ContinuousLinearMap.comp_apply, e1, e2, e3, ContinuousLinearMap.comp_apply]

end Breakdown.Periodic

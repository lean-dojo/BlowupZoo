/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsShell
public import NavierStokes.Unforced.Torus.SeqDefs
public import NavierStokes.Unforced.Torus.StatementsSeqOps
public import NavierStokes.Unforced.Transfer.StatementsFrame
public import PDE.Analysis.Complex.Definitions

/-!
# The linearized operators on sequences of pieces, on the whole space and on the torus

The mild equation is linearized around a sequence of pieces `fₙ`, one continuous curve for each step
of time, and the unknown is a bounded sequence `z` of such curves with a seed `e`.
`Breakdown.Periodic.r3Op` on `ℝ³` and `Breakdown.Periodic.torusOp` on the torus send `(e, z)` to `z`
minus a weighted shift of `z`, the seed term of `e` and the diagonal term `2 B(fₙ, zₙ)`. An
approximant, `Breakdown.Periodic.Approximant`, is a sequence of finite combinations of test fields
with continuous weights. `NavierStokes.Unforced.Torus.StatementsInverse` states the propositions on
these operators.

## Motivation

The torus chain (question `unforced`) linearizes the mild equation around a sequence of
pieces, one for each step of a geometric subdivision of time, and needs a right inverse of
the linearized operator on bounded sequences. This module defines the sequence spaces, the
approximants and the operators of this linearized problem on `ℝ³` and on the torus. It serves
the transfer of the right inverse.

## The idea

A piece is a continuous curve on a step `[0, L]` with values in `Freq.X`, in `V` or in the
space of shell data. `R3Seq`, `TorusSeq` and `ShellSeq` are the bounded sequences of pieces.
If `fₙ` are mild pieces linked by the rescaling, a perturbation `θⁿ zₙ` with a seed `e` in a
finite-dimensional space satisfies to first order `zₙ - 2 B(fₙ, zₙ) - Sₙ = gₙ`. Here
`S₀ = G J e`, and for `n > 0` the term `Sₙ` is the free evolution from the rescaled end value
of `zₙ₋₁`, divided by `θ`. The operators `r3Op` and `torusOp` send `(e, z)` to the left side:
the identity minus the shift minus the seed minus the diagonal operator `2 B(fₙ, ·)`. An
`Approximant` is a sequence of finite combinations of test fields with continuous weights.
Its pieces on `ℝ³` are combinations of embeddings; its pieces on the torus are combinations
of transplants. For an approximant the diagonal operator is the composition of a restriction
to shell data with a source operator.

## Main results

The module has only definitions.

* **definition** `Breakdown.Periodic.R3Seq`, `Breakdown.Periodic.TorusSeq`,
  `Breakdown.Periodic.ShellSeq`: the bounded sequences of pieces with values in `Freq.X`, in
  `V` and in `ShellData`.
* **definition** `Breakdown.Periodic.Approximant`: for each step `n`, finitely many test
  fields with support in the ball of radius `b` and continuous real weights on `[0, L]`, with
  the norms of the embeddings and of the weights bounded uniformly.
* **definition** `Breakdown.Periodic.Approximant.r3Piece`,
  `Breakdown.Periodic.Approximant.torusPiece`: the piece `s ↦ ∑ₗ wₙₗ(s) embedX φₙₗ`, and the
  piece `s ↦ ∑ₗ wₙₗ(s) μ^(1/4) toV(transplantField μ φₙₗ)` at the scale `μ`.
* **definition** `Breakdown.Periodic.r3Shift`, `Breakdown.Periodic.torusShift`: the weighted
  shifts; entry `n + 1` is the free evolution from the rescaled end value of entry `n`,
  divided by `θ`.
* **definition** `Breakdown.Periodic.r3Seed`, `Breakdown.Periodic.torusSeed`: the seed, which
  puts the free evolution of `J e` in the first entry.
* **definition** `Breakdown.Periodic.r3Lambda`, `Breakdown.Periodic.torusLambda`: the source
  operators of an approximant, from shell sequences to sequences of pieces.
* **definition** `Breakdown.Periodic.r3Restrict`, `Breakdown.Periodic.torusRestrict`: the
  restriction to shell data, entry by entry; on the torus at the scale `T λⁿ`.
* **definition** `Breakdown.Periodic.r3Op`, `Breakdown.Periodic.torusOp`: the linearized
  operators at a sequence of pieces `fₙ`.

## Relations

The module builds on the shell operators of `NavierStokes.Unforced.Torus.StatementsShell`,
the sequence operators of `NavierStokes.Unforced.Torus.SeqDefs` and the step operators of
`NavierStokes.Unforced.Transfer.StatementsFrame`.
`NavierStokes.Unforced.Torus.StatementsInverse` states the propositions on these operators,
among them `Breakdown.Periodic.BaseInverse` and `Breakdown.Periodic.ComparisonSmall`. The
fractional analogue `NavierStokes.Unforced.Frac.StTorusInverse` reuses the definitions.

## What stays open

Nothing is proved here: the module has definitions only. The operators are built from
operators that are defined by choice, with the default zero. That they act as described is
the content of the specifications proved in `NavierStokes.Unforced.Torus.SeqOps`.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

abbrev R3Seq (L : ℝ) := lp (fun _ : ℕ => Piece Freq.X L) ∞

abbrev TorusSeq (L : ℝ) := lp (fun _ : ℕ => Piece V L) ∞

abbrev ShellSeq (L : ℝ) := lp (fun _ : ℕ => Piece ShellData L) ∞

/-- For each step `n`, finitely many test fields with support in the closed ball of radius `b`, each
with a continuous real weight on `[0, L]`. The number `terms` of fields is the same for all `n`, and
the norms of the embeddings `Freq.embedX (field n l)` and of the weights are bounded uniformly. -/
structure Approximant (L b : ℝ) where
  terms : ℕ
  field : ℕ → Fin terms → Space → Space
  isTest : ∀ n l, IsTestField (field n l)
  support : ∀ n l, tsupport (field n l) ⊆ Metric.closedBall 0 b
  weight : ℕ → Fin terms → C(Icc (0 : ℝ) L, ℝ)
  bound : ∃ C : ℝ, ∀ n l, ‖Freq.embedX (field n l)‖ ≤ C ∧ ‖weight n l‖ ≤ C

def Approximant.r3Piece {L b : ℝ} (A : Approximant L b) (n : ℕ) : Piece Freq.X L :=
  ⟨fun s => ∑ l, A.weight n l s • Freq.embedX (A.field n l), by fun_prop⟩

def Approximant.torusPiece {L b : ℝ} (A : Approximant L b) (μ : ℝ) (n : ℕ) : Piece V L :=
  ⟨fun s => ∑ l, A.weight n l s • ((μ ^ (1 / 4 : ℝ)) • toV (transplantField μ (A.field n l))), by fun_prop⟩

def r3Lambda {L b : ℝ} (A : Approximant L b) : ShellSeq L →L[ℝ] R3Seq L :=
  seqOp fun n => ∑ l, pieceConv L (fun τ => lambdaR3 (A.field n l) (A.isTest n l) b τ) (A.weight n l)

def torusLambda {L b : ℝ} (A : Approximant L b) (T lam : ℝ) : ShellSeq L →L[ℝ] TorusSeq L :=
  seqOp fun n => ∑ l,
    pieceConv L (fun τ => lambdaTorus (A.field n l) (A.isTest n l) b (stepScale T lam n) τ) (A.weight n l)

def r3Restrict (L b : ℝ) : R3Seq L →L[ℝ] ShellSeq L := seqOp fun _ => pieceComp L (restrictR3 b)

def torusRestrict (L b T lam : ℝ) : TorusSeq L →L[ℝ] ShellSeq L :=
  seqOp fun n => pieceComp L (restrictTorus (stepScale T lam n) b)

def r3Shift (F : MildFramework Freq.X) (P : ℝ) (k : ℕ) (θ : ℝ) :
    R3Seq (MildFramework.stepLength P k) →L[ℝ] R3Seq (MildFramework.stepLength P k) :=
  seqShift fun _ => θ⁻¹ • (F.stepFree P k).comp (F.stepEnd P k)

def torusShift (hK : KernelSharpBound) (T lam θ : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam)
    (hl1 : lam ≤ 1) : TorusSeq (1 - lam) →L[ℝ] TorusSeq (1 - lam) :=
  seqShift fun n => (lam ^ (1 / 4 : ℝ) / θ) •
    ((stepFrame hK (stepScale T lam (n + 1)) (stepScale_pos hT hl (n + 1))
      (stepScale_le_one hT1 hl hl1 (n + 1))).pieceFree (1 - lam)).comp (pieceEnd (1 - lam))

def r3Seed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : MildFramework Freq.X) (P : ℝ)
    (k : ℕ) (J : E →L[ℝ] Freq.X) : E →L[ℝ] R3Seq (MildFramework.stepLength P k) :=
  seqSeed ((F.stepFree P k).comp J)

def torusSeed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hK : KernelSharpBound)
    (T lam : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1) (Jt : E →L[ℝ] V) :
    E →L[ℝ] TorusSeq (1 - lam) :=
  seqSeed (((stepFrame hK (stepScale T lam 0) (stepScale_pos hT hl 0)
      (stepScale_le_one hT1 hl hl1 0)).pieceFree (1 - lam)).comp Jt)

def r3Op {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : MildFramework Freq.X) (P : ℝ)
    (k : ℕ) (θ : ℝ) (J : E →L[ℝ] Freq.X) (f : ℕ → Piece Freq.X (MildFramework.stepLength P k)) :
    E × R3Seq (MildFramework.stepLength P k) →L[ℝ] R3Seq (MildFramework.stepLength P k) :=
  ContinuousLinearMap.snd ℝ _ _ - (r3Shift F P k θ).comp (ContinuousLinearMap.snd ℝ _ _) -
    (r3Seed F P k J).comp (ContinuousLinearMap.fst ℝ _ _) -
    (seqOp fun n => (2 : ℝ) • F.toHeatBilinear.pieceBil (MildFramework.stepLength P k) (f n)).comp
      (ContinuousLinearMap.snd ℝ _ _)

def torusOp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hK : KernelSharpBound)
    (T lam θ : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1) (Jt : E →L[ℝ] V)
    (f : ℕ → Piece V (1 - lam)) : E × TorusSeq (1 - lam) →L[ℝ] TorusSeq (1 - lam) :=
  ContinuousLinearMap.snd ℝ _ _ - (torusShift hK T lam θ hT hT1 hl hl1).comp (ContinuousLinearMap.snd ℝ _ _) -
    (torusSeed hK T lam hT hT1 hl hl1 Jt).comp (ContinuousLinearMap.fst ℝ _ _) -
    (seqOp fun n => (2 : ℝ) • (stepFrame hK (stepScale T lam n) (stepScale_pos hT hl n)
      (stepScale_le_one hT1 hl hl1 n)).pieceBil (1 - lam) (f n)).comp (ContinuousLinearMap.snd ℝ _ _)

end Breakdown.Periodic

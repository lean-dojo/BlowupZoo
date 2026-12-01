/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Transfer.VarConstIntegral
public import NavierStokes.Unforced.Transfer.PieceOperator
public import NavierStokes.Unforced.Transfer.Restrict
public import NavierStokes.Unforced.Transfer.Unique
public import NavierStokes.Unforced.Transfer.SmallData
public import NavierStokes.Unforced.Transfer.CompactSimple
public import NavierStokes.Unforced.Transfer.CompactPiece
public import NavierStokes.Unforced.Transfer.PiecePerturbation
public import NavierStokes.Unforced.Transfer.Scale
public import NavierStokes.Unforced.Transfer.OrbitPhysical
public import NavierStokes.Unforced.Transfer.OrbitNorm
public import NavierStokes.Unforced.Transfer.ProfilePiece
public import NavierStokes.Unforced.Transfer.Glue
public import NavierStokes.Unforced.Transfer.Monodromy
public import NavierStokes.Unforced.Transfer.DiscreteDichotomy
public import NavierStokes.Unforced.Transfer.PeriodicInverse
public import NavierStokes.Unforced.Transfer.Contraction
public import NavierStokes.Unforced.Transfer.Section
public import NavierStokes.Unforced.Transfer.StepData
public import NavierStokes.Unforced.Transfer.Main

/-!
# The transfer theorem from the spectral dichotomy, and the closed statements of the folder

The modules of this folder prove their statements from each other's statements as hypotheses. Here
we compose them, so that each statement holds on its own, and the main result is
`Breakdown.transferHolds_of_dichotomy`: if the spectral dichotomy `DichotomyHolds` holds, then near
every periodic orbit of a framework there is a mild solution that converges to the orbit in
self-similar variables. `NavierStokes.Unforced.Uniqueness.Space` and
`NavierStokes.Unforced.Weak.OrbitBreakdown` apply it to `Breakdown.dichotomyHolds`.

## Motivation

The modules of this folder prove their statements from each other's statements as
hypotheses. Which statements hold without hypotheses, and what does the transfer theorem
still need? (question `unforced`) This module composes the proofs. It is the end of the
transfer step, which the chains `space`, `torus`, `weak`, `cell` and `fractional` use.

## The idea

There is no new mathematics here. Starting from the estimate of the Duhamel integral, each
theorem of the folder is applied to the ones before it. The only input from outside is the
spectral dichotomy `DichotomyHolds` for a compact perturbation of a bounded operator, which
the folder `Spectral` proves. With it the linearized sequence problem has a right inverse
(`stepData`), and the transfer theorem follows: near every periodic orbit of a framework
there is a mild solution from a dense set of data that converges to the orbit in
self-similar variables at a rate `(1 - t)^κ`.

## Main results

* **all** `Breakdown.transferHolds_of_dichotomy`: if `DichotomyHolds` holds, then
  `TransferHolds` holds for every framework, every orbit, every dense subspace and every
  `ε > 0`.
* **all** `Breakdown.stepData`: if `DichotomyHolds` holds, then `StepDataStatement` holds.
* **all** `Breakdown.pieceOperator`, `Breakdown.mildUnique`, `Breakdown.mildSmallData`: the
  statements on the operators on pieces, on uniqueness of mild solutions and on small data,
  without hypotheses.
* **all** `Breakdown.orbitNorm`, `Breakdown.profilePiece`, `Breakdown.orbitPhysical`: the
  statements on orbits and their pieces.
* **all** `Breakdown.monodromy`, `Breakdown.periodicInverse`: the statements on the period
  map and on the right inverse from a dichotomy.

And five further closed statements: `compactSimple`, `compactPiece`, `piecePerturbation`,
`scale` and `glue`.

## Relations

The module imports all proof modules of the folder. `Breakdown.breakdownOnSpace_of_profile` of
`NavierStokes.Unforced.Uniqueness.Space` and `NavierStokes.Unforced.Weak.OrbitBreakdown` apply
`transferHolds_of_dichotomy` to `Breakdown.dichotomyHolds`. `NavierStokes.Unforced.Torus.Main`
uses `stepData`, `orbitNorm`, `profilePiece` and `pieceOperator`, and
`NavierStokes.Unforced.Frac.ScaledExports` reuses several statements for another scaling.

## What stays open

The transfer theorem is an implication from a periodic orbit of a framework. The module does
not produce an orbit; in the library an orbit comes only from a profile.
-/

@[expose] public section

namespace Breakdown

/-- The Duhamel term and the free evolution of a frame are bounded operators on pieces. For every
frame on a Banach space and every `T > 0`, `pieceBil T f g t = ∫ s in 0..t, K (t - s) (f s) (g s)`
with `‖pieceBil T‖ ≤ 4 * CK * T ^ (1/4)` if `T ≤ 1`, and `pieceFree T x t = G t x` with
`‖pieceFree T‖ ≤ 1`. The proof is `Breakdown.pieceOperator_of` applied to the estimate of the
Duhamel integral, `Breakdown.varConstIntegral`. -/
theorem pieceOperator : PieceOperatorStatement := pieceOperator_of varConstIntegral

theorem mildUnique : UniqueStatement := unique_of varConstIntegral restrict

theorem mildSmallData : SmallDataStatement := smallData_of varConstIntegral pieceOperator

theorem compactSimple : CompactSimpleStatement := compactSimple_of varConstIntegral pieceOperator

theorem compactPiece : CompactPieceStatement := compactPiece_of compactSimple

/-- A solution of the perturbation equation on a piece gives a mild solution. For a frame,
`0 < T ≤ 1` and a mild solution `ub` on `[0, T]`: if
`v = pieceFree T x + 2 • pieceBil T ub v + pieceBil T v v`, then `v 0 = x` and `ub + v` is a mild
solution on `[0, T]`. The proof is `Breakdown.piecePerturbation_of` applied to
`Breakdown.varConstIntegral` and `Breakdown.pieceOperator`. -/
theorem piecePerturbation : PiecePerturbationStatement :=
  piecePerturbation_of varConstIntegral pieceOperator

theorem scale : ScaleStatement := scale_of varConstIntegral

theorem orbitPhysical : OrbitPhysicalStatement := orbitPhysical_of varConstIntegral

/-- The norm of an orbit is bounded below by a positive constant. For every framework, every
isometry `ρ` that commutes with it and every orbit `w`, there is `c > 0` with `c ≤ ‖w s‖` for all
`s`. The proof is `Breakdown.orbitNorm_of` applied to `Breakdown.orbitPhysical`,
`Breakdown.mildUnique` and `Breakdown.mildSmallData`. -/
theorem orbitNorm : OrbitNormStatement := orbitNorm_of orbitPhysical mildUnique mildSmallData

/-- The pieces of an orbit on the steps are mild solutions, and their ends match after dilation. For
a framework, an isometry `ρ` that commutes with it, an orbit `w` of period `P`, `k > 0` and every
`n`, the piece `n` has the values of `selfSimilar w (n * (P / k))` on `[0, 1 - e^(-P/k)]` and is a
mild solution there, `D (e^(-P/k))` sends its end value to the start value of the piece `n + 1`, the
piece `n + k` is `ρ` applied to the piece `n`, and each piece has norm at most `e^(P/(4k)) M` if
`‖w s‖ ≤ M` for all `s`. The proof is `Breakdown.profilePiece_of` applied to
`Breakdown.orbitPhysical`. -/
theorem profilePiece : ProfilePieceStatement := profilePiece_of orbitPhysical

/-- Mild pieces on `[0, 1 - μ]` whose ends match after dilation glue into a mild solution on
`[0, 1)`. For a framework and `0 < μ < 1`, if the `u n` are mild solutions with
`u (n + 1) 0 = D μ (u n (1 - μ))`, then `gluePieces μ u` is a mild solution, and at each `t` it is a
dilated piece: `D (1 - t) (gluePieces μ u t) = D (1 - s) (u n s)` with `1 - t = μ ^ n * (1 - s)`.
The proof is `Breakdown.glue_of` applied to `Breakdown.scale`, `Breakdown.concat` and
`Breakdown.shift`. -/
theorem glue : GlueStatement := glue_of scale concat shift

/-- The linearized flow over one period is a compact perturbation of an operator of norm at most
`e^(-P/4)`. For a framework, an isometry `ρ` that commutes with it, an orbit `w` of period `P` and
`k > 0`, if `‖stepOp w P k n‖ ≤ 1/4` for all `n`, then each `1 - stepOp w P k n` has an inverse of
norm at most `4/3`, the step maps repeat after `k` steps up to conjugation by `ρ`, and `ρ⁻¹` times
the product of the first `k` step maps is that operator,
`ρ⁻¹ (D (e^(-P/k)) ∘ G (1 - e^(-P/k))) ^ k`, plus a compact one. The proof is
`Breakdown.monodromy_of` applied to `Breakdown.pieceOperator`, `Breakdown.compactPiece` and
`Breakdown.profilePiece`. -/
theorem monodromy : MonodromyStatement := monodromy_of pieceOperator compactPiece profilePiece

/-- A dichotomy of the period map gives a bounded right inverse of the linearized sequence problem.
If an idempotent `Pu` splits the period map `ρ⁻¹ * iterProd (stepMap A Γ Ev) k` as in the conclusion
of `DichotomyHolds`, with rates `r₁ < θ ^ k < r₂`, then under the other hypotheses of
`PeriodicInverseStatement` a bounded operator sends each bounded sequence `g` to `(e, z)` with `e`
in the range of `Pu` and `z n - A n (z n) - θ⁻¹ • Γ (Ev (z (n - 1))) = g n` for `n ≥ 1`. The proof
is `Breakdown.periodicInverse_of` applied to `Breakdown.discreteDichotomy`. -/
theorem periodicInverse : PeriodicInverseStatement := periodicInverse_of discreteDichotomy

/-- If `DichotomyHolds` holds, the linearized sequence problem along an orbit has a bounded right
inverse. For every framework, every isometry `ρ` that commutes with it, every orbit `w` of period
`P`, every dense subspace `C'` and every `t₀ > 0` there are `k > 0` with step length
`1 - e^(-P/k) ≤ t₀`, a weight `θ` with `e^(-P/(4k)) < θ < 1`, step operators with
`‖stepOp w P k n‖ ≤ 1/4`, a subspace `V` of finite dimension, a map `J` into `C'` and a bounded
right inverse `R` whose first component lies in `V`. The proof is `Breakdown.stepData_of` applied to
`Breakdown.monodromy`, `Breakdown.profilePiece`, `Breakdown.orbitBound`, `Breakdown.pieceOperator`,
`Breakdown.periodicInverse`, `Breakdown.exists_section` and the hypothesis. -/
theorem stepData (hD : DichotomyHolds) : StepDataStatement :=
  stepData_of monodromy profilePiece orbitBound pieceOperator periodicInverse exists_section hD

/-- If the spectral dichotomy `DichotomyHolds` holds, then the transfer theorem `TransferHolds`
holds. For every framework, every isometry `ρ` that commutes with it, every orbit `w`, every dense
subspace `C'` and every `ε > 0` there is a mild solution `u` on `[0, 1)` with `u 0 ∈ C'`,
`‖u 0 - w 0‖ < ε` and `‖D (1 - t) (u t) - w (-log (1 - t))‖ ≤ C * (1 - t) ^ κ` for some `C` and some
`κ > 0`. The proof is `Breakdown.transferHolds_of` applied to `Breakdown.stepData`,
`Breakdown.contraction`, `Breakdown.piecePerturbation`, `Breakdown.profilePiece` and
`Breakdown.glue`. -/
theorem transferHolds_of_dichotomy (hD : DichotomyHolds) : TransferHolds :=
  transferHolds_of (stepData hD) contraction piecePerturbation profilePiece glue

end Breakdown

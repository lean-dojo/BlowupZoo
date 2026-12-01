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
# Statements of the transfer argument about mild solutions of a frame

Ten propositions state the local theory of mild solutions of a frame, such as uniqueness and
existence for small data. The first is `Breakdown.VarConstIntegralStatement`: for continuous `u`,
`v` on `[a, b]` bounded by `M` and `N`, the integral `∫ s in a..t, K (t - s) (u s) (v s)` exists, is
continuous in `t` and has norm at most `4 CK (t - a)^(1/4) M N` if `t - a ≤ 1`. A frame has no
dilation, so the propositions also serve the torus: `NavierStokes.Unforced.Torus.Glue` uses four of
them.

## Motivation

The local theory of mild solutions is the same on `ℝ³` and on the torus: it needs a heat
flow and a kernel with the bound `τ^(-3/4)`, and no dilation. This module states that theory
as propositions about a frame (question `unforced`). They serve the transfer theorem and the
chain `torus`.

## The idea

For a frame the Duhamel integral of two bounded continuous curves over an interval of
length `ℓ ≤ 1` is bounded by `4 CK ℓ^(1/4)` times the two bounds, because
`∫₀^ℓ r^(-3/4) dr = 4 ℓ^(1/4)`. All other statements rest on this estimate: the Duhamel term
and the free evolution are bounded operators on pieces; the Duhamel formula can be
restricted, concatenated and shifted; mild solutions are unique; small data have solutions;
the end value of the linearized Duhamel term is a compact operator when the kernel is
compact on a dense set; and a solution of the perturbation equation on a piece gives a mild
solution.

## Main results

The module has only definitions.

* **definition** `Breakdown.VarConstIntegralStatement`: for continuous curves `u`, `v` on
  `[a, b]` bounded by `M` and `N`, the function `s ↦ K (t - s) (u s, v s)` is integrable on
  `[a, t]`, its integral is at most `4 CK (t - a)^(1/4) M N` for `t - a ≤ 1`, and the
  integral is continuous in `t`.
* **definition** `Breakdown.PieceOperatorStatement`: the values and the norms of `pieceBil T`
  and `pieceFree T`.
* **definition** `Breakdown.RestrictStatement`, `Breakdown.ConcatStatement`,
  `Breakdown.ShiftStatement`: the Duhamel formula under restriction, concatenation and shift
  of the time interval.
* **definition** `Breakdown.UniqueStatement`: two mild solutions with the same initial value
  agree, on `[a, b)` and on `[a, b]`.
* **definition** `Breakdown.SmallDataStatement`: there is `c > 0` such that every `x` with
  `‖x‖ ≤ c` has a mild solution on `[0, 1]` bounded by `2 ‖x‖`.
* **definition** `Breakdown.CompactSimpleStatement`, `Breakdown.CompactPieceStatement`: the
  operator `g ↦ (pieceBil T f g)(T)` is compact, for `f(t) = φ(t) y` with `K τ y` compact,
  and for every piece when the kernel is compact on a dense set.
* **definition** `Breakdown.PiecePerturbationStatement`: if `ub` is a mild solution on
  `[0, T]` and `v = pieceFree x + 2 pieceBil (ub, v) + pieceBil (v, v)`, then `v 0 = x` and
  `ub + v` is a mild solution on `[0, T]`.

## Relations

The module uses the definitions of `NavierStokes.Unforced.Transfer.StatementsDefs`. The
statements are proved by `Breakdown.varConstIntegral`, `Breakdown.pieceOperator_of`,
`Breakdown.restrict`, `Breakdown.concat`, `Breakdown.shift`, `Breakdown.unique_of`,
`Breakdown.smallData_of`, `Breakdown.compactSimple_of`, `Breakdown.compactPiece_of` and
`Breakdown.piecePerturbation_of`. Twenty-nine modules import this one, among them the gluing
and the perturbation on the torus and the scaled transfer of the fractional folder.

## What stays open

The module proves nothing. All ten statements are proved in the folder for every frame.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- The proposition that the Duhamel integral of two bounded continuous curves of a frame `H`
exists, is bounded and is continuous in `t`. For `u`, `v` continuous on `[a, b]` with `‖u s‖ ≤ M`
and `‖v s‖ ≤ N` there, `s ↦ H.K (t - s) (u s) (v s)` is integrable on `[a, t]` for `t` in `[a, b]`,
and `t ↦ ∫ s in a..t, H.K (t - s) (u s) (v s)` is continuous on `[a, b]`. If `t - a ≤ 1`, the
integral has norm at most `4 * H.CK * (t - a)^(1/4) * M * N`. -/
def VarConstIntegralStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (H : HeatBilinear X)
    (u v : ℝ → X) (a b M N : ℝ), a ≤ b → ContinuousOn u (Icc a b) → ContinuousOn v (Icc a b) →
    (∀ s ∈ Icc a b, ‖u s‖ ≤ M) → (∀ s ∈ Icc a b, ‖v s‖ ≤ N) →
    (∀ t ∈ Icc a b, IntervalIntegrable (fun s => H.K (t - s) (u s) (v s)) volume a t) ∧
    (∀ t ∈ Icc a b, t - a ≤ 1 →
      ‖∫ s in a..t, H.K (t - s) (u s) (v s)‖ ≤ 4 * H.CK * (t - a) ^ (1 / 4 : ℝ) * M * N) ∧
    ContinuousOn (fun t => ∫ s in a..t, H.K (t - s) (u s) (v s)) (Icc a b)

/-- The proposition that `H.pieceBil T` and `H.pieceFree T` are the Duhamel term and the free
evolution on pieces of a frame `H`, with their bounds, for `T > 0`. For pieces `f`, `g` and `t` in
`[0, T]`, `H.pieceBil T f g t = ∫ s in 0..t, H.K (t - s) (extendPiece f s) (extendPiece g s)` and
`H.pieceFree T x t = H.G t x`. Also `‖H.pieceFree T‖ ≤ 1`, and `‖H.pieceBil T‖ ≤ 4 * H.CK * T^(1/4)`
if `T ≤ 1`. -/
def PieceOperatorStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (H : HeatBilinear X)
    (T : ℝ), 0 < T →
    (∀ (f g : Piece X T) (t : Icc (0 : ℝ) T),
      H.pieceBil T f g t = ∫ s in (0 : ℝ)..t, H.K (t - s) (extendPiece f s) (extendPiece g s)) ∧
    (T ≤ 1 → ‖H.pieceBil T‖ ≤ 4 * H.CK * T ^ (1 / 4 : ℝ)) ∧
    (∀ (x : X) (t : Icc (0 : ℝ) T), H.pieceFree T x t = H.G t x) ∧
    ‖H.pieceFree T‖ ≤ 1

def RestrictStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (H : HeatBilinear X)
    (u : ℝ → X) (a m t : ℝ), a ≤ m → m ≤ t → ContinuousOn u (Icc a t) →
    H.VarConst u a m → H.VarConst u a t → H.VarConst u m t

def ConcatStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (H : HeatBilinear X)
    (u : ℝ → X) (a m t : ℝ), a ≤ m → m ≤ t → ContinuousOn u (Icc a t) →
    H.VarConst u a m → H.VarConst u m t → H.VarConst u a t

def ShiftStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (H : HeatBilinear X)
    (u : ℝ → X) (a t c : ℝ), H.VarConst u a t ↔ H.VarConst (fun s => u (s + c)) (a - c) (t - c)

/-- The proposition that two mild solutions `u`, `v` of a frame with `u a = v a` agree. If both are
mild solutions on `[a, b)`, then `u t = v t` on `[a, b)`, and if both are mild solutions on
`[a, b]`, then `u t = v t` on `[a, b]`. -/
def UniqueStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (H : HeatBilinear X)
    (u v : ℝ → X) (a b : ℝ),
    (H.IsMildOn u a b → H.IsMildOn v a b → u a = v a → ∀ t ∈ Ico a b, u t = v t) ∧
    (H.IsMildOnIcc u a b → H.IsMildOnIcc v a b → u a = v a → ∀ t ∈ Icc a b, u t = v t)

/-- The proposition that every frame has `c > 0` such that every `x` with `‖x‖ ≤ c` starts a mild
solution `u` on `[0, 1]` with `‖u t‖ ≤ 2 ‖x‖` there. -/
def SmallDataStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (H : HeatBilinear X),
    ∃ c > 0, ∀ x : X, ‖x‖ ≤ c → ∃ u : ℝ → X, u 0 = x ∧ H.IsMildOnIcc u 0 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ ≤ 2 * ‖x‖

def CompactSimpleStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (H : HeatBilinear X)
    (T : ℝ) (y : X) (φ : C(Icc (0 : ℝ) T, ℝ)) (f : Piece X T), 0 < T → T ≤ 1 →
    (∀ τ, 0 < τ → IsCompactOperator (H.K τ y)) → (∀ t, f t = φ t • y) →
    IsCompactOperator ((pieceEnd T).comp (H.pieceBil T f))

def CompactPieceStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (H : HeatBilinear X)
    (T : ℝ), 0 < T → T ≤ 1 → H.HasCompactKernel →
    ∀ f : Piece X T, IsCompactOperator ((pieceEnd T).comp (H.pieceBil T f))

/-- The proposition that a solution `v` of the perturbation equation on a piece, added to a mild
solution `ub` of a frame `H`, gives a mild solution. For `0 < T ≤ 1` and pieces `ub`, `v` on
`[0, T]`, if `ub` is a mild solution on `[0, T]` and `v = H.pieceFree T x + 2 • H.pieceBil T ub v +
H.pieceBil T v v`, then `v` starts at `x` and `ub + v` is a mild solution on `[0, T]`. -/
def PiecePerturbationStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (H : HeatBilinear X)
    (T : ℝ) (ub v : Piece X T) (x : X), 0 < T → T ≤ 1 →
    H.IsMildOnIcc (extendPiece ub) 0 T →
    v = H.pieceFree T x + (2 : ℝ) • H.pieceBil T ub v + H.pieceBil T v v →
    extendPiece v 0 = x ∧ H.IsMildOnIcc (extendPiece (ub + v)) 0 T

end Breakdown

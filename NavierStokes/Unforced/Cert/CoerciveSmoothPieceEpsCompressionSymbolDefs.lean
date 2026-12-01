/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionAssembly

/-!
# Definitions for the compression bounds: matrices with three rows, phases and symbols

A family `A_β` of matrices from `ℂ^q` to `ℂ³`, indexed by a finite set `H` of harmonics, acts on a
sequence of modes `g` by `f_ι = Σ_{β ∈ H} A_β g_{ι-β}`.
`Breakdown.Coercive.Internal.SmoothPieceEpsCompression.symbolMat` is its symbol
`Σ_{β ∈ H} e^{i(2π β₁ τ + β₂ φ)} A_β` in the variables `(τ, φ)` of the time shift and the rotation.
Nothing is proved here: the other definitions restrict the product and its pairing to a set `T` of
modes, and `NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionGrid` and the later
compression modules state their bounds in this notation.

## Motivation

The compression bounds are stated for abstract products in mode space, not for fields. This
module fixes the notation: a matrix that maps `ℂ^q` to `ℂ³`, the phase of a harmonic, and the
symbol of a finite family of matrices. It serves the coercive theorems (chains coercive and
cell; question `unforced`).

## The idea

A family `A_β` of matrices indexed by a finite set `H` of harmonics `β = (β₁, β₂)` acts on a
sequence of modes `g` by `f_ι = Σ_{β ∈ H} A_β g_{ι-β}`. In the variables `(τ, φ)` of the time
shift and the rotation this is the multiplication by the symbol
`M(τ, φ) = Σ_{β ∈ H} e^{i(2π β₁ τ + β₂ φ)} A_β`. Three further definitions restrict the product
to a set `T` of modes: the part of `f_ι` with `ι - β ∈ T`, the squared amplitude of a mode
when the mode is in `T`, and the pairing of `x_ι` with that part when `ι ∈ T`.

## Main results

The module has definitions only.

* **definition** `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.applyMat`: the vector
  `(A u)ᵢ = Σⱼ A(i, j) uⱼ` for `A : Fin 3 → q → ℂ` and `u : q → ℂ`.
* **definition** `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.torusPhase`: the phase
  `e^{i(2π β₁ τ + β₂ φ)}`.
* **definition** `Breakdown.Coercive.Internal.SmoothPieceEpsCompression.symbolMat`: the symbol
  `Σ_{β ∈ H} torusPhase β τ φ · A_β`.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionAssembly`.
The definitions are used by `NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionGrid`,
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionSymbol`,
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionProduct`,
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionVector`,
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCompressionParts` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEpsSymbolBound`.

## What stays open

Nothing is proved here.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothPieceEpsCompression

open Internal.SmoothPieceEpsCore

/-- The vector `(A u)ᵢ = Σⱼ A(i, j) uⱼ` for `A : Fin 3 → q → ℂ` and `u : q → ℂ`. -/
def applyMat {q : Type} [Fintype q] (A : Fin 3 → q → ℂ) (u : q → ℂ) : Fin 3 → ℂ := fun i => ∑ j, A i j * u j

/-- The phase `e^{i(2π β₁ τ + β₂ φ)}`. -/
def torusPhase (β : ℤ × ℤ) (τ φ : ℝ) : ℂ := Complex.exp (((2 * Real.pi * β.1 * τ + β.2 * φ : ℝ) : ℂ) * Complex.I)

/-- The symbol `Σ_{β ∈ H} torusPhase β τ φ · A_β`. -/
def symbolMat {q : Type} [Fintype q] (H : Finset (ℤ × ℤ)) (A : ℤ × ℤ → Fin 3 → q → ℂ) (τ φ : ℝ) :
    Fin 3 → q → ℂ :=
  fun i j => ∑ β ∈ H, torusPhase β τ φ * A β i j

open Classical in
def halfPart {q : Type} [Fintype q] (H : Finset (ℤ × ℤ)) (T : Set (ℤ × ℤ)) (A : ℤ × ℤ → Fin 3 → q → ℂ)
    (g : ℤ × ℤ → q → ℂ) (ι : ℤ × ℤ) : Fin 3 → ℂ :=
  ∑ β ∈ H, if ι - β ∈ T then applyMat (A β) (g (ι - β)) else 0

open Classical in
def halfSq {p : Type} [Fintype p] (T : Set (ℤ × ℤ)) (x : ℤ × ℤ → p → ℂ) (ι : ℤ × ℤ) : ℝ :=
  if ι ∈ T then cnormSq (x ι) else 0

open Classical in
def halfPairing {q : Type} [Fintype q] (H : Finset (ℤ × ℤ)) (T : Set (ℤ × ℤ)) (A : ℤ × ℤ → Fin 3 → q → ℂ)
    (x : ℤ × ℤ → Fin 3 → ℂ) (g : ℤ × ℤ → q → ℂ) (ι : ℤ × ℤ) : ℂ :=
  if ι ∈ T then cdot (x ι) (halfPart H T A g ι) else 0

end Internal.SmoothPieceEpsCompression

end Coercive

end Breakdown

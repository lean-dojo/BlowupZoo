/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsInverse
public import NavierStokes.Unforced.Torus.StatementsApprox
public import PDE.Analysis.Complex.Definitions

/-!
# Statements about the pieces of the approximate solution on the torus

The interval `[0, T)` is cut into the steps `[T - T λⁿ, T - T λⁿ⁺¹]`, and on the step `n` the
periodic approximate field is rescaled to `[0, 1 - λ]` and multiplied by `(T λⁿ)^(1/4)`. The piece
`Breakdown.Periodic.approxPiece` is built from this curve in `V`, and seven propositions state what
the pieces must satisfy. For example `Breakdown.Periodic.ApproxLinks` says that the pieces are given
by this formula and that the start of each is `λ^(1/4)` times the end of the one before. All seven
are hypotheses of `Breakdown.Periodic.torusBlowup_of_parts`.

## Motivation

The solution on the torus is built step by step in self-similar time, as a perturbation of
pieces of the approximate solution. What must these pieces satisfy? This module defines them
and states seven properties as propositions (question `unforced`), for the chain `torus`.

## The idea

The time interval `[0, T)` is cut into the steps `[T - T λⁿ, T - T λⁿ⁺¹]`. On the step `n` the
periodic approximate field is rescaled to the interval `[0, 1 - λ]` and multiplied by
`(T λⁿ)^(1/4)`; this is the piece `approxPiece W T λ n`, a continuous curve in `V`. The
propositions say: the pieces are given by this formula and the end of one piece is `λ^(1/4)`
times the start of the next (`ApproxLinks`); each piece solves the mild equation of its step up
to an error of size `θⁿ K T^(1/4)` (`ApproxResidualSmall`); for small `T` the pieces are close to
the transplanted pieces of an approximant of the orbit on `ℝ³` (`ApproxClose`), are bounded
above and below (`ApproxSizes`), and start near a transplanted test field (`DatumClose`).
`ApproximantExists` says that the pieces of the orbit on `ℝ³` are approximated by finite sums
of test fields with continuous weights.

## Main results

The module has only definitions.

* **definition** `Breakdown.Periodic.approxPeriodic`, `Breakdown.Periodic.approxPiece`: the
  approximate field made periodic with `wrap`, and its rescaled piece on the step `n`.
* **definition** `Breakdown.Periodic.ApproxLinks`: for every profile, `0 < T ≤ 1` and
  `0 < λ < 1`, the formula of the pieces and the matching of their ends.
* **definition** `Breakdown.Periodic.ApproxResidualSmall`: for every profile and
  `λ^(1/4) < θ` there is `K ≥ 0` such that for all `0 < T ≤ 1` and all `n` the piece differs
  from its free evolution plus its bilinear term by at most `θⁿ K T^(1/4)`.
* **definition** `Breakdown.Periodic.ApproxClose`: if an approximant is within `ε` of the
  pieces of the embedded profile on `ℝ³`, then for small `T` its transplanted pieces are
  within `ε + δ` of the approximate pieces.
* **definition** `Breakdown.Periodic.ApproxSizes`: if `c ≤ ‖embed (W s)‖` for all `s`, then for
  small `T` the pieces are bounded by some `M` and their values have norm at least `c/2`.
* **definition** `Breakdown.Periodic.DatumClose`: for a test field `ψ₀` and small `T`, the
  element `T^(1/4) toV (transplantField T ψ₀)` is within `‖embed ψ₀ - embed (W 0)‖ + δ` of the
  start of the first piece.
* **definition** `Breakdown.Periodic.ToVAdd`: `toV (f + g) = toV f + toV g` for smooth,
  periodic, divergence-free `f` and `g`.
* **definition** `Breakdown.Periodic.ApproximantExists`: for an orbit that comes from a
  profile, every `k > 0` and every `ε > 0` there is an approximant within `ε` of all pieces of
  the orbit.

## Relations

The module uses `Breakdown.Periodic.approxField` of
`NavierStokes.Unforced.Torus.StatementsApprox`, the frames and step scales of
`NavierStokes.Unforced.Torus.StatementsSteps` and the approximants of
`NavierStokes.Unforced.Torus.InverseDefs`. The propositions are proved by
`Breakdown.Periodic.approxLinks`, `Breakdown.Periodic.approxResidualSmall`,
`Breakdown.Periodic.approxClose`, `Breakdown.Periodic.approxSizes`,
`Breakdown.Periodic.datumClose`, `Breakdown.Periodic.toVAdd` and
`Breakdown.Periodic.approximantExists`. All seven are hypotheses of
`Breakdown.Periodic.torusBlowup_of_parts` in `NavierStokes.Unforced.Torus.Assembly`.

## What stays open

The module proves nothing. Every statement is about a given profile in the sense of
`Breakdown.IsSimilarityProfile`; no profile is constructed.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

def approxPeriodic (W : ℝ → Space → Space) (T t : ℝ) (x : Space) : Space := approxField W T t (wrap x)

def approxPiece (W : ℝ → Space → Space) (T lam : ℝ) (n : ℕ) : Piece V (1 - lam) :=
  toPiece (1 - lam) fun s =>
    (stepScale T lam n) ^ (1 / 4 : ℝ) • toV (approxPeriodic W T (stepStart T lam n + stepScale T lam n * s))

/-- The proposition that the pieces `approxPiece W T lam n` of a similarity profile `W` have an
explicit formula and matching ends. For `0 < T ≤ 1`, `0 < lam < 1` and `s` in `[0, 1 - lam]`,
`approxPiece W T lam n s = (stepScale T lam n)^(1/4) • toV (approxPeriodic W T (stepStart T lam n +
stepScale T lam n * s))`. The start of the piece `n + 1` is `lam^(1/4)` times the end of the piece
`n`. -/
def ApproxLinks : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C T lam : ℝ), IsSimilarityProfile W q C →
    0 < T → T ≤ 1 → 0 < lam → lam < 1 → ∀ n : ℕ,
      (∀ s : Icc (0 : ℝ) (1 - lam), approxPiece W T lam n s = (stepScale T lam n) ^ (1 / 4 : ℝ) •
        toV (approxPeriodic W T (stepStart T lam n + stepScale T lam n * s))) ∧
      extendPiece (approxPiece W T lam (n + 1)) 0 = lam ^ (1 / 4 : ℝ) • pieceEnd (1 - lam) (approxPiece W T lam n)

/-- The proposition that each piece `approxPiece W T lam n` of a similarity profile solves the mild
equation of its step up to an error `θ ^ n * (K * T^(1/4))`. Assume `KernelSharpBound` (the bound
`‖kernel τ‖ ≤ C τ^(-3/4)` of the kernel), `0 < lam < 1` and `lam^(1/4) < θ`. Then there is `K ≥ 0`
such that for all `0 < T ≤ 1` and all `n` the piece differs in norm by at most this error from the
free evolution of its start plus its bilinear term, both taken in `stepFrame` at the scale
`stepScale T lam n`. -/
def ApproxResidualSmall : Prop :=
  ∀ (hK : KernelSharpBound) (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C lam θ : ℝ)
    (hl : 0 < lam) (hl1 : lam < 1), IsSimilarityProfile W q C → lam ^ (1 / 4 : ℝ) < θ →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (n : ℕ),
      ‖approxPiece W T lam n -
        (stepFrame hK (stepScale T lam n) (stepScale_pos hT hl n)
          (stepScale_le_one hT1 hl hl1.le n)).pieceFree (1 - lam)
            (extendPiece (approxPiece W T lam n) 0) -
        (stepFrame hK (stepScale T lam n) (stepScale_pos hT hl n)
          (stepScale_le_one hT1 hl hl1.le n)).pieceBil (1 - lam)
            (approxPiece W T lam n) (approxPiece W T lam n)‖ ≤ θ ^ n * (K * T ^ (1 / 4 : ℝ))

/-- The proposition that an approximant close to the pieces of a similarity profile on `ℝ³` is close
to the approximate pieces on the torus for small `T`. Let `F` be a framework on `Freq.X` with
`F.D = Freq.dilX`, `W` a profile, `P`, `k`, `b`, `δ > 0` and `A` an approximant with `‖A.r3Piece n -
F.profilePiece (fun s => Freq.embedX (W s)) P k n‖ ≤ ε` for all `n`. Then there is `T₀ > 0` such
that `‖approxPiece W T lam n - A.torusPiece (stepScale T lam n) n‖ ≤ ε + δ` for `0 < T < T₀` and all
`n`, with `lam = e^(-P/k)`. -/
def ApproxClose : Prop :=
  ∀ (F : MildFramework Freq.X), F.D = Freq.dilX → ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ)
    (C P : ℝ) (k : ℕ) (b ε δ : ℝ) (A : Approximant (MildFramework.stepLength P k) b),
    IsSimilarityProfile W q C → 0 < P → 0 < k → 0 < b → 0 < δ →
    (∀ n, ‖A.r3Piece n - F.profilePiece (fun s => Freq.embedX (W s)) P k n‖ ≤ ε) →
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, 0 < T → T < T₀ → ∀ n,
      ‖approxPiece W T (Real.exp (-(P / k))) n - A.torusPiece (stepScale T (Real.exp (-(P / k))) n) n‖ ≤ ε + δ

/-- The proposition that the pieces `approxPiece W T lam n` of a similarity profile `W` are bounded
above and below for small `T`. If `0 < lam < 1`, `c > 0` and `c ≤ ‖Freq.embedX (W s)‖` for all `s`,
there are `T₀ > 0` and `M` such that for `0 < T < T₀` and all `n`, `‖approxPiece W T lam n‖ ≤ M` and
`c / 2 ≤ ‖approxPiece W T lam n s‖` for `s` in `[0, 1 - lam]`. -/
def ApproxSizes : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C lam c : ℝ), IsSimilarityProfile W q C →
    0 < lam → lam < 1 → 0 < c → (∀ s, c ≤ ‖Freq.embedX (W s)‖) →
    ∃ (T₀ M : ℝ), 0 < T₀ ∧ ∀ T : ℝ, 0 < T → T < T₀ → ∀ n,
      ‖approxPiece W T lam n‖ ≤ M ∧ ∀ s : Icc (0 : ℝ) (1 - lam), c / 2 ≤ ‖approxPiece W T lam n s‖

/-- The proposition that for small `T` a transplanted test field `ψ₀` is as close to the start of
the first piece as `ψ₀` is to `W 0` on `ℝ³`, up to `δ`. Let `W` be a similarity profile,
`0 < lam < 1`, `δ > 0` and `ψ₀` a test field with support in the closed ball of radius `b > 0`. Then
there is `T₀ > 0` such that `‖T^(1/4) • toV (transplantField T ψ₀) - extendPiece (approxPiece W T
lam 0) 0‖ ≤ ‖Freq.embedX ψ₀ - Freq.embedX (W 0)‖ + δ` for `0 < T < T₀`. -/
def DatumClose : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C lam b δ : ℝ) (ψ₀ : Space → Space),
    IsSimilarityProfile W q C → 0 < lam → lam < 1 → IsTestField ψ₀ → tsupport ψ₀ ⊆ Metric.closedBall 0 b →
    0 < b → 0 < δ → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, 0 < T → T < T₀ →
      ‖(T ^ (1 / 4 : ℝ)) • toV (transplantField T ψ₀) - extendPiece (approxPiece W T lam 0) 0‖ ≤
        ‖Freq.embedX ψ₀ - Freq.embedX (W 0)‖ + δ

/-- The proposition that `toV (f + g) = toV f + toV g` for smooth, periodic, divergence-free `f` and
`g`. -/
def ToVAdd : Prop :=
  ∀ f g : Space → Space, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → IsPeriodic f → IsPeriodic g →
    (∀ x, divergenceAt f x = 0) → (∀ x, divergenceAt g x = 0) → toV (f + g) = toV f + toV g

/-- The proposition that an orbit that comes from a similarity profile has, for every `k > 0` and
`ε > 0`, an approximant within `ε` of all its pieces. Let `F` be a framework on `Freq.X` and `W` a
profile such that `s ↦ Freq.embedX (W s)` is an orbit of `F` of period `P` for the isometry
`Freq.rotX R`, which commutes with `F`. Then there are `b > 0` and an approximant `A` with
`‖A.r3Piece n - F.profilePiece (fun s => Freq.embedX (W s)) P k n‖ ≤ ε` for all `n`. -/
def ApproximantExists : Prop :=
  ∀ (F : MildFramework Freq.X) (R : Space ≃ₗᵢ[ℝ] Space) (W : ℝ → Space → Space) (q : ℝ → Space → ℝ)
    (C P : ℝ), F.Commutes (Freq.rotX R) → F.IsOrbit (Freq.rotX R) (fun s => Freq.embedX (W s)) P →
    IsSimilarityProfile W q C → ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
      ∃ b : ℝ, 0 < b ∧ ∃ A : Approximant (MildFramework.stepLength P k) b,
        ∀ n, ‖A.r3Piece n - F.profilePiece (fun s => Freq.embedX (W s)) P k n‖ ≤ ε

end Breakdown.Periodic

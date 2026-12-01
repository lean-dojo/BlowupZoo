/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusInverse
public import NavierStokes.Unforced.Frac.StTorusApprox
public import NavierStokes.Unforced.Torus.StatementsApproxSteps
public import PDE.Analysis.Complex.Definitions

/-!
# Statements about the pieces of the approximate solution on the torus, fractional case

## Motivation

The solution on the torus is built step by step, as a perturbation of pieces of the
approximate solution. What must these pieces satisfy for the perturbation argument? This
module defines the pieces for a rotating fractional profile and states six properties as
propositions. It serves the analogue with fractional dissipation of the construction on the
torus (question `unforced`).

## The idea

On the step `n`, which starts at `tₙ = T - Tλⁿ` and has the scale `μₙ = Tλⁿ`, the periodic
approximate field is rescaled to `[0, 1 - λ]` and multiplied by `μₙ^κ`, `κ = 1 - 3/(4α)`.
This is the piece `fracApproxPiece α a U T λ n`, a curve in `V`. The propositions say: the
pieces are given by this formula and the start of piece `n+1` is `λ^κ` times the end of
piece `n`; each piece solves the mild equation of its step up to an error
`θⁿ K T^(1/(4α))`; for small `T` the pieces are close to the transplanted pieces of an
approximant of the orbit on `ℝ³`, are bounded above and below, and start near a transplanted
test field; and the pieces of the orbit on `ℝ³` are approximated by finite sums of test
fields with continuous weights.

## Main results

The module has only definitions: one object and six propositions with a parameter `α`.

* **definition** `Breakdown.Periodic.fracApproxPiece`: the curve
  `s ↦ μₙ^κ toV (latticePeriodize (fracApproxField α a U T (tₙ + μₙ s)))` on `[0, 1 - λ]`,
  made a piece by `toPiece`, which returns zero if the curve is not continuous.
* **definition** `Breakdown.Periodic.FracApproxLinks`: for a profile with viscosity one,
  `0 < T ≤ 1` and `0 < λ < 1`, the piece has the formula at every `s`, and the link between
  consecutive pieces holds.
* **definition** `Breakdown.Periodic.FracApproxResidualSmall`: for a profile and
  `λ^(1/(4α)) < θ` there is `K ≥ 0` such that for all `0 < T ≤ 1` and all `n` the piece
  differs from its free evolution plus its bilinear term by at most `θⁿ K T^(1/(4α))`.
* **definition** `Breakdown.Periodic.FracApproxClose`: if an approximant is within `ε` of
  the pieces of the embedded slices on `ℝ³`, then for every `δ > 0` and small `T` its
  transplanted pieces at the scales `simScale α (Tλⁿ)` are within `ε + δ` of the approximate
  pieces; here `λ = e^(-P'/k)`.
* **definition** `Breakdown.Periodic.FracApproxSizes`: if `c ≤ ‖embedX (rotatingSlice a U s)‖`
  for all `s`, with `c > 0`, then for small `T` the pieces are bounded by some `M` and their
  values have norm at least `c/2`.
* **definition** `Breakdown.Periodic.FracDatumClose`: for a test field `ψ₀` and small `T`,
  the transplant of `ψ₀` at the scale `simScale α T` is within
  `‖embedX ψ₀ - embedX (rotatingSlice a U 0)‖ + δ` of the start of the first piece.
* **definition** `Breakdown.Periodic.FracApproximantExists`: for an orbit made of the
  embedded slices of a profile, every `k > 0` and every `ε > 0` there are `b > 0` and an
  approximant with supports in the ball of radius `b` within `ε` of all pieces of the orbit.

## Relations

The module uses `Breakdown.Periodic.fracApproxField` of
`NavierStokes.Unforced.Frac.StTorusApprox`, the frame `Breakdown.Periodic.fracStepFrame` and
the approximants of `NavierStokes.Unforced.Torus.InverseDefs`. The propositions are proved in
`NavierStokes.Unforced.Frac.TorusApproxLinks`, `NavierStokes.Unforced.Frac.TorusApproxResidual`,
`NavierStokes.Unforced.Frac.TorusApproxClose`, `NavierStokes.Unforced.Frac.TorusApproxSizes`,
`NavierStokes.Unforced.Frac.TorusApproxDatum` and `NavierStokes.Unforced.Frac.TorusApproximants`.
All six are hypotheses of `Breakdown.Periodic.fracTorusBlowup_of_parts`.

## What stays open

Nothing is proved here. Every statement is about a given rotating profile with viscosity
one; no profile is constructed.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

def fracApproxPiece (α a : ℝ) (U : Space → Space) (T lam : ℝ) (n : ℕ) : Piece V (1 - lam) :=
  toPiece (1 - lam) fun s =>
    (stepScale T lam n) ^ dilExponent α •
      toV (latticePeriodize (fracApproxField α a U T (stepStart T lam n + stepScale T lam n * s)))

def FracApproxLinks (α : ℝ) : Prop :=
  ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ) (T lam : ℝ), IsRotatingProfile α a 1 U P →
    0 < T → T ≤ 1 → 0 < lam → lam < 1 → ∀ n : ℕ,
      (∀ s : Icc (0 : ℝ) (1 - lam), fracApproxPiece α a U T lam n s = (stepScale T lam n) ^ dilExponent α •
        toV (latticePeriodize (fracApproxField α a U T (stepStart T lam n + stepScale T lam n * s)))) ∧
      extendPiece (fracApproxPiece α a U T lam (n + 1)) 0 =
        lam ^ dilExponent α • pieceEnd (1 - lam) (fracApproxPiece α a U T lam n)

def FracApproxResidualSmall (α : ℝ) (hα : 1 < α) : Prop :=
  ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ) (lam θ : ℝ) (hl : 0 < lam) (hl1 : lam < 1),
    IsRotatingProfile α a 1 U P → lam ^ (1 / (4 * α)) < θ →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (n : ℕ),
      ‖fracApproxPiece α a U T lam n -
        (fracStepFrame α hα (stepScale T lam n) (stepScale_pos hT hl n)
          (stepScale_le_one hT1 hl hl1.le n)).pieceFree (1 - lam)
            (extendPiece (fracApproxPiece α a U T lam n) 0) -
        (fracStepFrame α hα (stepScale T lam n) (stepScale_pos hT hl n)
          (stepScale_le_one hT1 hl hl1.le n)).pieceBil (1 - lam)
            (fracApproxPiece α a U T lam n) (fracApproxPiece α a U T lam n)‖ ≤
        θ ^ n * (K * T ^ (1 / (4 * α)))

def FracApproxClose (α : ℝ) : Prop :=
  ∀ (F : ScaledMildFramework Freq.X (dilExponent α)), F.D = Freq.fracDilX α →
    ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ) (P' : ℝ) (k : ℕ) (b ε δ : ℝ)
    (A : Approximant (MildFramework.stepLength P' k) b),
    IsRotatingProfile α a 1 U P → 0 < P' → 0 < k → 0 < b → 0 < δ →
    (∀ n, ‖A.r3Piece n - F.profilePiece (fun s => Freq.embedX (rotatingSlice a U s)) P' k n‖ ≤ ε) →
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, 0 < T → T < T₀ → ∀ n,
      ‖fracApproxPiece α a U T (Real.exp (-(P' / k))) n -
        A.torusPiece (simScale α (stepScale T (Real.exp (-(P' / k))) n)) n‖ ≤ ε + δ

def FracApproxSizes (α : ℝ) : Prop :=
  ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ) (lam c : ℝ), IsRotatingProfile α a 1 U P →
    0 < lam → lam < 1 → 0 < c → (∀ s, c ≤ ‖Freq.embedX (rotatingSlice a U s)‖) →
    ∃ (T₀ M : ℝ), 0 < T₀ ∧ ∀ T : ℝ, 0 < T → T < T₀ → ∀ n,
      ‖fracApproxPiece α a U T lam n‖ ≤ M ∧ ∀ s : Icc (0 : ℝ) (1 - lam), c / 2 ≤ ‖fracApproxPiece α a U T lam n s‖

def FracDatumClose (α : ℝ) : Prop :=
  ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ) (lam b δ : ℝ) (ψ₀ : Space → Space),
    IsRotatingProfile α a 1 U P → 0 < lam → lam < 1 → IsTestField ψ₀ → tsupport ψ₀ ⊆ Metric.closedBall 0 b →
    0 < b → 0 < δ → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, 0 < T → T < T₀ →
      ‖(simScale α T ^ (1 / 4 : ℝ)) • toV (transplantField (simScale α T) ψ₀) -
          extendPiece (fracApproxPiece α a U T lam 0) 0‖ ≤
        ‖Freq.embedX ψ₀ - Freq.embedX (rotatingSlice a U 0)‖ + δ

def FracApproximantExists (α : ℝ) : Prop :=
  ∀ (F : ScaledMildFramework Freq.X (dilExponent α)) (R : Space ≃ₗᵢ[ℝ] Space) (a : ℝ) (U : Space → Space)
    (P : Space → ℝ) (P' : ℝ), F.Commutes (Freq.rotX R) →
    F.IsOrbit (Freq.rotX R) (fun s => Freq.embedX (rotatingSlice a U s)) P' →
    IsRotatingProfile α a 1 U P → ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
      ∃ b : ℝ, 0 < b ∧ ∃ A : Approximant (MildFramework.stepLength P' k) b,
        ∀ n, ‖A.r3Piece n - F.profilePiece (fun s => Freq.embedX (rotatingSlice a U s)) P' k n‖ ≤ ε

end Breakdown.Periodic

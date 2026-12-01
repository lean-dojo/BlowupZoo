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
# Statements of the transfer argument about a framework and an orbit

Eight propositions state what the transfer theorem needs about a framework and a periodic orbit, for
example that the norm of the orbit is bounded above and below and that its pieces match and glue.
The main one is `Breakdown.StepDataStatement`: for every orbit there are a number of steps `k`, a
weight `e^(-P/(4k)) < θ < 1` and a bounded right inverse of the linearized sequence problem. The
modules of the folder prove them, `StepDataStatement` from the spectral dichotomy `DichotomyHolds`,
and `Breakdown.transferHolds_of` takes three of them as hypotheses.

## Motivation

The transfer theorem follows an orbit of the self-similar flow of a framework. This module
states, as propositions, the facts about frameworks and orbits that its proof combines
(question `unforced`). They serve the transfer theorem, and several are used on the torus.

## The idea

A framework has a heat flow, a bilinear kernel and a dilation `D μ` that multiplies norms by
`μ^(1/4)`. An orbit is a continuous, nonzero curve `w` that solves the Duhamel formula of the
self-similar flow and satisfies `w (s + P) = ρ (w s)` for an isometry `ρ`. The statements
follow the proof: mild solutions scale; the orbit is a mild solution in the original
variables; its norm is bounded above and below; its pieces on the steps match; rescaled
pieces glue; the linearized flow over a period is a compact perturbation of a contraction;
and the linearized sequence problem has a right inverse.

## Main results

The module has only definitions.

* **definition** `Breakdown.ScaleStatement`: if `u` is a mild solution on `[0, μ T]`, then
  `s ↦ D μ (u (μ s))` is one on `[0, T]`.
* **definition** `Breakdown.OrbitPhysicalStatement`: a continuous solution `w` of the
  self-similar Duhamel formula gives the mild solution `selfSimilar w s₀` on `[0, 1)`.
* **definition** `Breakdown.OrbitBoundStatement`, `Breakdown.OrbitNormStatement`: the norm of
  an orbit is bounded above, and bounded below by a positive constant.
* **definition** `Breakdown.ProfilePieceStatement`: the pieces of an orbit on the steps are
  mild solutions, their ends match after dilation, they repeat after `k` steps up to `ρ`, and
  they are bounded by `e^(P/(4k))` times the bound of the orbit.
* **definition** `Breakdown.GlueStatement`: mild pieces on `[0, 1 - μ]` whose ends match after
  dilation glue into a mild solution on `[0, 1)`.
* **definition** `Breakdown.MonodromyStatement`: if all step operators have norm at most
  `1/4`, the product of the step maps over a period, composed with `ρ⁻¹`, is a compact
  perturbation of an operator of norm at most `e^(-P/4)`.
* **definition** `Breakdown.StepDataStatement`: for every orbit, every dense subspace `C'`
  and every `t₀ > 0` there are a number of steps `k` with step length at most `t₀`, a weight
  `e^(-P/(4k)) < θ < 1`, step operators of norm at most `1/4`, a subspace of finite
  dimension, a map `J` into `C'` and a bounded right inverse of the linearized sequence
  problem.

## Relations

The module uses the definitions of `NavierStokes.Unforced.Transfer.StatementsDefs`. The
statements are proved by `Breakdown.scale_of`, `Breakdown.orbitPhysical_of`,
`Breakdown.orbitBound`, `Breakdown.orbitNorm_of`, `Breakdown.profilePiece_of`,
`Breakdown.glue_of`, `Breakdown.monodromy_of` and `Breakdown.stepData_of`.
`Breakdown.transferHolds_of` and `Breakdown.Periodic.torusBlowup_of_parts` take several of
them as hypotheses.

## What stays open

The module proves nothing. `StepDataStatement` is derived in the folder from the spectral
dichotomy `Breakdown.DichotomyHolds`, which the folder `Spectral` proves.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace Breakdown

/-- The proposition that mild solutions of a framework `F` scale with the dilation `F.D`. For
`μ > 0` and `T ≥ 0`, if `u` is a mild solution on `[0, μ T]`, then `s ↦ F.D μ (u (μ * s))` is a mild
solution on `[0, T]`. -/
def ScaleStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (F : MildFramework X) (u : ℝ → X) (μ T : ℝ), 0 < μ → 0 ≤ T →
    F.IsMildOnIcc u 0 (μ * T) → F.IsMildOnIcc (fun s => F.D μ (u (μ * s))) 0 T

/-- The proposition that a continuous solution `w` of the self-similar Duhamel formula of a
framework `F` is a mild solution in the original variables. If `w s = F.S (s - s') (w s') + ∫ σ in
s'..s, F.Ks (s - σ) (w σ) (w σ)` with an integrable integrand for all `s' ≤ s`, then
`F.selfSimilar w s₀` is a mild solution on `[0, 1)` for every `s₀`. -/
def OrbitPhysicalStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (F : MildFramework X) (w : ℝ → X), Continuous w →
    (∀ s' s, s' ≤ s →
      IntervalIntegrable (fun σ => F.Ks (s - σ) (w σ) (w σ)) volume s' s ∧
        w s = F.S (s - s') (w s') + ∫ σ in s'..s, F.Ks (s - σ) (w σ) (w σ)) →
    ∀ s₀ : ℝ, F.IsMildOn (F.selfSimilar w s₀) 0 1

def OrbitBoundStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (F : MildFramework X) (ρ : X ≃ₗᵢ[ℝ] X) (w : ℝ → X) (P : ℝ), F.IsOrbit ρ w P →
    ∃ M : ℝ, ∀ s, ‖w s‖ ≤ M

def OrbitNormStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (F : MildFramework X) (ρ : X ≃ₗᵢ[ℝ] X), F.Commutes ρ →
    ∀ (w : ℝ → X) (P : ℝ), F.IsOrbit ρ w P → ∃ c > 0, ∀ s, c ≤ ‖w s‖

/-- The proposition that the pieces `F.profilePiece w P k n` of an orbit `w` of period `P` are mild
solutions that match, repeat and are bounded. For `k > 0` the piece `n` equals
`F.selfSimilar w (n * (P / k))` on `[0, MildFramework.stepLength P k]` and is a mild solution there,
`F.D (e^(-P/k))` sends its end value to the start of the piece `n + 1`, and the piece `n + k` is `ρ`
of the piece `n`. Its norm is at most `e^(P/(4k)) * M` when `‖w s‖ ≤ M` for all `s`, and `ρ` is the
isometry of the orbit, which commutes with `F`. -/
def ProfilePieceStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (F : MildFramework X) (ρ : X ≃ₗᵢ[ℝ] X), F.Commutes ρ →
    ∀ (w : ℝ → X) (P : ℝ), F.IsOrbit ρ w P → ∀ k : ℕ, 0 < k → ∀ n : ℕ,
      (∀ t : Icc (0 : ℝ) (MildFramework.stepLength P k),
        F.profilePiece w P k n t = F.selfSimilar w (n * (P / k)) t) ∧
      F.IsMildOnIcc (extendPiece (F.profilePiece w P k n)) 0 (MildFramework.stepLength P k) ∧
      F.D (Real.exp (-(P / k))) (pieceEnd (MildFramework.stepLength P k) (F.profilePiece w P k n)) =
        extendPiece (F.profilePiece w P k (n + 1)) 0 ∧
      (∀ t : Icc (0 : ℝ) (MildFramework.stepLength P k),
        F.profilePiece w P k (n + k) t = ρ (F.profilePiece w P k n t)) ∧
      ∀ M : ℝ, (∀ s, ‖w s‖ ≤ M) → ‖F.profilePiece w P k n‖ ≤ Real.exp (P / k / 4) * M

/-- The proposition that mild pieces on `[0, 1 - μ]` whose ends match after dilation glue into a
mild solution on `[0, 1)`. Here `0 < μ < 1`, each `u n` is a mild solution of the framework `F` on
`[0, 1 - μ]`, `u (n + 1)` starts at `F.D μ` of the end of `u n`, and the glued curve is
`F.gluePieces μ u`. Each `t` in `[0, 1)` has `n` and `s` in `[0, 1 - μ)` with `1 - t = μⁿ (1 - s)`
and `F.D (1 - t) (F.gluePieces μ u t) = F.D (1 - s) (extendPiece (u n) s)`. -/
def GlueStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (F : MildFramework X) (μ : ℝ) (u : ℕ → Piece X (1 - μ)), 0 < μ → μ < 1 →
    (∀ n, F.IsMildOnIcc (extendPiece (u n)) 0 (1 - μ)) →
    (∀ n, extendPiece (u (n + 1)) 0 = F.D μ (extendPiece (u n) (1 - μ))) →
    F.IsMildOn (F.gluePieces μ u) 0 1 ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∃ (n : ℕ) (s : ℝ), s ∈ Ico 0 (1 - μ) ∧ 1 - t = μ ^ n * (1 - s) ∧
        F.D (1 - t) (F.gluePieces μ u t) = F.D (1 - s) (extendPiece (u n) s)

/-- The proposition that the linearized sequence problem along an orbit has a bounded right inverse.
For every orbit `w` of period `P` of a framework `F`, dense subspace `C'` and `t₀ > 0` there are
`k > 0` with `MildFramework.stepLength P k ≤ t₀` and `e^(-P/(4k)) < θ < 1` such that the step
operators `Aₙ = F.stepOp w P k n` have norm at most `1/4`. There are also a finite-dimensional
subspace `V`, a bounded `J` into `C'` and a bounded right inverse `g ↦ (e, z)` with `e` in `V` of
the problem `zₙ - Aₙ zₙ - θ⁻¹ Γ (Ev zₙ₋₁) = gₙ`, where `Γ = F.stepFree P k`, `Ev = F.stepEnd P k`,
and `Γ (J e)` is the last term for `n = 0`. -/
def StepDataStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (F : MildFramework X) (ρ : X ≃ₗᵢ[ℝ] X), F.Commutes ρ →
    ∀ (w : ℝ → X) (P : ℝ), F.IsOrbit ρ w P →
    ∀ C' : Submodule ℝ X, Dense (C' : Set X) → ∀ t₀ : ℝ, 0 < t₀ →
    ∃ (k : ℕ) (θ : ℝ), 0 < k ∧ MildFramework.stepLength P k ≤ t₀ ∧
      Real.exp (-(P / k)) ^ (1 / 4 : ℝ) < θ ∧ θ < 1 ∧
      (∀ n, ‖F.stepOp w P k n‖ ≤ 1 / 4) ∧
      ∃ (V : Submodule ℝ X) (J : X →L[ℝ] X)
        (R : lp (fun _ : ℕ => Piece X (MildFramework.stepLength P k)) ∞ →L[ℝ]
          X × lp (fun _ : ℕ => Piece X (MildFramework.stepLength P k)) ∞),
        FiniteDimensional ℝ V ∧ (∀ x, J x ∈ C') ∧ (∀ g, (R g).1 ∈ V) ∧
        ∀ g n, (R g).2 n - F.stepOp w P k n ((R g).2 n) -
          (if n = 0 then F.stepFree P k (J (R g).1)
            else θ⁻¹ • F.stepFree P k (F.stepEnd P k ((R g).2 (n - 1)))) = g n

/-- The proposition that the linearized flow over one period of an orbit is a compact perturbation
of an operator of norm at most `e^(-P/4)`. Let `w` be an orbit of period `P` of a framework `F` with
isometry `ρ`, `k > 0`, `‖F.stepOp w P k n‖ ≤ 1/4` for all `n`, and `Φₙ = stepMap (F.stepOp w P k)
(F.stepFree P k) (F.stepEnd P k) n`. Then each `1 - F.stepOp w P k n` is invertible with inverse of
norm at most `4/3`, `Φₙ₊ₖ = ρ Φₙ ρ⁻¹`, and `ρ⁻¹ * iterProd Φ k` differs by a compact operator from
`ρ⁻¹ * (F.D (e^(-P/k)) ∘ F.G (MildFramework.stepLength P k)) ^ k`, whose norm is at most `e^(-P/4)`.
-/
def MonodromyStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (F : MildFramework X) (ρ : X ≃ₗᵢ[ℝ] X), F.Commutes ρ →
    ∀ (w : ℝ → X) (P : ℝ), F.IsOrbit ρ w P → ∀ k : ℕ, 0 < k →
    (∀ n, ‖F.stepOp w P k n‖ ≤ 1 / 4) →
    (∀ n, IsUnit (1 - F.stepOp w P k n)) ∧
    (∀ n, ‖Ring.inverse (1 - F.stepOp w P k n)‖ ≤ 4 / 3) ∧
    (∀ n, stepMap (F.stepOp w P k) (F.stepFree P k) (F.stepEnd P k) (n + k) =
      (ρ.toContinuousLinearEquiv : X →L[ℝ] X) *
        stepMap (F.stepOp w P k) (F.stepFree P k) (F.stepEnd P k) n *
        (ρ.symm.toContinuousLinearEquiv : X →L[ℝ] X)) ∧
    IsCompactOperator ((ρ.symm.toContinuousLinearEquiv : X →L[ℝ] X) *
        iterProd (stepMap (F.stepOp w P k) (F.stepFree P k) (F.stepEnd P k)) k -
      (ρ.symm.toContinuousLinearEquiv : X →L[ℝ] X) *
        ((F.D (Real.exp (-(P / k)))).comp (F.G (MildFramework.stepLength P k))) ^ k) ∧
    ‖(ρ.symm.toContinuousLinearEquiv : X →L[ℝ] X) *
        ((F.D (Real.exp (-(P / k)))).comp (F.G (MildFramework.stepLength P k))) ^ k‖ ≤
      Real.exp (-(P / 4))

end Breakdown

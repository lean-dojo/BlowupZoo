/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.ScaledDefs

/-!
# The statements of the transfer theorem for a dilation exponent `κ`

## Motivation

The transfer theorem for a `ScaledMildFramework` is proved in steps, each in its own module.
This module states the steps and the theorem as propositions, so that each proof module can
take the others as hypotheses. It is the plan of the transfer theorem in the analogue with
fractional dissipation (question `unforced`). The cell layer of the unforced equations also
reaches it.

## The idea

Every proposition quantifies over all Hilbert spaces `X`, all exponents `κ` (positive, where
needed) and all frameworks. They mirror the statements of the folder `Transfer` for
`MildFramework`; the exponent `1/4` of the dilation is replaced by `κ`, for instance in the
bound `e^{κP/k} M` of a piece and in the bound `e^{-κP}` of the free monodromy.

## Main results

The module has only definitions. Each is a proposition; none is proved here.

* **definition** `Breakdown.ScaledTransferHolds`: near every orbit there is a mild solution
  `u` on `[0, 1)` with datum in a given dense subspace, within `ε` of `w 0`, and with
  `‖D (1 - t) (u t) - w (-log (1 - t))‖ ≤ C (1 - t)^κ'` for some `κ' > 0`.
* **definition** `Breakdown.ScaledStepDataStatement`: for an orbit, a dense subspace `C'` and
  `t₀, κ₀ > 0` there are a number `k` of steps with `stepLength P k ≤ t₀`, a weight `θ < 1`
  above `(e^{-P/k})^κ` and `(e^{-P/k})^κ₀`, step operators of norm at most `1/4`, a finite
  dimensional subspace `V`, a map `J` into `C'` and a bounded right inverse `R` of the
  linearized recursion on bounded sequences of pieces, with initial data in `V`.
* **definition** `Breakdown.ScaledMonodromyStatement`: invertibility of `1 - stepOp n`,
  periodicity of the step maps up to `ρ`, compactness of the monodromy minus its free part,
  and the bound `e^{-κP}` of the free part.
* **definition** `Breakdown.ScaledProfilePieceStatement`: the pieces of an orbit are mild
  solutions, match at their ends, repeat after `k` steps up to `ρ`, and are bounded.
* **definition** `Breakdown.ScaledGlueStatement`: matching mild pieces glue to a mild solution
  on `[0, 1)`.
* **definition** `Breakdown.ScaledOrbitNormStatement`,
  `Breakdown.ScaledOrbitBoundStatement`: an orbit is bounded below by a positive constant,
  and bounded above.
* **definition** `Breakdown.ScaledOrbitPhysicalStatement`: a continuous curve with the flow
  identity in self-similar time gives a mild solution on `[0, 1)` in the time `t`.
* **definition** `Breakdown.ScaledScaleStatement`: if `u` is mild on `[0, μ T]` then
  `s ↦ D μ (u (μ s))` is mild on `[0, T]`.

## Relations

The module imports `NavierStokes.Unforced.Frac.ScaledDefs`. It is imported by the eight proof
modules `NavierStokes.Unforced.Frac.ScaledScale` to `NavierStokes.Unforced.Frac.ScaledMain`
and by `NavierStokes.Unforced.Frac.StProfile`. The propositions are proved in
`NavierStokes.Unforced.Frac.ScaledExports` (and `Breakdown.scaledOrbitBound` in
`NavierStokes.Unforced.Frac.ScaledOrbitNorm`).

## What stays open

The module only states. A name that ends in `Statement` or `Holds` is a proposition, not a
proof.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace Breakdown

def ScaledScaleStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (κ : ℝ)
    (F : ScaledMildFramework X κ) (u : ℝ → X) (μ T : ℝ), 0 < μ → 0 ≤ T →
    F.IsMildOnIcc u 0 (μ * T) → F.IsMildOnIcc (fun s => F.D μ (u (μ * s))) 0 T

def ScaledOrbitPhysicalStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (κ : ℝ),
    0 < κ → ∀ (F : ScaledMildFramework X κ) (w : ℝ → X), Continuous w →
    (∀ s' s, s' ≤ s →
      IntervalIntegrable (fun σ => F.Ks (s - σ) (w σ) (w σ)) volume s' s ∧
        w s = F.S (s - s') (w s') + ∫ σ in s'..s, F.Ks (s - σ) (w σ) (w σ)) →
    ∀ s₀ : ℝ, F.IsMildOn (F.selfSimilar w s₀) 0 1

def ScaledOrbitBoundStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (κ : ℝ),
    0 < κ → ∀ (F : ScaledMildFramework X κ) (ρ : X ≃ₗᵢ[ℝ] X) (w : ℝ → X) (P : ℝ),
    F.IsOrbit ρ w P → ∃ M : ℝ, ∀ s, ‖w s‖ ≤ M

def ScaledOrbitNormStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (κ : ℝ),
    0 < κ → ∀ (F : ScaledMildFramework X κ) (ρ : X ≃ₗᵢ[ℝ] X), F.Commutes ρ →
    ∀ (w : ℝ → X) (P : ℝ), F.IsOrbit ρ w P → ∃ c > 0, ∀ s, c ≤ ‖w s‖

def ScaledProfilePieceStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (κ : ℝ),
    0 < κ → ∀ (F : ScaledMildFramework X κ) (ρ : X ≃ₗᵢ[ℝ] X), F.Commutes ρ →
    ∀ (w : ℝ → X) (P : ℝ), F.IsOrbit ρ w P → ∀ k : ℕ, 0 < k → ∀ n : ℕ,
      (∀ t : Icc (0 : ℝ) (MildFramework.stepLength P k),
        F.profilePiece w P k n t = F.selfSimilar w (n * (P / k)) t) ∧
      F.IsMildOnIcc (extendPiece (F.profilePiece w P k n)) 0 (MildFramework.stepLength P k) ∧
      F.D (Real.exp (-(P / k))) (pieceEnd (MildFramework.stepLength P k) (F.profilePiece w P k n)) =
        extendPiece (F.profilePiece w P k (n + 1)) 0 ∧
      (∀ t : Icc (0 : ℝ) (MildFramework.stepLength P k),
        F.profilePiece w P k (n + k) t = ρ (F.profilePiece w P k n t)) ∧
      ∀ M : ℝ, (∀ s, ‖w s‖ ≤ M) → ‖F.profilePiece w P k n‖ ≤ Real.exp (κ * (P / k)) * M

def ScaledGlueStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (κ : ℝ)
    (F : ScaledMildFramework X κ) (μ : ℝ) (u : ℕ → Piece X (1 - μ)), 0 < μ → μ < 1 →
    (∀ n, F.IsMildOnIcc (extendPiece (u n)) 0 (1 - μ)) →
    (∀ n, extendPiece (u (n + 1)) 0 = F.D μ (extendPiece (u n) (1 - μ))) →
    F.IsMildOn (F.gluePieces μ u) 0 1 ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∃ (n : ℕ) (s : ℝ), s ∈ Ico 0 (1 - μ) ∧ 1 - t = μ ^ n * (1 - s) ∧
        F.D (1 - t) (F.gluePieces μ u t) = F.D (1 - s) (extendPiece (u n) s)

def ScaledStepDataStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (κ : ℝ),
    0 < κ → ∀ (F : ScaledMildFramework X κ) (ρ : X ≃ₗᵢ[ℝ] X), F.Commutes ρ →
    ∀ (w : ℝ → X) (P : ℝ), F.IsOrbit ρ w P →
    ∀ C' : Submodule ℝ X, Dense (C' : Set X) → ∀ t₀ : ℝ, 0 < t₀ → ∀ κ₀ : ℝ, 0 < κ₀ →
    ∃ (k : ℕ) (θ : ℝ), 0 < k ∧ MildFramework.stepLength P k ≤ t₀ ∧
      Real.exp (-(P / k)) ^ κ < θ ∧ Real.exp (-(P / k)) ^ κ₀ < θ ∧ θ < 1 ∧
      (∀ n, ‖F.stepOp w P k n‖ ≤ 1 / 4) ∧
      ∃ (V : Submodule ℝ X) (J : X →L[ℝ] X)
        (R : lp (fun _ : ℕ => Piece X (MildFramework.stepLength P k)) ∞ →L[ℝ]
          X × lp (fun _ : ℕ => Piece X (MildFramework.stepLength P k)) ∞),
        FiniteDimensional ℝ V ∧ (∀ x, J x ∈ C') ∧ (∀ g, (R g).1 ∈ V) ∧
        ∀ g n, (R g).2 n - F.stepOp w P k n ((R g).2 n) -
          (if n = 0 then F.stepFree P k (J (R g).1)
            else θ⁻¹ • F.stepFree P k (F.stepEnd P k ((R g).2 (n - 1)))) = g n

def ScaledMonodromyStatement : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (κ : ℝ),
    0 < κ → ∀ (F : ScaledMildFramework X κ) (ρ : X ≃ₗᵢ[ℝ] X), F.Commutes ρ →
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
      Real.exp (-(κ * P))

def ScaledTransferHolds : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (κ : ℝ),
    0 < κ → ∀ (F : ScaledMildFramework X κ) (ρ : X ≃ₗᵢ[ℝ] X), F.Commutes ρ →
    ∀ (w : ℝ → X) (P : ℝ), F.IsOrbit ρ w P →
    ∀ (C' : Submodule ℝ X), Dense (C' : Set X) → ∀ ε : ℝ, 0 < ε →
    ∃ u : ℝ → X, u 0 ∈ C' ∧ ‖u 0 - w 0‖ < ε ∧ F.IsMildOn u 0 1 ∧
      ∃ C κ' : ℝ, 0 < κ' ∧ ∀ t ∈ Ico (0 : ℝ) 1,
        ‖F.D (1 - t) (u t) - w (-log (1 - t))‖ ≤ C * (1 - t) ^ κ'

end Breakdown

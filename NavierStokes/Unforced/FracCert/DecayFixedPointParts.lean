/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StDecay
public import PDE.Analysis.Complex.Definitions

/-!
# Statements of the six parts of the fixed point identity of a rotating profile

## Motivation

The identity `V = T(V ⊗ V)` of a weak rotating profile is proved from pairings with test
fields. Which facts does that proof need? This module states them as six propositions, one
for each lemma. It serves the analogue with fractional dissipation of the step "a weak
profile is a profile" (question `unforced`).

## The idea

`U` is an element of the space `Freq.X` with all moments (every homogeneous Sobolev norm
of order `k ≥ 1` of its velocity is finite), `V = profileField U` its velocity field,
`T = farFieldOp α a` and `V ⊗ V = tensorSq V`. A weak rotating profile is a nonzero `U`
that satisfies the profile equation with the rate `a` against nice fields; a nice field is
the real inverse Fourier transform of a smooth symbol `m` of compact support with
`m(-ξ) = conj m(ξ)` and `ξ·m(ξ) = 0` that is zero near the origin. The difference
`Θ = V - T(V ⊗ V)` is shown to vanish by testing it against the fields `physField m` of all
such symbols without the condition `ξ·m(ξ) = 0`. For that one needs: a weighted `L²` bound
of `T(V ⊗ V)`; the value of the pairings of `V` and of `T(V ⊗ V)` with a nice field, which
are the same Duhamel integral; and that both fields are orthogonal to gradients. The
annulus statement is the conclusion of these.

## Main results

The module has only definitions: six propositions. In all of them `1 < α < 5/4`, except
`ProfileGradientFreeStatement`, which does not depend on `α`.

* **definition** `Breakdown.FracCert.FarFieldWeightedStatement`: for `U` with all moments,
  `(1+|y|)⁻¹ T(V ⊗ V)` is square integrable.
* **definition** `Breakdown.FracCert.ProfileMildFormStatement`: for a weak rotating profile
  `U` with all moments and a nice field `φ`,
  `∫ V·φ = -∫₀^∞ trilinear U U (heatField α (1 - e^(-τ)) (simAdj α a e^τ φ)) dτ`.
* **definition** `Breakdown.FracCert.FarFieldPairingStatement`: for `U` with all moments and
  a nice field `φ`, `∫ T(V ⊗ V)·φ` equals the same integral.
* **definition** `Breakdown.FracCert.ProfileGradientFreeStatement`: for `U` with all
  moments and a symbol `q` of the class above of the form `q(ξ) = c(ξ) ξ`,
  `∫ V · physField q = 0`.
* **definition** `Breakdown.FracCert.FarFieldGradientFreeStatement`: the same for
  `T(V ⊗ V)` in place of `V`.
* **definition** `Breakdown.FracCert.FixedPointAnnulusStatement`: for a weak rotating
  profile `U` with all moments and every symbol `m` of the class above,
  `∫ Θ · physField m = 0`.

## Relations

The propositions are proved by `Breakdown.FracCert.farFieldWeighted`,
`Breakdown.FracCert.profileMildForm`, `Breakdown.FracCert.farFieldPairing_of_regular`,
`Breakdown.FracCert.profileGradientFree`, `Breakdown.FracCert.farFieldGradientFree` and
`Breakdown.FracCert.fixedPointAnnulus_of`. `Breakdown.FracCert.profileFixedPoint_of_annulus`
derives the identity from them. The operators are defined in
`NavierStokes.Unforced.FracCert.StDecay`.

## What stays open

Nothing is proved here: the module has definitions only. The folder proves all six
propositions; `NavierStokes.Unforced.FracCert.Main` closes their hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.SmoothFlow

def FarFieldWeightedStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), HasAllMoments U →
    MemLp (fun y => (1 + ‖y‖)⁻¹ • farFieldOp α a (tensorSq (profileField U)) y) 2 volume

def FixedPointAnnulusStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U →
    ∀ m : Space → Coef, (∀ ξ, m (-ξ) = conjVec (m ξ)) → ContDiff ℝ ∞ m →
      HasCompactSupport m → (∃ r : ℝ, 0 < r ∧ ∀ ξ, ‖ξ‖ < r → m ξ = 0) →
      ∫ y, inner ℝ (profileField U y - farFieldOp α a (tensorSq (profileField U)) y) (physField m y) = 0

def ProfileMildFormStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), IsWeakRotatingProfile α a U → HasAllMoments U →
    ∀ φ, IsNiceField φ → ∫ y, inner ℝ (profileField U y) (φ y) =
      -∫ τ in Ioi (0 : ℝ), trilinear U U (heatField α (1 - Real.exp (-τ)) (simAdj α a (Real.exp τ) φ))

def FarFieldPairingStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), HasAllMoments U →
    ∀ φ, IsNiceField φ → ∫ y, inner ℝ (farFieldOp α a (tensorSq (profileField U)) y) (φ y) =
      -∫ τ in Ioi (0 : ℝ), trilinear U U (heatField α (1 - Real.exp (-τ)) (simAdj α a (Real.exp τ) φ))

def ProfileGradientFreeStatement : Prop :=
  ∀ U : X, HasAllMoments U →
    ∀ q : Space → Coef, (∀ ξ, q (-ξ) = conjVec (q ξ)) → ContDiff ℝ ∞ q →
      HasCompactSupport q → (∃ r : ℝ, 0 < r ∧ ∀ ξ, ‖ξ‖ < r → q ξ = 0) →
      (∃ c : Space → ℂ, ∀ ξ, q ξ = c ξ • freqVec ξ) →
      ∫ y, inner ℝ (profileField U y) (physField q y) = 0

def FarFieldGradientFreeStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : X), HasAllMoments U →
    ∀ q : Space → Coef, (∀ ξ, q (-ξ) = conjVec (q ξ)) → ContDiff ℝ ∞ q →
      HasCompactSupport q → (∃ r : ℝ, 0 < r ∧ ∀ ξ, ‖ξ‖ < r → q ξ = 0) →
      (∃ c : Space → ℂ, ∀ ξ, q ξ = c ξ • freqVec ξ) →
      ∫ y, inner ℝ (farFieldOp α a (tensorSq (profileField U)) y) (physField q y) = 0

end Breakdown.FracCert

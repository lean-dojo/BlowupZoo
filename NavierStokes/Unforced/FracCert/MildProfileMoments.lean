/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StMildProfile
public import NavierStokes.Unforced.Frac.RExports
import PDE.Analysis.Complex.Definitions

/-!
# A weak rotating profile has all moments on the Fourier side

## Motivation

A weak rotating profile is an element of the space `X`, so only its gradient is known to be
square integrable. Its regularity needs `|ξ|ᵏ` times its symbol in `L²` for every `k ≥ 1`. This
module derives it from the smoothing of mild solutions. It serves the step "a weak rotating
profile is a profile" of the analogue with fractional dissipation (question `unforced`).

## The idea

The curve `u(s) = simOp α a (1 - s) U` is a mild solution of the fractional equation on
`[0, 3/4]` (first hypothesis). A mild solution has all moments at every positive time (second
hypothesis), so `u(1/2)` has all moments. The maps `simOp` form a group in `μ` (third
hypothesis), so `U = simOp α a 2 (u(1/2))`, and `simOp` keeps the property of having all
moments (fourth hypothesis).

## Main results

* **all** `Breakdown.FracCert.profileMoments_of`: assume `MildOfWeakProfileStatement`,
  `MildSmoothingStatement`, `SimOpComposeStatement` and `SimOpMomentsStatement`. Then for
  `1 < α < 5/4` every weak rotating profile `U` satisfies `HasAllMoments U`: for each `k ≥ 1`
  the integral of `|ξ|^{2k} |Û(ξ)|²` is finite, `Û` being the symbol of the field
  (`ProfileMomentsStatement`).

## Relations

The propositions are defined in `NavierStokes.Unforced.FracCert.StMildProfile` and
`NavierStokes.Unforced.FracCert.StatementsSmooth`; the framework of the fractional equation
comes from `Breakdown.Freq.fracFramework_holds` (`NavierStokes.Unforced.Frac.RExports`).
`NavierStokes.Unforced.FracCert.Main` supplies the hypotheses and passes the result to
`Breakdown.FracCert.weakToProfile_of`.

## What stays open

The four hypotheses are propositions that other modules of the folder prove.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq

theorem profileMoments_of (h1 : MildOfWeakProfileStatement) (h2 : MildSmoothingStatement)
    (h3 : SimOpComposeStatement) (h4 : SimOpMomentsStatement) : ProfileMomentsStatement := by
  intro α hα hα' a U hU
  obtain ⟨⟨F, hG, hK, -⟩, -⟩ := Freq.fracFramework_holds α hα
  have hF : IsConcreteFrame α F := ⟨hG, hK⟩
  have hmild := h1 α hα hα' a U hU F hF (3 / 4) (by norm_num) (by norm_num)
  have hhalf := h2 α hα hα' F hF _ (3 / 4) (by norm_num) hmild (1 / 2) ⟨by norm_num, by norm_num⟩
  have hmom := h4 α a 2 hα (by norm_num) _ hhalf
  obtain ⟨hone, hcomp⟩ := h3 α a hα
  have heq : simOp α a 2 (simOp α a (1 - 1 / 2) U) = U := by
    rw [hcomp 2 (1 - 1 / 2) (by norm_num) (by norm_num)]
    have : (2 : ℝ) * (1 - 1 / 2) = 1 := by norm_num
    rw [this, hone]
  rw [heq] at hmom
  exact hmom

end Breakdown.FracCert

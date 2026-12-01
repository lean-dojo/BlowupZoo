/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.NovemberOddBridge
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.OddLamChecks
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.RowKernel

/-!
# The program of the eigenfunction with the generated literals

## Motivation

The row checks of the forcing fields of (4.57) of arXiv:2509.25116v3 (p. 40) run `eigenKernel`
with the generated literals `forcingLamLit` and `forcingMomentLit`. Do the facts about
`eigenKernel` that hold for all checked literals hold for these?

## The idea

Yes: the generated theorem `forcingLam_check` is the hypothesis `OddLamChecked forcingLamLit`.
So the coefficient rows are those of the odd class, the program is valid once the stored
numerators are bounded, and the bridge of the odd class applies at every node whose stages pass
their guard.

## Main results

All for the November data (one example).

* `forcingLam_checked`: `OddLamChecked forcingLamLit`.
* `forcingEigenKernel_oddLamRows`: the coefficient rows of
  `eigenKernel forcingLamLit forcingMomentLit` are those of the odd class on the scale `2⁵⁶`.
* `forcingEigenKernel_valid`: the program is valid, from `EigenRowsFit 112`.
* `abs_forcingLaterValue_sub_cosPart_le`: the bridge of the odd class for this program.

## Relations

`forcingLam_check` (`ExactCert/ForcingGram/OddLamChecks.lean`, generated), `forcingLamLit`,
`forcingMomentLit` (`ExactCert/ForcingGram/OddLam.lean`, `Moment.lean`), `eigenKernel_lam`,
`eigenKernel_valid`, `abs_eigenLaterValue_sub_cosPart_le`
(`Exact/Transport/NovemberOddBridge.lean`). The symmetry and the parity of the parts of this
program are `cosPartVal_symm_odd`, `cosPartVal_parity_odd` (`Exact/Transport/OddLaurent.lean`)
with `forcingEigenKernel_oddLamRows`.

## What stays open

`EigenRowsFit 112` and the distance of the raw eigenfunction to the stored numerators are
hypotheses, as in `Exact/Transport/NovemberOddBridge.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.FiniteRank.Laurent
open NavierStokes.Nonuniqueness.FiniteRank.Laurent.LaurentKernel

/-- The generated literals of the coefficient rows pass the check. -/
theorem forcingLam_checked : OddLamChecked forcingLamLit :=
  fun _ hg _ hl ↦ forcingLam_check hg hl

/-- The coefficient rows of the program of the eigenfunction with the generated literals are
the rounded Laurent coefficients of the odd class on the scale `2⁵⁶`. -/
theorem forcingEigenKernel_oddLamRows :
    (eigenKernel forcingLamLit forcingMomentLit).OddLamRows 56 :=
  (eigenKernel_lam forcingLamLit forcingMomentLit forcingLam_checked).1

/-- The program of the eigenfunction with the generated literals is valid with the data bound
`2¹⁴²` and the coefficient bound `2⁶⁸`, when the stored numerators are at most `2¹¹²`. -/
theorem forcingEigenKernel_valid (h : EigenRowsFit 112) :
    (eigenKernel forcingLamLit forcingMomentLit).Valid (2 ^ 142) (2 ^ 68) :=
  eigenKernel_valid forcingLamLit forcingMomentLit forcingLam_checked h

/-- **The later columns and the swirl of an odd field against the cosine parts of the program of
the row checks**: `abs_eigenLaterValue_sub_cosPart_le` for the generated literals. -/
theorem abs_forcingLaterValue_sub_cosPart_le (hfit : EigenRowsFit 112)
    {B : SpectralProfile.Eigenpair.CandidateCoefficients
      (eigenKernel forcingLamLit forcingMomentLit).M
      (eigenKernel forcingLamLit forcingMomentLit).L} {εd : ℝ}
    (hB : (eigenKernel forcingLamLit forcingMomentLit).LaterData B 0 150 εd) {a : ℕ}
    (hstage : ∀ A < 3, ∀ βk : Bool,
      signedGuardCheck (eigenKernel forcingLamLit forcingMomentLit).w₁ eigenStageGuard
        ((eigenKernel forcingLamLit forcingMomentLit).F *
          (eigenKernel forcingLamLit forcingMomentLit).L)
        ((eigenKernel forcingLamLit forcingMomentLit).stageOne a A βk) = true)
    {Tang : ℕ → ℝ}
    (hTa : ∀ κ < 7, ∀ (l : Fin (eigenKernel forcingLamLit forcingMomentLit).L) (θ : ℝ),
      |oddAngularPart (eigenKernel forcingLamLit forcingMomentLit).L κ (trigModes θ) l| ≤
        Tang κ) (v : Fin 10) (θ : ℝ) :
    |tableTransportedValues B.laterVelocityTrig
        ((a : ℝ) * Real.pi / (2 * (eigenKernel forcingLamLit forcingMomentLit).N)) θ v -
      sinFactor v θ * laurentCos (eigenKernel forcingLamLit forcingMomentLit).T
        (fun i ↦ ((eigenKernel forcingLamLit forcingMomentLit).cosPartVal a v 0 i : ℝ) /
          2 ^ 56) θ| ≤
      oddPartError (eigenKernel forcingLamLit forcingMomentLit) Tang 0 150 56 56 (2 ^ 68)
        ((slotBias eigenStageGuard : ℕ) : ℝ) εd v :=
  abs_eigenLaterValue_sub_cosPart_le forcingLamLit forcingMomentLit forcingLam_checked hfit hB
    hstage hTa v θ

end NavierStokes.Nonuniqueness.Exact.November

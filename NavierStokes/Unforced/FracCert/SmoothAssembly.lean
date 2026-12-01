/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StatementsSmooth
public import PDE.Analysis.Complex.Definitions

/-!
# A mild solution of the fractional equation has all moments at positive times

## Motivation

A weak rotating profile generates a mild solution of the fractional equation in the space
`X`. To show that the profile is smooth one shows that a mild solution, at every positive
time, has `|ξ|ᵏ` times its symbol in `L²` for every `k ≥ 1`. This module assembles the
induction from its three steps. It serves the step "a weak rotating profile is a profile" of
the analogue with fractional dissipation (question `unforced`).

## The idea

Let `u` be a mild solution on `[0, t]`. It is continuous, so its norm in `X`, which is the
moment of order one, is bounded. The first gain bounds the moment of order `α + 1/2` on
`[σ, t]` for each `σ > 0`. Since `α + 1/2 > 3/2`, this and the moment of order one bound the
`L¹` norm of the symbol. The moment step then raises the order by one, as long as the `L¹`
norm and the previous moment are bounded on every `[σ, t]`. Induction on `k` gives all moments
at the time `σ`.

## Main results

* **all** `Breakdown.FracCert.mildSmoothing_of`: assume `MildFirstGainStatement`,
  `SupFromGainStatement` and `MildMomentStepStatement`. Then for `1 < α < 5/4`, a framework
  with the heat flow and the bilinear term of the fractional equation, a mild solution `u` on
  `[0, t]` and `0 < σ ≤ t`, the element `u σ` has all moments (`MildSmoothingStatement`).

The other 3 declarations are private.

## Relations

The four propositions are defined in `NavierStokes.Unforced.FracCert.StatementsSmooth`. The
hypotheses are proved in `NavierStokes.Unforced.FracCert.SmoothFirstGain`,
`NavierStokes.Unforced.FracCert.SmoothSupGain` and
`NavierStokes.Unforced.FracCert.SmoothMomentStep`. `NavierStokes.Unforced.FracCert.Main` passes
the result to `Breakdown.FracCert.profileMoments_of`.

## What stays open

Nothing beyond the three hypotheses, which the modules named above prove.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.SmoothFlow

private theorem lintegral_enorm_sq_eq (x : X) :
    ∫⁻ ξ, ‖(x : L2C) ξ‖ₑ ^ 2 = ENNReal.ofReal ‖x‖ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := ((x : L2C) : Space → Coef))
    (p := 2) two_ne_zero (Lp.aestronglyMeasurable _)
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h
  rw [← h, show ‖x‖ = ‖(x : L2C)‖ from rfl, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

private theorem weight_sq_le (ξ : Space) (v : Coef) :
    ‖ξ‖ ^ (2 * 1) * (|(2 * π * ‖ξ‖)⁻¹| * ‖v‖) ^ 2 ≤ (2 * π)⁻¹ ^ 2 * ‖v‖ ^ 2 := by
  rcases eq_or_ne ‖ξ‖ 0 with h | h
  · simp [h]
    positivity
  · have hp : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    have e : ‖ξ‖ ^ (2 * 1) * |(2 * π * ‖ξ‖)⁻¹| ^ 2 = (2 * π)⁻¹ ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      field_simp
    rw [mul_pow, ← mul_assoc, e]

private theorem homNormSq_one_le (x : X) :
    homNormSq 1 (symbolX x) ≤ ENNReal.ofReal ((2 * π)⁻¹ ^ 2) * ENNReal.ofReal ‖x‖ ^ 2 := by
  unfold homNormSq symbolX
  rw [← lintegral_enorm_sq_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  simp only [← ofReal_norm, norm_smul, Real.norm_eq_abs]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (weight_sq_le ξ _)

theorem mildSmoothing_of (h1 : MildFirstGainStatement) (h2 : SupFromGainStatement)
    (h3 : MildMomentStepStatement) : MildSmoothingStatement := by
  intro α hα1 hα2 F hF u t ht hu σ hσ
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  set A : ℝ≥0∞ := ENNReal.ofReal ((2 * π)⁻¹ ^ 2) * ENNReal.ofReal B ^ 2 with hA
  have hAt : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hH1 : ∀ s ∈ Icc 0 t, homNormSq 1 (symbolX (u s)) ≤ A := by
    intro s hs
    refine (homNormSq_one_le _).trans ?_
    rw [hA]
    gcongr
    exact hB s hs
  obtain ⟨C2, hC2⟩ := h2 (α + 1 / 2) (by linarith)
  have hW : ∀ σ ∈ Ioc 0 t, ∃ C : ℝ, ∀ s ∈ Icc σ t,
      freqL1Norm (symbolX (u s)) ≤ ENNReal.ofReal C := by
    intro σ' hσ'
    obtain ⟨C1, hC1⟩ := h1 α hα1 hα2 F hF u t ht hu σ' hσ'
    set E : ℝ≥0∞ := ENNReal.ofReal C2 * (A ^ (1 / 2 : ℝ) + ENNReal.ofReal C1 ^ (1 / 2 : ℝ)) with hEd
    have hE : E ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) hAt,
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top⟩)
    refine ⟨E.toReal, fun s hs => ?_⟩
    rw [ENNReal.ofReal_toReal hE]
    have hs0 : s ∈ Icc 0 t := ⟨hσ'.1.le.trans hs.1, hs.2⟩
    refine (hC2 (u s) ((hC1 s hs).trans_lt ENNReal.ofReal_lt_top)).trans ?_
    rw [hEd]
    gcongr
    · exact hH1 s hs0
    · exact hC1 s hs
  have key : ∀ k : ℕ, 1 ≤ k → ∀ σ ∈ Ioc 0 t, ∃ C : ℝ, ∀ s ∈ Icc σ t,
      homNormSq k (symbolX (u s)) ≤ ENNReal.ofReal C := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro σ' hσ'
      refine ⟨A.toReal, fun s hs => ?_⟩
      rw [ENNReal.ofReal_toReal hAt]
      exact hH1 s ⟨hσ'.1.le.trans hs.1, hs.2⟩
    | succ k hk ih =>
      refine h3 α hα1 hα2 F hF u t ht hu k hk ?_
      intro σ' hσ'
      obtain ⟨Cw, hw⟩ := hW σ' hσ'
      obtain ⟨Ck, hCk⟩ := ih σ' hσ'
      refine ⟨(ENNReal.ofReal Cw + ENNReal.ofReal Ck).toReal, fun s hs => ?_⟩
      rw [ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)]
      exact add_le_add (hw s hs) (hCk s hs)
  intro k hk
  obtain ⟨C, hC⟩ := key k hk σ hσ
  exact (hC σ ⟨le_rfl, hσ.2⟩).trans_lt ENNReal.ofReal_lt_top

end Breakdown.FracCert

/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Profile.StatementsSlice

/-!
# Time slices of a profile: decay, and a bound for the self-similar time derivative

Each time slice `W(s)` of a similarity profile is a decay field, and the combination
`∂ₛW + ½ W + ½ (y·∇)W`, the time derivative in physical variables up to a factor, decays like
`(1 + |y|)⁻³`. The main results are `Breakdown.sliceDecay_holds` (`SliceDecay`) and
`Breakdown.similarityDerivBound_holds` (`SimilarityDerivBound`), where the proof gives the constant
`6C + C²`. `NavierStokes.Unforced.Profile.Orbit` passes the first to `Breakdown.physicalMild_holds`
and the second to `Breakdown.physicalDifference_holds` and `Breakdown.physicalPairingDeriv_holds`.

## Motivation

The notion of a realization applies to decay fields, and the estimates for the profile in
physical variables need a bound for its time derivative. The module derives both from the
definition of a similarity profile: each time slice `W(s)` is a decay field, and the
combination `∂ₛW + ½ W + ½ (y·∇)W`, which is the time derivative in physical variables up to
a factor, decays like `(1 + |y|)⁻³`. It serves step 1 of the chain, from a profile to an
orbit (question `unforced`). The chains space, torus, weak and cell reach the module.

## The idea

A similarity profile has `‖∇ʲW(s, y)‖ ≤ C/(1 + |y|)^(j+1)` for `j = 0, 1, 2` and
`‖∇q(s, y)‖ ≤ C/(1 + |y|)³`. The cases `j = 0, 1`, with smoothness and zero divergence, are
the definition of a decay field. For the second claim use the profile equation:
`∂ₛW + ½ W + ½ (y·∇)W = ΔW - (W·∇)W - ∇q`. The three terms on the right are bounded by
`3C/(1 + |y|)³`, `C²/(1 + |y|)³` and `3C/(1 + |y|)³`. No bound on `∂ₛW` itself is assumed.

## Main results

* **all** `Breakdown.sliceDecay_holds`: for every similarity profile `(W, q)` with constant
  `C` and every `s`, the field `W(s)` is a decay field (`SliceDecay`).
* **all** `Breakdown.similarityDerivBound_holds`: for every similarity profile there is `K`
  (the proof gives `6C + C²`) with
  `‖∂ₛW(s, y) + ½ W(s, y) + ½ (y·∇)W(s, y)‖ ≤ K/(1 + ‖y‖)³` for all `s`, `y`
  (`SimilarityDerivBound`).

The other six declarations are private.

## Relations

The structure `Breakdown.IsSimilarityProfile` and the statements are defined in
`NavierStokes.Unforced.Profile.StatementsSlice`. `NavierStokes.Unforced.Profile.Orbit` passes
the first theorem to `Breakdown.physicalMild_holds` and `Breakdown.embeddedOrbitOfParts_holds`,
and the second to `Breakdown.physicalDifference_holds` and
`Breakdown.physicalPairingDeriv_holds`.

## What stays open

Nothing: both statements are proved for every similarity profile. That a similarity profile
exists is not shown in the library.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

private lemma norm_advectionAt_le (v : Space → Space) (x : Space) :
    ‖advectionAt v x‖ ≤ ‖fderiv ℝ v x‖ * ‖v x‖ :=
  (fderiv ℝ v x).le_opNorm (v x)

/-- Every time slice `W(s)` of a similarity profile is a decay field. The proof reads the clauses
off the definition of a similarity profile: smoothness, zero divergence, and the decay of `W(s)` and
of `∇W(s)`, which are the cases `j = 0` and `j = 1` of its field `decay`. -/
theorem sliceDecay_holds : SliceDecay := by
  intro W q C h s
  refine ⟨contDiff_slice h.smooth s, h.div s, C, fun y => ⟨?_, ?_⟩⟩
  · have h0 := h.decay s y 0 (by norm_num)
    simpa using h0
  · have h1 := h.decay s y 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at h1
    simpa using h1

/-- The combination `∂ₛW + ½ W + ½ (y·∇)W` of a similarity profile is at most `K/(1 + ‖y‖)³` in
norm, for some `K`. The proof replaces the combination by `ΔW - (W·∇)W - ∇q` with the profile
equation and bounds the three terms by `3C/(1 + ‖y‖)³`, `C²/(1 + ‖y‖)³` and `3C/(1 + ‖y‖)³`, from
the decay of the profile, which gives `K = 6 C + C²`. -/
theorem similarityDerivBound_holds : SimilarityDerivBound := by
  intro W q C h
  refine ⟨6 * C + C ^ 2, fun s y => ?_⟩
  set t : ℝ := 1 + ‖y‖ with ht
  have tpos : 0 < t := by positivity
  have e : deriv (fun σ => W σ y) s + (1 / 2 : ℝ) • W s y + (1 / 2 : ℝ) • fderiv ℝ (W s) y y
      = sumSecondPartialsAt (W s) y - advectionAt (W s) y - gradientAt (q s) y := by
    have hr := h.residual s y
    calc deriv (fun σ => W σ y) s + (1 / 2 : ℝ) • W s y + (1 / 2 : ℝ) • fderiv ℝ (W s) y y
        = deriv (fun σ => W σ y) s + (1 / 2 : ℝ) • W s y + (1 / 2 : ℝ) • fderiv ℝ (W s) y y
          - SimilarityResidual W q s y := by rw [hr, sub_zero]
      _ = sumSecondPartialsAt (W s) y - advectionAt (W s) y - gradientAt (q s) y := by
          unfold SimilarityResidual
          abel
  rw [e]
  have h0 : ‖W s y‖ ≤ C / t ^ 1 := by
    have := h.decay s y 0 (by norm_num)
    simpa using this
  have h1 : ‖fderiv ℝ (W s) y‖ ≤ C / t ^ 2 := by
    have := h.decay s y 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at this
    simpa using this
  have h2 : ‖iteratedFDeriv ℝ 2 (W s) y‖ ≤ C / t ^ 3 := h.decay s y 2 (by norm_num)
  have hp : ‖fderiv ℝ (q s) y‖ ≤ C / t ^ 3 := h.decay_pressure s y
  have hL := norm_sumSecondPartialsAt_le (W s) y
  have hG := norm_gradientAt_le (q s) y
  have hA := norm_advectionAt_le (W s) y
  have hA' : ‖advectionAt (W s) y‖ ≤ C / t ^ 2 * (C / t ^ 1) := by
    refine hA.trans ?_
    exact mul_le_mul h1 h0 (norm_nonneg _) ((norm_nonneg _).trans h1)
  have hsum : ‖sumSecondPartialsAt (W s) y - advectionAt (W s) y - gradientAt (q s) y‖
      ≤ ‖sumSecondPartialsAt (W s) y‖ + ‖advectionAt (W s) y‖ + ‖gradientAt (q s) y‖ := by
    refine (norm_sub_le _ _).trans ?_
    gcongr
    exact norm_sub_le _ _
  have eq1 : C / t ^ 2 * (C / t ^ 1) = C ^ 2 / t ^ 3 := by
    field_simp
  have eq2 : (6 * C + C ^ 2) / t ^ 3 = 3 * (C / t ^ 3) + C ^ 2 / t ^ 3 + 3 * (C / t ^ 3) := by
    ring
  rw [eq2]
  rw [eq1] at hA'
  nlinarith [hsum, hL, hG, hA', h2, hp]

end Breakdown

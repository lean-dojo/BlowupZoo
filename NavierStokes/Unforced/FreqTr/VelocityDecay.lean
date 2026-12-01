/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
public import PDE.Analysis.Complex.Definitions

/-!
# The velocity of the symbol of a field with decay is the field

## Motivation

The velocity map `velocity : X → L⁶` is fixed by its values on symbols of test fields. A
profile is not a test field: it is smooth and decays like `1/(1 + |y|)`. Does the velocity of
its symbol give the profile back? The module proves this for all decay fields. The link
between the advection term and the trilinear form uses it. It serves the realization of the
equations on the Fourier side (step 1 of the chain; question `unforced`). Every headline chain
reaches it.

## The idea

Let `f` be a decay field. By density there are test fields `φ` with `embedX φ` close to
`embedX f` in `X`. The velocity map is continuous, so `velocity (embedX φ) = φ` is close to
`velocity (embedX f)` in `L⁶`. On the other side `φ - f` is a decay field, so the Sobolev
inequality gives `‖φ - f‖_{L⁶} ≤ S ‖∇(φ - f)‖_{L²} = S ‖embedX φ - embedX f‖`. Hence
`velocity (embedX f)` and `f` have distance zero in `L⁶`.

## Main results

* **all** `Breakdown.Freq.velocityDecay`: for every decay field `f`, almost everywhere
  `velocity (embedX f) = f` (`VelocityDecay`). Hypotheses: `VelocityExists`, `TestDense`,
  `TestSpanSpec`, `EmbedLinear`, `EmbedNorm` and `GradSixDecay`; two further ones are not used.

## Relations

The hypotheses are statements of `NavierStokes.Unforced.FreqTr.Statements`; the Sobolev
inequality is `Breakdown.Freq.gradSixDecay`. `NavierStokes.Unforced.FreqTr.Realization` closes
the theorem as `Breakdown.Freq.velocityDecay_holds`, which 15 modules use, and passes it to
`Breakdown.Freq.advectionTrilinear`.

The module uses the shared lemmas `Breakdown.isDecayField_of_isTestField` and `Breakdown.decay_sub`
of `NavierStokes.Unforced.Base.Realization`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

/-- If `VelocityExists`, `TestDense`, `TestSpanSpec`, `EmbedLinear`, `EmbedNorm` and `GradSixDecay`
hold, then `VelocityDecay` holds. It says that `velocity (embedX f) = f` almost everywhere for every
decay field `f`. The statement has two further hypotheses, `TestDenseGraph` and `EmbedMem`, which
the proof does not use. -/
theorem velocityDecay (h1 : VelocityExists) (_h2 : TestDenseGraph) (h3 : TestDense)
    (h4 : TestSpanSpec) (h5 : EmbedLinear) (h6 : EmbedNorm) (h7 : GradSixDecay) (_h8 : EmbedMem) :
    VelocityDecay := by
  intro f hf
  have hV : VelocitySpec velocity := by
    have hex : ∃ V, VelocitySpec V := h1
    unfold velocity
    rw [dite_eq_left hex]
    exact hex.choose_spec
  obtain ⟨S, hS⟩ := h7
  have hf6 : MemLp f 6 volume := (hS f hf).1
  have key : velocity (embedX f) = hf6.toLp f := by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set K : ℝ := ‖(velocity : X →L[ℝ] L6R)‖ + |S| + 1 with hKdef
    have hK : 0 < K := by positivity
    obtain ⟨x, hxball, hxs⟩ := Metric.dense_iff.mp h3 (embedX f) (ε / K) (div_pos hε hK)
    obtain ⟨φ, hφ, rfl⟩ := h4 x hxs
    have hφd := isDecayField_of_isTestField hφ
    have hφ6 : MemLp φ 6 volume := (hS φ hφd).1
    have hdiff : IsDecayField (φ - f) := decay_sub hφd hf
    have hb := (hS (φ - f) hdiff).2
    have hn : Real.sqrt (∫ y, ∑ i : Fin 3, ‖fderiv ℝ (φ - f) y (unitVector i)‖ ^ 2) =
        ‖embedX φ - embedX f‖ := by
      rw [← h5.2.1 φ f hφd hf, ← h6 _ hdiff, Real.sqrt_sq (norm_nonneg _)]
    have hL : ‖hφ6.toLp φ - hf6.toLp f‖ = (eLpNorm (φ - f) 6 volume).toReal := by
      rw [← MemLp.toLp_sub, Lp.norm_toLp]
    have hvφ : velocity (embedX φ) = hφ6.toLp φ := by
      rw [hV φ hφ]
      unfold toLpOrZero
      rw [dite_eq_left hφ6]
    have hd : ‖embedX φ - embedX f‖ < ε / K := by
      rw [← dist_eq_norm]
      exact hxball
    have hd' : ‖embedX f - embedX φ‖ = ‖embedX φ - embedX f‖ := norm_sub_rev _ _
    have hA : ‖velocity (embedX f) - velocity (embedX φ)‖ ≤
        ‖(velocity : X →L[ℝ] L6R)‖ * ‖embedX φ - embedX f‖ := by
      rw [← map_sub, ← hd']
      exact ContinuousLinearMap.le_opNorm _ _
    have hB : ‖hφ6.toLp φ - hf6.toLp f‖ ≤ |S| * ‖embedX φ - embedX f‖ := by
      rw [hL, ← hn]
      refine hb.trans ?_
      rw [hn]
      exact mul_le_mul_of_nonneg_right (le_abs_self S) (norm_nonneg _)
    have hsplit : velocity (embedX f) - hf6.toLp f =
        (velocity (embedX f) - velocity (embedX φ)) + (hφ6.toLp φ - hf6.toLp f) := by
      rw [hvφ]
      abel
    have hKd : K * ‖embedX φ - embedX f‖ ≤ ε := by
      have := (mul_lt_mul_of_pos_left hd hK).le
      rwa [mul_div_cancel₀ _ hK.ne'] at this
    rw [hsplit, zero_add]
    calc _ ≤ ‖velocity (embedX f) - velocity (embedX φ)‖ + ‖hφ6.toLp φ - hf6.toLp f‖ :=
          norm_add_le _ _
      _ ≤ ‖(velocity : X →L[ℝ] L6R)‖ * ‖embedX φ - embedX f‖ + |S| * ‖embedX φ - embedX f‖ :=
          add_le_add hA hB
      _ ≤ K * ‖embedX φ - embedX f‖ := by
          rw [hKdef, ← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ ε := hKd
  rw [key]
  exact hf6.coeFn_toLp

end Breakdown.Freq

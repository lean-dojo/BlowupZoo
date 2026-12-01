/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Weak.StatementsTime
public import NavierStokes.Unforced.FreqTr.MildOfWeak
import PDE.Analysis.Complex.Definitions

/-!
# On good times a weak solution equals its Duhamel expression

The weak form tested against the heat flow gives the Duhamel formula only after pairing with
smoothed elements, and here we remove the smoothing. The main result is
`Breakdown.WeakProfile.varConstGood_holds`, the proposition `VarConstGood`: if `BilinIntegrable` and
`VarConstInner` hold, then for a bounded curve `y` in `X`, a good set `E` and `t₀ ≤ t` in `E`,
`varConst y t₀ t = y t`. `Breakdown.breakdownOnSpace_of_weak` in `NavierStokes.Unforced.Weak.Main`
supplies it to `Breakdown.WeakProfile.weakOrbitOfParts_holds`.

## Motivation

The weak form tested against the heat flow gives the Duhamel formula only after pairing with
smoothed elements. This module removes the smoothing: on good times the curve itself equals its
Duhamel expression. It serves the step from a weak profile to an orbit, for the breakdown on
`ℝ³` from a weak profile (question `unforced`).

## The idea

Let `Z` be the difference between `y(t)` and the Duhamel expression of `y` from `t₀` at the
time `t`. The paired identity, with the test element `ψ = Z`, and the semigroup and shift rules
of the heat operator give `⟨Z, heat(ε) Z⟩ = 0` for every `ε > 0`. As `ε` tends to zero,
`heat(ε) Z` tends to `Z`, so `‖Z‖² = 0`.

## Main results

* **all** `Breakdown.WeakProfile.varConstGood_holds`: given the propositions `BilinIntegrable`
  and `VarConstInner`, for every curve `y` in `X` that is bounded on `(l, r)` and measurable up
  to a null set, every good set `E`, and all `t₀ ≤ t` in `E`, the Duhamel expression of `y` from
  `t₀` at the time `t` equals `y(t)`. This is the proposition `VarConstGood`.

## Relations

Uses the propositions of `NavierStokes.Unforced.Weak.StatementsTime` and the theorems on the
heat semigroup of the Fourier realization through `NavierStokes.Unforced.FreqTr.MildOfWeak`.
Used by `NavierStokes.Unforced.Weak.Main` and `NavierStokes.Unforced.CertTorus.TopStatements`.

## What stays open

`BilinIntegrable` and `VarConstInner` are hypotheses of the statement; the modules of the same
names in this folder prove them.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.WeakProfile

open Freq Freq.Internal.MildOfWeak

/-- On good times a bounded weak solution equals its Duhamel expression. In full, `VarConstGood`: if
`BilinIntegrable` and `VarConstInner` hold, then for every curve `y` in `X` that is bounded on
`(l, r)` and measurable up to a null set, every good set `E` and all `t₀ ≤ t` in `E`,
`varConst y t₀ t = y t`. The proof sets `Z = y t - varConst y t₀ t`, gets `⟨Z, heatX ε Z⟩ = 0` for
every `ε > 0` from the paired identity with `ψ = Z` and the semigroup and shift rules of the heat
operator, and lets `ε → 0`, which gives `‖Z‖² = 0`. -/
theorem varConstGood_holds : VarConstGood := by
  intro hBI hDI y l r M E hM hy hE t₀ ht₀ t ht htt
  have h5 := heat_holds
  have h9 := bilinShift_holds
  have hl : l < t₀ := (hE.sub ht₀).1
  have hr : t < r := (hE.sub ht).2
  have hint : IntervalIntegrable (fun τ => bilinX (t - τ) (y τ) (y τ)) volume t₀ t := by
    have := hBI y l r M hM hy t₀ t 0 hl htt hr le_rfl
    simpa only [add_zero] using this
  obtain ⟨Z, hZ⟩ : ∃ Z : X, Z = y t - heatX (t - t₀) (y t₀) -
      ∫ τ in t₀..t, bilinX (t - τ) (y τ) (y τ) := ⟨_, rfl⟩
  have key : ∀ ε, 0 < ε → inner ℝ Z (heatX ε Z) = 0 := by
    intro ε hε
    have hd := hDI hBI y l r M E hM hy hE t₀ ht₀ t ht htt ε hε Z
    have e1 : inner ℝ (heatX (t - t₀) (y t₀)) (heatX ε Z) =
        inner ℝ (y t₀) (heatX (t - t₀ + ε) Z) := by
      refine (h5.2.2.2.2.1 _ _ _).trans ?_
      rw [h5.2.1 (t - t₀) ε (sub_nonneg.2 htt) hε.le, ContinuousLinearMap.comp_apply]
    have e2 : inner ℝ (∫ τ in t₀..t, bilinX (t - τ) (y τ) (y τ)) (heatX ε Z) =
        ∫ τ in t₀..t, inner ℝ (bilinX (t - τ + ε) (y τ) (y τ)) Z := by
      refine (inner_intervalIntegral hint (heatX ε Z)).trans ?_
      apply intervalIntegral.integral_congr_ae
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton t)] with s hs hs'
      rw [uIoc_of_le htt] at hs'
      have hlt : s < t := lt_of_le_of_ne hs'.2 hs
      refine (h5.2.2.2.2.1 ε _ Z).symm.trans ?_
      have hb := h9 ε (t - s) hε.le (sub_pos.2 hlt) (y s) (y s)
      rw [add_comm ε (t - s)] at hb
      exact congrArg (fun q => inner ℝ q Z) hb
    have s0 : inner ℝ Z (heatX ε Z) = inner ℝ (y t - heatX (t - t₀) (y t₀) -
        ∫ τ in t₀..t, bilinX (t - τ) (y τ) (y τ)) (heatX ε Z) :=
      congrArg (fun q => inner ℝ q (heatX ε Z)) hZ
    have s1 := inner_sub_left (𝕜 := ℝ) (y t - heatX (t - t₀) (y t₀))
      (∫ τ in t₀..t, bilinX (t - τ) (y τ) (y τ)) (heatX ε Z)
    have s2 := inner_sub_left (𝕜 := ℝ) (y t) (heatX (t - t₀) (y t₀)) (heatX ε Z)
    linarith [s0, s1, s2, e1, e2, hd]
  have hZ0 : Z = 0 := by
    have hc : ContinuousWithinAt (fun ε => heatX ε Z) (Ici 0) 0 :=
      h5.2.2.2.1 Z 0 (mem_Ici.2 (le_refl (0 : ℝ)))
    have hlim : Filter.Tendsto (fun ε => inner ℝ Z (heatX ε Z)) (nhdsWithin 0 (Ioi 0))
        (nhds (inner ℝ Z (heatX 0 Z))) :=
      Filter.Tendsto.inner (𝕜 := ℝ) tendsto_const_nhds (hc.mono Ioi_subset_Ici_self).tendsto
    rw [h5.1, ContinuousLinearMap.id_apply] at hlim
    have h0 : Filter.Tendsto (fun ε => inner ℝ Z (heatX ε Z)) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε hε => (key ε hε).symm)
    exact inner_self_eq_zero.1 (tendsto_nhds_unique hlim h0)
  rw [hZ, sub_sub, sub_eq_zero] at hZ0
  exact hZ0.symm

end Breakdown.WeakProfile

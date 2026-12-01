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
# The Duhamel expression of a weak solution is a mild solution

Suppose a curve `y` in `X`, bounded and measurable on `(l, r)`, equals its Duhamel expression
`z = varConst y t₀` at almost every time of `[t₀, r)`. `Breakdown.WeakProfile.mildFromGood_holds`
shows that, given `BilinIntegrable`, if `z` is continuous on `[t₀, r)`, then `z` is a mild solution
on `[a, b]` for all `t₀ ≤ a < b < r`. The proof replaces `y` by `z` under the integral and restarts
at `a` with the semigroup law of the heat flow and its shift rule for the bilinear term.
`NavierStokes.Unforced.Weak.Main` uses it.

## Motivation

On a set of times of full measure a weak solution equals its Duhamel expression. Does the
Duhamel expression, which is defined and continuous for all times, satisfy the mild equation of
the framework? This module proves it. It serves the step from a weak profile to an orbit, for
the breakdown on `ℝ³` from a weak profile (question `unforced`).

## The idea

Let `z` be the Duhamel expression of `y` from the time `t₀`, continuous on `[t₀, r)`, with
`z(t) = y(t)` for the good times `t ≥ t₀`, which have full measure. In the integral
`∫ bilin(t - τ)(y(τ), y(τ)) dτ` the curve `y` can be replaced by `z`, since they differ on a null
set. To restart at a later time `a`, the integral over `[t₀, t]` is split at `a`, and the
semigroup law of the heat operator together with the shift rule
`heat(s) bilin(τ) = bilin(s + τ)` turns the part before `a` into `heat(t - a) z(a)`.

## Main results

* **all** `Breakdown.WeakProfile.mildFromGood_holds`: given the proposition `BilinIntegrable`,
  let `y` be bounded on `(l, r)` and measurable up to a null set, `E` a subset of `(l, r)` of
  full measure, and `t₀` in `(l, r)`. If the Duhamel expression `z` of `y` from `t₀` is
  continuous on `[t₀, r)` and `z(t) = y(t)` for all `t ≥ t₀` in `E`, then `z` is a mild solution
  on `[a, b]` for all `t₀ ≤ a < b < r`. This is the proposition `MildFromGood`.

## Relations

Uses the propositions of `NavierStokes.Unforced.Weak.StatementsTime` and the theorems of the
Fourier realization on the heat semigroup and the bilinear term, through
`NavierStokes.Unforced.FreqTr.MildOfWeak`. Used by `NavierStokes.Unforced.Weak.Main` and
`NavierStokes.Unforced.CertTorus.TopStatements`.

## What stays open

`BilinIntegrable`, the continuity of the Duhamel expression and its agreement with `y` on `E`
are hypotheses; the modules `BilinIntegrable`, `ContinuousVarConst` and `VarConstGood` of this
folder prove them.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.WeakProfile

open Freq Freq.Internal.MildOfWeak

/-- If `BilinIntegrable` holds, a continuous Duhamel expression that agrees with its curve on a set
of full measure is a mild solution. Let `y` be bounded on `(l, r)` and measurable up to a null set,
`E` of full measure in `(l, r)`, `t₀` in `(l, r)` and `z = varConst y t₀`, continuous on `[t₀, r)`
with `z t = y t` for `t ≥ t₀` in `E`. Then `IsMildX z a b` for `t₀ ≤ a < b < r` (the proposition
`MildFromGood`), and `BilinIntegrable` says that `τ ↦ bilinX (t - τ + ε) (y τ) (y τ)` is integrable
on `[t₀, t]` for `ε ≥ 0`. -/
theorem mildFromGood_holds : MildFromGood := by
  intro hBI y l r M t₀ E hM hy hsub hnull ht₀ hc hgood a b hta0 hab hbr
  have h5 := heat_holds
  have h9 := bilinShift_holds
  have hIcc : Icc a b ⊆ Ico t₀ r := fun s hs => ⟨hta0.trans hs.1, hs.2.trans_lt hbr⟩
  have hcab : ContinuousOn (varConst y t₀) (Icc a b) := hc.mono hIcc
  refine ⟨hcab, fun t ht => ⟨bilin_intervalIntegrable bilin_holds.2 bilinCont_holds hcab ht, ?_⟩⟩
  have htr : t < r := ht.2.trans_lt hbr
  have hIt : IntervalIntegrable (fun τ => bilinX (t - τ) (y τ) (y τ)) volume t₀ t := by
    have := hBI y l r M hM hy t₀ t 0 ht₀.1 (hta0.trans ht.1) htr le_rfl
    simpa only [add_zero] using this
  have hmem : a ∈ uIcc t₀ t := mem_uIcc_of_le hta0 ht.1
  have hIa : IntervalIntegrable (fun τ => bilinX (t - τ) (y τ) (y τ)) volume t₀ a :=
    hIt.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem)
  have hIat : IntervalIntegrable (fun τ => bilinX (t - τ) (y τ) (y τ)) volume a t :=
    hIt.mono_set (uIcc_subset_uIcc hmem right_mem_uIcc)
  have Ga : IntervalIntegrable (fun τ => bilinX (a - τ) (y τ) (y τ)) volume t₀ a := by
    have := hBI y l r M hM hy t₀ a 0 ht₀.1 hta0 (hab.trans hbr) le_rfl
    simpa only [add_zero] using this
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hIa hIat
  have e1 : heatX (t - a) (heatX (a - t₀) (y t₀)) = heatX (t - t₀) (y t₀) := by
    rw [← ContinuousLinearMap.comp_apply, ← h5.2.1 _ _ (sub_nonneg.2 ht.1) (sub_nonneg.2 hta0),
      show t - a + (a - t₀) = t - t₀ by ring]
  have e2 : heatX (t - a) (∫ τ in t₀..a, bilinX (a - τ) (y τ) (y τ)) =
      ∫ τ in t₀..a, bilinX (t - τ) (y τ) (y τ) := by
    refine (ContinuousLinearMap.intervalIntegral_comp_comm (heatX (t - a)) Ga).symm.trans ?_
    apply intervalIntegral.integral_congr_ae
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton a)] with s hs hs'
    rw [uIoc_of_le hta0] at hs'
    have hlt : s < a := lt_of_le_of_ne hs'.2 hs
    have hb := h9 (t - a) (a - s) (sub_nonneg.2 ht.1) (sub_pos.2 hlt) (y s) (y s)
    have hq : t - a + (a - s) = t - s := by ring
    refine hb.trans ?_
    exact congrArg (fun q => bilinX q (y s) (y s)) hq
  have hae : ∀ᵐ τ ∂volume, τ ∈ Ioo l r → τ ∈ E := by
    refine ae_iff.2 (measure_mono_null ?_ hnull)
    intro τ hτ
    exact Classical.not_imp.1 hτ
  have e3 : ∫ τ in a..t, bilinX (t - τ) (y τ) (y τ) =
      ∫ τ in a..t, bilinX (t - τ) (varConst y t₀ τ) (varConst y t₀ τ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with s hs hs'
    rw [uIoc_of_le ht.1] at hs'
    have hsE : s ∈ E := hs ⟨ht₀.1.trans_le (hta0.trans_lt hs'.1).le, hs'.2.trans_lt htr⟩
    exact congrArg (fun q => bilinX (t - s) q q) (hgood s hsE (hta0.trans hs'.1.le)).symm
  have hheat : heatX (t - a) (varConst y t₀ a) =
      heatX (t - t₀) (y t₀) + ∫ τ in t₀..a, bilinX (t - τ) (y τ) (y τ) :=
    (map_add (heatX (t - a)) (heatX (a - t₀) (y t₀))
      (∫ τ in t₀..a, bilinX (a - τ) (y τ) (y τ))).trans (congrArg₂ (· + ·) e1 e2)
  calc varConst y t₀ t = heatX (t - t₀) (y t₀) + ((∫ τ in t₀..a, bilinX (t - τ) (y τ) (y τ)) +
        ∫ τ in a..t, bilinX (t - τ) (y τ) (y τ)) :=
        congrArg (fun q => heatX (t - t₀) (y t₀) + q) hsplit.symm
    _ = (heatX (t - t₀) (y t₀) + ∫ τ in t₀..a, bilinX (t - τ) (y τ) (y τ)) +
        ∫ τ in a..t, bilinX (t - τ) (y τ) (y τ) := (add_assoc _ _ _).symm
    _ = heatX (t - a) (varConst y t₀ a) +
        ∫ s in a..t, bilinX (t - s) (varConst y t₀ s) (varConst y t₀ s) :=
        congrArg₂ (· + ·) hheat.symm e3

end Breakdown.WeakProfile

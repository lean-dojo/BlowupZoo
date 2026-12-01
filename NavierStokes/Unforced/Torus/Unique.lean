/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Torus.Basic
public import NavierStokes.Unforced.Torus.StatementsAnalysis
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# Mild solutions on the torus are unique

Two mild solutions on the torus with the same initial value agree: the kernel bound `C τ^(-3/4)`
halves the supremum of their difference on each short block of time, so the difference vanishes. The
main result is `Breakdown.Periodic.mildUniqueness`: if `KernelSharpBound` holds, then a mild
solution on `[a, b)` and a mild solution on `[a, b]` with the same value at `a` agree on `[a, b)`.
`NavierStokes.Unforced.Torus.Reduction` uses it in
`Breakdown.Periodic.breakdownOnTorus_of_torusBlowup`.

## Motivation

The constructed mild solution on the torus is unbounded. To conclude that no smooth periodic
solution exists, the mild solution that a smooth solution defines must be the constructed one
(question `unforced`). This module proves the uniqueness, for the last step of the chain
`torus`.

## The idea

The difference `w = u - v` of two mild solutions with the same initial value satisfies
`w(t) = ∫ kernel (t - s) (w(s), u(s) + v(s)) ds`, because the kernel is symmetric. With the
bound `‖kernel τ‖ ≤ C τ^(-3/4)` the integral over an interval of length `ℓ` on which `w` may
be nonzero is at most `4 C M ℓ^(1/4)` times the supremum of `‖w‖`, where `M` bounds
`‖u + v‖`. On a short interval this factor is at most `1/2`, so the supremum is at most half
of itself and `w` vanishes there. The interval is covered by finitely many such blocks.

## Main results

* **all** `Breakdown.Periodic.mildUniqueness`: if `KernelSharpBound` holds, the proposition
  `MildUniqueness` holds: a mild solution on `[a, b)` and a mild solution on `[a, b]` with the
  same value at `a` agree on `[a, b)`.
* **general lemma** `Breakdown.Periodic.Unique.Internal.kernel_sq_sub_sq`:
  `kernel τ (x, x) - kernel τ (y, y) = kernel τ (x - y, x + y)`.
* **general lemma** `Breakdown.Periodic.Unique.Internal.local_contraction`: the halving of the
  supremum on a short block.
* **general lemma** `Breakdown.Periodic.Unique.Internal.mild_difference_eq`: the integral equation
  of the difference.

And five further lemmas.

## Relations

The propositions are defined in `NavierStokes.Unforced.Torus.StatementsAnalysis`; the kernel
and its symmetry come from `NavierStokes.Unforced.Torus.Basic`.
`NavierStokes.Unforced.Torus.Reduction` uses the theorem in
`Breakdown.Periodic.breakdownOnTorus_of_torusBlowup`.

The module uses the shared lemma `Breakdown.Periodic.zero_of_blocks` of
`NavierStokes.Unforced.Torus.Lattice`.

## What stays open

`KernelSharpBound` is a hypothesis; `NavierStokes.Unforced.Torus.KernelBound` proves it.
Nothing else is assumed.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Periodic

namespace Unique.Internal

/-- `kernel τ (x, x) - kernel τ (y, y) = kernel τ (x - y, x + y)`. -/
theorem kernel_sq_sub_sq (τ : ℝ) (x y : V) :
    kernel τ x x - kernel τ y y = kernel τ (x - y) (x + y) := by
  simp only [map_sub, map_add, sub_apply]
  rw [kernel_symm τ x y]
  abel

theorem integral_sub_rpow (t₀ t : ℝ) :
    ∫ s in t₀..t, (t - s) ^ (-(3 / 4 : ℝ)) = 4 * (t - t₀) ^ (1 / 4 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(3 / 4 : ℝ))), sub_self,
    integral_rpow (Or.inl (by norm_num))]
  have e : -(3 / 4 : ℝ) + 1 = 1 / 4 := by norm_num
  rw [e, Real.zero_rpow (by norm_num)]
  ring

theorem intervalIntegrable_sub_rpow (t₀ t : ℝ) :
    IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(3 / 4 : ℝ))) volume t₀ t := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := t - t₀) (b := t - t)
    (r := -(3 / 4 : ℝ)) (by norm_num)).comp_sub_left t
  simpa only [sub_sub_cancel] using h

theorem norm_integral_kernel_le {C M S t₀ t : ℝ}
    (hK : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ‖kernel τ‖ ≤ C * τ ^ (-(3 / 4 : ℝ)))
    (hC : 0 < C) (hS : 0 ≤ S) (w z : ℝ → V) (ht : t₀ ≤ t) (ht1 : t - t₀ ≤ 1)
    (hw : ∀ s ∈ Icc t₀ t, ‖w s‖ ≤ S) (hz : ∀ s ∈ Icc t₀ t, ‖z s‖ ≤ M) :
    ‖∫ s in t₀..t, kernel (t - s) (w s) (z s)‖ ≤ C * M * S * (4 * (t - t₀) ^ (1 / 4 : ℝ)) := by
  calc ‖∫ s in t₀..t, kernel (t - s) (w s) (z s)‖
      ≤ ∫ s in t₀..t, C * M * S * (t - s) ^ (-(3 / 4 : ℝ)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht ?_
          ((intervalIntegrable_sub_rpow t₀ t).const_mul (C * M * S))
        filter_upwards [volume.ae_ne t] with s hst hs
        have hs' : s ∈ Icc t₀ t := Ioc_subset_Icc_self hs
        have hτ : 0 < t - s := sub_pos.2 (lt_of_le_of_ne hs.2 hst)
        have hτ1 : t - s ≤ 1 := by linarith [hs.1]
        have hk := hK (t - s) hτ hτ1
        have hp : 0 ≤ (t - s) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hτ.le _
        calc ‖kernel (t - s) (w s) (z s)‖ ≤ ‖kernel (t - s)‖ * ‖w s‖ * ‖z s‖ :=
              ContinuousLinearMap.le_opNorm₂ _ _ _
          _ ≤ (C * (t - s) ^ (-(3 / 4 : ℝ))) * S * M := by
              gcongr
              · exact hw s hs'
              · exact hz s hs'
          _ = C * M * S * (t - s) ^ (-(3 / 4 : ℝ)) := by ring
    _ = C * M * S * (4 * (t - t₀) ^ (1 / 4 : ℝ)) := by
        rw [intervalIntegral.integral_const_mul, integral_sub_rpow t₀ t]

/-- If `w r = ∫ₐʳ kernel (r - s) (w s) (z s) ds`, `w = 0` on `[a, t₀]`, and `‖w‖ ≤ S`, `‖z‖ ≤ M` on
`[t₀, r]`, then `‖w r‖ ≤ S/2`. The block `[t₀, r]` is short: `a ≤ t₀ ≤ r`, `r - t₀ ≤ 1` and
`r - t₀ ≤ ε⁴`, where `4 C M ε ≤ 1/2` and `‖kernel τ‖ ≤ C τ^(-3/4)` for `0 < τ ≤ 1`. Here `C > 0`,
`M, S, ε ≥ 0`, and the integrand is integrable on `[a, r]`. -/
theorem local_contraction {C M S ε a t₀ r : ℝ}
    (hK : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ‖kernel τ‖ ≤ C * τ ^ (-(3 / 4 : ℝ)))
    (hC : 0 < C) (hM : 0 ≤ M) (hS : 0 ≤ S) (hε0 : 0 ≤ ε) (hε : 4 * C * M * ε ≤ 1 / 2)
    (w z : ℝ → V) (hat₀ : a ≤ t₀) (hr : t₀ ≤ r) (hr1 : r - t₀ ≤ 1) (hrε : r - t₀ ≤ ε ^ 4)
    (hint : IntervalIntegrable (fun s => kernel (r - s) (w s) (z s)) volume a r)
    (heq : w r = ∫ s in a..r, kernel (r - s) (w s) (z s))
    (hw0 : ∀ s ∈ Icc a t₀, w s = 0)
    (hw : ∀ s ∈ Icc t₀ r, ‖w s‖ ≤ S) (hz : ∀ s ∈ Icc t₀ r, ‖z s‖ ≤ M) :
    ‖w r‖ ≤ S / 2 := by
  have h1 : IntervalIntegrable (fun s => kernel (r - s) (w s) (z s)) volume a t₀ :=
    hint.mono_set (by
      rw [uIcc_of_le hat₀, uIcc_of_le (hat₀.trans hr)]
      exact Icc_subset_Icc le_rfl hr)
  have h2 : IntervalIntegrable (fun s => kernel (r - s) (w s) (z s)) volume t₀ r :=
    hint.mono_set (by
      rw [uIcc_of_le hr, uIcc_of_le (hat₀.trans hr)]
      exact Icc_subset_Icc hat₀ le_rfl)
  have hzero : ∫ s in a..t₀, kernel (r - s) (w s) (z s) = 0 := by
    have hc : EqOn (fun s => kernel (r - s) (w s) (z s)) (fun _ => (0 : V)) (uIcc a t₀) := by
      intro s hs
      rw [uIcc_of_le hat₀] at hs
      simp only [hw0 s hs, map_zero, zero_apply]
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
  rw [heq, ← intervalIntegral.integral_add_adjacent_intervals h1 h2, hzero, zero_add]
  have hb := norm_integral_kernel_le hK hC hS w z hr hr1 hw hz
  have hq : (r - t₀) ^ (1 / 4 : ℝ) ≤ ε := rpow_quarter_le hε0 (sub_nonneg.2 hr) hrε
  refine hb.trans ?_
  have hCMS : 0 ≤ C * M * S := by positivity
  calc C * M * S * (4 * (r - t₀) ^ (1 / 4 : ℝ)) ≤ C * M * S * (4 * ε) := by gcongr
    _ = S * (4 * C * M * ε) := by ring
    _ ≤ S * (1 / 2) := by gcongr
    _ = S / 2 := by ring

/-- Let `u` be a mild solution on `[a, b)` and `v` one on `[a, b]`, with `u a = v a`. Then for `t`
in `[a, b)`, `u t - v t = ∫ₐᵗ kernel (t - s) (u s - v s) (u s + v s) ds`, and the integrand is
integrable on `[a, t]`. -/
theorem mild_difference_eq {u v : ℝ → V} {a b : ℝ} (hu : IsMildOn u a b) (hv : IsMildOnIcc v a b)
    (hav : u a = v a) (t : ℝ) (ht : t ∈ Ico a b) :
    IntervalIntegrable (fun s => kernel (t - s) (u s - v s) (u s + v s)) volume a t ∧
      u t - v t = ∫ s in a..t, kernel (t - s) (u s - v s) (u s + v s) := by
  obtain ⟨hiu, hequ⟩ := hu.2 t ht
  obtain ⟨hiv, heqv⟩ := hv.2 t (Ico_subset_Icc_self ht)
  have hf : (fun s => kernel (t - s) (u s - v s) (u s + v s)) =
      fun s => kernel (t - s) (u s) (u s) - kernel (t - s) (v s) (v s) := by
    funext s
    rw [kernel_sq_sub_sq]
  rw [hf]
  refine ⟨hiu.sub hiv, ?_⟩
  rw [intervalIntegral.integral_sub hiu hiv, hequ, heqv, hav]
  abel

end Unique.Internal

open Unique.Internal in
/-- A mild solution on `[a, b)` and one on `[a, b]` with the same value at `a` agree on `[a, b)`.
The hypothesis is `KernelSharpBound`, say with the constant `C`. The proof fixes `c < b`, bounds
`‖u + v‖` by `M` on `[a, c]`, and covers `[a, c]` by blocks of length `min 1 ε⁴` with
`ε = 1/(8CM + 8)` (`Breakdown.Periodic.zero_of_blocks`), on each of which
`Breakdown.Periodic.Unique.Internal.local_contraction` halves the supremum of `‖u - v‖`, so `u - v`
vanishes. -/
theorem mildUniqueness (hK : KernelSharpBound) : MildUniqueness := by
  obtain ⟨C, hC, hKC⟩ := hK
  intro u v a b hu hv hav c hc
  have hcb : Icc a c ⊆ Ico a b := Icc_subset_Ico_right hc.2
  have hcont : ContinuousOn (fun s => u s + v s) (Icc a c) :=
    (hu.1.mono hcb).add (hv.1.mono (hcb.trans Ico_subset_Icc_self))
  have hwcont : ContinuousOn (fun s => u s - v s) (Icc a c) :=
    (hu.1.mono hcb).sub (hv.1.mono (hcb.trans Ico_subset_Icc_self))
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max M₀ 0 := ⟨_, rfl⟩
  have hM : 0 ≤ M := hMdef ▸ le_max_right _ _
  have hMb : ∀ s ∈ Icc a c, ‖u s + v s‖ ≤ M :=
    fun s hs => (hM₀ s hs).trans (hMdef ▸ le_max_left _ _)
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / (8 * C * M + 8) := ⟨_, rfl⟩
  have hCM : 0 ≤ C * M := mul_nonneg hC.le hM
  have hεpos : 0 < ε := by rw [hεdef]; positivity
  have hε : 4 * C * M * ε ≤ 1 / 2 := by
    rw [hεdef, show 4 * C * M * (1 / (8 * C * M + 8)) = 4 * C * M / (8 * C * M + 8) by ring,
      div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min 1 (ε ^ 4) := ⟨_, rfl⟩
  have hδpos : 0 < δ := hδdef ▸ lt_min one_pos (pow_pos hεpos 4)
  have hδ1 : δ ≤ 1 := hδdef ▸ min_le_left _ _
  have hδε : δ ≤ ε ^ 4 := hδdef ▸ min_le_right _ _
  have hall : ∀ t ∈ Icc a c, (fun s => u s - v s) t = 0 := by
    refine zero_of_blocks hδpos (fun s => u s - v s) (by simp [hav]) ?_
    intro t₀ t hat₀ ht₀t htc htδ hw0
    have ht₂ : t₀ ≤ min (t₀ + δ) c := le_min (by linarith) (by linarith)
    have hsub : Icc t₀ (min (t₀ + δ) c) ⊆ Icc a c := Icc_subset_Icc hat₀ (min_le_right _ _)
    refine zero_on_block (fun s => u s - v s) (hwcont.mono hsub) ht₂ ?_ t
      ⟨ht₀t.le, le_min htδ htc⟩
    intro S hS hSb r hr
    have hrδ : r - t₀ ≤ δ := by linarith [hr.2.trans (min_le_left _ _)]
    obtain ⟨hint, heq⟩ := mild_difference_eq hu hv hav r (hcb (hsub hr))
    exact local_contraction hKC hC hM hS hεpos.le hε (fun s => u s - v s) (fun s => u s + v s)
      hat₀ hr.1 (hrδ.trans hδ1) (hrδ.trans hδε) hint heq hw0
      (fun s hs => hSb s ⟨hs.1, hs.2.trans hr.2⟩)
      (fun s hs => hMb s (hsub ⟨hs.1, hs.2.trans hr.2⟩))
  exact sub_eq_zero.1 (hall c ⟨hc.1, le_rfl⟩)

end Breakdown.Periodic

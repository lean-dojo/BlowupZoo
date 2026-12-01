/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Frac.StTorusBasic
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.MeasureTheory.IntervalIntegral

/-!
# Mild solutions of the fractional equation on the torus are unique

## Motivation

The statement on the torus is proved by contradiction: a global smooth periodic solution would
be a mild solution that stays bounded, while the constructed mild solution is unbounded. For
this the two must agree as long as both exist. This module proves that uniqueness in the space
of periodic fields, for the dissipation `(-Δ)^α`. It serves the analogue with fractional
dissipation, in the statement on the torus (question `unforced`).

## The idea

A mild solution satisfies `u(t) = H(t - a) u(a) + ∫_a^t K(t - s)(u(s), u(s)) ds`, with the heat
operator `H` (`fracTorusHeat α`) and the bilinear kernel `K` (`fracTorusKernel α`). The kernel
is symmetric, so `K(x, x) - K(y, y) = K(x - y, x + y)`, and the difference `w = u - v` of two
solutions with the same value at `a` satisfies `w(t) = ∫_a^t K(t - s)(w(s), u(s) + v(s)) ds`.
The kernel bound is `‖K(τ)‖ ≤ C τ^(-γ)` for `0 < τ ≤ 1` with `γ = 3/(4α) < 1`, and
`∫_{t₀}^t (t - s)^(-γ) ds = (t - t₀)^(1-γ) / (1-γ)`. Suppose that `w = 0` up to a time `t₀`, and
that `‖u + v‖ ≤ M` and `‖w‖ ≤ S` on a block `[t₀, t₀ + δ]`. Then
`‖w‖ ≤ C M S δ^(1-γ) / (1-γ) ≤ S/2` on the block when `δ` is small. A continuous curve for which
every bound can be halved is zero. So `w` vanishes on the block, and finitely many blocks of the
same length `δ` cover `[a, c]` for each `c < b`.

## Main results

* **all** `Breakdown.Periodic.fracTorusMildUniqueness_of`: for `1 < α < 5/4`, if
  `FracTorusHeatAlgebra α`, `FracTorusKernelAlgebra α` and `FracTorusKernelSharpBound α` hold,
  then `FracTorusMildUniqueness α` holds: a mild solution on `[a, b)` and a mild solution on
  `[a, b]` with the same value at `a` agree on `[a, b)`. The proof does not use the first
  hypothesis.
* **all** `Breakdown.Periodic.FracTorusUnique.Internal.mild_difference_eq`: for a symmetric
  kernel, `u` mild on `[a, b)`, `v` mild on `[a, b]`, `u(a) = v(a)` and `t ∈ [a, b)`:
  `u(t) - v(t) = ∫_a^t K(t - s)(u(s) - v(s), u(s) + v(s)) ds`, and the integrand is integrable.
* **all** `Breakdown.Periodic.FracTorusUnique.Internal.norm_integral_kernel_le`: if
  `‖K(τ)‖ ≤ C τ^(-γ)` for `0 < τ ≤ 1`, `γ < 1`, `t - t₀ ≤ 1`, `‖w‖ ≤ S` and `‖z‖ ≤ M` on
  `[t₀, t]`, then `‖∫_{t₀}^t K(t - s)(w(s), z(s)) ds‖ ≤ C M S (t - t₀)^(1-γ) / (1-γ)`.
* **all** `Breakdown.Periodic.FracTorusUnique.Internal.local_contraction`: if moreover
  `w(r) = ∫_a^r K(r - s)(w(s), z(s)) ds`, `w = 0` on `[a, t₀]`, and `(r - t₀)^(1-γ) ≤ ε` with
  `C M ε ≤ (1-γ)/2`, then `‖w(r)‖ ≤ S/2`.
* **general lemma** `Breakdown.Periodic.FracTorusUnique.Internal.kernel_sq_sub_sq`,
  `PDE.Analysis.integral_sub_rpow` (in `PDE.Analysis.MeasureTheory.IntervalIntegral`),
  `PDE.Analysis.intervalIntegrable_sub_rpow` (in `PDE.Analysis.MeasureTheory.IntervalIntegral`): the
  identity `K(x, x) - K(y, y) = K(x - y, x + y)` for a symmetric kernel, the value of `∫_{t₀}^t (t -
  s)^(-γ) ds` for `γ < 1`, and the integrability of its integrand.

## Relations

The definitions and the three hypotheses are in `NavierStokes.Unforced.Frac.StTorusBasic`. The
hypotheses are proved in other modules of the folder (`Breakdown.Periodic.fracTorusHeatAlgebra`,
`Breakdown.Periodic.fracTorusKernelAlgebra`, `Breakdown.Periodic.fracTorusKernelSharpBound_of`).
`NavierStokes.Unforced.Frac.TorusExports` uses the result in
`Breakdown.Periodic.fractionalBreakdownOnTorus_of_torusBlowup`. The module is the analogue of
`Breakdown.Periodic.mildUniqueness` of the folder `Torus`, where the exponent of the kernel
bound is `3/4`.

The module uses the shared lemmas `Breakdown.Periodic.zero_on_block` and
`Breakdown.Periodic.zero_of_blocks` of `NavierStokes.Unforced.Torus.Lattice`.

## What stays open

Nothing inside the module: uniqueness is proved for every pair of mild solutions as stated,
from the hypotheses on the kernel. The second solution must be mild on the closed interval
`[a, b]`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Periodic

namespace FracTorusUnique.Internal

theorem kernel_sq_sub_sq {α : ℝ} (hsymm : ∀ τ u v, fracTorusKernel α τ u v = fracTorusKernel α τ v u)
    (τ : ℝ) (x y : V) :
    fracTorusKernel α τ x x - fracTorusKernel α τ y y =
      fracTorusKernel α τ (x - y) (x + y) := by
  simp only [map_sub, map_add, sub_apply]
  rw [hsymm τ x y]
  abel

theorem norm_integral_kernel_le {α γ C M S t₀ t : ℝ} (hγ : γ < 1)
    (hK : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ‖fracTorusKernel α τ‖ ≤ C * τ ^ (-γ))
    (hC : 0 < C) (hS : 0 ≤ S) (w z : ℝ → V) (ht : t₀ ≤ t) (ht1 : t - t₀ ≤ 1)
    (hw : ∀ s ∈ Icc t₀ t, ‖w s‖ ≤ S) (hz : ∀ s ∈ Icc t₀ t, ‖z s‖ ≤ M) :
    ‖∫ s in t₀..t, fracTorusKernel α (t - s) (w s) (z s)‖ ≤
      C * M * S * ((t - t₀) ^ (-γ + 1) / (-γ + 1)) := by
  calc ‖∫ s in t₀..t, fracTorusKernel α (t - s) (w s) (z s)‖
      ≤ ∫ s in t₀..t, C * M * S * (t - s) ^ (-γ) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht ?_
          ((intervalIntegrable_sub_rpow hγ t₀ t).const_mul (C * M * S))
        filter_upwards [volume.ae_ne t] with s hst hs
        have hs' : s ∈ Icc t₀ t := Ioc_subset_Icc_self hs
        have hτ : 0 < t - s := sub_pos.2 (lt_of_le_of_ne hs.2 hst)
        have hτ1 : t - s ≤ 1 := by linarith [hs.1]
        have hk := hK (t - s) hτ hτ1
        have hp : 0 ≤ (t - s) ^ (-γ) := Real.rpow_nonneg hτ.le _
        calc ‖fracTorusKernel α (t - s) (w s) (z s)‖
              ≤ ‖fracTorusKernel α (t - s)‖ * ‖w s‖ * ‖z s‖ :=
              ContinuousLinearMap.le_opNorm₂ _ _ _
          _ ≤ (C * (t - s) ^ (-γ)) * S * M := by
              gcongr
              · exact hw s hs'
              · exact hz s hs'
          _ = C * M * S * (t - s) ^ (-γ) := by ring
    _ = C * M * S * ((t - t₀) ^ (-γ + 1) / (-γ + 1)) := by
        rw [intervalIntegral.integral_const_mul, integral_sub_rpow hγ t₀ t]

theorem local_contraction {α γ C M S ε a t₀ r : ℝ} (hγ : γ < 1)
    (hK : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ‖fracTorusKernel α τ‖ ≤ C * τ ^ (-γ))
    (hC : 0 < C) (hM : 0 ≤ M) (hS : 0 ≤ S) (hε : C * M * ε ≤ (-γ + 1) / 2)
    (w z : ℝ → V) (hat₀ : a ≤ t₀) (hr : t₀ ≤ r) (hr1 : r - t₀ ≤ 1)
    (hrε : (r - t₀) ^ (-γ + 1) ≤ ε)
    (hint : IntervalIntegrable (fun s => fracTorusKernel α (r - s) (w s) (z s)) volume a r)
    (heq : w r = ∫ s in a..r, fracTorusKernel α (r - s) (w s) (z s))
    (hw0 : ∀ s ∈ Icc a t₀, w s = 0)
    (hw : ∀ s ∈ Icc t₀ r, ‖w s‖ ≤ S) (hz : ∀ s ∈ Icc t₀ r, ‖z s‖ ≤ M) :
    ‖w r‖ ≤ S / 2 := by
  have h1 : IntervalIntegrable (fun s => fracTorusKernel α (r - s) (w s) (z s)) volume a t₀ :=
    hint.mono_set (by
      rw [uIcc_of_le hat₀, uIcc_of_le (hat₀.trans hr)]
      exact Icc_subset_Icc le_rfl hr)
  have h2 : IntervalIntegrable (fun s => fracTorusKernel α (r - s) (w s) (z s)) volume t₀ r :=
    hint.mono_set (by
      rw [uIcc_of_le hr, uIcc_of_le (hat₀.trans hr)]
      exact Icc_subset_Icc hat₀ le_rfl)
  have hzero : ∫ s in a..t₀, fracTorusKernel α (r - s) (w s) (z s) = 0 := by
    have hc : EqOn (fun s => fracTorusKernel α (r - s) (w s) (z s)) (fun _ => (0 : V))
        (uIcc a t₀) := by
      intro s hs
      rw [uIcc_of_le hat₀] at hs
      simp only [hw0 s hs, map_zero, zero_apply]
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
  rw [heq, ← intervalIntegral.integral_add_adjacent_intervals h1 h2, hzero, zero_add]
  have hb := norm_integral_kernel_le hγ hK hC hS w z hr hr1 hw hz
  refine hb.trans ?_
  have hp : 0 < -γ + 1 := by linarith
  have hCM : 0 ≤ C * M := mul_nonneg hC.le hM
  have hx : C * M * (r - t₀) ^ (-γ + 1) ≤ (-γ + 1) / 2 :=
    (mul_le_mul_of_nonneg_left hrε hCM).trans hε
  calc C * M * S * ((r - t₀) ^ (-γ + 1) / (-γ + 1))
      = S * (C * M * (r - t₀) ^ (-γ + 1)) / (-γ + 1) := by ring
    _ ≤ S * ((-γ + 1) / 2) / (-γ + 1) := by gcongr
    _ = S / 2 := by field_simp

theorem mild_difference_eq {α : ℝ}
    (hsymm : ∀ τ u v, fracTorusKernel α τ u v = fracTorusKernel α τ v u)
    {u v : ℝ → V} {a b : ℝ} (hu : IsFracTorusMildOn α u a b) (hv : IsFracTorusMildOnIcc α v a b)
    (hav : u a = v a) (t : ℝ) (ht : t ∈ Ico a b) :
    IntervalIntegrable (fun s => fracTorusKernel α (t - s) (u s - v s) (u s + v s)) volume a t ∧
      u t - v t = ∫ s in a..t, fracTorusKernel α (t - s) (u s - v s) (u s + v s) := by
  obtain ⟨hiu, hequ⟩ := hu.2 t ht
  obtain ⟨hiv, heqv⟩ := hv.2 t (Ico_subset_Icc_self ht)
  have hf : (fun s => fracTorusKernel α (t - s) (u s - v s) (u s + v s)) =
      fun s => fracTorusKernel α (t - s) (u s) (u s) - fracTorusKernel α (t - s) (v s) (v s) := by
    funext s
    rw [kernel_sq_sub_sq hsymm]
  rw [hf]
  refine ⟨hiu.sub hiv, ?_⟩
  rw [intervalIntegral.integral_sub hiu hiv, hequ, heqv, hav]
  abel

end FracTorusUnique.Internal

open FracTorusUnique.Internal in
theorem fracTorusMildUniqueness_of (α : ℝ) (h1 : 1 < α) (h2 : α < 5 / 4)
    (_hH : FracTorusHeatAlgebra α) (hK : FracTorusKernelAlgebra α)
    (hS : FracTorusKernelSharpBound α) : FracTorusMildUniqueness α := by
  obtain ⟨C, hC, hKC⟩ := hS
  have hsymm := hK.2.1
  have hγ : 3 / (4 * α) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  set γ : ℝ := 3 / (4 * α) with hγdef
  have hp : 0 < -γ + 1 := by linarith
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
  have hCM : 0 ≤ C * M := mul_nonneg hC.le hM
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = (-γ + 1) / (2 * (C * M) + 2) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hεdef]; positivity
  have hε : C * M * ε ≤ (-γ + 1) / 2 := by
    rw [hεdef, show C * M * ((-γ + 1) / (2 * (C * M) + 2)) =
      (-γ + 1) * (C * M) / (2 * (C * M) + 2) by ring, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min 1 (ε ^ (-γ + 1)⁻¹) := ⟨_, rfl⟩
  have hδpos : 0 < δ := hδdef ▸ lt_min one_pos (Real.rpow_pos_of_pos hεpos _)
  have hδ1 : δ ≤ 1 := hδdef ▸ min_le_left _ _
  have hδε : δ ^ (-γ + 1) ≤ ε := by
    calc δ ^ (-γ + 1) ≤ (ε ^ (-γ + 1)⁻¹) ^ (-γ + 1) :=
          Real.rpow_le_rpow hδpos.le (hδdef ▸ min_le_right _ _) hp.le
      _ = ε := Real.rpow_inv_rpow hεpos.le hp.ne'
  have hall : ∀ t ∈ Icc a c, (fun s => u s - v s) t = 0 := by
    refine zero_of_blocks hδpos (fun s => u s - v s) (by simp [hav]) ?_
    intro t₀ t hat₀ ht₀t htc htδ hw0
    have ht₂ : t₀ ≤ min (t₀ + δ) c := le_min (by linarith) (by linarith)
    have hsub : Icc t₀ (min (t₀ + δ) c) ⊆ Icc a c := Icc_subset_Icc hat₀ (min_le_right _ _)
    refine zero_on_block (fun s => u s - v s) (hwcont.mono hsub) ht₂ ?_ t
      ⟨ht₀t.le, le_min htδ htc⟩
    intro S hS hSb r hr
    have hrδ : r - t₀ ≤ δ := by linarith [hr.2.trans (min_le_left _ _)]
    have hrε : (r - t₀) ^ (-γ + 1) ≤ ε :=
      (Real.rpow_le_rpow (sub_nonneg.2 hr.1) hrδ hp.le).trans hδε
    obtain ⟨hint, heq⟩ := mild_difference_eq hsymm hu hv hav r (hcb (hsub hr))
    exact local_contraction hγ hKC hC hM hS hε (fun s => u s - v s) (fun s => u s + v s)
      hat₀ hr.1 (hrδ.trans hδ1) hrε hint heq hw0
      (fun s hs => hSb s ⟨hs.1, hs.2.trans hr.2⟩)
      (fun s hs => hMb s (hsub ⟨hs.1, hs.2.trans hr.2⟩))
  exact sub_eq_zero.1 (hall c ⟨hc.1, le_rfl⟩)

end Breakdown.Periodic

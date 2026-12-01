/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Compensation.Instance
public import NavierStokes.Nonuniqueness.Exact.Compensation.RadialBounds
public import Upstream.PDEAtlas.Analysis.Approximation.FiniteDifferenceMeanValue
import FloatLib.Tactic.Interval

/-!
# The derivatives of the November compensation matrix on its bands

## Motivation

The bound (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) inside the ball uses the
estimate of Section 7.4 for a sum that contains `Q` along `t = (11 π / 32) tan β`. It needs
bounds of `∂tt Q`, `∂t Q` and `∂θθ Q` on a range of `t`. Are they among the facts that the
certificate of (4.72) has proved already?

## The idea

Yes. The tests of the second derivatives of `Q`, which the kernel has run for (4.72), make the
numbers `qD0 b`, `qD1 b`, `qG0`, `qG1` samples of the second derivatives on the `32` bands
`t ∈ [b π / 64, (b + 1) π / 64]` (`Expansion.BandSamples`). On a band the Frobenius norm of
`∂tt Q` is at most `qD0 b / 2²⁰⁸ + (53/1000) qG0 / 2²⁰⁸`, and on the plane at most
`qG0 / 2²⁰⁸`. On a range of bands the bound is that of the largest `qD0`. The first derivative
`∂t Q` vanishes at `t = 0`, so its norm is at most `t qG0 / 2²⁰⁸`.

## Main results

* `Bands.q_bandSamples` (one example, the November `Q`): the samples of the second
  derivatives. No hypothesis.
* `Bands.q_radialSecond_le`, `Bands.q_angularSecond_le` (one example, every range of bands
  `lo ≤ b ≤ hi < 32` and every bound of the hints on the range): the Frobenius norms of `∂tt Q`
  and `∂θθ Q` for `t ∈ [lo π / 64, (hi + 1) π / 64]`, `θ ∈ [0, π/2]`.
* `Bands.q_radialFirst_le` (one example): `|∂t Q|_F ≤ t qG0 / 2²⁰⁸` for `t ≥ 0`.

## Relations

`bandSamples_of_checks` with `Bands.qSecondChecks`, as in `Bands.q_le_of_checks`;
`Expansion.BandSamples.radialSecond_le`, `angularSecond_le`, `radialSecond_le_global` and
`Expansion.frobenius_radialFirst_le` of `Compensation/RadialBounds.lean`;
`exists_adjacent_bracket` (staged for PDEAtlas). `ExactCert/Strain/Inner.lean` uses the three
bounds.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November.Bands

open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Exact.Compensation Set Finset
  PDE.Analysis.Approximation

/-- **The samples of the second derivatives of the November `Q`** on its `32` bands, from the
tests that the kernel has run for (4.72). -/
theorem q_bandSamples :
    compensation.BandSamples 32 64 1024 (((4 : ℕ) : ℝ) * Real.pi / (2 * ((8192 : ℕ) : ℝ)))
      (((8 : ℕ) : ℝ) * Real.pi / (2 * ((8192 : ℕ) : ℝ))) (53 / 1000) ((qG0 : ℝ) / 2 ^ 208)
      ((qG1 : ℝ) / 2 ^ 208) (fun b ↦ (qD0 b : ℝ) / 2 ^ 208) fun b ↦ (qD1 b : ℝ) / 2 ^ 208 := by
  have hG₀ : ∀ b < 32, (qD0 b : ℝ) ≤ (1 - 53 / 1000) * (qG0 : ℝ) := fun b hb ↦ by
    have h' := (Nat.cast_le (α := ℝ)).mpr (q_global b hb).1
    push_cast at h'
    linarith
  have hG₁ : ∀ b < 32, (qD1 b : ℝ) ≤ (1 - 53 / 1000) * (qG1 : ℝ) := fun b hb ↦ by
    have h' := (Nat.cast_le (α := ℝ)).mpr (q_global b hb).2
    push_cast at h'
    linarith
  exact bandSamples_of_checks (E := compensation) (N := 8192) (Bb := 32) (r := 64) (d := 4)
    (N₁ := 1024) (sd := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (sound .cosOdd false ang1025_eq)
    (evaluates_q ang1025 1025) rfl q_eta0 q_eta1 qSecondChecks kappa_le (by interval) hG₀ hG₁

/-- The width of a band of `Q` in `t` is `π / 64`. -/
theorem bandWidth_eq :
    ((64 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) * Real.pi / (2 * ((8192 : ℕ) : ℝ))) = Real.pi / 64 := by
  push_cast
  ring

/-- A point of a range of bands lies in one band of the range. -/
theorem exists_band_of_mem {lo hi : ℕ} (hlo : lo ≤ hi) {t : ℝ}
    (ht : t ∈ Icc ((lo : ℝ) * (Real.pi / 64)) (((hi : ℝ) + 1) * (Real.pi / 64))) :
    ∃ b, lo ≤ b ∧ b ≤ hi ∧
      t ∈ Icc ((b : ℝ) * (Real.pi / 64)) ((b : ℝ) * (Real.pi / 64) + Real.pi / 64) := by
  obtain ⟨i, hi', h₁, h₂⟩ := exists_adjacent_bracket
    (fun i : ℕ ↦ ((lo + i : ℕ) : ℝ) * (Real.pi / 64)) (N := hi + 1 - lo) (x := t) (by omega)
    (by simpa using ht.1) (by
      have e : ((lo + (hi + 1 - lo) : ℕ) : ℝ) = (hi : ℝ) + 1 := by
        rw [show lo + (hi + 1 - lo) = hi + 1 by omega]
        push_cast
        ring
      rw [e]
      exact ht.2)
  refine ⟨lo + i, by omega, by omega, h₁, ?_⟩
  have e : ((lo + (i + 1) : ℕ) : ℝ) * (Real.pi / 64) =
      ((lo + i : ℕ) : ℝ) * (Real.pi / 64) + Real.pi / 64 := by
    push_cast
    ring
  rw [← e]
  exact h₂

/-- **`∂tt Q` on a range of bands.** If `qD0 b ≤ F` for the bands `lo ≤ b ≤ hi < 32`, the
Frobenius norm of `∂tt Q` is at most `F / 2²⁰⁸ + (53/1000) qG0 / 2²⁰⁸` for
`t ∈ [lo π / 64, (hi + 1) π / 64]` and `θ ∈ [0, π/2]`. -/
theorem q_radialSecond_le {lo hi F : ℕ} (hlo : lo ≤ hi) (hhi : hi < 32)
    (hF : ∀ b, lo ≤ b → b ≤ hi → qD0 b ≤ F) {t θ : ℝ}
    (ht : t ∈ Icc ((lo : ℝ) * (Real.pi / 64)) (((hi : ℝ) + 1) * (Real.pi / 64)))
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    ∑ i, ∑ j, compensation.radialSecond.normalizedMatrix t θ i j ^ 2 ≤
      ((F : ℝ) / 2 ^ 208 + 53 / 1000 * ((qG0 : ℝ) / 2 ^ 208)) ^ 2 := by
  obtain ⟨b, hb₀, hb₁, htb⟩ := exists_band_of_mem hlo ht
  have key := q_bandSamples.radialSecond_le (b := b) (by omega) (t := t) (θ := θ)
    (by rwa [bandWidth_eq]) hθ
  refine key.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  have hFb : (qD0 b : ℝ) ≤ F := by exact_mod_cast hF b hb₀ hb₁
  have := div_le_div_of_nonneg_right hFb (by positivity : (0 : ℝ) ≤ 2 ^ 208)
  linarith

/-- **`∂θθ Q` on a range of bands.** If `qD1 b ≤ F` for the bands `lo ≤ b ≤ hi < 32`, the
Frobenius norm of `∂θθ Q` is at most `F / 2²⁰⁸ + (53/1000) qG1 / 2²⁰⁸` for
`t ∈ [lo π / 64, (hi + 1) π / 64]` and `θ ∈ [0, π/2]`. -/
theorem q_angularSecond_le {lo hi F : ℕ} (hlo : lo ≤ hi) (hhi : hi < 32)
    (hF : ∀ b, lo ≤ b → b ≤ hi → qD1 b ≤ F) {t θ : ℝ}
    (ht : t ∈ Icc ((lo : ℝ) * (Real.pi / 64)) (((hi : ℝ) + 1) * (Real.pi / 64)))
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    ∑ i, ∑ j, compensation.angularSecond.normalizedMatrix t θ i j ^ 2 ≤
      ((F : ℝ) / 2 ^ 208 + 53 / 1000 * ((qG1 : ℝ) / 2 ^ 208)) ^ 2 := by
  obtain ⟨b, hb₀, hb₁, htb⟩ := exists_band_of_mem hlo ht
  have key := q_bandSamples.angularSecond_le (b := b) (by omega) (t := t) (θ := θ)
    (by rwa [bandWidth_eq]) hθ
  refine key.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  have hFb : (qD1 b : ℝ) ≤ F := by exact_mod_cast hF b hb₀ hb₁
  have := div_le_div_of_nonneg_right hFb (by positivity : (0 : ℝ) ≤ 2 ^ 208)
  linarith

/-- **`∂t Q` from `∂tt Q`.** For `t ≥ 0` the Frobenius norm of `∂t Q` is at most
`t qG0 / 2²⁰⁸`: the first derivative vanishes at `t = 0`, and `qG0 / 2²⁰⁸` bounds `∂tt Q` on
the plane. -/
theorem q_radialFirst_le {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ∑ i, ∑ j, compensation.radialFirst.normalizedMatrix t θ i j ^ 2 ≤
      (t * ((qG0 : ℝ) / 2 ^ 208)) ^ 2 :=
  compensation.frobenius_radialFirst_le (fun _ ↦ rfl) (by positivity)
    (fun u v ↦ q_bandSamples.radialSecond_le_global u v) ht θ

end NavierStokes.Nonuniqueness.Exact.November.Bands

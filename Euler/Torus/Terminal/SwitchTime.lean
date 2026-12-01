/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalSwitchTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Launch.ActivationProfiles
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Time derivatives of the time cutoff of a wave

A later wave is switched on by the cutoff `t ↦ σ(r (t - t₀))`, with `σ` a fixed smooth step from
zero to one, and each time derivative of this cutoff brings out one factor `r`.
`TorusEuler.exists_waveSwitch_iteratedDeriv_bound`: there are constants `C q ≥ 0` with
`|iteratedDeriv q (waveSwitch t₀ r) t| ≤ C q * r^q` for all `t₀`, `t` and `r > 0`. By
`TorusEuler.iteratedDeriv_waveSwitch_zero_of_not_mem`, the derivatives of order `q ≥ 1` vanish
outside `[t₀, t₀ + 1/r]`. `Euler.Torus.Terminal.InductiveTerminalSwitchTime` applies both to the
cutoff of each later wave.

## Motivation

A wave after the first is multiplied by a cutoff in time `χ̃(t) = σ(r (t - t₀))`, which switches
it on during the interval `[t₀, t₀ + 1/r]` (Subsection 6.2 of the paper). The time derivatives
of the leading profile `χ̃ A_1` and of the error `χ̃' (A_1 + C[A_1])` that the cutoff leaves contain
derivatives of `χ̃` of every order. How large are they, and where are they supported? The
auxiliary note on terminal smoothness uses two facts in Section 2, in the paragraph on the two
inverses and at the end of the paragraph on the sources and the expansion: `|χ̃^(l)| ≤ C_l r^l`,
and the error vanishes with all its time derivatives outside `[t₀, t₀ + 1/r]`. This module proves
both for the cutoff of the library. The module serves the auxiliary theorem on terminal
smoothness, not Theorem 1.1.

## The idea

The cutoff is a fixed smooth step `σ`, equal to zero on `(-∞, 0]` and to one on `[1, ∞)`, composed
with the affine clock `t ↦ r (t - t₀)`. By the chain rule each time derivative brings out one
factor `r`. The derivatives of `σ` of positive order vanish outside `[0, 1]`, where `σ` is
constant, and they are bounded on `[0, 1]` because they are continuous and the interval is
compact. This gives one constant for each order, independent of `t₀` and `r`.

## Main results

* **lemma** `TorusEuler.iteratedDeriv_waveSwitch`: for all `q`, `t₀`, `r` and `t`, the derivative
  of order `q` of `χ̃` at `t` is `r^q` times the derivative of order `q` of `σ` at `r (t - t₀)`.
* **lemma** `TorusEuler.iteratedDeriv_waveSwitch_zero_of_not_mem`: for `q ≥ 1` and `r > 0`, the
  derivative of order `q` of `χ̃` vanishes at every `t` outside `[t₀, t₀ + 1/r]`.
* **lemma** `TorusEuler.exists_waveSwitch_iteratedDeriv_bound`: there are constants `C q ≥ 0` such
  that the derivative of order `q` of `χ̃` is at most `C q · r^q` in absolute value, for all `t₀`,
  all `r > 0` and all `t`.

## Relations

The cutoff is `TorusEuler.waveSwitch` (`Euler.Torus.Launch.ActivationProfiles`), built on
Mathlib's `Real.smoothTransition`. The three lemmas are used in
`Euler.Torus.Terminal.InductiveTerminalSwitchTime`, where
`TorusEuler.InductiveEulerTip.SelectedLaterInput.exists_switchTimeJetBudget` applies them to the
cutoff of a later wave of the construction: there the rate `r` is at most the parent frequency,
and on the support of the derivatives the wave is still small compared with its peak.

## What stays open

The lemmas are about the scalar cutoff alone. That the rate is at most the parent frequency, and
that the weight of the wave is small on `[t₀, t₀ + 1/r]`, are properties of the construction
proved in `Euler.Torus.Terminal.InductiveTerminalSwitchTime`. The constants `C q` are suprema of
derivatives of `σ` and are not computed.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace TorusEuler

/-- The affine physical clock contributes exactly one factor of the rate
per time derivative.

For every order `q`, every activation time `t₀`, every rate `r` and every time `t`, the
derivative of order `q` of the time cutoff `t ↦ σ(r (t - t₀))` at `t` equals `r^q` times the
derivative of order `q` of the step `σ` at the point `r (t - t₀)`. The support and the size of the
derivatives of the cutoff are read off from this formula. The proof is the chain rule for a
translation and a dilation of the variable. -/
theorem iteratedDeriv_waveSwitch (q : ℕ) (t₀ r t : ℝ) :
    iteratedDeriv q (waveSwitch t₀ r) t =
      r ^ q * iteratedDeriv q Real.smoothTransition (r * (t - t₀)) := by
  calc
    _ = iteratedDeriv q (fun u => Real.smoothTransition (r * u)) (t - t₀) :=
      congrFun (iteratedDeriv_comp_sub_const q (fun u => Real.smoothTransition (r * u)) t₀) t
    _ = _ := congrFun (iteratedDeriv_comp_const_mul
      (Real.smoothTransition.contDiff : ContDiff ℝ q Real.smoothTransition) r) (t - t₀)

private theorem iteratedDeriv_smoothTransition_zero_of_not_mem {q : ℕ} (hq : 0 < q) {s : ℝ}
    (hs : s ∉ Icc (0 : ℝ) 1) : iteratedDeriv q Real.smoothTransition s = 0 := by
  by_cases h₀ : s < 0
  · have hEq : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h₀] with _ hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [hEq.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right (Nat.ne_of_gt hq)]
  · have h₁ : 1 < s := lt_of_not_ge fun h => hs ⟨le_of_not_gt h₀, h⟩
    have hEq : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h₁] with _ hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [hEq.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right (Nat.ne_of_gt hq)]

/-- Positive-order time derivatives have support in the physical switch interval.

For `q ≥ 1` and a rate `r > 0`, the derivative of order `q` of the time cutoff vanishes at every
time `t` outside `[t₀, t₀ + 1/r]`. So the terms of the construction that contain a derivative of
the cutoff live on this interval, on which the wave is still small. The proof uses that the step
`σ` is constant on `(-∞, 0]` and on `[1, ∞)`, so its derivatives of positive order vanish outside
`[0, 1]`. -/
theorem iteratedDeriv_waveSwitch_zero_of_not_mem {q : ℕ} (hq : 0 < q)
    {t₀ r t : ℝ} (hr : 0 < r) (ht : t ∉ Icc t₀ (t₀ + 1 / r)) :
    iteratedDeriv q (waveSwitch t₀ r) t = 0 := by
  have h : r * (t - t₀) ∉ Icc (0 : ℝ) 1 := by
    rintro ⟨hleft, hright⟩
    have h₀ := nonneg_of_mul_nonneg_right hleft hr
    have h₁ := (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hright)
    exact ht ⟨by linarith, by linarith⟩
  rw [iteratedDeriv_waveSwitch, iteratedDeriv_smoothTransition_zero_of_not_mem hq h, mul_zero]

/-- A single fixed coefficient at each order bounds all time derivatives
of the same switch. The bounds depend on the physical rate by (r^q).

There are constants `C q ≥ 0` such that for every order `q`, every activation time `t₀`, every
rate `r > 0` and every time `t`, the derivative of order `q` of the time cutoff at `t` is at most
`C q · r^q` in absolute value. This is the bound `|χ̃^(l)| ≤ C_l r^l` that the auxiliary note uses
for the time derivatives of the leading profile and of the error of the cutoff. The proof takes
for `C q` a bound of the derivative of order `q` of the step `σ`, which exists because that
derivative is continuous and vanishes outside `[0, 1]` when `q ≥ 1`, and `0 ≤ σ ≤ 1`. -/
theorem exists_waveSwitch_iteratedDeriv_bound :
    ∃ C : ℕ → ℝ, (∀ q, 0 ≤ C q) ∧
      ∀ q t₀ r t, 0 < r → |iteratedDeriv q (waveSwitch t₀ r) t| ≤ C q * r ^ q := by
  have hBounds (q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |iteratedDeriv q Real.smoothTransition s| ≤ C := by
    by_cases hq : q = 0
    · subst q
      exact ⟨1, zero_le_one, fun s => by
        rw [iteratedDeriv_zero, abs_of_nonneg (Real.smoothTransition.nonneg s)]
        exact Real.smoothTransition.le_one s⟩
    have hc : Continuous (iteratedDeriv q Real.smoothTransition) :=
      (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).continuous_iteratedDeriv q
        (by simp)
    obtain ⟨s, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hc.abs.continuousOn
    refine ⟨|iteratedDeriv q Real.smoothTransition s|, abs_nonneg _, fun x => ?_⟩
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact hmax hx
    · rw [iteratedDeriv_smoothTransition_zero_of_not_mem (Nat.pos_of_ne_zero hq) hx, abs_zero]
      exact abs_nonneg _
  choose C hC hBound using hBounds
  refine ⟨C, hC, fun q t₀ r t hr => ?_⟩
  rw [iteratedDeriv_waveSwitch, abs_mul, abs_of_nonneg (pow_nonneg hr.le _)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hBound q (r * (t - t₀))) (pow_nonneg hr.le q)

end TorusEuler

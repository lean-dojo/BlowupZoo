/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.Statement
import PDE.Analysis.Calculus.SmoothTransitionGlobalBounds
public import PDE.Analysis.Calculus.Deriv
public import PDE.Analysis.MeasureTheory.IntervalIntegral
public import PDE.Analysis.Order.MinMax

/-!
# A window in time that turns integrals over the line into integrals over one period

A smooth window `χ` in time turns integrals over the line into integrals over one period:
`∫ χ a = ∫₀¹ a` and `∫ χ' a = 0` for every function `a` of period one that is integrable on
`[0, 1]`. The window is `Breakdown.RepresentationParts.windowBump`, `θ(s + 1) - θ(s)` for the smooth
transition `θ` of Mathlib, and `Breakdown.RepresentationParts.integral_windowBump_mul` is the first
identity. A second cutoff `Breakdown.RepresentationParts.stripCutoff` vanishes outside `[-2, 2]` and
satisfies `stripCutoff · windowBump = windowBump`.
`NavierStokes.Unforced.CellReduction.AdjointRepresentation` uses both.

## Motivation

The weak equation of a perturbation is tested with fields of compact support in time, while
the clause `adjoint_defect` is about integrals over one period. This module defines a smooth
window `χ` in time such that `∫ χ a = ∫₀¹ a` and `∫ χ' a = 0` for every function `a` of period
one, and a second cutoff that is one on the support of `χ`. It serves the cell chain, in the
step from a cell system to an extended certificate (question `unforced`).

## The idea

Let `θ` be the smooth transition function of Mathlib, which is zero for `s ≤ 0` and one for
`s ≥ 1`. The window is `windowBump s = θ(s + 1) - θ(s)`. It is smooth, vanishes outside
`[-1, 1]`, and `windowBump (u - 1) + windowBump u = 1` for `0 ≤ u ≤ 1`. For a function `a` of
period one, a shift of the part of the integral over `[-1, 0]` gives
`∫ windowBump · a = ∫₀¹ a`, and the same computation with the derivative gives
`∫ windowBump' · a = 0`. The second cutoff is `stripCutoff s = θ(s + 2) θ(2 - s)`. It is
smooth, vanishes outside `[-2, 2]`, and `stripCutoff · windowBump = windowBump`.

## Main results

* **definition** `Breakdown.RepresentationParts.windowBump`,
  `Breakdown.RepresentationParts.stripCutoff`: the window and the second cutoff.
* **general lemma** `Breakdown.RepresentationParts.windowBump_contDiff`,
  `Breakdown.RepresentationParts.windowBump_eq_zero`,
  `Breakdown.RepresentationParts.windowBump_hasCompactSupport`,
  `Breakdown.RepresentationParts.abs_windowBump_le`: the window is smooth, vanishes outside
  `[-1, 1]`, has compact support and is at most one in absolute value.
* **general lemma** `Breakdown.RepresentationParts.integral_windowBump_mul`,
  `Breakdown.RepresentationParts.integral_deriv_windowBump_mul`: for `a` of period one that is
  integrable on `[0, 1]`, `∫ windowBump · a = ∫₀¹ a` and `∫ windowBump' · a = 0`.
* **general lemma** `Breakdown.RepresentationParts.stripCutoff_contDiff`,
  `Breakdown.RepresentationParts.stripCutoff_eq_zero`,
  `Breakdown.RepresentationParts.stripCutoff_mul_windowBump`: the second cutoff is smooth,
  vanishes outside `[-2, 2]`, and `stripCutoff · windowBump = windowBump`.
* **general lemma** `Breakdown.RepresentationParts.exists_abs_deriv_windowBump_le`,
  `Breakdown.RepresentationParts.exists_abs_deriv_stripCutoff_le`: the derivatives of the two
  cutoffs are bounded.

and 19 further lemmas.

## Relations

The module imports only `NavierStokes.Unforced.Cert.Statement`.
`NavierStokes.Unforced.CellReduction.AdjointRepresentation` uses the window, the second cutoff
and the two integral identities;
`NavierStokes.Unforced.CellReduction.AdjointRepresentationStrip` uses the last result.

The proofs use `PDE.Analysis.deriv_smoothTransition_zero_of_nonpos` and
`PDE.Analysis.deriv_smoothTransition_zero_of_one_le` of PDEAtlas
(`PDE.Analysis.Calculus.SmoothTransitionGlobalBounds`), which is imported for the proofs only, so
that no other module sees it.

The module uses the shared lemmas `PDE.Analysis.setLIntegral_four_periods_le` of
`PDE.Analysis.MeasureTheory.Lintegral`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace RepresentationParts

def windowBump (s : ℝ) : ℝ := Real.smoothTransition (s + 1) - Real.smoothTransition s

def stripCutoff (s : ℝ) : ℝ := Real.smoothTransition (s + 2) * Real.smoothTransition (2 - s)

theorem Internal.transition_contDiff : ContDiff ℝ ∞ Real.smoothTransition :=
  Real.smoothTransition.contDiff (n := ⊤)

theorem Internal.windowBump_eq_zero_of_le {s : ℝ} (hs : s ≤ -1) : windowBump s = 0 := by
  unfold windowBump
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem Internal.windowBump_eq_zero_of_ge {s : ℝ} (hs : 1 ≤ s) : windowBump s = 0 := by
  unfold windowBump
  rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le hs]
  ring

theorem Internal.windowBump_pair {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    windowBump (u - 1) + windowBump u = 1 := by
  unfold windowBump
  rw [sub_add_cancel, Real.smoothTransition.zero_of_nonpos (by linarith : u - 1 ≤ 0),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ u + 1)]
  ring

theorem Internal.deriv_windowBump (s : ℝ) :
    deriv windowBump s =
      deriv Real.smoothTransition (s + 1) - deriv Real.smoothTransition s := by
  have h1 : HasDerivAt (fun x => Real.smoothTransition (x + 1))
      (deriv Real.smoothTransition (s + 1)) s :=
    HasDerivAt.comp_add_const s 1 (differentiable_smoothTransition (s + 1)).hasDerivAt
  exact (h1.sub (differentiable_smoothTransition s).hasDerivAt).deriv

theorem Internal.deriv_windowBump_eq_zero_of_le {s : ℝ} (hs : s ≤ -1) :
    deriv windowBump s = 0 := by
  rw [Internal.deriv_windowBump, PDE.Analysis.deriv_smoothTransition_zero_of_nonpos (by linarith),
    PDE.Analysis.deriv_smoothTransition_zero_of_nonpos (by linarith)]
  ring

theorem Internal.deriv_windowBump_eq_zero_of_ge {s : ℝ} (hs : 1 ≤ s) :
    deriv windowBump s = 0 := by
  rw [Internal.deriv_windowBump, PDE.Analysis.deriv_smoothTransition_zero_of_one_le (by linarith),
    PDE.Analysis.deriv_smoothTransition_zero_of_one_le hs]
  ring

theorem Internal.deriv_windowBump_pair {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    deriv windowBump (u - 1) + deriv windowBump u = 0 := by
  rw [Internal.deriv_windowBump, Internal.deriv_windowBump, sub_add_cancel,
    PDE.Analysis.deriv_smoothTransition_zero_of_nonpos (by linarith : u - 1 ≤ 0),
    PDE.Analysis.deriv_smoothTransition_zero_of_one_le (by linarith : 1 ≤ u + 1)]
  ring

theorem windowBump_contDiff : ContDiff ℝ ∞ windowBump := by
  have h := Internal.transition_contDiff
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (s + 1)) :=
    h.comp (contDiff_id.add contDiff_const)
  exact h1.sub h

theorem windowBump_eq_zero {s : ℝ} (hs : s ∉ Set.Icc (-1 : ℝ) 1) : windowBump s = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with hs | hs
  · exact Internal.windowBump_eq_zero_of_le hs.le
  · exact Internal.windowBump_eq_zero_of_ge hs.le

theorem windowBump_hasCompactSupport : HasCompactSupport windowBump :=
  HasCompactSupport.intro isCompact_Icc (fun _ hx => windowBump_eq_zero hx)

theorem deriv_windowBump_eq_zero {s : ℝ} (hs : s ∉ Set.Icc (-1 : ℝ) 1) : deriv windowBump s = 0 :=
  deriv_eq_zero_of_notMem_of_isClosed isClosed_Icc (fun _ hx => windowBump_eq_zero hx) hs

theorem abs_windowBump_le (s : ℝ) : |windowBump s| ≤ 1 := by
  unfold windowBump
  have h1 := Real.smoothTransition.monotone (show s ≤ s + 1 by linarith)
  have h2 := Real.smoothTransition.le_one (s + 1)
  have h3 := Real.smoothTransition.nonneg s
  rw [abs_le]
  constructor <;> linarith

theorem exists_abs_deriv_windowBump_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ s, |deriv windowBump s| ≤ M :=
  exists_abs_deriv_le_of_contDiff windowBump_contDiff windowBump_hasCompactSupport

theorem stripCutoff_contDiff : ContDiff ℝ ∞ stripCutoff := by
  have h := Internal.transition_contDiff
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (s + 2)) :=
    h.comp (contDiff_id.add contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (2 - s)) :=
    h.comp (contDiff_const.sub contDiff_id)
  exact h1.mul h2

theorem stripCutoff_eq_zero {s : ℝ} (hs : s ∉ Set.Icc (-2 : ℝ) 2) : stripCutoff s = 0 := by
  unfold stripCutoff
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with hs | hs
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 - s ≤ 0), mul_zero]

theorem deriv_stripCutoff_eq_zero {s : ℝ} (hs : s ∉ Set.Icc (-2 : ℝ) 2) : deriv stripCutoff s = 0 :=
  deriv_eq_zero_of_notMem_of_isClosed isClosed_Icc (fun _ hx => stripCutoff_eq_zero hx) hs

theorem abs_stripCutoff_le (s : ℝ) : |stripCutoff s| ≤ 1 := by
  unfold stripCutoff
  have h1 := Real.smoothTransition.nonneg (s + 2)
  have h2 := Real.smoothTransition.le_one (s + 2)
  have h3 := Real.smoothTransition.nonneg (2 - s)
  have h4 := Real.smoothTransition.le_one (2 - s)
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg h1 h3]

theorem exists_abs_deriv_stripCutoff_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ s, |deriv stripCutoff s| ≤ M :=
  exists_abs_deriv_le_of_contDiff stripCutoff_contDiff
    (HasCompactSupport.intro isCompact_Icc (fun _ hx => stripCutoff_eq_zero hx))

theorem stripCutoff_mul_windowBump (s : ℝ) : stripCutoff s * windowBump s = windowBump s := by
  by_cases hs : s ∈ Set.Icc (-1 : ℝ) 1
  · unfold stripCutoff
    rw [Real.smoothTransition.one_of_one_le (by linarith [hs.1]),
      Real.smoothTransition.one_of_one_le (by linarith [hs.2]), one_mul, one_mul]
  · rw [windowBump_eq_zero hs, mul_zero]

theorem integral_windowBump_mul {a : ℝ → ℝ} (ha : ∀ s, a (s + 1) = a s)
    (hi : IntegrableOn a (Set.Icc (0 : ℝ) 1)) :
    ∫ s, windowBump s * a s = ∫ s in Set.Icc (0 : ℝ) 1, a s := by
  have hz : ∀ s, s ∉ Set.Ioo (-1 : ℝ) 1 → windowBump s = 0 := fun s hs => by
    rcases le_or_le_of_notMem_Ioo_one hs with h | h
    · exact Internal.windowBump_eq_zero_of_le h
    · exact Internal.windowBump_eq_zero_of_ge h
  rw [integral_mul_periodic windowBump_contDiff.continuous hz ha hi,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc (fun s hs => ?_)
  rw [Internal.windowBump_pair hs.1 hs.2, one_mul]

theorem integral_deriv_windowBump_mul {a : ℝ → ℝ} (ha : ∀ s, a (s + 1) = a s)
    (hi : IntegrableOn a (Set.Icc (0 : ℝ) 1)) :
    ∫ s, deriv windowBump s * a s = 0 := by
  have hz : ∀ s, s ∉ Set.Ioo (-1 : ℝ) 1 → deriv windowBump s = 0 := fun s hs => by
    rcases le_or_le_of_notMem_Ioo_one hs with h | h
    · exact Internal.deriv_windowBump_eq_zero_of_le h
    · exact Internal.deriv_windowBump_eq_zero_of_ge h
  rw [integral_mul_periodic (windowBump_contDiff.continuous_deriv (by norm_num)) hz ha hi]
  have e : ∫ s in (0 : ℝ)..1, (deriv windowBump (s - 1) + deriv windowBump s) * a s =
      ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [Internal.deriv_windowBump_pair hs.1 hs.2, zero_mul]
  rw [e]
  simp

end RepresentationParts

end Breakdown

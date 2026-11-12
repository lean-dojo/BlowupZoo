/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Main
public import BoussinesqBlowup.Hypotheses
import AffineCore.Cascade.Framework.Planar.SlabCalculus
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Slices for the mean part of the cascade lemma

Three facts about time slices of a function `H` on `t < T` that the mean part of part (i) of the
cascade lemma uses: smooth slices, compact support of a slice that vanishes outside a tube
`|Minv x| > ℓ` with `Minv` invertible, and evenness of the Laplacian of an even slice.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace Laplacian
open scoped ContDiff

namespace AffineCore.Construction.Cascade.CascadeLemmaIMeansAux

open BoussinesqBlowup

/-- The time slice of a smooth function on `t < T` is smooth at each `t < T`. -/
theorem contDiff_slice {H : ℝ × R2 → ℝ} {T : ℝ}
    (hH : ContDiffOn ℝ ∞ H (Set.Iio T ×ˢ Set.univ)) {t : ℝ}
    (ht : t < T) : ContDiff ℝ ∞ (fun y : R2 ↦ H (t, y)) := by
  have hι : ContDiff ℝ ∞ (fun y : R2 ↦ ((t, y) : ℝ × R2)) := contDiff_prodMk_right t
  have hmaps : Set.univ ⊆ (fun y : R2 ↦ ((t, y) : ℝ × R2)) ⁻¹' (Set.Iio T ×ˢ Set.univ) := by
    intro y _; exact ⟨ht, Set.mem_univ _⟩
  have := hH.comp hι.contDiffOn hmaps
  exact contDiffOn_univ.1 this

/-- A function that vanishes where `|Minv x| > ℓ`, with `Minv` invertible, has compact support. -/
theorem hasCompactSupport_of_vanish_tube {g : R2 → ℝ} {ell : ℝ} (Minv M : R2 →L[ℝ] R2)
    (hM : ∀ a, M (Minv a) = a) (h : ∀ x, ell < ‖Minv x‖ → g x = 0) : HasCompactSupport g := by
  refine HasCompactSupport.intro ((isCompact_closedBall (0 : R2) ell).image M.continuous) ?_
  intro x hx
  apply h
  by_contra hle
  exact hx ⟨Minv x, by simpa using not_lt.1 hle, hM x⟩

/-- The Laplacian of the slice of a smooth function even in `x` is even. -/
theorem laplacian_slice_even {H : ℝ × R2 → ℝ} {T : ℝ}
    (hH : ContDiffOn ℝ ∞ H (Set.Iio T ×ˢ Set.univ))
    (heven : ∀ t x, H (t, -x) = H (t, x)) {t : ℝ} (ht : t < T) (x : R2) :
    Δ (fun y ↦ H (t, y)) (-x) = Δ (fun y ↦ H (t, y)) x :=
  AffineCore.Planar.Slab.laplacian_even (contDiff_slice hH ht) (WithTop.coe_le_coe.mpr le_top)
    (fun y ↦ heven t y) x

end AffineCore.Construction.Cascade.CascadeLemmaIMeansAux

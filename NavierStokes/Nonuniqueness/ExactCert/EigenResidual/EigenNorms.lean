/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Norms
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Deltas

/-!
# The norms of the 29 factor tables of the November eigenfunction

## Motivation

The statement on the 29 program variables of the stored odd field takes a bound `ν t` of the norm of
each factor table of the data rows, and a bound `νΔ t` of the norm of the factor tables of the
differences between the arrays of the field and the data rows. Which numbers are they for the rows
of the November eigenfunction?

## The idea

`eigenν t` is the stored bound `eigenNormBound t` over `2^(120 + shift)`, and
`eigenνΔ ηR ηP ηS ηA t` is the bound of the entries of the array of the factor times
`eigenDeltaBound t` over `2^shift`, with `shift = 600` for the factors of the radial and of the
polar array and `0` for the others. The two statements of `EigenResidual.NormSums` give the bounds
with the computed sums, and the kernel checks of `EigenResidual.Norms` and `EigenResidual.Deltas`
replace the sums by the stored numbers. The bounds `eigenν t` lie between `2.308·10⁻³` (factor 15)
and `1.870·10⁵` (factor 7).

## Main results

All for one example, the November eigenfunction with 300 radial and 150 angular modes.

* `eigenν`, `eigenνΔ`, `eigenν_nonneg`, `eigenνΔ_nonneg`: the bounds.
* `eigenTableNorm_eigenRows_le`: for `t < 29`, the norm of the factor table `t` of the stored rows
  is at most `eigenν t`.
* `eigenTableNorm_le_eigenνΔ`: for `t < 29` and all rational arrays whose entries are at most `ηR`,
  `ηP`, `ηS`, `ηA` in absolute value, the norm of the factor table `t` is at most
  `eigenνΔ ηR ηP ηS ηA t`.

## Relations

The general statements are `eigenTableNorm_dataArray_le` and `eigenTableNorm_le_of_abs_le`
(`EigenResidual.NormSums`), the numerators of the angular weights are `eigenAngNum_spec`, and the
checks are `eigenNormBounds_check` and `eigenDeltaBounds_check`. The two theorems have the form of
the hypotheses `hν` and `hΔ` of `OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_later`
(`EigenResidual.FactorJoin`). The certificate of (4.65) has `profileν`, `profileνΔ` and the two
facts inside `profile_compactifiedResidualEnergy_le` (`ExactCert/Residual/Energy.lean`).

## What stays open

The bounds `ηR`, `ηP`, `ηS`, `ηA` of the entries of the differences are parameters here. They come
from the checks of the data rows of the eigenfunction.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- The norm bounds of the factor tables of the stored rows of the eigenfunction. -/
noncomputable def eigenν (t : ℕ) : ℝ :=
  (eigenNormBound t : ℝ) / 2 ^ (120 + eigenNormShift 150 t)

/-- The norm bounds of the factor tables of arrays whose entries are at most `ηR` (radial), `ηP`
(polar), `ηS` (swirl) and `ηA` (pressure) in absolute value. -/
noncomputable def eigenνΔ (ηR ηP ηS ηA : ℝ) (t : ℕ) : ℝ :=
  eigenNormEta ηR ηP ηS ηA t * (eigenDeltaBound t : ℝ) / 2 ^ eigenNormShift 150 t

/-- Every norm bound of the stored rows is nonnegative. -/
theorem eigenν_nonneg (t : ℕ) : 0 ≤ eigenν t := by unfold eigenν; positivity

/-- Every norm bound of arrays with small entries is nonnegative, if the four bounds of the entries
are. -/
theorem eigenνΔ_nonneg {ηR ηP ηS ηA : ℝ} (hR : 0 ≤ ηR) (hP : 0 ≤ ηP) (hS : 0 ≤ ηS)
    (hA : 0 ≤ ηA) (t : ℕ) : 0 ≤ eigenνΔ ηR ηP ηS ηA t := by
  unfold eigenνΔ
  exact div_nonneg (mul_nonneg (eigenNormEta_nonneg hR hP hS hA t) (Nat.cast_nonneg _))
    (by positivity)

/-- **The norms of the 29 factor tables of the stored rows of the November eigenfunction.** For
every `t < 29`, the `ℓ¹` norm of the factor table `t` of the arrays of the stored rows `eigenRad`,
`eigenPol`, `eigenSw`, `eigenPr` is at most `eigenν t`. The kernel has checked the 29 weighted sums.
-/
theorem eigenTableNorm_eigenRows_le : ∀ t < 29,
    eigenTableNorm (dataArray 150 300 eigenRad) (dataArray 150 (300 + 1) eigenPol)
      (dataArray 150 300 eigenSw) (dataArray 150 300 eigenPr) t ≤ eigenν t :=
  fun t ht ↦ (eigenTableNorm_dataArray_le eigenAngNum_spec ht).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast eigenNormBounds_check ⟨t, ht⟩)
      (by positivity))

/-- **The norms of the 29 factor tables of arrays with small entries, for 300 radial and 150 angular
modes.** For every `t < 29` and all rational arrays `ΔR`, `ΔP`, `ΔS`, `ΔA` whose entries are at most
`ηR`, `ηP`, `ηS`, `ηA` in absolute value, the `ℓ¹` norm of the factor table `t` of the arrays is at
most `eigenνΔ ηR ηP ηS ηA t`. -/
theorem eigenTableNorm_le_eigenνΔ {ηR ηP ηS ηA : ℝ} : ∀ t < 29,
    ∀ (ΔR : Fin 300 → Fin 150 → ℚ) (ΔP : Fin (300 + 1) → Fin 150 → ℚ)
      (ΔS ΔA : Fin 300 → Fin 150 → ℚ),
    (∀ m l, |(ΔR m l : ℝ)| ≤ ηR) → (∀ m l, |(ΔP m l : ℝ)| ≤ ηP) →
    (∀ m l, |(ΔS m l : ℝ)| ≤ ηS) → (∀ m l, |(ΔA m l : ℝ)| ≤ ηA) →
    eigenTableNorm ΔR ΔP ΔS ΔA t ≤ eigenνΔ ηR ηP ηS ηA t := by
  intro t ht ΔR ΔP ΔS ΔA hR hP hS hA
  have hη : 0 ≤ eigenNormEta ηR ηP ηS ηA t :=
    eigenNormEta_nonneg ((abs_nonneg _).trans (hR ⟨0, by norm_num⟩ ⟨0, by norm_num⟩))
      ((abs_nonneg _).trans (hP ⟨0, by norm_num⟩ ⟨0, by norm_num⟩))
      ((abs_nonneg _).trans (hS ⟨0, by norm_num⟩ ⟨0, by norm_num⟩))
      ((abs_nonneg _).trans (hA ⟨0, by norm_num⟩ ⟨0, by norm_num⟩)) t
  refine (eigenTableNorm_le_of_abs_le eigenAngNum_spec hR hP hS hA ht).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast eigenDeltaBounds_check ⟨t, ht⟩) hη) (by positivity)

end NavierStokes.Nonuniqueness.Exact.EigenResidual

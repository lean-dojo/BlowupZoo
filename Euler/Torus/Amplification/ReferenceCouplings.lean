/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/ReferenceCouplings.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The cancellation in the two reference coupling numerators

The numerators of the two couplings of a new frame, at the reference values, are rewritten in forms
from which their sizes can be read off. `TorusEuler.referenceCouplingNumerators` does it for real
numbers with `x = ετ²/2`, `(1 + x²)s² = 1` and `Y = s(1 + e) - ετxs²/2`:
`-1 + εx + 2(1 + x²)Y² + 2ετxY = 1 + 4e + 2e² + εxs²`, with a similar identity for the first
numerator. `Euler.Torus.Amplification.ReferenceRatio` applies it to the reference couplings of a
function `Y` of this form.

## Motivation

After its peak the new wave must offer the next wave a frame in which the older gradient has two
positive couplings with a small ratio. In the reference calculation the numerator of the second
coupling `η₊` contains three terms that are large once `εx ≥ 1`. Do they cancel? This module
carries the algebraic step in the proof of Lemma 2.5 of the paper (Section 2.2): the two
numerators `N_ν` and `N_η` of the couplings of the new frame, at the reference values, are
rewritten in the forms from which their sizes are read off.

## The idea

Lemma 2.4 gives `Y = p - q` with `p = s (1 + e)` and `q = ετxs²/2`. Then `2ετx = 4q/s²`, so
`2(1 + x²)Y² + 2ετxY = (2(p - q)² + 4q(p - q))/s² = 2(p² - q²)/s² = 2(1 + e)² - εx·x²s²`. Since
`1 - x²s² = s²`, this turns `N_η = -1 + εx + 2(1 + x²)Y² + 2ετxY` into
`1 + 4e + 2e² + εxs²`: the large terms have cancelled. The same substitution gives
`N_ν = x + ε + 2ετY = x - ε + 2εs² + 2ετs(1 + e)`. Only the relations `x = ετ²/2` and
`(1 + x²)s² = 1` are used, as polynomial identities, and nothing is divided by `s`.

## Main results

* **lemma** `TorusEuler.referenceCouplingNumerators`: for real numbers `ε`, `τ`, `x`, `s`, `e`,
  `Y` with `x = ετ²/2`, `(1 + x²)s² = 1` and `Y = s(1 + e) - ετxs²/2`:
  `x + ε + 2ετY = x - ε + 2εs² + 2ετs(1 + e)` and
  `-1 + εx + 2(1 + x²)Y² + 2ετxY = 1 + 4e + 2e² + εxs²`.

## Relations

The module imports only Mathlib. `Euler.Torus.Amplification.ReferenceRatio` applies the lemma to
the functions `TorusEuler.ReferenceRiccati.x`, `TorusEuler.ReferenceRiccati.s` and to a solution
of the Riccati equation of the form `TorusEuler.ReferenceRiccati.referenceY`, and derives from
the two forms the bounds `TorusEuler.ReferenceRiccati.reference_couplings_late_bound` for the
reference couplings after `τ = √2/ε`.

## What stays open

The lemma is an identity between real numbers. That `Y` has the stated form is the content of
Lemma 2.4 (`TorusEuler.ReferenceRiccati.riccati_exists_Ici`). The sizes of the two right sides,
and the comparison of the couplings of the true wave with these reference values, are proved in
`Euler.Torus.Amplification.ReferenceRatio` and
`Euler.Torus.Amplification.GrowingCouplingComparison`.
-/

@[expose] public section

namespace TorusEuler

/-- The reference coupling numerator identities in the proof of Lemma 2.5: for real numbers with
`x = ε τ² / 2`, `(1 + x²) s² = 1` and `Y = s (1 + e) - ε τ x s² / 2`, the numerator
`N_ν = x + ε + 2 ε τ Y` of the first coupling equals `x - ε + 2 ε s² + 2 ε τ s (1 + e)`, and the
numerator `N_η = -1 + ε x + 2 (1 + x²) Y² + 2 ε τ x Y` of the second coupling equals
`1 + 4 e + 2 e² + ε x s²`. In `N_η` three terms that are large once `ε x ≥ 1` cancel; the late
bounds `N_η = 1 + O(ε)` and `N_ν s = 1 + O(ε²)` of Lemma 2.5 are read off from the right sides.
The proof writes `Y = p - q` with `p = s (1 + e)` and `q = ε τ x s² / 2` and uses
`2 ε τ x = 4 (1 + x²) q`; it never divides by `s`. -/
theorem referenceCouplingNumerators (ε τ x s e Y : ℝ)
    (hx : x = ε * τ ^ 2 / 2)
    (hs : (1 + x ^ 2) * s ^ 2 = 1)
    (hY : Y = s * (1 + e) - ε * τ * x * s ^ 2 / 2) :
    (x + ε + 2 * ε * τ * Y = x - ε + 2 * ε * s ^ 2 + 2 * ε * τ * s * (1 + e)) ∧
    (-1 + ε * x + 2 * (1 + x ^ 2) * Y ^ 2 + 2 * ε * τ * x * Y =
      1 + 4 * e + 2 * e ^ 2 + ε * x * s ^ 2) := by
  have hτ : (ε * τ) ^ 2 = 2 * ε * x := by
    linear_combination -2 * ε * hx
  have hs' : x ^ 2 * s ^ 2 = 1 - s ^ 2 := by
    linear_combination hs
  constructor
  · rw [hY]
    linear_combination -(x * s ^ 2) * hτ - 2 * ε * hs'
  · let p := s * (1 + e)
    let q := ε * τ * x * s ^ 2 / 2
    change Y = p - q at hY
    have hp : (1 + x ^ 2) * p ^ 2 = (1 + e) ^ 2 := by
      dsimp [p]
      linear_combination (1 + e) ^ 2 * hs
    have hq : (1 + x ^ 2) * q ^ 2 = ε * x ^ 3 * s ^ 2 / 2 := by
      dsimp [q]
      linear_combination ((ε * τ) ^ 2 * x ^ 2 * s ^ 2 / 4) * hs +
        (x ^ 2 * s ^ 2 / 4) * hτ
    have hcross : 2 * ε * τ * x = 4 * (1 + x ^ 2) * q := by
      dsimp [q]
      linear_combination -2 * ε * τ * x * hs
    calc
      -1 + ε * x + 2 * (1 + x ^ 2) * Y ^ 2 + 2 * ε * τ * x * Y =
          -1 + ε * x + 2 * ((1 + x ^ 2) * p ^ 2 - (1 + x ^ 2) * q ^ 2) := by
            rw [hY, hcross]
            ring
      _ = 1 + 4 * e + 2 * e ^ 2 + ε * x * s ^ 2 := by
            rw [hp, hq]
            linear_combination -ε * x * hs'

end TorusEuler

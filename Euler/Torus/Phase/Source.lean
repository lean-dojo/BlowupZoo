/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PhaseSource.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Phase.Calculus
public import Euler.Torus.Statement

/-!
# The phase average of the fast source: integration by parts in the phase

Integration by parts over one period of the phase moves the derivative from a periodic profile `Y`
to the weight `C·κ`, with no boundary terms. The lemma `TorusEuler.phaseMean_fastSource` says: if
`C` and `Y` have period one, `Y` has a continuous derivative `Y_s`, and `C(s)·κ = -∂ₛ⁻¹(divV)(s)`
with `divV` continuous, then `⟨(C·κ) Y_s⟩ = ⟨divV Y⟩`. Here `⟨·⟩` is the average over one period,
`phaseMean`, and `∂ₛ⁻¹` is the primitive `phasePrimitive`. `Euler.Torus.Hierarchy.SourceAssembly`
uses the identity for the mean source of a level of the expansion.

## Motivation

In the expansion of Section 5 of the paper, the divergence correction `C` of one oscillation moves
the phase of another oscillation `Y`. This gives the term `(C·κ) ∂ₛY` in the error, which contains a
fast derivative. Its phase average enters the source of the mean correction. Equation (5.42)
rewrites this average as `⟨(C_{i-1}·κ) ∂ₛY_j⟩ = ⟨(d·V_{i-1}) Y_j⟩`, without the fast derivative, so
that the mean source has the size that Theorem 5.6 states. This module proves the identity at a
fixed time and label.

## The idea

By the second identity of (3.6), `C·κ = -∂_s⁻¹(d·V)`. The derivative of this weight in the phase is
`-d·V`. Integration by parts over one period has no boundary terms for periodic functions. It moves
the phase derivative from `Y` to the weight and changes the sign.

## Main results

* **lemma** `TorusEuler.phaseMean_fastSource`: let `κ` be a vector, let `C` and `Y` be profiles of
  period one in the phase with values in `ℝ³`, `Y` differentiable with a continuous derivative
  `Y_s`, and let `divV` be a continuous scalar profile with `C(s)·κ = -∂_s⁻¹(divV)(s)` for all `s`.
  Then `⟨(C·κ) Y_s⟩ = ⟨divV Y⟩`.

## Relations

The module uses `phaseMean_smul_deriv` and `hasDerivAt_phasePrimitive` of
`Euler.Torus.Phase.Calculus`. Its hypothesis on `C·κ` is the conclusion of
`waveCorrection_longitudinal_of_mean_zero` in `Euler.Torus.Phase.WaveCompletion`.
`Euler.Torus.Hierarchy.SourceAssembly` uses the identity when it assembles the mean source of a
level of the expansion.

## What stays open

The statement is at a fixed time and label. That `divV` is the divergence `d·V` of the oscillation
in the labels and that `C` is its divergence correction are inputs, which the folder `Hierarchy`
supplies. The module proves no bound.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TorusEuler

/-- The completion contribution to the averaged fast source in (5.42). At fixed time and label, `C`
is the completion profile, `Y` is the differentiated profile, and `divV` is the scalar profile of
the pulled-back divergence of `V`. If `C` and `Y` have period one, `Y` is differentiable in the
phase with a continuous derivative `Y_s`, `divV` is continuous, and `C(s)·κ = -∂_s⁻¹(divV)(s)` for
every `s`, then `⟨(C·κ) Y_s⟩ = ⟨divV Y⟩`.

This is equation (5.42) of the paper: the fast derivative is removed from the mean source, which
keeps the mean corrections of the size stated in Theorem 5.6. `Euler.Torus.Hierarchy.SourceAssembly`
uses it. The proof integrates by parts over one period (`phaseMean_smul_deriv`); the derivative of
the weight `C·κ` is `-divV`. -/
theorem phaseMean_fastSource (κ : Vec3) (C Y Y_s : ℝ → Vec3) (divV : ℝ → ℝ)
    (hCper : Function.Periodic C 1) (hYper : Function.Periodic Y 1)
    (hY : ∀ s, HasDerivAt Y (Y_s s) s) (hYs : Continuous Y_s) (hdivV : Continuous divV)
    (hslave : ∀ s, ⟪C s, κ⟫_ℝ = -phasePrimitive divV s) :
    phaseMean (fun s => ⟪C s, κ⟫_ℝ • Y_s s) = phaseMean (fun s => divV s • Y s) := by
  have hweight : ∀ s, HasDerivAt (fun r => ⟪C r, κ⟫_ℝ) (-divV s) s := by
    have heq : (fun r => ⟪C r, κ⟫_ℝ) = fun r => -phasePrimitive divV r := funext hslave
    intro s
    rw [heq]
    exact (hasDerivAt_phasePrimitive hdivV s).neg
  have hweightper : Function.Periodic (fun s => ⟪C s, κ⟫_ℝ) 1 := by
    intro s
    exact congrArg (fun v => ⟪v, κ⟫_ℝ) (hCper s)
  rw [phaseMean_smul_deriv hweight hY hdivV.neg hYs hweightper hYper]
  simp [phaseMean, neg_smul]

end TorusEuler

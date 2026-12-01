/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedNodes
public import NavierStokes.Unforced.Cert.HeldNonzero
import PDE.Analysis.Complex.Definitions
import PDE.Analysis.Scalar.Inequalities

/-!
# The profile plus the perturbation is not zero, extended certificate

A weak profile must not vanish almost everywhere, so the perturbation `v` must not cancel the
approximate profile. `Breakdown.Cert.extendedHeldNonzeroHolds_of` shows, if `ReadingEnergyHolds`
holds, that for a held solution `(f, κ)` of an extended certificate and a reading `(v, G, H)` of
`freeInv (d.period q) f`, the field `d.profile q + v` is not almost everywhere zero. If it were, the
clause `nontrivial` of the certificate, `4ε²/w_* < ‖∇W^a‖²`, would contradict the size bound of a
held solution. `Breakdown.extended_certificate_orbit_proved` passes it to the chain, where
`Breakdown.Cert.extendedSigmaProfileOfHeldHolds_of` consumes it.

## Motivation

A weak profile must not vanish almost everywhere. The fixed point argument produces the field
`W = W^a + v`, the approximate profile plus a small perturbation. Could the perturbation cancel
the profile? This module excludes it for an extended certificate. It serves the fixed point
argument that leads from an extended certificate to a weak profile (question `unforced`); the
chains certificate and cell reach it.

## The idea

Suppose `W^a + v = 0` almost everywhere on `ℝ × ℝ³`. Then `∇W^a = -∇v` almost everywhere, so
`‖∇W^a‖² = ‖∇v‖²` in `L²` of one period and `ℝ³`. The weight is at least `w_*`, so
`w_* ‖∇v‖²` is at most the weighted energy of `v`, which is at most `(2ε)²` by the size bound
of a held solution. The clause `nontrivial` of the certificate says `4ε²/w_* < ‖∇W^a‖²`. This
is a contradiction.

## Main results

* **all** `Breakdown.Cert.extendedHeldNonzeroHolds_of`: the proposition
  `ExtendedHeldNonzeroHolds`. For every extended certificate `d`, every `q` in `d.params`,
  every held solution `(f, κ)` at `q` and every reading `(v, G, H)` of
  `freeInv (d.period q) f` (`IsReadingOf`), the field `d.profile q + v` is not zero almost
  everywhere on `ℝ × ℝ³`. Hypothesis: `ReadingEnergyHolds`.

This is the only declaration of the module.

## Relations

The proof uses the lemmas of `NavierStokes.Unforced.Cert.HeldNonzero`:
`Breakdown.Cert.Internal.HeldNonzero.periodLIntegral_matSq_eq`,
`Breakdown.Cert.Internal.HeldNonzero.weighted_lower`,
`Breakdown.Cert.Internal.HeldNonzero.weighted_ne_top` and
`PDE.Analysis.false_of_mul_le_of_lt_mul`. `Breakdown.Cert.ReadingEnergyHolds` is
proved in `NavierStokes.Unforced.Cert.ReadingEnergy`.
`Breakdown.extended_certificate_orbit_proved` passes the theorem to the assembly, where
`Breakdown.Cert.extendedSigmaProfileOfHeldHolds_of` consumes it.

## What stays open

The inequality `nontrivial` is a clause of `IsExtendedCertificate`; it is a hypothesis on the
data. The statement says that the field is not zero; it gives no lower bound for it.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Filter Set

noncomputable section

namespace Breakdown.Cert

open Freq

open Internal.HeldNonzero

/-- `ReadingEnergyHolds` implies `ExtendedHeldNonzeroHolds`. The conclusion says: for every extended
certificate `d`, every `q` in `d.params`, every held solution `(f, κ)` at `q` and every reading
`(v, G, H)` of `freeInv (d.period q) f` (`IsReadingOf`), the field `d.profile q + v` is not almost
everywhere zero on `ℝ × ℝ³`. The hypothesis equates the weighted energy, the squared `L²` norm of
the gradient and the pin values of a reading with those of the element that it reads. -/
theorem extendedHeldNonzeroHolds_of (h : ReadingEnergyHolds) : ExtendedHeldNonzeroHolds := by
  intro k d hd q hq f κ hs v G H hr hz
  have hw : IsAdmissibleWeight d.weightFn d.weight :=
    ⟨hd.weight_pos, hd.weightFn_measurable, hd.weightFn_lower, d.weightMax, hd.weightFn_upper⟩
  obtain ⟨he, -, -⟩ := h _ _ hw _ v G H hr
  have hW : ∀ σ, ContDiff ℝ 1 (d.profile q σ) := fun σ =>
    hd.profile_smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have h5 := hd.nontrivial q hq
  rw [periodLIntegral_matSq_eq hW hr hz] at h5
  have hBt : periodLIntegral (fun σ y => matSq (G σ y)) ≠ ⊤ := by
    intro hB
    rw [hB, ENNReal.toReal_top] at h5
    have := hd.weight_pos
    have : 0 ≤ 4 * d.sizeBound ^ 2 / d.weight := by positivity
    linarith
  have hAt := weighted_ne_top hw hr hBt
  have hlow := ENNReal.toReal_mono hAt (weighted_lower hw G H)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd.weight_pos.le] at hlow
  unfold weightedEnergy at he
  have hκ : 0 ≤ ∑ i, κ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : energyW d.weightFn (freeInv (d.period q) f) + ∑ i, κ i ^ 2 ≤ (2 * d.sizeBound) ^ 2 :=
    (Real.sqrt_le_iff.1 (show Real.sqrt (energyW d.weightFn (freeInv (d.period q) f) + ∑ i, κ i ^ 2)
      ≤ 2 * d.sizeBound from hs.size)).2
  rw [div_lt_iff₀ hd.weight_pos] at h5
  exact false_of_mul_le_of_lt_mul hlow he h2 hκ h5

end Breakdown.Cert

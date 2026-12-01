/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StMildProfile
public import NavierStokes.Unforced.Frac.OpCovariance
public import NavierStokes.Unforced.Frac.NNicePairing

/-!
# The fractional power commutes with the self-similar change of variables on test fields

## Motivation

The weak equation of a rotating profile is tested with fields that are rescaled and rotated.
The mild form needs the fractional power of such a field. This module computes it. It serves
the step "a weak rotating profile is a profile" of the analogue with fractional dissipation
(question `unforced`).

## The idea

The test field `simAdj α a μ φ` is `c φ(l y)` with `l = μ^{1/(2α)}` and `c = μ^{2/α - 1}`,
rotated about the axis by the angle `-a log μ`. The operator `(-Δ)^α`, as the singular integral
`fractionalPowerAt`, commutes with rotations and with multiplication by a constant, and a
dilation by `l` multiplies it by `l^{2α} = μ`. A nice field is a Schwartz field, so it is twice
continuously differentiable, which is what these rules need.

## Main results

* **all** `Breakdown.FracCert.powerSimAdj`: for `α > 1`, `μ > 0`, every `a` and a nice field
  `φ`, `fractionalPowerAt α (simAdj α a μ φ) = μ • simAdj α a μ (fractionalPowerAt α φ)`
  (`PowerSimAdjStatement`).
* **general lemma** `Breakdown.FracCert.MildPowerSimInternal.contDiff_two_of_nice`: a nice field is
  twice continuously differentiable.

## Relations

`simAdj` is defined in `NavierStokes.Unforced.FracCert.StWeak` and the proposition in
`NavierStokes.Unforced.FracCert.StMildProfile`. The rules for `fractionalPowerAt` under
dilations, rotations and constants come from `NavierStokes.Unforced.Frac.OpCovariance`.
`NavierStokes.Unforced.FracCert.Main` passes the theorem to
`Breakdown.FracCert.mildOfWeakProfile_of`.

## What stays open

Nothing: the identity is proved for all nice fields.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq

namespace MildPowerSimInternal

theorem contDiff_two_of_nice {φ : Space → Space} (hφ : IsNiceField φ) : ContDiff ℝ 2 φ := by
  obtain ⟨S, hS⟩ := Internal.NicePairing.rapid_of_nice hφ
  rw [← hS]
  exact S.smooth 2

end MildPowerSimInternal

open MildPowerSimInternal in
theorem powerSimAdj : PowerSimAdjStatement := by
  intro α a μ hα hμ φ hφ
  have hc2 := contDiff_two_of_nice hφ
  set R : Space ≃ₗᵢ[ℝ] Space := axialRotation (-(a * Real.log μ)) with hR
  set l : ℝ := μ ^ (1 / (2 * α)) with hl
  set c : ℝ := μ ^ (4 * (1 / (2 * α)) - 1) with hc
  have hl0 : 0 < l := Real.rpow_pos_of_pos hμ _
  have hlμ : l ^ (2 * α) = μ := by
    rw [hl, ← Real.rpow_mul hμ.le]
    have : 1 / (2 * α) * (2 * α) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hw : ContDiff ℝ 2 (fun x => φ (l • x)) := hc2.comp (contDiff_const_smul l)
  have hv : ContDiff ℝ 2 (fun x => c • φ (l • x)) := hw.const_smul c
  funext y
  have e1 : simAdj α a μ φ = fun x => R ((fun x => c • φ (l • x)) (R.symm x)) := rfl
  have e2 : simAdj α a μ (fractionalPowerAt α φ) =
      fun x => R (c • fractionalPowerAt α φ (l • R.symm x)) := rfl
  rw [e1, (covariance α _ hv).2.2.1 R y, (covariance α _ hw).2.1 c (R.symm y),
    (covariance α φ hc2).1 l hl0 (R.symm y), e2]
  simp only [Pi.smul_apply, hlμ, map_smul, smul_comm μ c]

end Breakdown.FracCert

/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedNodes
public import NavierStokes.Unforced.Cert.SupBound
import PDE.Analysis.Complex.Definitions

/-!
# The supremum in time of the gradient norm is bounded by the weighted energy, extended form

The nonlinear term needs the supremum in time of `‖∇u(σ)‖` in `L²`, and the coercive estimate
controls only norms integrated over a period. The main result is
`Breakdown.Cert.extendedSupBoundHolds_of`: if seven propositions hold, then for an extended
certificate and the free solution `u` of a symmetric right side, `(supGrad u)²` is bounded by the
weighted energy `E` of `u` and by `√E`. The bound is `(1/weight + 2 (period q/twist) formBound) E +
2 (period q/twist) (‖(bordered (f, κ)).1‖ + actuatorBound * vecNorm κ) √E`, and
`Breakdown.extended_certificate_orbit_proved` uses it.

## Motivation

The nonlinear term `(u·∇)u` is estimated through the supremum in time of `‖∇u(σ)‖` in `L²`,
while the coercive estimate controls only norms that are integrated over a period. Can the
supremum be bounded by the weighted energy? This module proves the bound for the solution of
the free problem, for an extended certificate. It serves the fixed point argument that leads
from an extended certificate to a weak profile (question `unforced`); the chains certificate
and cell reach it.

## The idea

For `u = freeInv S f` with `f` symmetric and `y(σ) = ‖∇u(σ)‖²`, the energy identity of the
free problem between two times says
`(y(b) - y(a))/(2S) = ∫_a^b (⟨f, -Δu⟩ - ‖Δu‖² - y/4) dσ`. Write `f` as the first component `B`
of `bordered (f, κ)` minus the convection term and minus the forces. At almost every time the
frozen form bounds the convection term: `‖Δu‖² + y/4 + ⟨conv, -Δu⟩ ≥ -c₃ (‖Δu‖² + ∫ w|∇u|²)`.
There is a time `a` at which `y(a)` is at most its mean, which is at most the energy `E`
divided by `w_*`, and integrating from `a` over at most one period gives
`y ≤ (1/w_* + 2 (S/m) c₃) E + 2 (S/m)(‖B‖ + b_* |κ|) √E`. The integer `m` is `2` when a symmetry
shifts the time by one half; then `y` has period one half and half a period suffices.

## Main results

* **all** `Breakdown.Cert.extendedSupBoundHolds_of`: the proposition `ExtendedSupBoundHolds`.
  For every extended certificate `d`, every `q` in `d.params`, every symmetric `f` in `HH` and
  every `κ`, with `u = freeInv (d.period q) f` and `E = energyW d.weightFn u`: `supGrad u` is
  finite and `(supGrad u)² ≤ (1/weight + 2 (period q/twist) formBound) E +
  2 (period q/twist) (‖(bordered (f, κ)).1‖ + actuatorBound * vecNorm κ) √E`. Hypotheses:
  `FreeEnergyLocalHolds`, `ExtendedFrozenBridgeHolds`, `ExtendedInvarianceHolds`,
  `ExtendedDataHolds`, `ReadingEnergyHolds`, `ExtendedConvectionHolds`, `FreeEquivariantHolds`.
  The proof does not use `ExtendedInvarianceHolds` and `ReadingEnergyHolds`.

This is the only declaration of the module.

## Relations

The estimate itself is `Breakdown.Cert.Internal.SupBound.core_bound` of
`NavierStokes.Unforced.Cert.SupBound`, with
`Breakdown.Cert.Internal.SupBound.half_periodic` and
`Breakdown.Cert.Internal.SupBound.supGrad_bound`; this module supplies its inputs for extended
data. The energy identity is `Breakdown.Cert.freeEnergyLocalHolds_of` and the frozen form at a
fixed time is `Breakdown.Cert.extendedFrozenBridgeHolds_of`.
`Breakdown.extended_certificate_orbit_proved` passes the theorem to the assembly, where
`Breakdown.Cert.extendedHeldMapsToHolds_of` and the contraction estimate consume it.

## What stays open

The propositions are hypotheses here; other modules prove them. The lower bound of the frozen
form comes from the clauses `frozen_form` and `form_shift` of the certificate, which are
estimates for every field of a class and are hypotheses on the data.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter Set

noncomputable section

namespace Breakdown.Cert

open Freq

set_option maxHeartbeats 4000000 in
open Internal.SupBound in
/-- The supremum in time of the gradient norm of the free solution is bounded by the weighted
energy. If seven propositions hold, among them `FreeEnergyLocalHolds` and
`ExtendedFrozenBridgeHolds`, then `ExtendedSupBoundHolds`: for an extended certificate,
`u = freeInv (d.period q) f` with `f` symmetric and `E = energyW d.weightFn u`, `supGrad u` is
finite and `(supGrad u)² ≤ (1/weight + 2 (period q/twist) formBound) E + 2 (period q/twist)
(‖(bordered (f, κ)).1‖ + actuatorBound * vecNorm κ) √E`. The proof takes the continuous function `y`
of the energy identity, shows by `half_periodic` that it has period one half when the twist is `2`,
and applies `core_bound` and `supGrad_bound`. -/
theorem extendedSupBoundHolds_of (h1 : FreeEnergyLocalHolds) (h2 : ExtendedFrozenBridgeHolds)
    (_h3 : ExtendedInvarianceHolds) (h4 : ExtendedDataHolds) (_h5 : ReadingEnergyHolds)
    (h6 : ExtendedConvectionHolds) (h7 : FreeEquivariantHolds) :
    ExtendedSupBoundHolds := by
  intro k d hd q hq f hf κ
  have hP : 0 < d.period q := hd.period_pos q hq
  obtain ⟨y, hyc, hyper, hyae, hid⟩ := h1 (d.period q) hP f
  have hN : d.twist = 1 ∨ d.twist = 2 := hd.twist_mem.imp id fun h => h.1
  have hhalf : d.twist = 2 → ∀ σ, y (σ + 1 / 2) = y σ := by
    intro htw
    rcases hd.twist_mem with h | ⟨_, Q, hQ⟩
    · omega
    · exact half_periodic _ d.symmetries Q hQ (h7 d.symmetries (d.period q) hP f hf) y hyc hyae
  have hfb : 0 ≤ d.formBound :=
    (add_nonneg hd.modelFormBound_nonneg hd.formShift_nonneg).trans hd.formBound_ge
  have hex := (h6 d hd q hq).1
  have hconv : ConvectionSpec d.toCertificateData q (convection d.toCertificateData q) := by
    unfold convection
    rw [dite_eq_left hex]
    exact hex.choose_spec
  have hB : (bordered d.toCertificateData q (f, κ)).1 =
      f + convection d.toCertificateData q (freeInv (d.period q) f)
        + actuatorH d.toCertificateData κ := by
    unfold bordered
    simp
    rfl
  have hb := core_bound hN hP hd.weight_pos hd.weightFn_measurable hd.weightFn_lower
    hd.weightFn_upper hfb (freeInv (d.period q) f) f (bordered d.toCertificateData q (f, κ)).1
    (actuatorH d.toCertificateData κ) (convection d.toCertificateData q (freeInv (d.period q) f))
    (fun t => solField (sliceConvection (d.profile q (circleRep t))
      (gradPart (sliceOf (freeInv (d.period q) f) t))))
    y hyc hyper hyae hid hhalf (h2 d hd q hq f hf) (hconv _) hB ((h4 d hd q hq).2.2.2.2.1 κ)
  exact supGrad_bound _ y _ hyae hb

end Breakdown.Cert

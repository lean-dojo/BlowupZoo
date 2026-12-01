/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedNodes
public import PDE.Analysis.Complex.Definitions

/-!
# The multiplier of the held solution is continuous in the parameter, extended certificate

The fixed point argument ends at a parameter `q` where the total multiplier `d.multiplier q + κ(q)`
vanishes, and finding it needs continuity in `q`. The main result is
`Breakdown.Cert.extendedMultiplierContinuityHolds_of`: if `ExtendedHeldLimitHolds` and
`ExtendedHeldExistsUniqueHolds` hold, then for a normalized extended certificate this map is
continuous on the parameter set. `NavierStokes.Unforced.Cert.ExtendedMain` uses it, and
`Breakdown.Cert.extendedExistsZeroHeldHolds_of` takes the continuity as a hypothesis.

## Motivation

The fixed point argument ends by finding a parameter `q` at which the total multiplier of the
extra forces, `d.multiplier q + κ(q)`, vanishes. The topological argument that finds it needs
this map to be continuous on the parameter set. This module proves the continuity for a
normalized extended certificate. It serves the fixed point argument that leads from an extended
certificate to a weak profile (question `unforced`); the chains certificate and cell reach it.

## The idea

At each `q` in the parameter set there is exactly one held solution, with multipliers `κ(q)`.
Let `qₙ → q` in the set. By the limit theorem for held solutions a subsequence of `κ(qₙ)`
converges to the multipliers of some held solution at `q`, and by uniqueness these are `κ(q)`.
So every subsequence of `κ(qₙ)` has a further subsequence that converges to `κ(q)`, which is
continuity at `q` within the set. The first summand `d.multiplier` is continuous by a clause of
the certificate.

## Main results

* **all** `Breakdown.Cert.extendedMultiplierContinuityHolds_of`: the proposition
  `ExtendedMultiplierContinuityHolds`. For every normalized extended certificate `d` the map
  `d.multiplierOf` is continuous on `d.params`. Hypotheses: `ExtendedHeldLimitHolds`,
  `ExtendedHeldExistsUniqueHolds`.
* **definition** `Breakdown.Cert.Internal.ExtendedMultiplierContinuity.heldMultiplier`: the
  multipliers `κ` of a held solution at `p`, chosen if one exists, and `0` otherwise.
* **all** `Breakdown.Cert.Internal.ExtendedMultiplierContinuity.heldMultiplier_continuousOn`:
  under the same two hypotheses and for a normalized extended certificate `d`,
  `heldMultiplier d` is continuous on `d.params`.
* **all** `Breakdown.Cert.Internal.ExtendedMultiplierContinuity.heldMultiplier_spec`,
  `Breakdown.Cert.Internal.ExtendedMultiplierContinuity.multiplierOf_eq`: if a held solution
  exists at `p`, then one exists with the multipliers `heldMultiplier d p`; and
  `d.multiplierOf p = d.multiplier p + heldMultiplier d p`.

## Relations

The two hypotheses are stated in `NavierStokes.Unforced.Cert.ExtendedNodes` and proved by
`Breakdown.Cert.extendedHeldLimitHolds_of` and
`Breakdown.Cert.extendedHeldExistsUniqueHolds_of`. `Breakdown.extended_certificate_orbit_proved`
passes the theorem to the assembly, where `Breakdown.Cert.extendedExistsZeroHeldHolds_of`
consumes it. The first form of a certificate has the same statement in
`NavierStokes.Unforced.Cert.MultiplierContinuity`.

## What stays open

The two propositions are hypotheses here; other modules prove them. `d.multiplierOf` is defined
by a choice with the default `0`, so it is the multiplier of the held solution only where a
held solution exists, which the uniqueness hypothesis supplies on `d.params`.
-/

@[expose] public section

open scoped Topology
open Filter

noncomputable section

namespace Breakdown.Cert

namespace Internal.ExtendedMultiplierContinuity

open scoped Classical

/-- The multipliers `κ` of a held solution at `p`, chosen if one exists, and `0` otherwise. -/
def heldMultiplier {k : ℕ} (d : ExtendedCertificateData k) (p : Fin k → ℝ) : Fin k → ℝ :=
  if h : ∃ κ, ∃ f, d.IsHeldSolution p f κ then h.choose else 0

theorem heldMultiplier_spec {k : ℕ} (d : ExtendedCertificateData k) (p : Fin k → ℝ)
    (h : ∃ κ, ∃ f, d.IsHeldSolution p f κ) : ∃ f, d.IsHeldSolution p f (heldMultiplier d p) := by
  unfold heldMultiplier
  rw [dite_eq_left h]
  exact h.choose_spec

theorem multiplierOf_eq {k : ℕ} (d : ExtendedCertificateData k) :
    d.multiplierOf = fun p => d.multiplier p + heldMultiplier d p := rfl

/-- If `ExtendedHeldLimitHolds` and `ExtendedHeldExistsUniqueHolds`, then `heldMultiplier d` is
continuous on `d.params` for a normalized extended certificate `d`. The first says that held
solutions at parameters `pₙ → q` in `d.params` have a subsequence whose multipliers converge to
those of a held solution at `q`. The second says that every `q` in `d.params` has exactly one held
solution. -/
theorem heldMultiplier_continuousOn (h1 : ExtendedHeldLimitHolds)
    (h2 : ExtendedHeldExistsUniqueHolds) {k : ℕ} (d : ExtendedCertificateData k)
    (hd : IsNormalExtendedCertificate d) :
    ContinuousOn (heldMultiplier d) d.params := by
  have hex : ∀ p ∈ d.params, ∃ f, d.IsHeldSolution p f (heldMultiplier d p) := by
    intro p hp
    obtain ⟨f, κ, hf, -⟩ := h2 d hd p hp
    exact heldMultiplier_spec d p ⟨κ, f, hf⟩
  intro q hq
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  rw [tendsto_nhdsWithin_iff] at hns
  obtain ⟨hlim, hev⟩ := hns
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hmem : ∀ n, ns (n + N) ∈ d.params := fun n => hN _ (Nat.le_add_left N n)
  have hlim' : Tendsto (fun n => ns (n + N)) atTop (𝓝 q) := (tendsto_add_atTop_iff_nat N).2 hlim
  choose f hf using fun n => hex _ (hmem n)
  obtain ⟨φ, -, f₀, κ₀, h₀, hκ⟩ := h1 d hd.certificate (fun n => ns (n + N)) q hmem hq hlim' f
    (fun n => heldMultiplier d (ns (n + N))) hf
  obtain ⟨fq, hfq⟩ := hex q hq
  obtain ⟨g, μ, -, huniq⟩ := h2 d hd q hq
  have e1 := (huniq _ _ hfq).2
  have e2 := (huniq _ _ h₀).2
  refine ⟨fun n => φ n + N, ?_⟩
  rw [e1, ← e2]
  exact hκ

end Internal.ExtendedMultiplierContinuity

open Internal.ExtendedMultiplierContinuity in
/-- The total multiplier of the held solution is continuous in the parameter, for a normalized
extended certificate. If `ExtendedHeldLimitHolds` and `ExtendedHeldExistsUniqueHolds` hold, then
`ExtendedMultiplierContinuityHolds`: the map `q ↦ d.multiplier q + κ(q)`, in Lean
`Breakdown.ExtendedCertificateData.multiplierOf`, is continuous on the parameter set. The proof adds
the clause `multiplier_continuous` of the certificate and `heldMultiplier_continuousOn`. -/
theorem extendedMultiplierContinuityHolds_of (h1 : ExtendedHeldLimitHolds)
    (h2 : ExtendedHeldExistsUniqueHolds) : ExtendedMultiplierContinuityHolds := by
  intro k d hd
  rw [multiplierOf_eq]
  exact hd.certificate.multiplier_continuous.add (heldMultiplier_continuousOn h1 h2 d hd)

end Breakdown.Cert

/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.Nodes
public import PDE.Analysis.Complex.Definitions

/-!
# The multiplier of the held solution depends continuously on the parameter

## Motivation

The last step of the fixed point of a certificate looks for a parameter at which the extra
forces cancel, with a fixed point theorem for continuous maps of a box. So the multiplier
must be a continuous function of the parameter. This module proves that. It serves the step
"continuity in the parameter" of the fixed point of a certificate (question `unforced`),
in the chain certificate.

## The idea

For each `p` in the box there is exactly one held solution `(f, κ)`
(`HeldExistsUniqueHolds`), and `multiplierOf d p` is `d.multiplier p + κ(p)`. Let `pₙ → q` in
the box. By `HeldLimitHolds` a subsequence of `κ(pₙ)` converges to the multiplier of some held
solution at `q`, and by uniqueness that multiplier is `κ(q)`. So every subsequence has a
further subsequence that converges to `κ(q)`, which is continuity at `q`. The summand
`d.multiplier` is continuous by a condition of the certificate.

## Main results

* **all** `Breakdown.Cert.multiplierContinuityHolds_of`: from `HeldLimitHolds` and
  `HeldExistsUniqueHolds`, the proposition `MultiplierContinuityHolds`: for every certificate
  `d` the map `multiplierOf d` is continuous on the box `d.box`.
* **definition** `Breakdown.Cert.Internal.MultiplierContinuity.heldMultiplier`: the multiplier
  `κ` of a held solution at `p`, chosen if one exists, and zero otherwise.
* **all** `Breakdown.Cert.Internal.MultiplierContinuity.heldMultiplier_continuousOn`: under
  the two hypotheses, `heldMultiplier d` is continuous on the box of a certificate `d`.

Two further lemmas: `heldMultiplier_spec` (the chosen multiplier belongs to a held solution
if one exists) and `multiplierOf_eq` (`multiplierOf d p = d.multiplier p + heldMultiplier d p`).

## Relations

`Breakdown.Cert.multiplierOf` and `Breakdown.Cert.IsHeldSolution` are defined in
`NavierStokes.Unforced.Cert.Basic`, the propositions in `NavierStokes.Unforced.Cert.Nodes`.
The hypotheses are proved by `Breakdown.Cert.heldLimitHolds_of` and
`Breakdown.Cert.heldExistsUniqueHolds_of`. `NavierStokes.Unforced.Cert.Main` passes the result
to `Breakdown.Cert.existsZeroHeldHolds_of`, which finds the zero of the multiplier.

## What stays open

The two propositions are hypotheses here; other modules prove them from the conditions of a
certificate. `multiplierOf` is a definition by choice with the default zero, so the statement
has content only where a held solution exists; `HeldExistsUniqueHolds` gives that on the box.
-/

@[expose] public section

open scoped Topology
open Filter

noncomputable section

namespace Breakdown.Cert

namespace Internal.MultiplierContinuity

open scoped Classical

def heldMultiplier {k : ℕ} (d : CertificateData k) (p : Fin k → ℝ) : Fin k → ℝ :=
  if h : ∃ κ, ∃ f, IsHeldSolution d p f κ then h.choose else 0

theorem heldMultiplier_spec {k : ℕ} (d : CertificateData k) (p : Fin k → ℝ)
    (h : ∃ κ, ∃ f, IsHeldSolution d p f κ) : ∃ f, IsHeldSolution d p f (heldMultiplier d p) := by
  unfold heldMultiplier
  rw [dite_eq_left h]
  exact h.choose_spec

theorem multiplierOf_eq {k : ℕ} (d : CertificateData k) :
    multiplierOf d = fun p => d.multiplier p + heldMultiplier d p := rfl

theorem heldMultiplier_continuousOn (h1 : HeldLimitHolds) (h2 : HeldExistsUniqueHolds)
    {k : ℕ} (d : CertificateData k) (hd : IsCertificate d) :
    ContinuousOn (heldMultiplier d) d.box := by
  have hex : ∀ p ∈ d.box, ∃ f, IsHeldSolution d p f (heldMultiplier d p) := by
    intro p hp
    obtain ⟨f, κ, hf, -⟩ := h2 d hd p hp
    exact heldMultiplier_spec d p ⟨κ, f, hf⟩
  intro q hq
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  rw [tendsto_nhdsWithin_iff] at hns
  obtain ⟨hlim, hev⟩ := hns
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hmem : ∀ n, ns (n + N) ∈ d.box := fun n => hN _ (Nat.le_add_left N n)
  have hlim' : Tendsto (fun n => ns (n + N)) atTop (𝓝 q) := (tendsto_add_atTop_iff_nat N).2 hlim
  choose f hf using fun n => hex _ (hmem n)
  obtain ⟨φ, -, f₀, κ₀, h₀, hκ⟩ := h1 d hd (fun n => ns (n + N)) q hmem hq hlim' f
    (fun n => heldMultiplier d (ns (n + N))) hf
  obtain ⟨fq, hfq⟩ := hex q hq
  obtain ⟨g, μ, -, huniq⟩ := h2 d hd q hq
  have e1 := (huniq _ _ hfq).2
  have e2 := (huniq _ _ h₀).2
  refine ⟨fun n => φ n + N, ?_⟩
  rw [e1, ← e2]
  exact hκ

end Internal.MultiplierContinuity

open Internal.MultiplierContinuity in
theorem multiplierContinuityHolds_of (h1 : HeldLimitHolds) (h2 : HeldExistsUniqueHolds) :
    MultiplierContinuityHolds := by
  intro k d hd
  rw [multiplierOf_eq]
  exact hd.multiplier_continuous.add (heldMultiplier_continuousOn h1 h2 d hd)

end Breakdown.Cert

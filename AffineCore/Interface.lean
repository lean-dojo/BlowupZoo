/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Interface.Proofs.DeliveredHyps
import AffineCore.Interface.Proofs.OrderOfChoice
import AffineCore.Interface.Proofs.ThresholdExists

/-!
# Interface: the hypotheses of the cascade from the skeleton

The cascade lemma of `AffineCore.Cascade` is stated under hypotheses on the skeleton, collected in
`AffineCore.Interface.DeliveredHyps`. This step derives them from the bounds of `AffineCore.Gauge`
and the readout facts of `AffineCore.Skeleton` when the first frequency `N₁` is large, and shows
that `N₁` and the derivative counts can be chosen.

## Main results

* `AffineCore.Interface.DeliveredHypsStatement.proof`: for valid cascade letters with
  `(1 + Ĉ_Ω) e ^ (G_hi + ε) ≤ C_Θ` there are constants such that, for every dominating master
  sequence `K`, every readout that satisfies `AffineCore.StdHypA` and the largeness hypothesis
  `AffineCore.Interface.Largeness`, with derivative counts selected by `K`, satisfies
  `AffineCore.Interface.DeliveredHyps`.
* `AffineCore.Interface.ThresholdExists.proof`: for valid windows, an admissible design, `ε > 0`
  and every `K` there is a threshold `N_*` such that `Largeness` holds for every `N₁ ≥ N_*`.
* `AffineCore.Interface.OrderOfChoice.proof`: the derivative counts `AffineCore.kOfMaster` are
  admissible and pass their master thresholds.
* `AffineCore.Interface.closed`: the three results together.

## How it works

`DeliveredHypsStatement.proof` combines one statement per part of `DeliveredHyps`: the sizes of the
gauge, the core and the clock rates (`AffineCore.Interface.DeliveredSizesStatement.proof`), the
admissibility of the design and its profile bounds, the control of the skeleton derivatives in the
gauge, the amplitude law, the propagator bounds, the size of the top pair, the nesting of the
cores, the curl inverse on small sources, the smoothness of the skeleton and the frame relations
(`AffineCore.Interface.DeliveredFrameRelationsStatement.proof`). Each clause of `Largeness` holds
for every large enough `N₁`, which gives `ThresholdExists.proof`. Each part is proved in its own
module and the proofs that rest on it use that proof, so `AffineCore.Interface.closed` is the
triple of the three results.

## What it takes and what the later steps use

It uses `AffineCore.TimeRegularity.Statement` through `AffineCore.StdHypA`, the readout facts of
`AffineCore.Skeleton`, and the propagator bound, the amplitude bounds, the curl inverse and the
nesting of the cores of `AffineCore.Cascade`. `AffineCore.Assembly` uses the three results.
-/

public section

namespace AffineCore

/-- The closing result of the interface step: the hypotheses of the cascade are delivered, the
threshold on the first frequency exists, and the derivative counts pass their thresholds. -/
theorem Interface.closed : Interface.DeliveredHypsStatement ∧ Interface.ThresholdExists ∧
    Interface.OrderOfChoice :=
  ⟨Interface.DeliveredHypsStatement.proof, Interface.ThresholdExists.proof,
    Interface.OrderOfChoice.proof⟩

end AffineCore

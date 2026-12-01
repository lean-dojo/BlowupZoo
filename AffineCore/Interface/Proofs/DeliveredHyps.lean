/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Interface.Statement.Hypotheses
import AffineCore.Interface.Proofs.DeliveredAmplitudeBound
import AffineCore.Interface.Proofs.DeliveredAmplitudeLaw
import AffineCore.Interface.Proofs.DeliveredBogovskiiBound
import AffineCore.Interface.Proofs.DeliveredCoreNesting
import AffineCore.Interface.Proofs.DeliveredDerivControl
import AffineCore.Interface.Proofs.DeliveredDesign
import AffineCore.Interface.Proofs.DeliveredFrameRelations
import AffineCore.Interface.Proofs.DeliveredPropagatorBounds
import AffineCore.Interface.Proofs.DeliveredSizes
import AffineCore.Interface.Proofs.DeliveredSmoothness

/-!
# Proposition 6.1, assembled

Proposition 6.1 delivers the hypotheses of the cascade lemma at every stage: `r* < Q_m`, the base
cascade hypotheses and the nesting of the cores. It is assembled from its parts H0' to H8 and the
facts of Section 2 (`DeliveredHypsStatement.proof`).

## How it works

The cascade lemma describes the layer of one stage on its background, and its hypotheses H0' to H8
ask for properties of the skeleton readout at that stage, of the design and of the curl inverse.
Lemma S gives the amplitude law of the top pair and the sign of `Θ_m` and keeps the amplitudes near
their seed during the ramp (H3), and its loop equations give the relations of Section 2 between the
flow maps, the covector and the strain (`DeliveredFrameRelationsStatement.proof`). Theorem A gives
the `Π_m` control of the skeleton (H2, from parts A1 and A2) and its smoothness at every order (H8,
from part A3), and Proposition 5.1 (c), (d) turns the control of the amplitude coefficients into
bounds on the propagator and on the derivatives of the top pair (H4). The size of the top pair (H5)
comes from the windows of Lemma S up to the landing and after it from a bound on the drift, which
follows from the windows and the largeness of `N₁`. The nesting Lemma 2.5 gives the nesting of the
cores (H6), Lemma 3.1 (e) bounds the rotated Bogovskii operator on sources in the ball of radius
`1/4` (H7), the standing hypotheses give the admissible design and the profile bounds (H1), and the
largeness of `N₁` together with the dominating master sequence gives the comparisons of the gauge,
the core size and the clock rates in (H0'). In `DeliveredHypsStatement.proof` we fix the constants
`cj` of (H2) before the constants `C'` of (H4), which depend on them, and collect the parts.
-/

public section

noncomputable section
open Real Set

namespace AffineCore

open Cascade

namespace Interface

/-- Proposition 6.1. For valid cascade letters and `(1 + Ĉ_Ω) e^(G_hi + ε) ≤ C_Θ` there are
constants `cj` and `C'` such that every readout in standing with Theorem A, under `Largeness` and a
selected dominating master sequence, receives the delivery of `DeliveredHyps` at every stage. -/
theorem DeliveredHypsStatement.proof : DeliveredHypsStatement := by
  intro W Lc A C P B ε hLc hF1
  obtain ⟨cj, hcj⟩ := DeliveredDerivControlStatement.proof W Lc A C P B ε hLc
  obtain ⟨Cprime, hCp⟩ :=
    DeliveredPropagatorBoundsStatement.proof DeliveredSizesStatement.proof W Lc A C P B ε hLc cj
  refine ⟨cj, Cprime, fun Kmaster hMD N1 k S hA hL hMS m hm ↦ ?_⟩
  obtain ⟨hord, hH2⟩ := hcj Kmaster N1 k S hA hL m hm
  have hH4 := hCp Kmaster hMD N1 k S hA hL hMS m hm hH2.2.2.2.2.2.2
  have hH0p := DeliveredSizesStatement.proof W Lc A C P B ε hLc Kmaster hMD N1 k S hA hL hMS m hm
  have hH5 :=
    DeliveredAmplitudeBoundStatement.proof W Lc A C P B ε hLc hF1 Kmaster N1 k S hA hL m hm
  exact ⟨hord, ⟨⟨hH0p, DeliveredDesignStatement.proof W Lc A C P B ε hLc Kmaster N1 k S hA hL m hm,
    hH2, DeliveredAmplitudeLawStatement.proof W Lc A C P B ε hLc Kmaster N1 k S hA hL m hm, hH4,
    hH5⟩,
    DeliveredBogovskiiBoundStatement.proof W Lc A C P B ε hLc Kmaster N1 k S hA hL m hm,
    DeliveredSmoothnessStatement.proof W Lc A C P B ε hLc Kmaster N1 k S hA hL m hm,
    DeliveredFrameRelationsStatement.proof W Lc A C P B ε hLc Kmaster N1 k S hA hL m hm⟩,
    DeliveredCoreNestingStatement.proof W Lc A C P B ε hLc Kmaster N1 k S hA hL m hm⟩

end Interface

end AffineCore

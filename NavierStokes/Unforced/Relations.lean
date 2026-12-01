/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Unforced.Outline

/-!
# How the statements of the unforced library relate to each other

## Motivation

The package of Alpöge and Buckmaster reaches its conclusions by several routes: from a weak
profile it proves the statement on `ℝ³` directly, and the statement on the torus through a smooth
profile; from a cell system it proves both statements in one theorem. Do these routes meet, that
is, are these statements of the package also consequences of the one chain of
`NavierStokes.Unforced.Outline` (question `unforced` of the site)? This module proves it for four
of them, so the kernel checks how these results fit together.

## The idea

The chain of `NavierStokes.Unforced.Outline` is: cell system, extended certificate, weak profile,
profile, the two breakdown statements. Each statement of the package that starts later in the
chain, or that keeps only one of the two conclusions, is a projection of a theorem of the chain.
The command `recovers` (`Questions.Answers`) proves the statement of an existing theorem again
from other results, adds no declaration and records the link. It refuses a proof that uses the
theorem itself, so each line below is another derivation, which does not use the theorem that it
proves again. The two derivations share the theorems below them in the chain.

## Main results

All four are conditional existence statements, of scope **construction**: from the hypothesis
the proof builds the data of the conclusion.

* `recovers Breakdown.breakdown_on_space_of_weak`: the statement on `ℝ³` from a weak profile is
  proved again through the smooth profile: if a weak profile exists, a profile exists
  (`NavierStokes.Unforced.profile_of_weakProfile`), and a profile gives the statement
  (`Breakdown.breakdown_on_space`). The package proves it without the smooth profile, by its own
  argument for weak solutions.
* `recovers Breakdown.certificate_breakdown_on_space` and
  `recovers Breakdown.extended_certificate_breakdown_on_space`: the statement on `ℝ³` from a
  certificate, in either form, is the first half of `NavierStokes.Unforced.breakdown_of_certificate`
  and of `NavierStokes.Unforced.breakdown_of_extendedCertificate`.
* `recovers Breakdown.CellLayerSystem.breakdownOnSpaceAndTorus_of_cell_system_condition`: both
  statements from a cell system follow from the extended certificate that the cell system contains
  (`NavierStokes.Unforced.breakdown_of_cellSystem`).

## Relations

Uses `NavierStokes.Unforced.Outline`. The four theorems that are proved again are theorems of
`NavierStokes.Unforced.Solution`. The statement files state the first and the last; the two from
a certificate are compositions of that module. The site reads these links from the record
that `#questions_json` writes.

## What stays open

No relation between the two forms of a certificate (`Breakdown.CertificateHypothesis` and
`Breakdown.ExtendedCertificateHypothesis`) is proved here: neither is derived from the other. The
converse arrows of the chain are not proved either. One of them should hold: a smooth profile
should be a weak profile, since its decay gives the integrability and an integration by parts
gives the weak equation; the library does not prove it. The others are not expected: a profile
need not come from a certificate, and breakdown need not come from a profile.
-/

namespace NavierStokes.Unforced

open Breakdown

/-- The statement on `ℝ³` from a weak profile, through the smooth profile. -/
recovers Breakdown.breakdown_on_space_of_weak := fun h ↦ (breakdown_of_weakProfile h).1

/-- The statement on `ℝ³` from a certificate is half of `breakdown_of_certificate`. -/
recovers Breakdown.certificate_breakdown_on_space := fun h ↦ (breakdown_of_certificate h).1

/-- The statement on `ℝ³` from an extended certificate is half of
`breakdown_of_extendedCertificate`. -/
recovers Breakdown.extended_certificate_breakdown_on_space := fun h ↦
  (breakdown_of_extendedCertificate h).1

/-- Both statements from a cell system, through the extended certificate that it contains. -/
recovers Breakdown.CellLayerSystem.breakdownOnSpaceAndTorus_of_cell_system_condition :=
  fun D X R T Y N B h ↦ breakdown_of_cellSystem D X R T Y N B h

end NavierStokes.Unforced

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.MeshWords
public import NavierStokes.Nonuniqueness.ExactCert.Residual.TrigTable1410

/-!
# The words of the mesh `1410` are sound

## Motivation

The exact rule of the operator part of the residuals of (4.77) of arXiv:2509.25116v3 (p. 43)
needs a mesh `β_a = a π / (2N)` with `N ≥ 1304`. The tree has a checked table at `N = 1410`.
Are its words sound in the sense of level 8's programs?

## The idea

Yes: every stored pair is the entry of `trigTable 1410 62` (`trigTableWords1410_eq`, a kernel
check), and a checked table has sound words (`wordsSound_of_pairedWordEntry_eq`).

## Main results

* `wordsSound_trigTableLiteral1410 : WordsSound 1410 trigTableLiteral1410` (one example, the
  mesh `1410`).

## Relations

`Residual.trigTableLiteral1410`, `trigTableWords1410`, `trigTableWords1410_eq`
(`ExactCert/Residual/TrigTable1410Data.lean`, `TrigTable1410.lean`),
`InverseResidual.wordsSound_of_pairedWordEntry_eq` (`Exact/InverseResidual/MeshWords.lean`). The
twin for the mesh `1212` is `November.wordsSound_trigTableLiteral1212`
(`ExactCert/ForcingGram/TrigTable1212.lean`).

## What stays open

Nothing here. Whether the operator family uses this mesh is the choice of its program.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (wordsSound_of_pairedWordEntry_eq)

/-- **The stored words of the mesh `1410` are sound**: the signed slots `2k` and `2k + 1` of
the packed literal are within one unit of `2^62 cos (k π / 2820)` and `2^62 sin (k π / 2820)`,
for `k ≤ 4 · 1410`. -/
theorem wordsSound_trigTableLiteral1410 : WordsSound 1410 trigTableLiteral1410 :=
  wordsSound_of_pairedWordEntry_eq 64 (by decide) trigTableWords1410_eq

end NavierStokes.Nonuniqueness.Exact.Residual

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.MeshWords
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.TrigTable2008

/-!
# The words of the mesh `2008` are sound

## Motivation

The rules for (4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, p. 43)
read the rows of the residual of a stored odd field at the period nodes `a π / 4016`. The row
program of these fields takes the cosines and the sines of a node from a literal of words, and
its soundness asks that the words be sound in the sense of level 8's programs (`WordsSound`).
The tree has a checked table at the mesh `2008`. Are its words sound?

## The idea

Yes: every stored pair is the entry of `trigTable 2008 62` (`trigTableWords2008_eq`, eight
kernel checks), and a checked table has sound words (`wordsSound_of_pairedWordEntry_eq`).

## Main results

* `wordsSound_trigTableLiteral2008 : WordsSound 2008 trigTableLiteral2008` (scope `example`:
  the mesh `2008`).

## Relations

Used: `EigenResidual.trigTableLiteral2008`, `trigTableWords2008`
(`ExactCert/EigenResidual/TrigTable2008Data.lean`), `trigTableWords2008_eq`
(`ExactCert/EigenResidual/TrigTable2008.lean`),
`InverseResidual.wordsSound_of_pairedWordEntry_eq` (`Exact/InverseResidual/MeshWords.lean`).
The twin for the mesh `1410` is `Residual.wordsSound_trigTableLiteral1410`
(`Exact/InverseResidual/MeshWords1410.lean`); both are cases of
`wordsSound_of_pairedWordEntry_eq`.

User: `wordsSoundAt_betaNode` (`Exact/OddPrograms/NodeRecords.lean`) takes the statement as
its hypothesis `hlit` at the mesh `2008`.

## What stays open

Nothing here. No node of the mesh `2008` is checked in this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (wordsSound_of_pairedWordEntry_eq)

/-- **The stored words of the mesh `2008` are sound**: the signed slots `2k` and `2k + 1` of
the packed literal are within one unit of `2^62 cos (k π / 4016)` and `2^62 sin (k π / 4016)`,
for `k ≤ 4 · 2008`. One example, the mesh `2008`. -/
theorem wordsSound_trigTableLiteral2008 : WordsSound 2008 trigTableLiteral2008 :=
  wordsSound_of_pairedWordEntry_eq 64 (by decide) trigTableWords2008_eq

end NavierStokes.Nonuniqueness.Exact.EigenResidual

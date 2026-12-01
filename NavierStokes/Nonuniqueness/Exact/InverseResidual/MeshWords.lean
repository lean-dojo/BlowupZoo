/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FactorNodes
public import Upstream.SymLean.Numerics.PackedWordEntry

/-!
# Sound words of a mesh from a checked table

## Motivation

The mode values of the operator rows of (4.77) of arXiv:2509.25116v3 (p. 43) are read from the
words of a mesh `β_a = a π / (2N)` under the hypothesis `WordsSound N lit` of level 8. The
certificate of a table proves another statement: every stored pair is the entry of
`trigTable N 62` that it stands for. Does the second statement give the first, for every mesh?

## The idea

Yes. The pair `k` of the lookup tree of a packed literal is the pair of the signed slots `2k`
and `2k + 1` of the literal, and an entry of `trigTable N 62` is within `1` of `2^62 cos` and
`2^62 sin` at `k π / (2N)`. These are the two halves of `WordsSound`.

## Main results

* `wordsSound_of_pairedWordEntry_eq` (all meshes `N > 0`, all literals, every depth of the
  lookup tree): a literal whose pairs are the entries of `trigTable N 62` has sound words.

## Relations

`FiniteRank.WordsSound` (`Profile/FiniteRank/FactorNodes.lean`),
`CAS.Numerics.pairedWordEntry_ofPacked` (staged, `Upstream/SymLean/Numerics/PackedWordEntry.lean`),
`CAS.Numerics.pairedWordEntry_trigTable_sound`. Level 8 proves the conclusion for its tables one
at a time (`wordsSound_trigTableLiteral606`, `wordsSound_trigTableLiteral612`,
`Profile/FiniteRank/InteractionTables.lean`), and so does
`November.wordsSound_trigTableLiteral1212` (`ExactCert/ForcingGram/TrigTable1212.lean`); each is
the case of its mesh. `InverseResidual.NodeModes` takes the conclusion as its hypothesis.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound)

/-- **A checked table of a mesh has sound words.** If every pair of the lookup tree of the
packed literal `lit` is the entry of `trigTable N 62` at its index, then the signed slots `2k`
and `2k + 1` of `lit` are within one unit of `2^62 cos (k π / (2N))` and
`2^62 sin (k π / (2N))` for `k ≤ 4N`: the literal has sound words in the sense of level 8. For
every mesh `N > 0`, every literal and every depth of the tree. -/
theorem wordsSound_of_pairedWordEntry_eq {N lit : ℕ} (depth : ℕ) (hN : 0 < N)
    (h : ∀ k : Fin (4 * N + 1),
      pairedWordEntry (Binary64WordTree.ofPacked depth (2 * (4 * N + 1)) lit) k =
        trigTable N 62 k) : WordsSound N lit := by
  intro k hk
  have hs := pairedWordEntry_trigTable_sound hN h ⟨k, Nat.lt_succ_of_le hk⟩
  rw [pairedWordEntry_ofPacked] at hs
  exact hs

end NavierStokes.Nonuniqueness.Exact.InverseResidual

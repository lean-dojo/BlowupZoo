/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 0, rows 0 to 104

The node tests of the tested `β` rows `0 ≤ a ≤ 104` of the stored even field 0 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 0 with `0 ≤ a ≤ 104`. -/
def field00Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 4, 519370551401379072), (4, 4, 519633950853577600), (8, 4, 520328986305465280),
  (12, 4, 521111547022577856), (16, 4, 521922729742601536), (20, 4, 531145332871291456),
  (24, 4, 555965200487791936), (28, 4, 591414479436513280), (32, 4, 634119964380287744),
  (36, 4, 681953741533262976), (40, 4, 733326608010011008), (44, 4, 787221329378655872),
  (48, 4, 842973885669281152), (52, 4, 900145341326467456), (56, 4, 958393425460200832),
  (60, 4, 1017390676554561920), (64, 4, 1076675441677554816), (68, 4, 1135721375413513856),
  (72, 4, 1196471214505212160), (76, 4, 1256001531967718912), (80, 4, 1316349064110603008),
  (84, 4, 1375654730636372480), (88, 4, 1435856135078002944), (92, 4, 1493065580136035584),
  (96, 4, 1553703895452487424), (100, 4, 1611267294227664640), (104, 4, 1666953011090626048)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `0` in `field00Rows1`, with `0 ≤ a ≤ 104`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field00Rows1_all : field00Rows1.all (evenOpRowCheck 0) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp

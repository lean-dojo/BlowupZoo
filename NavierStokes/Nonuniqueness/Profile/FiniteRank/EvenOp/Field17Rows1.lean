/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 17, rows 0 to 224

The node tests of the tested `β` rows `0 ≤ a ≤ 224` of the stored even field 17 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 17 with `0 ≤ a ≤ 224`. -/
def field17Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 6, 4374051040663666176), (8, 6, 3887249104326140928), (16, 6, 3716472627796412416),
  (24, 6, 4121190884507410944), (32, 6, 4118396582273917952), (40, 6, 4067208643423407616),
  (48, 6, 4942273824975773696), (56, 6, 5273271725615659008), (64, 6, 4841767175955188736),
  (72, 3, 3698086924174786560), (80, 9, 2245274428514834432), (88, 9, 2136134728478687232),
  (96, 9, 1792970523583929344), (104, 9, 1873388329218507776), (112, 9, 2435630467964057088),
  (120, 9, 2855531052520997376), (128, 9, 3093802406021285376), (136, 9, 3103133852250689024),
  (144, 9, 2928454169925874176), (152, 9, 2543027948311098880), (160, 9, 1982185197220295424),
  (168, 9, 1388249547957013504), (176, 9, 850988603976549760), (184, 9, 694801843409406336),
  (192, 9, 806127755104025088), (200, 9, 851466988650285824), (208, 9, 1183798082920505856),
  (216, 9, 1380691863218166528), (224, 9, 1517930085051167232)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `17` in `field17Rows1`, with `0 ≤ a ≤ 224`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field17Rows1_all : field17Rows1.all (evenOpRowCheck 17) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp

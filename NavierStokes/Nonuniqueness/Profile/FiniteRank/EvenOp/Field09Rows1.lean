/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 9, rows 0 to 64

The node tests of the tested `β` rows `0 ≤ a ≤ 64` of the stored even field 9 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 9 with `0 ≤ a ≤ 64`. -/
def field09Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 2, 25445565246791051264), (2, 2, 25358844699353331712), (4, 2, 25098999032897185792),
  (6, 2, 24668526677700950016), (8, 2, 24072460116514936832), (10, 2, 23317640955922933760),
  (12, 2, 22412841109325776896), (14, 2, 21507712848211597312), (16, 2, 20813404051174516736),
  (18, 2, 20273769881818687488), (20, 2, 19836349256362629120), (22, 2, 19462845753929095168),
  (24, 2, 19128696920163014656), (27, 6, 18671397585040443392), (30, 6, 18250098187490387968),
  (33, 6, 17868359527081541632), (36, 6, 17517840530255849472), (39, 6, 17159677725383481344),
  (42, 6, 16736798218785540096), (45, 6, 16238536239327854592), (48, 6, 15590326158747078656),
  (52, 6, 14532718819303127040), (56, 6, 13246692472399761408), (60, 6, 11774307019701436416),
  (64, 6, 10181832555375316992)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `9` in `field09Rows1`, with `0 ≤ a ≤ 64`, satisfies
the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`. -/
theorem field09Rows1_all : field09Rows1.all (evenOpRowCheck 9) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp

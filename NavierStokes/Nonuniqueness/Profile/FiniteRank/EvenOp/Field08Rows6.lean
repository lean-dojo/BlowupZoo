/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 8, rows 492 to 600

The node tests of the tested `β` rows `492 ≤ a ≤ 600` of the stored even field 8 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 8 with `492 ≤ a ≤ 600`. -/
def field08Rows6 : List (ℕ × ℕ × ℕ) := [
  (492, 6, 12443833264211), (496, 6, 10006653681687), (500, 6, 8021544790803),
  (504, 6, 6343384832591), (508, 6, 4998686018479), (512, 6, 4010063973312),
  (516, 6, 3030208681885), (520, 6, 2333087838568), (524, 6, 1746067042681),
  (528, 6, 1351832796754), (532, 6, 1012676976885), (536, 6, 754473666587), (540, 6, 566932151594),
  (544, 6, 425256737272), (548, 6, 322449666693), (552, 6, 249303371077), (556, 6, 207968133066),
  (560, 6, 159048985387), (564, 6, 136863594008), (568, 6, 124002929964), (572, 6, 119420735762),
  (576, 6, 119411518670), (580, 6, 112397245529), (584, 6, 106516188557), (588, 6, 105509105533),
  (592, 6, 103776451031), (596, 6, 101395050672), (600, 3, 100536274617)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `8` in `field08Rows6`, with `492 ≤ a ≤ 600`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field08Rows6_all : field08Rows6.all (evenOpRowCheck 8) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp

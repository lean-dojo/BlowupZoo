/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 2, rows 390 to 558

The node tests of the tested `β` rows `390 ≤ a ≤ 558` of the stored even field 2 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 2 with `390 ≤ a ≤ 558`. -/
def field02Rows4 : List (ℕ × ℕ × ℕ) := [
  (390, 6, 5022721381689425), (396, 6, 3762495273937088), (402, 6, 2843320774211652),
  (408, 6, 2164754711300582), (414, 6, 1657223270244809), (420, 6, 1275095459422282),
  (426, 6, 983410958712068), (432, 6, 760336010627185), (438, 6, 588252857734678),
  (444, 6, 455107258529308), (450, 6, 351620212005496), (456, 6, 279972072330693),
  (462, 6, 227840781534626), (468, 6, 183113827936668), (474, 6, 146788025552771),
  (480, 6, 115771431026346), (486, 6, 90578526219895), (492, 6, 70087894023771),
  (498, 6, 53787925563973), (504, 6, 40229430757828), (510, 6, 29860553963810),
  (516, 6, 21654687098104), (522, 6, 15393401294768), (528, 6, 10700734023699),
  (534, 6, 7226477188059), (540, 6, 4732035134002), (546, 6, 2991729550262),
  (552, 6, 1795036089632), (558, 6, 1047019553573)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `2` in `field02Rows4`, with `390 ≤ a ≤ 558`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field02Rows4_all : field02Rows4.all (evenOpRowCheck 2) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp

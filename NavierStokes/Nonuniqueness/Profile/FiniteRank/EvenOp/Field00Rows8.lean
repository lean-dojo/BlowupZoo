/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 0, rows 484 to 588

The node tests of the tested `β` rows `484 ≤ a ≤ 588` of the stored even field 0 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 0 with `484 ≤ a ≤ 588`. -/
def field00Rows8 : List (ℕ × ℕ × ℕ) := [
  (484, 4, 2279278824842374), (488, 4, 1867513210107891), (492, 4, 1594654377696427),
  (496, 4, 1352077926600733), (500, 4, 1138585493664809), (504, 4, 951147005505148),
  (508, 4, 787874977249215), (512, 4, 647553230019210), (516, 4, 526639419766196),
  (520, 4, 424013670873442), (524, 4, 337720715615164), (528, 4, 265572562656050),
  (532, 4, 205933536780485), (536, 4, 157480101040614), (540, 4, 118320224967695),
  (544, 4, 87199751293014), (548, 4, 62992566440532), (552, 4, 44408893555096),
  (556, 4, 30449157990975), (560, 4, 20258658326941), (564, 4, 12936463213223),
  (568, 4, 7915560844769), (572, 4, 4615121064237), (576, 4, 2518472210454),
  (580, 4, 1288083774753), (584, 4, 618831813233), (588, 4, 291134834120)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `0` in `field00Rows8`, with `484 ≤ a ≤ 588`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field00Rows8_all : field00Rows8.all (evenOpRowCheck 0) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp

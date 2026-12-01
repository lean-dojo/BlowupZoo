/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 4, rows 184 to 279

The node tests of the tested `β` rows `184 ≤ a ≤ 279` of the stored even field 4 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 4 with `184 ≤ a ≤ 279`. -/
def field04Rows3 : List (ℕ × ℕ × ℕ) := [
  (184, 4, 4751630209653230592), (188, 4, 4612565396310311936), (192, 4, 4449393480993655808),
  (196, 4, 4271827133791353856), (200, 4, 4088081818953922560), (204, 4, 3904560087047870464),
  (208, 4, 3725649306792318976), (212, 4, 3566581099906183168), (216, 4, 3458431619251553792),
  (220, 4, 3361571068420823552), (224, 4, 3297468272312497664), (228, 4, 3267851762076670976),
  (232, 4, 3224968917227610112), (236, 4, 3163877389671874560), (240, 4, 3613777872987418624),
  (244, 4, 4455782087654213120), (248, 4, 5386265072446730240), (252, 4, 6299189656544559104),
  (256, 4, 7133979190496013312), (260, 4, 7756853574983634944), (264, 1, 9145108312488058880),
  (267, 3, 9659925901056778240), (270, 3, 10263048155609622528), (273, 3, 12652788712489797632),
  (276, 3, 14938841249873823744), (279, 3, 16771212608977739776)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `4` in `field04Rows3`, with `184 ≤ a ≤ 279`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field04Rows3_all : field04Rows3.all (evenOpRowCheck 4) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp

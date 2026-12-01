/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 4, rows 81 to 180

The node tests of the tested `β` rows `81 ≤ a ≤ 180` of the stored even field 4 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 4 with `81 ≤ a ≤ 180`. -/
def field04Rows2 : List (ℕ × ℕ × ℕ) := [
  (81, 6, 13519550239656140800), (84, 6, 12986414836786315264), (87, 6, 12485029568633786368),
  (90, 6, 11903085116988219392), (93, 6, 11309822462378999808), (96, 2, 10705987798436466688),
  (100, 4, 9851794839060488192), (104, 4, 9013932746667567104), (108, 4, 8179442740706606080),
  (112, 4, 7364125519483143168), (116, 4, 6581763298396572672), (120, 4, 5843439801654161408),
  (124, 4, 5157740401651573760), (128, 4, 4537469082364732416), (132, 4, 3985946366595361792),
  (136, 4, 3507436903364127232), (140, 4, 3163850213530547200), (144, 4, 3440103742261497344),
  (148, 4, 3832263724141447168), (152, 4, 4183029097075820544), (156, 4, 4478559657197023232),
  (160, 4, 4696582693201002496), (164, 4, 4856034480037453824), (168, 4, 4958243001628252160),
  (172, 4, 4989189612365211648), (176, 4, 4956864944405775360), (180, 4, 4871140292446604288)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `4` in `field04Rows2`, with `81 ≤ a ≤ 180`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field04Rows2_all : field04Rows2.all (evenOpRowCheck 4) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp

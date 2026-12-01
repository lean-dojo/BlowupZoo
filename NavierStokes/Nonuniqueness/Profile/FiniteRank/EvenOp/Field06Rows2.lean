/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 6, rows 96 to 222

The node tests of the tested `β` rows `96 ≤ a ≤ 222` of the stored even field 6 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 6 with `96 ≤ a ≤ 222`. -/
def field06Rows2 : List (ℕ × ℕ × ℕ) := [
  (96, 3, 6914259386537809920), (100, 12, 5877428296279794688), (104, 12, 5188667868277826560),
  (108, 12, 4432834496013028352), (112, 12, 4460590071260390912), (116, 12, 4906291319736482816),
  (120, 2, 5269675180041168896), (126, 2, 5603606208860018688), (132, 2, 5685793819097209856),
  (138, 2, 5546886243307057152), (144, 1, 5231341737602354176), (150, 3, 4772357513140120576),
  (156, 3, 4203096513996226560), (162, 3, 3543850573404891136), (168, 1, 2847918779147068416),
  (174, 4, 2139315066991419392), (180, 4, 2221739007673850624), (186, 4, 2375469745042631168),
  (192, 4, 2406454548993296896), (198, 4, 2333115707418699776), (204, 4, 2149937956777297408),
  (210, 4, 1925211152806800640), (216, 1, 2061244114972301824), (222, 3, 2494108905901649920)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `6` in `field06Rows2`, with `96 ≤ a ≤ 222`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field06Rows2_all : field06Rows2.all (evenOpRowCheck 6) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp

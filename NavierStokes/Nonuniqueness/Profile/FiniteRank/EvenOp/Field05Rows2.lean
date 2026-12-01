/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 5, rows 114 to 276

The node tests of the tested `β` rows `114 ≤ a ≤ 276` of the stored even field 5 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 5 with `114 ≤ a ≤ 276`. -/
def field05Rows2 : List (ℕ × ℕ × ℕ) := [
  (114, 3, 5184619722643981312), (120, 3, 4277054025147733504), (126, 6, 3589482676394452480),
  (132, 6, 4026041047313038848), (138, 6, 4307402327438730752), (144, 6, 4392829864613162496),
  (150, 6, 4304974286073441792), (156, 6, 4108107515218978304), (162, 6, 3852944951944575488),
  (168, 6, 3594412763880274944), (174, 6, 3328129157495120384), (180, 6, 3002890291946032640),
  (186, 6, 2759584680312463360), (192, 6, 2460484387858589184), (198, 6, 2390353747639769600),
  (204, 6, 2892702988731090432), (210, 6, 3311981480357347840), (216, 6, 3660751617141886464),
  (222, 6, 3906792835385239040), (228, 6, 4000324577672650752), (234, 6, 3881705565860587520),
  (240, 2, 3924849543841009664), (246, 4, 3943542293450320896), (252, 4, 3682434299187741184),
  (258, 4, 4123293251792532992), (264, 4, 5394820518429903872), (270, 4, 6896159558277348352),
  (276, 4, 6536716195358339072)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `5` in `field05Rows2`, with `114 ≤ a ≤ 276`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field05Rows2_all : field05Rows2.all (evenOpRowCheck 5) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp

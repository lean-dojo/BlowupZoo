/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 0, rows 108 to 212

The node tests of the tested `β` rows `108 ≤ a ≤ 212` of the stored even field 0 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 0 with `108 ≤ a ≤ 212`. -/
def field00Rows2 : List (ℕ × ℕ × ℕ) := [
  (108, 4, 1725598069871277056), (112, 4, 1780984778163205888), (116, 4, 1832755379716499456),
  (120, 4, 1886397859288745472), (124, 4, 1939434530161008384), (128, 4, 1988550139385719296),
  (132, 4, 2033438263346517248), (136, 4, 2073950663153813504), (140, 4, 2119582970104133632),
  (144, 4, 2161062997997582336), (148, 4, 2198469272754140928), (152, 4, 2232098091648532224),
  (156, 4, 2262515998585440512), (160, 4, 2290608287378655232), (164, 4, 2317625573266651136),
  (168, 4, 2345213630688146944), (172, 4, 2375427243180076032), (176, 4, 2410702619509243392),
  (180, 4, 2453788729561942528), (184, 4, 2507629501840491520), (188, 4, 2575166296839594496),
  (192, 4, 2659128827655480320), (196, 4, 2761765165753508864), (200, 4, 2884546907430989824),
  (204, 4, 3027615563134697472), (208, 4, 3195154468512318976), (212, 4, 3378144201752905728)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `0` in `field00Rows2`, with `108 ≤ a ≤ 212`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field00Rows2_all : field00Rows2.all (evenOpRowCheck 0) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 9, rows 68 to 184

The node tests of the tested `β` rows `68 ≤ a ≤ 184` of the stored even field 9 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 9 with `68 ≤ a ≤ 184`. -/
def field09Rows2 : List (ℕ × ℕ × ℕ) := [
  (68, 6, 8567902194319183872), (72, 3, 7058328743434524672), (76, 9, 5948328377551335424),
  (80, 9, 4863833230663560192), (84, 9, 4757012337828069376), (88, 9, 4909800879715775488),
  (92, 9, 5082577875712472064), (96, 9, 5297297744437001216), (100, 9, 5412436852179182592),
  (104, 9, 5335934416980609024), (108, 9, 5122252666177736704), (112, 9, 4737119297636777984),
  (116, 9, 4155600913216415232), (120, 9, 3537713770979324416), (124, 9, 2809405804910125568),
  (128, 9, 2540079640708890624), (132, 9, 2737563166676878336), (136, 9, 2825643358464267264),
  (140, 9, 2839031166946455552), (144, 9, 2790675438672600064), (148, 9, 2662325768461353472),
  (152, 9, 2407022544937470976), (156, 9, 2136271255029625856), (160, 9, 1887688500956548352),
  (164, 9, 1726472600989109504), (168, 3, 1563195608293798912), (172, 12, 1489692310632405504),
  (176, 12, 1599635651572491776), (180, 12, 1731807044952837376), (184, 12, 1792303877522656768)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `9` in `field09Rows2`, with `68 ≤ a ≤ 184`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field09Rows2_all : field09Rows2.all (evenOpRowCheck 9) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp

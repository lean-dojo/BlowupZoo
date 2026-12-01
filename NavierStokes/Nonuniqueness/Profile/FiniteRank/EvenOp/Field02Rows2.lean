/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 2, rows 96 to 222

The node tests of the tested `β` rows `96 ≤ a ≤ 222` of the stored even field 2 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 2 with `96 ≤ a ≤ 222`. -/
def field02Rows2 : List (ℕ × ℕ × ℕ) := [
  (96, 1, 14696362723836420096), (100, 3, 14454025473555275776), (104, 3, 14152300434050715648),
  (108, 3, 13807746779961389056), (112, 3, 13401198580724307968), (116, 3, 12955545013856905216),
  (120, 3, 12462633168103161856), (124, 6, 11920278557850726400), (128, 6, 11360614604989673472),
  (132, 6, 10750804074560335872), (136, 6, 10099741319357970432), (140, 6, 9417110528104775680),
  (144, 2, 8810703237172582400), (150, 4, 7783621457595402240), (156, 4, 6757033917807809536),
  (162, 4, 5771442122487753728), (168, 2, 4825725202402014208), (174, 6, 3964582640471706112),
  (180, 6, 3293112590481993728), (186, 6, 2862961628139923968), (192, 6, 2597270419192431616),
  (198, 6, 2459250897861103104), (204, 6, 2532821958958378496), (210, 6, 2750057614548209664),
  (216, 6, 3108621457955896832), (222, 6, 3462457523196860416)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `2` in `field02Rows2`, with `96 ≤ a ≤ 222`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field02Rows2_all : field02Rows2.all (evenOpRowCheck 2) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp

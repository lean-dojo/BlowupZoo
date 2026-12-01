/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows00
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows01
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows02
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows03
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows04
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows05
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows06
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows07
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows08
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows09
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows10
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows11
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows12
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows13
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows14
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows15
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows16
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows17
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows18
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows19
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows20
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows21
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows22
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows23
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows24
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows25
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows26
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows27
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows28
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows29
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows30
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows31
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows32
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows33
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows34
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows35
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows36
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows37
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows38
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows39
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows40
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows41
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRows42

/-!
# The row checks of the pointwise bound

The pointwise bound of the combined even fields is checked on a grid: at each of 169 stored `β`
rows, the sum of the 57 squared table values has to stay below a threshold at every `θ` node.
`supRowCheck_all` states that `supRowCheck (supPos r) 1 (supThr r)` holds for every row `r < 169`.
It only joins the checks `supRowCheck_000` to `supRowCheck_168` of the 43 shards `SupRows00` to
`SupRows42`, each a `decide +kernel`. `NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.Final`
uses it, with the moment checks, for the pointwise bound of the frozen even fields.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

/-- All 169 stored β rows satisfy the bound `supThr r` on the sum of 57 squared factor integers at
every θ node, with factor scale `2^220`. -/
theorem supRowCheck_all {r : ℕ} (hr : r < 169) :
    supRowCheck (supPos r) 1 (supThr r) = true := by
  interval_cases r
  exacts [supRowCheck_000, supRowCheck_001, supRowCheck_002, supRowCheck_003, supRowCheck_004,
    supRowCheck_005, supRowCheck_006, supRowCheck_007, supRowCheck_008, supRowCheck_009,
    supRowCheck_010, supRowCheck_011, supRowCheck_012, supRowCheck_013, supRowCheck_014,
    supRowCheck_015, supRowCheck_016, supRowCheck_017, supRowCheck_018, supRowCheck_019,
    supRowCheck_020, supRowCheck_021, supRowCheck_022, supRowCheck_023, supRowCheck_024,
    supRowCheck_025, supRowCheck_026, supRowCheck_027, supRowCheck_028, supRowCheck_029,
    supRowCheck_030, supRowCheck_031, supRowCheck_032, supRowCheck_033, supRowCheck_034,
    supRowCheck_035, supRowCheck_036, supRowCheck_037, supRowCheck_038, supRowCheck_039,
    supRowCheck_040, supRowCheck_041, supRowCheck_042, supRowCheck_043, supRowCheck_044,
    supRowCheck_045, supRowCheck_046, supRowCheck_047, supRowCheck_048, supRowCheck_049,
    supRowCheck_050, supRowCheck_051, supRowCheck_052, supRowCheck_053, supRowCheck_054,
    supRowCheck_055, supRowCheck_056, supRowCheck_057, supRowCheck_058, supRowCheck_059,
    supRowCheck_060, supRowCheck_061, supRowCheck_062, supRowCheck_063, supRowCheck_064,
    supRowCheck_065, supRowCheck_066, supRowCheck_067, supRowCheck_068, supRowCheck_069,
    supRowCheck_070, supRowCheck_071, supRowCheck_072, supRowCheck_073, supRowCheck_074,
    supRowCheck_075, supRowCheck_076, supRowCheck_077, supRowCheck_078, supRowCheck_079,
    supRowCheck_080, supRowCheck_081, supRowCheck_082, supRowCheck_083, supRowCheck_084,
    supRowCheck_085, supRowCheck_086, supRowCheck_087, supRowCheck_088, supRowCheck_089,
    supRowCheck_090, supRowCheck_091, supRowCheck_092, supRowCheck_093, supRowCheck_094,
    supRowCheck_095, supRowCheck_096, supRowCheck_097, supRowCheck_098, supRowCheck_099,
    supRowCheck_100, supRowCheck_101, supRowCheck_102, supRowCheck_103, supRowCheck_104,
    supRowCheck_105, supRowCheck_106, supRowCheck_107, supRowCheck_108, supRowCheck_109,
    supRowCheck_110, supRowCheck_111, supRowCheck_112, supRowCheck_113, supRowCheck_114,
    supRowCheck_115, supRowCheck_116, supRowCheck_117, supRowCheck_118, supRowCheck_119,
    supRowCheck_120, supRowCheck_121, supRowCheck_122, supRowCheck_123, supRowCheck_124,
    supRowCheck_125, supRowCheck_126, supRowCheck_127, supRowCheck_128, supRowCheck_129,
    supRowCheck_130, supRowCheck_131, supRowCheck_132, supRowCheck_133, supRowCheck_134,
    supRowCheck_135, supRowCheck_136, supRowCheck_137, supRowCheck_138, supRowCheck_139,
    supRowCheck_140, supRowCheck_141, supRowCheck_142, supRowCheck_143, supRowCheck_144,
    supRowCheck_145, supRowCheck_146, supRowCheck_147, supRowCheck_148, supRowCheck_149,
    supRowCheck_150, supRowCheck_151, supRowCheck_152, supRowCheck_153, supRowCheck_154,
    supRowCheck_155, supRowCheck_156, supRowCheck_157, supRowCheck_158, supRowCheck_159,
    supRowCheck_160, supRowCheck_161, supRowCheck_162, supRowCheck_163, supRowCheck_164,
    supRowCheck_165, supRowCheck_166, supRowCheck_167, supRowCheck_168]

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup

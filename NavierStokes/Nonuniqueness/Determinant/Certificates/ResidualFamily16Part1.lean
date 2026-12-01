/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily16
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 16, indices 75 to 149

Every stored row of family `16` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 75` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_75_check :
    resFam16_75 = resFamRow 16 75 ∧ signedGuardCheck 160 71 301 resFam16_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 76` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_76_check :
    resFam16_76 = resFamRow 16 76 ∧ signedGuardCheck 160 71 301 resFam16_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 77` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_77_check :
    resFam16_77 = resFamRow 16 77 ∧ signedGuardCheck 160 71 301 resFam16_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 78` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_78_check :
    resFam16_78 = resFamRow 16 78 ∧ signedGuardCheck 160 71 301 resFam16_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 79` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_79_check :
    resFam16_79 = resFamRow 16 79 ∧ signedGuardCheck 160 71 301 resFam16_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 80` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_80_check :
    resFam16_80 = resFamRow 16 80 ∧ signedGuardCheck 160 71 301 resFam16_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 81` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_81_check :
    resFam16_81 = resFamRow 16 81 ∧ signedGuardCheck 160 71 301 resFam16_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 82` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_82_check :
    resFam16_82 = resFamRow 16 82 ∧ signedGuardCheck 160 71 301 resFam16_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 83` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_83_check :
    resFam16_83 = resFamRow 16 83 ∧ signedGuardCheck 160 71 301 resFam16_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 84` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_84_check :
    resFam16_84 = resFamRow 16 84 ∧ signedGuardCheck 160 71 301 resFam16_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 85` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_85_check :
    resFam16_85 = resFamRow 16 85 ∧ signedGuardCheck 160 71 301 resFam16_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 86` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_86_check :
    resFam16_86 = resFamRow 16 86 ∧ signedGuardCheck 160 71 301 resFam16_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 87` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_87_check :
    resFam16_87 = resFamRow 16 87 ∧ signedGuardCheck 160 71 301 resFam16_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 88` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_88_check :
    resFam16_88 = resFamRow 16 88 ∧ signedGuardCheck 160 71 301 resFam16_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 89` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_89_check :
    resFam16_89 = resFamRow 16 89 ∧ signedGuardCheck 160 71 301 resFam16_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 90` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_90_check :
    resFam16_90 = resFamRow 16 90 ∧ signedGuardCheck 160 71 301 resFam16_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 91` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_91_check :
    resFam16_91 = resFamRow 16 91 ∧ signedGuardCheck 160 71 301 resFam16_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 92` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_92_check :
    resFam16_92 = resFamRow 16 92 ∧ signedGuardCheck 160 71 301 resFam16_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 93` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_93_check :
    resFam16_93 = resFamRow 16 93 ∧ signedGuardCheck 160 71 301 resFam16_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 94` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_94_check :
    resFam16_94 = resFamRow 16 94 ∧ signedGuardCheck 160 71 301 resFam16_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 95` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_95_check :
    resFam16_95 = resFamRow 16 95 ∧ signedGuardCheck 160 71 301 resFam16_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 96` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_96_check :
    resFam16_96 = resFamRow 16 96 ∧ signedGuardCheck 160 71 301 resFam16_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 97` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_97_check :
    resFam16_97 = resFamRow 16 97 ∧ signedGuardCheck 160 71 301 resFam16_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 98` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_98_check :
    resFam16_98 = resFamRow 16 98 ∧ signedGuardCheck 160 71 301 resFam16_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 99` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam16_99_check :
    resFam16_99 = resFamRow 16 99 ∧ signedGuardCheck 160 71 301 resFam16_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 100` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_100_check :
    resFam16_100 = resFamRow 16 100 ∧ signedGuardCheck 160 71 301 resFam16_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 101` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_101_check :
    resFam16_101 = resFamRow 16 101 ∧ signedGuardCheck 160 71 301 resFam16_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 102` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_102_check :
    resFam16_102 = resFamRow 16 102 ∧ signedGuardCheck 160 71 301 resFam16_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 103` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_103_check :
    resFam16_103 = resFamRow 16 103 ∧ signedGuardCheck 160 71 301 resFam16_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 104` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_104_check :
    resFam16_104 = resFamRow 16 104 ∧ signedGuardCheck 160 71 301 resFam16_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 105` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_105_check :
    resFam16_105 = resFamRow 16 105 ∧ signedGuardCheck 160 71 301 resFam16_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 106` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_106_check :
    resFam16_106 = resFamRow 16 106 ∧ signedGuardCheck 160 71 301 resFam16_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 107` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_107_check :
    resFam16_107 = resFamRow 16 107 ∧ signedGuardCheck 160 71 301 resFam16_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 108` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_108_check :
    resFam16_108 = resFamRow 16 108 ∧ signedGuardCheck 160 71 301 resFam16_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 109` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_109_check :
    resFam16_109 = resFamRow 16 109 ∧ signedGuardCheck 160 71 301 resFam16_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 110` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_110_check :
    resFam16_110 = resFamRow 16 110 ∧ signedGuardCheck 160 71 301 resFam16_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 111` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_111_check :
    resFam16_111 = resFamRow 16 111 ∧ signedGuardCheck 160 71 301 resFam16_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 112` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_112_check :
    resFam16_112 = resFamRow 16 112 ∧ signedGuardCheck 160 71 301 resFam16_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 113` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_113_check :
    resFam16_113 = resFamRow 16 113 ∧ signedGuardCheck 160 71 301 resFam16_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 114` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_114_check :
    resFam16_114 = resFamRow 16 114 ∧ signedGuardCheck 160 71 301 resFam16_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 115` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_115_check :
    resFam16_115 = resFamRow 16 115 ∧ signedGuardCheck 160 71 301 resFam16_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 116` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_116_check :
    resFam16_116 = resFamRow 16 116 ∧ signedGuardCheck 160 71 301 resFam16_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 117` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_117_check :
    resFam16_117 = resFamRow 16 117 ∧ signedGuardCheck 160 71 301 resFam16_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 118` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_118_check :
    resFam16_118 = resFamRow 16 118 ∧ signedGuardCheck 160 71 301 resFam16_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 119` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_119_check :
    resFam16_119 = resFamRow 16 119 ∧ signedGuardCheck 160 71 301 resFam16_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 120` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_120_check :
    resFam16_120 = resFamRow 16 120 ∧ signedGuardCheck 160 71 301 resFam16_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 121` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_121_check :
    resFam16_121 = resFamRow 16 121 ∧ signedGuardCheck 160 71 301 resFam16_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 122` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_122_check :
    resFam16_122 = resFamRow 16 122 ∧ signedGuardCheck 160 71 301 resFam16_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 123` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_123_check :
    resFam16_123 = resFamRow 16 123 ∧ signedGuardCheck 160 71 301 resFam16_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 124` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_124_check :
    resFam16_124 = resFamRow 16 124 ∧ signedGuardCheck 160 71 301 resFam16_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 125` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_125_check :
    resFam16_125 = resFamRow 16 125 ∧ signedGuardCheck 160 71 301 resFam16_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 126` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_126_check :
    resFam16_126 = resFamRow 16 126 ∧ signedGuardCheck 160 71 301 resFam16_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 127` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_127_check :
    resFam16_127 = resFamRow 16 127 ∧ signedGuardCheck 160 71 301 resFam16_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 128` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_128_check :
    resFam16_128 = resFamRow 16 128 ∧ signedGuardCheck 160 71 301 resFam16_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 129` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_129_check :
    resFam16_129 = resFamRow 16 129 ∧ signedGuardCheck 160 71 301 resFam16_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 130` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_130_check :
    resFam16_130 = resFamRow 16 130 ∧ signedGuardCheck 160 71 301 resFam16_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 131` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_131_check :
    resFam16_131 = resFamRow 16 131 ∧ signedGuardCheck 160 71 301 resFam16_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 132` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_132_check :
    resFam16_132 = resFamRow 16 132 ∧ signedGuardCheck 160 71 301 resFam16_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 133` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_133_check :
    resFam16_133 = resFamRow 16 133 ∧ signedGuardCheck 160 71 301 resFam16_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 134` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_134_check :
    resFam16_134 = resFamRow 16 134 ∧ signedGuardCheck 160 71 301 resFam16_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 135` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_135_check :
    resFam16_135 = resFamRow 16 135 ∧ signedGuardCheck 160 71 301 resFam16_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 136` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_136_check :
    resFam16_136 = resFamRow 16 136 ∧ signedGuardCheck 160 71 301 resFam16_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 137` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_137_check :
    resFam16_137 = resFamRow 16 137 ∧ signedGuardCheck 160 71 301 resFam16_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 138` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_138_check :
    resFam16_138 = resFamRow 16 138 ∧ signedGuardCheck 160 71 301 resFam16_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 139` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_139_check :
    resFam16_139 = resFamRow 16 139 ∧ signedGuardCheck 160 71 301 resFam16_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 140` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_140_check :
    resFam16_140 = resFamRow 16 140 ∧ signedGuardCheck 160 71 301 resFam16_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 141` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_141_check :
    resFam16_141 = resFamRow 16 141 ∧ signedGuardCheck 160 71 301 resFam16_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 142` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_142_check :
    resFam16_142 = resFamRow 16 142 ∧ signedGuardCheck 160 71 301 resFam16_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 143` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_143_check :
    resFam16_143 = resFamRow 16 143 ∧ signedGuardCheck 160 71 301 resFam16_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 144` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_144_check :
    resFam16_144 = resFamRow 16 144 ∧ signedGuardCheck 160 71 301 resFam16_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 145` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_145_check :
    resFam16_145 = resFamRow 16 145 ∧ signedGuardCheck 160 71 301 resFam16_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 146` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_146_check :
    resFam16_146 = resFamRow 16 146 ∧ signedGuardCheck 160 71 301 resFam16_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 147` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_147_check :
    resFam16_147 = resFamRow 16 147 ∧ signedGuardCheck 160 71 301 resFam16_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 148` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_148_check :
    resFam16_148 = resFamRow 16 148 ∧ signedGuardCheck 160 71 301 resFam16_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `16` (the profile swirl derivative rows) equals
`resFamRow 16 149` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam16_149_check :
    resFam16_149 = resFamRow 16 149 ∧ signedGuardCheck 160 71 301 resFam16_149 = true := by
  decide +kernel

/-- The stored sum of residual family `16` (the profile swirl derivative rows) equals the packed
row sum of `resFamList16`. -/
theorem resFamSum16_check : resFamSum16 = listRowSum resFamList16 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

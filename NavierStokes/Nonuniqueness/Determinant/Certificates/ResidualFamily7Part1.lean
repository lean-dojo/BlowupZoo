/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily7
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 7, indices 75 to 149

Every stored row of family `7` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `7` (the pressure rows) equals `resFamRow 7 75`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_75_check :
    resFam7_75 = resFamRow 7 75 ∧ signedGuardCheck 160 71 301 resFam7_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `7` (the pressure rows) equals `resFamRow 7 76`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_76_check :
    resFam7_76 = resFamRow 7 76 ∧ signedGuardCheck 160 71 301 resFam7_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `7` (the pressure rows) equals `resFamRow 7 77`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_77_check :
    resFam7_77 = resFamRow 7 77 ∧ signedGuardCheck 160 71 301 resFam7_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `7` (the pressure rows) equals `resFamRow 7 78`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_78_check :
    resFam7_78 = resFamRow 7 78 ∧ signedGuardCheck 160 71 301 resFam7_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `7` (the pressure rows) equals `resFamRow 7 79`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_79_check :
    resFam7_79 = resFamRow 7 79 ∧ signedGuardCheck 160 71 301 resFam7_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `7` (the pressure rows) equals `resFamRow 7 80`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_80_check :
    resFam7_80 = resFamRow 7 80 ∧ signedGuardCheck 160 71 301 resFam7_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `7` (the pressure rows) equals `resFamRow 7 81`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_81_check :
    resFam7_81 = resFamRow 7 81 ∧ signedGuardCheck 160 71 301 resFam7_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `7` (the pressure rows) equals `resFamRow 7 82`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_82_check :
    resFam7_82 = resFamRow 7 82 ∧ signedGuardCheck 160 71 301 resFam7_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `7` (the pressure rows) equals `resFamRow 7 83`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_83_check :
    resFam7_83 = resFamRow 7 83 ∧ signedGuardCheck 160 71 301 resFam7_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `7` (the pressure rows) equals `resFamRow 7 84`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_84_check :
    resFam7_84 = resFamRow 7 84 ∧ signedGuardCheck 160 71 301 resFam7_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `7` (the pressure rows) equals `resFamRow 7 85`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_85_check :
    resFam7_85 = resFamRow 7 85 ∧ signedGuardCheck 160 71 301 resFam7_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `7` (the pressure rows) equals `resFamRow 7 86`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_86_check :
    resFam7_86 = resFamRow 7 86 ∧ signedGuardCheck 160 71 301 resFam7_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `7` (the pressure rows) equals `resFamRow 7 87`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_87_check :
    resFam7_87 = resFamRow 7 87 ∧ signedGuardCheck 160 71 301 resFam7_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `7` (the pressure rows) equals `resFamRow 7 88`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_88_check :
    resFam7_88 = resFamRow 7 88 ∧ signedGuardCheck 160 71 301 resFam7_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `7` (the pressure rows) equals `resFamRow 7 89`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_89_check :
    resFam7_89 = resFamRow 7 89 ∧ signedGuardCheck 160 71 301 resFam7_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `7` (the pressure rows) equals `resFamRow 7 90`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_90_check :
    resFam7_90 = resFamRow 7 90 ∧ signedGuardCheck 160 71 301 resFam7_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `7` (the pressure rows) equals `resFamRow 7 91`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_91_check :
    resFam7_91 = resFamRow 7 91 ∧ signedGuardCheck 160 71 301 resFam7_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `7` (the pressure rows) equals `resFamRow 7 92`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_92_check :
    resFam7_92 = resFamRow 7 92 ∧ signedGuardCheck 160 71 301 resFam7_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `7` (the pressure rows) equals `resFamRow 7 93`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_93_check :
    resFam7_93 = resFamRow 7 93 ∧ signedGuardCheck 160 71 301 resFam7_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `7` (the pressure rows) equals `resFamRow 7 94`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_94_check :
    resFam7_94 = resFamRow 7 94 ∧ signedGuardCheck 160 71 301 resFam7_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `7` (the pressure rows) equals `resFamRow 7 95`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_95_check :
    resFam7_95 = resFamRow 7 95 ∧ signedGuardCheck 160 71 301 resFam7_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `7` (the pressure rows) equals `resFamRow 7 96`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_96_check :
    resFam7_96 = resFamRow 7 96 ∧ signedGuardCheck 160 71 301 resFam7_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `7` (the pressure rows) equals `resFamRow 7 97`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_97_check :
    resFam7_97 = resFamRow 7 97 ∧ signedGuardCheck 160 71 301 resFam7_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `7` (the pressure rows) equals `resFamRow 7 98`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_98_check :
    resFam7_98 = resFamRow 7 98 ∧ signedGuardCheck 160 71 301 resFam7_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `7` (the pressure rows) equals `resFamRow 7 99`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_99_check :
    resFam7_99 = resFamRow 7 99 ∧ signedGuardCheck 160 71 301 resFam7_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `7` (the pressure rows) equals `resFamRow 7 100`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_100_check :
    resFam7_100 = resFamRow 7 100 ∧ signedGuardCheck 160 71 301 resFam7_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `7` (the pressure rows) equals `resFamRow 7 101`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_101_check :
    resFam7_101 = resFamRow 7 101 ∧ signedGuardCheck 160 71 301 resFam7_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `7` (the pressure rows) equals `resFamRow 7 102`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_102_check :
    resFam7_102 = resFamRow 7 102 ∧ signedGuardCheck 160 71 301 resFam7_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `7` (the pressure rows) equals `resFamRow 7 103`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_103_check :
    resFam7_103 = resFamRow 7 103 ∧ signedGuardCheck 160 71 301 resFam7_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `7` (the pressure rows) equals `resFamRow 7 104`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_104_check :
    resFam7_104 = resFamRow 7 104 ∧ signedGuardCheck 160 71 301 resFam7_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `7` (the pressure rows) equals `resFamRow 7 105`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_105_check :
    resFam7_105 = resFamRow 7 105 ∧ signedGuardCheck 160 71 301 resFam7_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `7` (the pressure rows) equals `resFamRow 7 106`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_106_check :
    resFam7_106 = resFamRow 7 106 ∧ signedGuardCheck 160 71 301 resFam7_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `7` (the pressure rows) equals `resFamRow 7 107`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_107_check :
    resFam7_107 = resFamRow 7 107 ∧ signedGuardCheck 160 71 301 resFam7_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `7` (the pressure rows) equals `resFamRow 7 108`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_108_check :
    resFam7_108 = resFamRow 7 108 ∧ signedGuardCheck 160 71 301 resFam7_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `7` (the pressure rows) equals `resFamRow 7 109`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_109_check :
    resFam7_109 = resFamRow 7 109 ∧ signedGuardCheck 160 71 301 resFam7_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `7` (the pressure rows) equals `resFamRow 7 110`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_110_check :
    resFam7_110 = resFamRow 7 110 ∧ signedGuardCheck 160 71 301 resFam7_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `7` (the pressure rows) equals `resFamRow 7 111`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_111_check :
    resFam7_111 = resFamRow 7 111 ∧ signedGuardCheck 160 71 301 resFam7_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `7` (the pressure rows) equals `resFamRow 7 112`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_112_check :
    resFam7_112 = resFamRow 7 112 ∧ signedGuardCheck 160 71 301 resFam7_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `7` (the pressure rows) equals `resFamRow 7 113`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_113_check :
    resFam7_113 = resFamRow 7 113 ∧ signedGuardCheck 160 71 301 resFam7_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `7` (the pressure rows) equals `resFamRow 7 114`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_114_check :
    resFam7_114 = resFamRow 7 114 ∧ signedGuardCheck 160 71 301 resFam7_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `7` (the pressure rows) equals `resFamRow 7 115`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_115_check :
    resFam7_115 = resFamRow 7 115 ∧ signedGuardCheck 160 71 301 resFam7_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `7` (the pressure rows) equals `resFamRow 7 116`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_116_check :
    resFam7_116 = resFamRow 7 116 ∧ signedGuardCheck 160 71 301 resFam7_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `7` (the pressure rows) equals `resFamRow 7 117`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_117_check :
    resFam7_117 = resFamRow 7 117 ∧ signedGuardCheck 160 71 301 resFam7_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `7` (the pressure rows) equals `resFamRow 7 118`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_118_check :
    resFam7_118 = resFamRow 7 118 ∧ signedGuardCheck 160 71 301 resFam7_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `7` (the pressure rows) equals `resFamRow 7 119`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_119_check :
    resFam7_119 = resFamRow 7 119 ∧ signedGuardCheck 160 71 301 resFam7_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `7` (the pressure rows) equals `resFamRow 7 120`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_120_check :
    resFam7_120 = resFamRow 7 120 ∧ signedGuardCheck 160 71 301 resFam7_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `7` (the pressure rows) equals `resFamRow 7 121`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_121_check :
    resFam7_121 = resFamRow 7 121 ∧ signedGuardCheck 160 71 301 resFam7_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `7` (the pressure rows) equals `resFamRow 7 122`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_122_check :
    resFam7_122 = resFamRow 7 122 ∧ signedGuardCheck 160 71 301 resFam7_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `7` (the pressure rows) equals `resFamRow 7 123`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_123_check :
    resFam7_123 = resFamRow 7 123 ∧ signedGuardCheck 160 71 301 resFam7_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `7` (the pressure rows) equals `resFamRow 7 124`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_124_check :
    resFam7_124 = resFamRow 7 124 ∧ signedGuardCheck 160 71 301 resFam7_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `7` (the pressure rows) equals `resFamRow 7 125`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_125_check :
    resFam7_125 = resFamRow 7 125 ∧ signedGuardCheck 160 71 301 resFam7_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `7` (the pressure rows) equals `resFamRow 7 126`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_126_check :
    resFam7_126 = resFamRow 7 126 ∧ signedGuardCheck 160 71 301 resFam7_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `7` (the pressure rows) equals `resFamRow 7 127`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_127_check :
    resFam7_127 = resFamRow 7 127 ∧ signedGuardCheck 160 71 301 resFam7_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `7` (the pressure rows) equals `resFamRow 7 128`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_128_check :
    resFam7_128 = resFamRow 7 128 ∧ signedGuardCheck 160 71 301 resFam7_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `7` (the pressure rows) equals `resFamRow 7 129`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_129_check :
    resFam7_129 = resFamRow 7 129 ∧ signedGuardCheck 160 71 301 resFam7_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `7` (the pressure rows) equals `resFamRow 7 130`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_130_check :
    resFam7_130 = resFamRow 7 130 ∧ signedGuardCheck 160 71 301 resFam7_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `7` (the pressure rows) equals `resFamRow 7 131`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_131_check :
    resFam7_131 = resFamRow 7 131 ∧ signedGuardCheck 160 71 301 resFam7_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `7` (the pressure rows) equals `resFamRow 7 132`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_132_check :
    resFam7_132 = resFamRow 7 132 ∧ signedGuardCheck 160 71 301 resFam7_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `7` (the pressure rows) equals `resFamRow 7 133`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_133_check :
    resFam7_133 = resFamRow 7 133 ∧ signedGuardCheck 160 71 301 resFam7_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `7` (the pressure rows) equals `resFamRow 7 134`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_134_check :
    resFam7_134 = resFamRow 7 134 ∧ signedGuardCheck 160 71 301 resFam7_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `7` (the pressure rows) equals `resFamRow 7 135`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_135_check :
    resFam7_135 = resFamRow 7 135 ∧ signedGuardCheck 160 71 301 resFam7_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `7` (the pressure rows) equals `resFamRow 7 136`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_136_check :
    resFam7_136 = resFamRow 7 136 ∧ signedGuardCheck 160 71 301 resFam7_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `7` (the pressure rows) equals `resFamRow 7 137`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_137_check :
    resFam7_137 = resFamRow 7 137 ∧ signedGuardCheck 160 71 301 resFam7_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `7` (the pressure rows) equals `resFamRow 7 138`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_138_check :
    resFam7_138 = resFamRow 7 138 ∧ signedGuardCheck 160 71 301 resFam7_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `7` (the pressure rows) equals `resFamRow 7 139`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_139_check :
    resFam7_139 = resFamRow 7 139 ∧ signedGuardCheck 160 71 301 resFam7_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `7` (the pressure rows) equals `resFamRow 7 140`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_140_check :
    resFam7_140 = resFamRow 7 140 ∧ signedGuardCheck 160 71 301 resFam7_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `7` (the pressure rows) equals `resFamRow 7 141`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_141_check :
    resFam7_141 = resFamRow 7 141 ∧ signedGuardCheck 160 71 301 resFam7_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `7` (the pressure rows) equals `resFamRow 7 142`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_142_check :
    resFam7_142 = resFamRow 7 142 ∧ signedGuardCheck 160 71 301 resFam7_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `7` (the pressure rows) equals `resFamRow 7 143`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_143_check :
    resFam7_143 = resFamRow 7 143 ∧ signedGuardCheck 160 71 301 resFam7_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `7` (the pressure rows) equals `resFamRow 7 144`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_144_check :
    resFam7_144 = resFamRow 7 144 ∧ signedGuardCheck 160 71 301 resFam7_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `7` (the pressure rows) equals `resFamRow 7 145`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_145_check :
    resFam7_145 = resFamRow 7 145 ∧ signedGuardCheck 160 71 301 resFam7_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `7` (the pressure rows) equals `resFamRow 7 146`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_146_check :
    resFam7_146 = resFamRow 7 146 ∧ signedGuardCheck 160 71 301 resFam7_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `7` (the pressure rows) equals `resFamRow 7 147`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_147_check :
    resFam7_147 = resFamRow 7 147 ∧ signedGuardCheck 160 71 301 resFam7_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `7` (the pressure rows) equals `resFamRow 7 148`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_148_check :
    resFam7_148 = resFamRow 7 148 ∧ signedGuardCheck 160 71 301 resFam7_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `7` (the pressure rows) equals `resFamRow 7 149`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam7_149_check :
    resFam7_149 = resFamRow 7 149 ∧ signedGuardCheck 160 71 301 resFam7_149 = true := by
  decide +kernel

/-- The stored sum of residual family `7` (the pressure rows) equals the packed row sum of
`resFamList7`. -/
theorem resFamSum7_check : resFamSum7 = listRowSum resFamList7 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

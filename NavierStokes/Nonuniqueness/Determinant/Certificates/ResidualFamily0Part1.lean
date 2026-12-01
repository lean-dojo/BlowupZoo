/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily0
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 0, indices 75 to 149

Every stored row of family `0` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `0` (the scalar rows) equals `resFamRow 0 75` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_75_check :
    resFam0_75 = resFamRow 0 75 ∧ signedGuardCheck 160 71 301 resFam0_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `0` (the scalar rows) equals `resFamRow 0 76` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_76_check :
    resFam0_76 = resFamRow 0 76 ∧ signedGuardCheck 160 71 301 resFam0_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `0` (the scalar rows) equals `resFamRow 0 77` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_77_check :
    resFam0_77 = resFamRow 0 77 ∧ signedGuardCheck 160 71 301 resFam0_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `0` (the scalar rows) equals `resFamRow 0 78` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_78_check :
    resFam0_78 = resFamRow 0 78 ∧ signedGuardCheck 160 71 301 resFam0_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `0` (the scalar rows) equals `resFamRow 0 79` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_79_check :
    resFam0_79 = resFamRow 0 79 ∧ signedGuardCheck 160 71 301 resFam0_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `0` (the scalar rows) equals `resFamRow 0 80` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_80_check :
    resFam0_80 = resFamRow 0 80 ∧ signedGuardCheck 160 71 301 resFam0_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `0` (the scalar rows) equals `resFamRow 0 81` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_81_check :
    resFam0_81 = resFamRow 0 81 ∧ signedGuardCheck 160 71 301 resFam0_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `0` (the scalar rows) equals `resFamRow 0 82` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_82_check :
    resFam0_82 = resFamRow 0 82 ∧ signedGuardCheck 160 71 301 resFam0_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `0` (the scalar rows) equals `resFamRow 0 83` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_83_check :
    resFam0_83 = resFamRow 0 83 ∧ signedGuardCheck 160 71 301 resFam0_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `0` (the scalar rows) equals `resFamRow 0 84` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_84_check :
    resFam0_84 = resFamRow 0 84 ∧ signedGuardCheck 160 71 301 resFam0_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `0` (the scalar rows) equals `resFamRow 0 85` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_85_check :
    resFam0_85 = resFamRow 0 85 ∧ signedGuardCheck 160 71 301 resFam0_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `0` (the scalar rows) equals `resFamRow 0 86` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_86_check :
    resFam0_86 = resFamRow 0 86 ∧ signedGuardCheck 160 71 301 resFam0_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `0` (the scalar rows) equals `resFamRow 0 87` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_87_check :
    resFam0_87 = resFamRow 0 87 ∧ signedGuardCheck 160 71 301 resFam0_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `0` (the scalar rows) equals `resFamRow 0 88` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_88_check :
    resFam0_88 = resFamRow 0 88 ∧ signedGuardCheck 160 71 301 resFam0_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `0` (the scalar rows) equals `resFamRow 0 89` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_89_check :
    resFam0_89 = resFamRow 0 89 ∧ signedGuardCheck 160 71 301 resFam0_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `0` (the scalar rows) equals `resFamRow 0 90` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_90_check :
    resFam0_90 = resFamRow 0 90 ∧ signedGuardCheck 160 71 301 resFam0_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `0` (the scalar rows) equals `resFamRow 0 91` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_91_check :
    resFam0_91 = resFamRow 0 91 ∧ signedGuardCheck 160 71 301 resFam0_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `0` (the scalar rows) equals `resFamRow 0 92` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_92_check :
    resFam0_92 = resFamRow 0 92 ∧ signedGuardCheck 160 71 301 resFam0_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `0` (the scalar rows) equals `resFamRow 0 93` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_93_check :
    resFam0_93 = resFamRow 0 93 ∧ signedGuardCheck 160 71 301 resFam0_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `0` (the scalar rows) equals `resFamRow 0 94` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_94_check :
    resFam0_94 = resFamRow 0 94 ∧ signedGuardCheck 160 71 301 resFam0_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `0` (the scalar rows) equals `resFamRow 0 95` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_95_check :
    resFam0_95 = resFamRow 0 95 ∧ signedGuardCheck 160 71 301 resFam0_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `0` (the scalar rows) equals `resFamRow 0 96` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_96_check :
    resFam0_96 = resFamRow 0 96 ∧ signedGuardCheck 160 71 301 resFam0_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `0` (the scalar rows) equals `resFamRow 0 97` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_97_check :
    resFam0_97 = resFamRow 0 97 ∧ signedGuardCheck 160 71 301 resFam0_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `0` (the scalar rows) equals `resFamRow 0 98` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_98_check :
    resFam0_98 = resFamRow 0 98 ∧ signedGuardCheck 160 71 301 resFam0_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `0` (the scalar rows) equals `resFamRow 0 99` and
satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_99_check :
    resFam0_99 = resFamRow 0 99 ∧ signedGuardCheck 160 71 301 resFam0_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `0` (the scalar rows) equals `resFamRow 0 100`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_100_check :
    resFam0_100 = resFamRow 0 100 ∧ signedGuardCheck 160 71 301 resFam0_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `0` (the scalar rows) equals `resFamRow 0 101`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_101_check :
    resFam0_101 = resFamRow 0 101 ∧ signedGuardCheck 160 71 301 resFam0_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `0` (the scalar rows) equals `resFamRow 0 102`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_102_check :
    resFam0_102 = resFamRow 0 102 ∧ signedGuardCheck 160 71 301 resFam0_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `0` (the scalar rows) equals `resFamRow 0 103`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_103_check :
    resFam0_103 = resFamRow 0 103 ∧ signedGuardCheck 160 71 301 resFam0_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `0` (the scalar rows) equals `resFamRow 0 104`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_104_check :
    resFam0_104 = resFamRow 0 104 ∧ signedGuardCheck 160 71 301 resFam0_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `0` (the scalar rows) equals `resFamRow 0 105`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_105_check :
    resFam0_105 = resFamRow 0 105 ∧ signedGuardCheck 160 71 301 resFam0_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `0` (the scalar rows) equals `resFamRow 0 106`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_106_check :
    resFam0_106 = resFamRow 0 106 ∧ signedGuardCheck 160 71 301 resFam0_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `0` (the scalar rows) equals `resFamRow 0 107`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_107_check :
    resFam0_107 = resFamRow 0 107 ∧ signedGuardCheck 160 71 301 resFam0_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `0` (the scalar rows) equals `resFamRow 0 108`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_108_check :
    resFam0_108 = resFamRow 0 108 ∧ signedGuardCheck 160 71 301 resFam0_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `0` (the scalar rows) equals `resFamRow 0 109`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_109_check :
    resFam0_109 = resFamRow 0 109 ∧ signedGuardCheck 160 71 301 resFam0_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `0` (the scalar rows) equals `resFamRow 0 110`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_110_check :
    resFam0_110 = resFamRow 0 110 ∧ signedGuardCheck 160 71 301 resFam0_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `0` (the scalar rows) equals `resFamRow 0 111`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_111_check :
    resFam0_111 = resFamRow 0 111 ∧ signedGuardCheck 160 71 301 resFam0_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `0` (the scalar rows) equals `resFamRow 0 112`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_112_check :
    resFam0_112 = resFamRow 0 112 ∧ signedGuardCheck 160 71 301 resFam0_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `0` (the scalar rows) equals `resFamRow 0 113`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_113_check :
    resFam0_113 = resFamRow 0 113 ∧ signedGuardCheck 160 71 301 resFam0_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `0` (the scalar rows) equals `resFamRow 0 114`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_114_check :
    resFam0_114 = resFamRow 0 114 ∧ signedGuardCheck 160 71 301 resFam0_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `0` (the scalar rows) equals `resFamRow 0 115`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_115_check :
    resFam0_115 = resFamRow 0 115 ∧ signedGuardCheck 160 71 301 resFam0_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `0` (the scalar rows) equals `resFamRow 0 116`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_116_check :
    resFam0_116 = resFamRow 0 116 ∧ signedGuardCheck 160 71 301 resFam0_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `0` (the scalar rows) equals `resFamRow 0 117`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_117_check :
    resFam0_117 = resFamRow 0 117 ∧ signedGuardCheck 160 71 301 resFam0_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `0` (the scalar rows) equals `resFamRow 0 118`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_118_check :
    resFam0_118 = resFamRow 0 118 ∧ signedGuardCheck 160 71 301 resFam0_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `0` (the scalar rows) equals `resFamRow 0 119`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_119_check :
    resFam0_119 = resFamRow 0 119 ∧ signedGuardCheck 160 71 301 resFam0_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `0` (the scalar rows) equals `resFamRow 0 120`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_120_check :
    resFam0_120 = resFamRow 0 120 ∧ signedGuardCheck 160 71 301 resFam0_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `0` (the scalar rows) equals `resFamRow 0 121`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_121_check :
    resFam0_121 = resFamRow 0 121 ∧ signedGuardCheck 160 71 301 resFam0_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `0` (the scalar rows) equals `resFamRow 0 122`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_122_check :
    resFam0_122 = resFamRow 0 122 ∧ signedGuardCheck 160 71 301 resFam0_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `0` (the scalar rows) equals `resFamRow 0 123`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_123_check :
    resFam0_123 = resFamRow 0 123 ∧ signedGuardCheck 160 71 301 resFam0_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `0` (the scalar rows) equals `resFamRow 0 124`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_124_check :
    resFam0_124 = resFamRow 0 124 ∧ signedGuardCheck 160 71 301 resFam0_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `0` (the scalar rows) equals `resFamRow 0 125`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_125_check :
    resFam0_125 = resFamRow 0 125 ∧ signedGuardCheck 160 71 301 resFam0_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `0` (the scalar rows) equals `resFamRow 0 126`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_126_check :
    resFam0_126 = resFamRow 0 126 ∧ signedGuardCheck 160 71 301 resFam0_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `0` (the scalar rows) equals `resFamRow 0 127`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_127_check :
    resFam0_127 = resFamRow 0 127 ∧ signedGuardCheck 160 71 301 resFam0_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `0` (the scalar rows) equals `resFamRow 0 128`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_128_check :
    resFam0_128 = resFamRow 0 128 ∧ signedGuardCheck 160 71 301 resFam0_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `0` (the scalar rows) equals `resFamRow 0 129`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_129_check :
    resFam0_129 = resFamRow 0 129 ∧ signedGuardCheck 160 71 301 resFam0_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `0` (the scalar rows) equals `resFamRow 0 130`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_130_check :
    resFam0_130 = resFamRow 0 130 ∧ signedGuardCheck 160 71 301 resFam0_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `0` (the scalar rows) equals `resFamRow 0 131`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_131_check :
    resFam0_131 = resFamRow 0 131 ∧ signedGuardCheck 160 71 301 resFam0_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `0` (the scalar rows) equals `resFamRow 0 132`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_132_check :
    resFam0_132 = resFamRow 0 132 ∧ signedGuardCheck 160 71 301 resFam0_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `0` (the scalar rows) equals `resFamRow 0 133`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_133_check :
    resFam0_133 = resFamRow 0 133 ∧ signedGuardCheck 160 71 301 resFam0_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `0` (the scalar rows) equals `resFamRow 0 134`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_134_check :
    resFam0_134 = resFamRow 0 134 ∧ signedGuardCheck 160 71 301 resFam0_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `0` (the scalar rows) equals `resFamRow 0 135`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_135_check :
    resFam0_135 = resFamRow 0 135 ∧ signedGuardCheck 160 71 301 resFam0_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `0` (the scalar rows) equals `resFamRow 0 136`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_136_check :
    resFam0_136 = resFamRow 0 136 ∧ signedGuardCheck 160 71 301 resFam0_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `0` (the scalar rows) equals `resFamRow 0 137`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_137_check :
    resFam0_137 = resFamRow 0 137 ∧ signedGuardCheck 160 71 301 resFam0_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `0` (the scalar rows) equals `resFamRow 0 138`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_138_check :
    resFam0_138 = resFamRow 0 138 ∧ signedGuardCheck 160 71 301 resFam0_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `0` (the scalar rows) equals `resFamRow 0 139`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_139_check :
    resFam0_139 = resFamRow 0 139 ∧ signedGuardCheck 160 71 301 resFam0_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `0` (the scalar rows) equals `resFamRow 0 140`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_140_check :
    resFam0_140 = resFamRow 0 140 ∧ signedGuardCheck 160 71 301 resFam0_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `0` (the scalar rows) equals `resFamRow 0 141`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_141_check :
    resFam0_141 = resFamRow 0 141 ∧ signedGuardCheck 160 71 301 resFam0_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `0` (the scalar rows) equals `resFamRow 0 142`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_142_check :
    resFam0_142 = resFamRow 0 142 ∧ signedGuardCheck 160 71 301 resFam0_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `0` (the scalar rows) equals `resFamRow 0 143`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_143_check :
    resFam0_143 = resFamRow 0 143 ∧ signedGuardCheck 160 71 301 resFam0_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `0` (the scalar rows) equals `resFamRow 0 144`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_144_check :
    resFam0_144 = resFamRow 0 144 ∧ signedGuardCheck 160 71 301 resFam0_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `0` (the scalar rows) equals `resFamRow 0 145`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_145_check :
    resFam0_145 = resFamRow 0 145 ∧ signedGuardCheck 160 71 301 resFam0_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `0` (the scalar rows) equals `resFamRow 0 146`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_146_check :
    resFam0_146 = resFamRow 0 146 ∧ signedGuardCheck 160 71 301 resFam0_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `0` (the scalar rows) equals `resFamRow 0 147`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_147_check :
    resFam0_147 = resFamRow 0 147 ∧ signedGuardCheck 160 71 301 resFam0_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `0` (the scalar rows) equals `resFamRow 0 148`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_148_check :
    resFam0_148 = resFamRow 0 148 ∧ signedGuardCheck 160 71 301 resFam0_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `0` (the scalar rows) equals `resFamRow 0 149`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam0_149_check :
    resFam0_149 = resFamRow 0 149 ∧ signedGuardCheck 160 71 301 resFam0_149 = true := by
  decide +kernel

/-- The stored sum of residual family `0` (the scalar rows) equals the packed row sum of
`resFamList0`. -/
theorem resFamSum0_check : resFamSum0 = listRowSum resFamList0 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

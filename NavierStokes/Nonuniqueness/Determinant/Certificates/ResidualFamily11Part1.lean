/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily11
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 11, indices 75 to 149

Every stored row of family `11` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 75` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_75_check :
    resFam11_75 = resFamRow 11 75 ∧ signedGuardCheck 160 71 302 resFam11_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 76` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_76_check :
    resFam11_76 = resFamRow 11 76 ∧ signedGuardCheck 160 71 302 resFam11_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 77` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_77_check :
    resFam11_77 = resFamRow 11 77 ∧ signedGuardCheck 160 71 302 resFam11_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 78` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_78_check :
    resFam11_78 = resFamRow 11 78 ∧ signedGuardCheck 160 71 302 resFam11_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 79` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_79_check :
    resFam11_79 = resFamRow 11 79 ∧ signedGuardCheck 160 71 302 resFam11_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 80` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_80_check :
    resFam11_80 = resFamRow 11 80 ∧ signedGuardCheck 160 71 302 resFam11_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 81` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_81_check :
    resFam11_81 = resFamRow 11 81 ∧ signedGuardCheck 160 71 302 resFam11_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 82` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_82_check :
    resFam11_82 = resFamRow 11 82 ∧ signedGuardCheck 160 71 302 resFam11_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 83` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_83_check :
    resFam11_83 = resFamRow 11 83 ∧ signedGuardCheck 160 71 302 resFam11_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 84` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_84_check :
    resFam11_84 = resFamRow 11 84 ∧ signedGuardCheck 160 71 302 resFam11_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 85` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_85_check :
    resFam11_85 = resFamRow 11 85 ∧ signedGuardCheck 160 71 302 resFam11_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 86` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_86_check :
    resFam11_86 = resFamRow 11 86 ∧ signedGuardCheck 160 71 302 resFam11_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 87` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_87_check :
    resFam11_87 = resFamRow 11 87 ∧ signedGuardCheck 160 71 302 resFam11_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 88` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_88_check :
    resFam11_88 = resFamRow 11 88 ∧ signedGuardCheck 160 71 302 resFam11_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 89` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_89_check :
    resFam11_89 = resFamRow 11 89 ∧ signedGuardCheck 160 71 302 resFam11_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 90` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_90_check :
    resFam11_90 = resFamRow 11 90 ∧ signedGuardCheck 160 71 302 resFam11_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 91` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_91_check :
    resFam11_91 = resFamRow 11 91 ∧ signedGuardCheck 160 71 302 resFam11_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 92` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_92_check :
    resFam11_92 = resFamRow 11 92 ∧ signedGuardCheck 160 71 302 resFam11_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 93` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_93_check :
    resFam11_93 = resFamRow 11 93 ∧ signedGuardCheck 160 71 302 resFam11_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 94` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_94_check :
    resFam11_94 = resFamRow 11 94 ∧ signedGuardCheck 160 71 302 resFam11_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 95` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_95_check :
    resFam11_95 = resFamRow 11 95 ∧ signedGuardCheck 160 71 302 resFam11_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 96` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_96_check :
    resFam11_96 = resFamRow 11 96 ∧ signedGuardCheck 160 71 302 resFam11_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 97` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_97_check :
    resFam11_97 = resFamRow 11 97 ∧ signedGuardCheck 160 71 302 resFam11_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 98` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_98_check :
    resFam11_98 = resFamRow 11 98 ∧ signedGuardCheck 160 71 302 resFam11_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 99` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam11_99_check :
    resFam11_99 = resFamRow 11 99 ∧ signedGuardCheck 160 71 302 resFam11_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 100` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_100_check :
    resFam11_100 = resFamRow 11 100 ∧ signedGuardCheck 160 71 302 resFam11_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 101` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_101_check :
    resFam11_101 = resFamRow 11 101 ∧ signedGuardCheck 160 71 302 resFam11_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 102` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_102_check :
    resFam11_102 = resFamRow 11 102 ∧ signedGuardCheck 160 71 302 resFam11_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 103` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_103_check :
    resFam11_103 = resFamRow 11 103 ∧ signedGuardCheck 160 71 302 resFam11_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 104` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_104_check :
    resFam11_104 = resFamRow 11 104 ∧ signedGuardCheck 160 71 302 resFam11_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 105` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_105_check :
    resFam11_105 = resFamRow 11 105 ∧ signedGuardCheck 160 71 302 resFam11_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 106` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_106_check :
    resFam11_106 = resFamRow 11 106 ∧ signedGuardCheck 160 71 302 resFam11_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 107` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_107_check :
    resFam11_107 = resFamRow 11 107 ∧ signedGuardCheck 160 71 302 resFam11_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 108` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_108_check :
    resFam11_108 = resFamRow 11 108 ∧ signedGuardCheck 160 71 302 resFam11_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 109` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_109_check :
    resFam11_109 = resFamRow 11 109 ∧ signedGuardCheck 160 71 302 resFam11_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 110` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_110_check :
    resFam11_110 = resFamRow 11 110 ∧ signedGuardCheck 160 71 302 resFam11_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 111` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_111_check :
    resFam11_111 = resFamRow 11 111 ∧ signedGuardCheck 160 71 302 resFam11_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 112` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_112_check :
    resFam11_112 = resFamRow 11 112 ∧ signedGuardCheck 160 71 302 resFam11_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 113` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_113_check :
    resFam11_113 = resFamRow 11 113 ∧ signedGuardCheck 160 71 302 resFam11_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 114` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_114_check :
    resFam11_114 = resFamRow 11 114 ∧ signedGuardCheck 160 71 302 resFam11_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 115` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_115_check :
    resFam11_115 = resFamRow 11 115 ∧ signedGuardCheck 160 71 302 resFam11_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 116` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_116_check :
    resFam11_116 = resFamRow 11 116 ∧ signedGuardCheck 160 71 302 resFam11_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 117` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_117_check :
    resFam11_117 = resFamRow 11 117 ∧ signedGuardCheck 160 71 302 resFam11_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 118` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_118_check :
    resFam11_118 = resFamRow 11 118 ∧ signedGuardCheck 160 71 302 resFam11_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 119` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_119_check :
    resFam11_119 = resFamRow 11 119 ∧ signedGuardCheck 160 71 302 resFam11_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 120` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_120_check :
    resFam11_120 = resFamRow 11 120 ∧ signedGuardCheck 160 71 302 resFam11_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 121` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_121_check :
    resFam11_121 = resFamRow 11 121 ∧ signedGuardCheck 160 71 302 resFam11_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 122` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_122_check :
    resFam11_122 = resFamRow 11 122 ∧ signedGuardCheck 160 71 302 resFam11_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 123` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_123_check :
    resFam11_123 = resFamRow 11 123 ∧ signedGuardCheck 160 71 302 resFam11_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 124` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_124_check :
    resFam11_124 = resFamRow 11 124 ∧ signedGuardCheck 160 71 302 resFam11_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 125` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_125_check :
    resFam11_125 = resFamRow 11 125 ∧ signedGuardCheck 160 71 302 resFam11_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 126` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_126_check :
    resFam11_126 = resFamRow 11 126 ∧ signedGuardCheck 160 71 302 resFam11_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 127` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_127_check :
    resFam11_127 = resFamRow 11 127 ∧ signedGuardCheck 160 71 302 resFam11_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 128` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_128_check :
    resFam11_128 = resFamRow 11 128 ∧ signedGuardCheck 160 71 302 resFam11_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 129` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_129_check :
    resFam11_129 = resFamRow 11 129 ∧ signedGuardCheck 160 71 302 resFam11_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 130` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_130_check :
    resFam11_130 = resFamRow 11 130 ∧ signedGuardCheck 160 71 302 resFam11_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 131` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_131_check :
    resFam11_131 = resFamRow 11 131 ∧ signedGuardCheck 160 71 302 resFam11_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 132` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_132_check :
    resFam11_132 = resFamRow 11 132 ∧ signedGuardCheck 160 71 302 resFam11_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 133` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_133_check :
    resFam11_133 = resFamRow 11 133 ∧ signedGuardCheck 160 71 302 resFam11_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 134` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_134_check :
    resFam11_134 = resFamRow 11 134 ∧ signedGuardCheck 160 71 302 resFam11_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 135` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_135_check :
    resFam11_135 = resFamRow 11 135 ∧ signedGuardCheck 160 71 302 resFam11_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 136` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_136_check :
    resFam11_136 = resFamRow 11 136 ∧ signedGuardCheck 160 71 302 resFam11_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 137` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_137_check :
    resFam11_137 = resFamRow 11 137 ∧ signedGuardCheck 160 71 302 resFam11_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 138` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_138_check :
    resFam11_138 = resFamRow 11 138 ∧ signedGuardCheck 160 71 302 resFam11_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 139` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_139_check :
    resFam11_139 = resFamRow 11 139 ∧ signedGuardCheck 160 71 302 resFam11_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 140` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_140_check :
    resFam11_140 = resFamRow 11 140 ∧ signedGuardCheck 160 71 302 resFam11_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 141` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_141_check :
    resFam11_141 = resFamRow 11 141 ∧ signedGuardCheck 160 71 302 resFam11_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 142` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_142_check :
    resFam11_142 = resFamRow 11 142 ∧ signedGuardCheck 160 71 302 resFam11_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 143` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_143_check :
    resFam11_143 = resFamRow 11 143 ∧ signedGuardCheck 160 71 302 resFam11_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 144` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_144_check :
    resFam11_144 = resFamRow 11 144 ∧ signedGuardCheck 160 71 302 resFam11_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 145` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_145_check :
    resFam11_145 = resFamRow 11 145 ∧ signedGuardCheck 160 71 302 resFam11_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 146` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_146_check :
    resFam11_146 = resFamRow 11 146 ∧ signedGuardCheck 160 71 302 resFam11_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 147` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_147_check :
    resFam11_147 = resFamRow 11 147 ∧ signedGuardCheck 160 71 302 resFam11_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 148` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_148_check :
    resFam11_148 = resFamRow 11 148 ∧ signedGuardCheck 160 71 302 resFam11_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `11` (the profile scalar rows) equals
`resFamRow 11 149` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam11_149_check :
    resFam11_149 = resFamRow 11 149 ∧ signedGuardCheck 160 71 302 resFam11_149 = true := by
  decide +kernel

/-- The stored sum of residual family `11` (the profile scalar rows) equals the packed row sum of
`resFamList11`. -/
theorem resFamSum11_check : resFamSum11 = listRowSum resFamList11 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

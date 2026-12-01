/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily13
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 13, indices 75 to 149

Every stored row of family `13` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `13` (the profile polar rows) equals
`resFamRow 13 75` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_75_check :
    resFam13_75 = resFamRow 13 75 ∧ signedGuardCheck 160 71 302 resFam13_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `13` (the profile polar rows) equals
`resFamRow 13 76` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_76_check :
    resFam13_76 = resFamRow 13 76 ∧ signedGuardCheck 160 71 302 resFam13_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `13` (the profile polar rows) equals
`resFamRow 13 77` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_77_check :
    resFam13_77 = resFamRow 13 77 ∧ signedGuardCheck 160 71 302 resFam13_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `13` (the profile polar rows) equals
`resFamRow 13 78` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_78_check :
    resFam13_78 = resFamRow 13 78 ∧ signedGuardCheck 160 71 302 resFam13_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `13` (the profile polar rows) equals
`resFamRow 13 79` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_79_check :
    resFam13_79 = resFamRow 13 79 ∧ signedGuardCheck 160 71 302 resFam13_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `13` (the profile polar rows) equals
`resFamRow 13 80` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_80_check :
    resFam13_80 = resFamRow 13 80 ∧ signedGuardCheck 160 71 302 resFam13_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `13` (the profile polar rows) equals
`resFamRow 13 81` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_81_check :
    resFam13_81 = resFamRow 13 81 ∧ signedGuardCheck 160 71 302 resFam13_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `13` (the profile polar rows) equals
`resFamRow 13 82` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_82_check :
    resFam13_82 = resFamRow 13 82 ∧ signedGuardCheck 160 71 302 resFam13_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `13` (the profile polar rows) equals
`resFamRow 13 83` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_83_check :
    resFam13_83 = resFamRow 13 83 ∧ signedGuardCheck 160 71 302 resFam13_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `13` (the profile polar rows) equals
`resFamRow 13 84` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_84_check :
    resFam13_84 = resFamRow 13 84 ∧ signedGuardCheck 160 71 302 resFam13_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `13` (the profile polar rows) equals
`resFamRow 13 85` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_85_check :
    resFam13_85 = resFamRow 13 85 ∧ signedGuardCheck 160 71 302 resFam13_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `13` (the profile polar rows) equals
`resFamRow 13 86` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_86_check :
    resFam13_86 = resFamRow 13 86 ∧ signedGuardCheck 160 71 302 resFam13_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `13` (the profile polar rows) equals
`resFamRow 13 87` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_87_check :
    resFam13_87 = resFamRow 13 87 ∧ signedGuardCheck 160 71 302 resFam13_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `13` (the profile polar rows) equals
`resFamRow 13 88` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_88_check :
    resFam13_88 = resFamRow 13 88 ∧ signedGuardCheck 160 71 302 resFam13_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `13` (the profile polar rows) equals
`resFamRow 13 89` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_89_check :
    resFam13_89 = resFamRow 13 89 ∧ signedGuardCheck 160 71 302 resFam13_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `13` (the profile polar rows) equals
`resFamRow 13 90` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_90_check :
    resFam13_90 = resFamRow 13 90 ∧ signedGuardCheck 160 71 302 resFam13_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `13` (the profile polar rows) equals
`resFamRow 13 91` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_91_check :
    resFam13_91 = resFamRow 13 91 ∧ signedGuardCheck 160 71 302 resFam13_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `13` (the profile polar rows) equals
`resFamRow 13 92` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_92_check :
    resFam13_92 = resFamRow 13 92 ∧ signedGuardCheck 160 71 302 resFam13_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `13` (the profile polar rows) equals
`resFamRow 13 93` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_93_check :
    resFam13_93 = resFamRow 13 93 ∧ signedGuardCheck 160 71 302 resFam13_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `13` (the profile polar rows) equals
`resFamRow 13 94` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_94_check :
    resFam13_94 = resFamRow 13 94 ∧ signedGuardCheck 160 71 302 resFam13_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `13` (the profile polar rows) equals
`resFamRow 13 95` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_95_check :
    resFam13_95 = resFamRow 13 95 ∧ signedGuardCheck 160 71 302 resFam13_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `13` (the profile polar rows) equals
`resFamRow 13 96` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_96_check :
    resFam13_96 = resFamRow 13 96 ∧ signedGuardCheck 160 71 302 resFam13_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `13` (the profile polar rows) equals
`resFamRow 13 97` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_97_check :
    resFam13_97 = resFamRow 13 97 ∧ signedGuardCheck 160 71 302 resFam13_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `13` (the profile polar rows) equals
`resFamRow 13 98` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_98_check :
    resFam13_98 = resFamRow 13 98 ∧ signedGuardCheck 160 71 302 resFam13_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `13` (the profile polar rows) equals
`resFamRow 13 99` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam13_99_check :
    resFam13_99 = resFamRow 13 99 ∧ signedGuardCheck 160 71 302 resFam13_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `13` (the profile polar rows) equals
`resFamRow 13 100` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_100_check :
    resFam13_100 = resFamRow 13 100 ∧ signedGuardCheck 160 71 302 resFam13_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `13` (the profile polar rows) equals
`resFamRow 13 101` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_101_check :
    resFam13_101 = resFamRow 13 101 ∧ signedGuardCheck 160 71 302 resFam13_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `13` (the profile polar rows) equals
`resFamRow 13 102` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_102_check :
    resFam13_102 = resFamRow 13 102 ∧ signedGuardCheck 160 71 302 resFam13_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `13` (the profile polar rows) equals
`resFamRow 13 103` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_103_check :
    resFam13_103 = resFamRow 13 103 ∧ signedGuardCheck 160 71 302 resFam13_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `13` (the profile polar rows) equals
`resFamRow 13 104` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_104_check :
    resFam13_104 = resFamRow 13 104 ∧ signedGuardCheck 160 71 302 resFam13_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `13` (the profile polar rows) equals
`resFamRow 13 105` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_105_check :
    resFam13_105 = resFamRow 13 105 ∧ signedGuardCheck 160 71 302 resFam13_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `13` (the profile polar rows) equals
`resFamRow 13 106` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_106_check :
    resFam13_106 = resFamRow 13 106 ∧ signedGuardCheck 160 71 302 resFam13_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `13` (the profile polar rows) equals
`resFamRow 13 107` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_107_check :
    resFam13_107 = resFamRow 13 107 ∧ signedGuardCheck 160 71 302 resFam13_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `13` (the profile polar rows) equals
`resFamRow 13 108` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_108_check :
    resFam13_108 = resFamRow 13 108 ∧ signedGuardCheck 160 71 302 resFam13_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `13` (the profile polar rows) equals
`resFamRow 13 109` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_109_check :
    resFam13_109 = resFamRow 13 109 ∧ signedGuardCheck 160 71 302 resFam13_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `13` (the profile polar rows) equals
`resFamRow 13 110` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_110_check :
    resFam13_110 = resFamRow 13 110 ∧ signedGuardCheck 160 71 302 resFam13_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `13` (the profile polar rows) equals
`resFamRow 13 111` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_111_check :
    resFam13_111 = resFamRow 13 111 ∧ signedGuardCheck 160 71 302 resFam13_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `13` (the profile polar rows) equals
`resFamRow 13 112` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_112_check :
    resFam13_112 = resFamRow 13 112 ∧ signedGuardCheck 160 71 302 resFam13_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `13` (the profile polar rows) equals
`resFamRow 13 113` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_113_check :
    resFam13_113 = resFamRow 13 113 ∧ signedGuardCheck 160 71 302 resFam13_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `13` (the profile polar rows) equals
`resFamRow 13 114` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_114_check :
    resFam13_114 = resFamRow 13 114 ∧ signedGuardCheck 160 71 302 resFam13_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `13` (the profile polar rows) equals
`resFamRow 13 115` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_115_check :
    resFam13_115 = resFamRow 13 115 ∧ signedGuardCheck 160 71 302 resFam13_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `13` (the profile polar rows) equals
`resFamRow 13 116` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_116_check :
    resFam13_116 = resFamRow 13 116 ∧ signedGuardCheck 160 71 302 resFam13_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `13` (the profile polar rows) equals
`resFamRow 13 117` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_117_check :
    resFam13_117 = resFamRow 13 117 ∧ signedGuardCheck 160 71 302 resFam13_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `13` (the profile polar rows) equals
`resFamRow 13 118` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_118_check :
    resFam13_118 = resFamRow 13 118 ∧ signedGuardCheck 160 71 302 resFam13_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `13` (the profile polar rows) equals
`resFamRow 13 119` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_119_check :
    resFam13_119 = resFamRow 13 119 ∧ signedGuardCheck 160 71 302 resFam13_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `13` (the profile polar rows) equals
`resFamRow 13 120` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_120_check :
    resFam13_120 = resFamRow 13 120 ∧ signedGuardCheck 160 71 302 resFam13_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `13` (the profile polar rows) equals
`resFamRow 13 121` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_121_check :
    resFam13_121 = resFamRow 13 121 ∧ signedGuardCheck 160 71 302 resFam13_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `13` (the profile polar rows) equals
`resFamRow 13 122` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_122_check :
    resFam13_122 = resFamRow 13 122 ∧ signedGuardCheck 160 71 302 resFam13_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `13` (the profile polar rows) equals
`resFamRow 13 123` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_123_check :
    resFam13_123 = resFamRow 13 123 ∧ signedGuardCheck 160 71 302 resFam13_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `13` (the profile polar rows) equals
`resFamRow 13 124` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_124_check :
    resFam13_124 = resFamRow 13 124 ∧ signedGuardCheck 160 71 302 resFam13_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `13` (the profile polar rows) equals
`resFamRow 13 125` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_125_check :
    resFam13_125 = resFamRow 13 125 ∧ signedGuardCheck 160 71 302 resFam13_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `13` (the profile polar rows) equals
`resFamRow 13 126` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_126_check :
    resFam13_126 = resFamRow 13 126 ∧ signedGuardCheck 160 71 302 resFam13_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `13` (the profile polar rows) equals
`resFamRow 13 127` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_127_check :
    resFam13_127 = resFamRow 13 127 ∧ signedGuardCheck 160 71 302 resFam13_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `13` (the profile polar rows) equals
`resFamRow 13 128` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_128_check :
    resFam13_128 = resFamRow 13 128 ∧ signedGuardCheck 160 71 302 resFam13_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `13` (the profile polar rows) equals
`resFamRow 13 129` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_129_check :
    resFam13_129 = resFamRow 13 129 ∧ signedGuardCheck 160 71 302 resFam13_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `13` (the profile polar rows) equals
`resFamRow 13 130` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_130_check :
    resFam13_130 = resFamRow 13 130 ∧ signedGuardCheck 160 71 302 resFam13_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `13` (the profile polar rows) equals
`resFamRow 13 131` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_131_check :
    resFam13_131 = resFamRow 13 131 ∧ signedGuardCheck 160 71 302 resFam13_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `13` (the profile polar rows) equals
`resFamRow 13 132` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_132_check :
    resFam13_132 = resFamRow 13 132 ∧ signedGuardCheck 160 71 302 resFam13_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `13` (the profile polar rows) equals
`resFamRow 13 133` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_133_check :
    resFam13_133 = resFamRow 13 133 ∧ signedGuardCheck 160 71 302 resFam13_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `13` (the profile polar rows) equals
`resFamRow 13 134` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_134_check :
    resFam13_134 = resFamRow 13 134 ∧ signedGuardCheck 160 71 302 resFam13_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `13` (the profile polar rows) equals
`resFamRow 13 135` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_135_check :
    resFam13_135 = resFamRow 13 135 ∧ signedGuardCheck 160 71 302 resFam13_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `13` (the profile polar rows) equals
`resFamRow 13 136` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_136_check :
    resFam13_136 = resFamRow 13 136 ∧ signedGuardCheck 160 71 302 resFam13_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `13` (the profile polar rows) equals
`resFamRow 13 137` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_137_check :
    resFam13_137 = resFamRow 13 137 ∧ signedGuardCheck 160 71 302 resFam13_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `13` (the profile polar rows) equals
`resFamRow 13 138` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_138_check :
    resFam13_138 = resFamRow 13 138 ∧ signedGuardCheck 160 71 302 resFam13_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `13` (the profile polar rows) equals
`resFamRow 13 139` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_139_check :
    resFam13_139 = resFamRow 13 139 ∧ signedGuardCheck 160 71 302 resFam13_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `13` (the profile polar rows) equals
`resFamRow 13 140` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_140_check :
    resFam13_140 = resFamRow 13 140 ∧ signedGuardCheck 160 71 302 resFam13_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `13` (the profile polar rows) equals
`resFamRow 13 141` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_141_check :
    resFam13_141 = resFamRow 13 141 ∧ signedGuardCheck 160 71 302 resFam13_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `13` (the profile polar rows) equals
`resFamRow 13 142` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_142_check :
    resFam13_142 = resFamRow 13 142 ∧ signedGuardCheck 160 71 302 resFam13_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `13` (the profile polar rows) equals
`resFamRow 13 143` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_143_check :
    resFam13_143 = resFamRow 13 143 ∧ signedGuardCheck 160 71 302 resFam13_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `13` (the profile polar rows) equals
`resFamRow 13 144` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_144_check :
    resFam13_144 = resFamRow 13 144 ∧ signedGuardCheck 160 71 302 resFam13_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `13` (the profile polar rows) equals
`resFamRow 13 145` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_145_check :
    resFam13_145 = resFamRow 13 145 ∧ signedGuardCheck 160 71 302 resFam13_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `13` (the profile polar rows) equals
`resFamRow 13 146` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_146_check :
    resFam13_146 = resFamRow 13 146 ∧ signedGuardCheck 160 71 302 resFam13_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `13` (the profile polar rows) equals
`resFamRow 13 147` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_147_check :
    resFam13_147 = resFamRow 13 147 ∧ signedGuardCheck 160 71 302 resFam13_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `13` (the profile polar rows) equals
`resFamRow 13 148` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_148_check :
    resFam13_148 = resFamRow 13 148 ∧ signedGuardCheck 160 71 302 resFam13_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `13` (the profile polar rows) equals
`resFamRow 13 149` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam13_149_check :
    resFam13_149 = resFamRow 13 149 ∧ signedGuardCheck 160 71 302 resFam13_149 = true := by
  decide +kernel

/-- The stored sum of residual family `13` (the profile polar rows) equals the packed row sum of
`resFamList13`. -/
theorem resFamSum13_check : resFamSum13 = listRowSum resFamList13 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

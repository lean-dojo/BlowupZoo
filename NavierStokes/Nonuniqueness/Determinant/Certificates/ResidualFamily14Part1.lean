/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily14
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 14, indices 75 to 149

Every stored row of family `14` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 75` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_75_check :
    resFam14_75 = resFamRow 14 75 ∧ signedGuardCheck 160 71 302 resFam14_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 76` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_76_check :
    resFam14_76 = resFamRow 14 76 ∧ signedGuardCheck 160 71 302 resFam14_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 77` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_77_check :
    resFam14_77 = resFamRow 14 77 ∧ signedGuardCheck 160 71 302 resFam14_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 78` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_78_check :
    resFam14_78 = resFamRow 14 78 ∧ signedGuardCheck 160 71 302 resFam14_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 79` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_79_check :
    resFam14_79 = resFamRow 14 79 ∧ signedGuardCheck 160 71 302 resFam14_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 80` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_80_check :
    resFam14_80 = resFamRow 14 80 ∧ signedGuardCheck 160 71 302 resFam14_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 81` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_81_check :
    resFam14_81 = resFamRow 14 81 ∧ signedGuardCheck 160 71 302 resFam14_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 82` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_82_check :
    resFam14_82 = resFamRow 14 82 ∧ signedGuardCheck 160 71 302 resFam14_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 83` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_83_check :
    resFam14_83 = resFamRow 14 83 ∧ signedGuardCheck 160 71 302 resFam14_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 84` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_84_check :
    resFam14_84 = resFamRow 14 84 ∧ signedGuardCheck 160 71 302 resFam14_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 85` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_85_check :
    resFam14_85 = resFamRow 14 85 ∧ signedGuardCheck 160 71 302 resFam14_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 86` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_86_check :
    resFam14_86 = resFamRow 14 86 ∧ signedGuardCheck 160 71 302 resFam14_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 87` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_87_check :
    resFam14_87 = resFamRow 14 87 ∧ signedGuardCheck 160 71 302 resFam14_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 88` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_88_check :
    resFam14_88 = resFamRow 14 88 ∧ signedGuardCheck 160 71 302 resFam14_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 89` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_89_check :
    resFam14_89 = resFamRow 14 89 ∧ signedGuardCheck 160 71 302 resFam14_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 90` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_90_check :
    resFam14_90 = resFamRow 14 90 ∧ signedGuardCheck 160 71 302 resFam14_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 91` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_91_check :
    resFam14_91 = resFamRow 14 91 ∧ signedGuardCheck 160 71 302 resFam14_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 92` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_92_check :
    resFam14_92 = resFamRow 14 92 ∧ signedGuardCheck 160 71 302 resFam14_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 93` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_93_check :
    resFam14_93 = resFamRow 14 93 ∧ signedGuardCheck 160 71 302 resFam14_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 94` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_94_check :
    resFam14_94 = resFamRow 14 94 ∧ signedGuardCheck 160 71 302 resFam14_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 95` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_95_check :
    resFam14_95 = resFamRow 14 95 ∧ signedGuardCheck 160 71 302 resFam14_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 96` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_96_check :
    resFam14_96 = resFamRow 14 96 ∧ signedGuardCheck 160 71 302 resFam14_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 97` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_97_check :
    resFam14_97 = resFamRow 14 97 ∧ signedGuardCheck 160 71 302 resFam14_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 98` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_98_check :
    resFam14_98 = resFamRow 14 98 ∧ signedGuardCheck 160 71 302 resFam14_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 99` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam14_99_check :
    resFam14_99 = resFamRow 14 99 ∧ signedGuardCheck 160 71 302 resFam14_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 100` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_100_check :
    resFam14_100 = resFamRow 14 100 ∧ signedGuardCheck 160 71 302 resFam14_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 101` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_101_check :
    resFam14_101 = resFamRow 14 101 ∧ signedGuardCheck 160 71 302 resFam14_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 102` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_102_check :
    resFam14_102 = resFamRow 14 102 ∧ signedGuardCheck 160 71 302 resFam14_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 103` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_103_check :
    resFam14_103 = resFamRow 14 103 ∧ signedGuardCheck 160 71 302 resFam14_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 104` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_104_check :
    resFam14_104 = resFamRow 14 104 ∧ signedGuardCheck 160 71 302 resFam14_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 105` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_105_check :
    resFam14_105 = resFamRow 14 105 ∧ signedGuardCheck 160 71 302 resFam14_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 106` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_106_check :
    resFam14_106 = resFamRow 14 106 ∧ signedGuardCheck 160 71 302 resFam14_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 107` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_107_check :
    resFam14_107 = resFamRow 14 107 ∧ signedGuardCheck 160 71 302 resFam14_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 108` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_108_check :
    resFam14_108 = resFamRow 14 108 ∧ signedGuardCheck 160 71 302 resFam14_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 109` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_109_check :
    resFam14_109 = resFamRow 14 109 ∧ signedGuardCheck 160 71 302 resFam14_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 110` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_110_check :
    resFam14_110 = resFamRow 14 110 ∧ signedGuardCheck 160 71 302 resFam14_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 111` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_111_check :
    resFam14_111 = resFamRow 14 111 ∧ signedGuardCheck 160 71 302 resFam14_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 112` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_112_check :
    resFam14_112 = resFamRow 14 112 ∧ signedGuardCheck 160 71 302 resFam14_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 113` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_113_check :
    resFam14_113 = resFamRow 14 113 ∧ signedGuardCheck 160 71 302 resFam14_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 114` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_114_check :
    resFam14_114 = resFamRow 14 114 ∧ signedGuardCheck 160 71 302 resFam14_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 115` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_115_check :
    resFam14_115 = resFamRow 14 115 ∧ signedGuardCheck 160 71 302 resFam14_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 116` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_116_check :
    resFam14_116 = resFamRow 14 116 ∧ signedGuardCheck 160 71 302 resFam14_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 117` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_117_check :
    resFam14_117 = resFamRow 14 117 ∧ signedGuardCheck 160 71 302 resFam14_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 118` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_118_check :
    resFam14_118 = resFamRow 14 118 ∧ signedGuardCheck 160 71 302 resFam14_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 119` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_119_check :
    resFam14_119 = resFamRow 14 119 ∧ signedGuardCheck 160 71 302 resFam14_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 120` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_120_check :
    resFam14_120 = resFamRow 14 120 ∧ signedGuardCheck 160 71 302 resFam14_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 121` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_121_check :
    resFam14_121 = resFamRow 14 121 ∧ signedGuardCheck 160 71 302 resFam14_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 122` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_122_check :
    resFam14_122 = resFamRow 14 122 ∧ signedGuardCheck 160 71 302 resFam14_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 123` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_123_check :
    resFam14_123 = resFamRow 14 123 ∧ signedGuardCheck 160 71 302 resFam14_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 124` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_124_check :
    resFam14_124 = resFamRow 14 124 ∧ signedGuardCheck 160 71 302 resFam14_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 125` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_125_check :
    resFam14_125 = resFamRow 14 125 ∧ signedGuardCheck 160 71 302 resFam14_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 126` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_126_check :
    resFam14_126 = resFamRow 14 126 ∧ signedGuardCheck 160 71 302 resFam14_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 127` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_127_check :
    resFam14_127 = resFamRow 14 127 ∧ signedGuardCheck 160 71 302 resFam14_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 128` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_128_check :
    resFam14_128 = resFamRow 14 128 ∧ signedGuardCheck 160 71 302 resFam14_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 129` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_129_check :
    resFam14_129 = resFamRow 14 129 ∧ signedGuardCheck 160 71 302 resFam14_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 130` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_130_check :
    resFam14_130 = resFamRow 14 130 ∧ signedGuardCheck 160 71 302 resFam14_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 131` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_131_check :
    resFam14_131 = resFamRow 14 131 ∧ signedGuardCheck 160 71 302 resFam14_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 132` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_132_check :
    resFam14_132 = resFamRow 14 132 ∧ signedGuardCheck 160 71 302 resFam14_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 133` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_133_check :
    resFam14_133 = resFamRow 14 133 ∧ signedGuardCheck 160 71 302 resFam14_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 134` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_134_check :
    resFam14_134 = resFamRow 14 134 ∧ signedGuardCheck 160 71 302 resFam14_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 135` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_135_check :
    resFam14_135 = resFamRow 14 135 ∧ signedGuardCheck 160 71 302 resFam14_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 136` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_136_check :
    resFam14_136 = resFamRow 14 136 ∧ signedGuardCheck 160 71 302 resFam14_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 137` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_137_check :
    resFam14_137 = resFamRow 14 137 ∧ signedGuardCheck 160 71 302 resFam14_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 138` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_138_check :
    resFam14_138 = resFamRow 14 138 ∧ signedGuardCheck 160 71 302 resFam14_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 139` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_139_check :
    resFam14_139 = resFamRow 14 139 ∧ signedGuardCheck 160 71 302 resFam14_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 140` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_140_check :
    resFam14_140 = resFamRow 14 140 ∧ signedGuardCheck 160 71 302 resFam14_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 141` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_141_check :
    resFam14_141 = resFamRow 14 141 ∧ signedGuardCheck 160 71 302 resFam14_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 142` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_142_check :
    resFam14_142 = resFamRow 14 142 ∧ signedGuardCheck 160 71 302 resFam14_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 143` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_143_check :
    resFam14_143 = resFamRow 14 143 ∧ signedGuardCheck 160 71 302 resFam14_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 144` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_144_check :
    resFam14_144 = resFamRow 14 144 ∧ signedGuardCheck 160 71 302 resFam14_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 145` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_145_check :
    resFam14_145 = resFamRow 14 145 ∧ signedGuardCheck 160 71 302 resFam14_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 146` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_146_check :
    resFam14_146 = resFamRow 14 146 ∧ signedGuardCheck 160 71 302 resFam14_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 147` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_147_check :
    resFam14_147 = resFamRow 14 147 ∧ signedGuardCheck 160 71 302 resFam14_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 148` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_148_check :
    resFam14_148 = resFamRow 14 148 ∧ signedGuardCheck 160 71 302 resFam14_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `14` (the profile polar derivative rows) equals
`resFamRow 14 149` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam14_149_check :
    resFam14_149 = resFamRow 14 149 ∧ signedGuardCheck 160 71 302 resFam14_149 = true := by
  decide +kernel

/-- The stored sum of residual family `14` (the profile polar derivative rows) equals the packed
row sum of `resFamList14`. -/
theorem resFamSum14_check : resFamSum14 = listRowSum resFamList14 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

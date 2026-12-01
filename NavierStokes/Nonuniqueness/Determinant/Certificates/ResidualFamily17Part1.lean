/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily17
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 17, indices 75 to 149

Every stored row of family `17` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 75` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_75_check :
    resFam17_75 = resFamRow 17 75 ∧ signedGuardCheck 160 71 302 resFam17_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 76` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_76_check :
    resFam17_76 = resFamRow 17 76 ∧ signedGuardCheck 160 71 302 resFam17_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 77` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_77_check :
    resFam17_77 = resFamRow 17 77 ∧ signedGuardCheck 160 71 302 resFam17_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 78` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_78_check :
    resFam17_78 = resFamRow 17 78 ∧ signedGuardCheck 160 71 302 resFam17_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 79` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_79_check :
    resFam17_79 = resFamRow 17 79 ∧ signedGuardCheck 160 71 302 resFam17_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 80` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_80_check :
    resFam17_80 = resFamRow 17 80 ∧ signedGuardCheck 160 71 302 resFam17_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 81` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_81_check :
    resFam17_81 = resFamRow 17 81 ∧ signedGuardCheck 160 71 302 resFam17_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 82` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_82_check :
    resFam17_82 = resFamRow 17 82 ∧ signedGuardCheck 160 71 302 resFam17_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 83` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_83_check :
    resFam17_83 = resFamRow 17 83 ∧ signedGuardCheck 160 71 302 resFam17_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 84` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_84_check :
    resFam17_84 = resFamRow 17 84 ∧ signedGuardCheck 160 71 302 resFam17_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 85` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_85_check :
    resFam17_85 = resFamRow 17 85 ∧ signedGuardCheck 160 71 302 resFam17_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 86` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_86_check :
    resFam17_86 = resFamRow 17 86 ∧ signedGuardCheck 160 71 302 resFam17_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 87` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_87_check :
    resFam17_87 = resFamRow 17 87 ∧ signedGuardCheck 160 71 302 resFam17_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 88` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_88_check :
    resFam17_88 = resFamRow 17 88 ∧ signedGuardCheck 160 71 302 resFam17_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 89` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_89_check :
    resFam17_89 = resFamRow 17 89 ∧ signedGuardCheck 160 71 302 resFam17_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 90` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_90_check :
    resFam17_90 = resFamRow 17 90 ∧ signedGuardCheck 160 71 302 resFam17_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 91` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_91_check :
    resFam17_91 = resFamRow 17 91 ∧ signedGuardCheck 160 71 302 resFam17_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 92` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_92_check :
    resFam17_92 = resFamRow 17 92 ∧ signedGuardCheck 160 71 302 resFam17_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 93` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_93_check :
    resFam17_93 = resFamRow 17 93 ∧ signedGuardCheck 160 71 302 resFam17_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 94` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_94_check :
    resFam17_94 = resFamRow 17 94 ∧ signedGuardCheck 160 71 302 resFam17_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 95` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_95_check :
    resFam17_95 = resFamRow 17 95 ∧ signedGuardCheck 160 71 302 resFam17_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 96` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_96_check :
    resFam17_96 = resFamRow 17 96 ∧ signedGuardCheck 160 71 302 resFam17_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 97` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_97_check :
    resFam17_97 = resFamRow 17 97 ∧ signedGuardCheck 160 71 302 resFam17_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 98` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_98_check :
    resFam17_98 = resFamRow 17 98 ∧ signedGuardCheck 160 71 302 resFam17_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 99` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam17_99_check :
    resFam17_99 = resFamRow 17 99 ∧ signedGuardCheck 160 71 302 resFam17_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 100` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_100_check :
    resFam17_100 = resFamRow 17 100 ∧ signedGuardCheck 160 71 302 resFam17_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 101` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_101_check :
    resFam17_101 = resFamRow 17 101 ∧ signedGuardCheck 160 71 302 resFam17_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 102` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_102_check :
    resFam17_102 = resFamRow 17 102 ∧ signedGuardCheck 160 71 302 resFam17_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 103` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_103_check :
    resFam17_103 = resFamRow 17 103 ∧ signedGuardCheck 160 71 302 resFam17_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 104` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_104_check :
    resFam17_104 = resFamRow 17 104 ∧ signedGuardCheck 160 71 302 resFam17_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 105` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_105_check :
    resFam17_105 = resFamRow 17 105 ∧ signedGuardCheck 160 71 302 resFam17_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 106` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_106_check :
    resFam17_106 = resFamRow 17 106 ∧ signedGuardCheck 160 71 302 resFam17_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 107` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_107_check :
    resFam17_107 = resFamRow 17 107 ∧ signedGuardCheck 160 71 302 resFam17_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 108` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_108_check :
    resFam17_108 = resFamRow 17 108 ∧ signedGuardCheck 160 71 302 resFam17_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 109` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_109_check :
    resFam17_109 = resFamRow 17 109 ∧ signedGuardCheck 160 71 302 resFam17_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 110` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_110_check :
    resFam17_110 = resFamRow 17 110 ∧ signedGuardCheck 160 71 302 resFam17_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 111` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_111_check :
    resFam17_111 = resFamRow 17 111 ∧ signedGuardCheck 160 71 302 resFam17_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 112` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_112_check :
    resFam17_112 = resFamRow 17 112 ∧ signedGuardCheck 160 71 302 resFam17_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 113` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_113_check :
    resFam17_113 = resFamRow 17 113 ∧ signedGuardCheck 160 71 302 resFam17_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 114` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_114_check :
    resFam17_114 = resFamRow 17 114 ∧ signedGuardCheck 160 71 302 resFam17_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 115` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_115_check :
    resFam17_115 = resFamRow 17 115 ∧ signedGuardCheck 160 71 302 resFam17_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 116` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_116_check :
    resFam17_116 = resFamRow 17 116 ∧ signedGuardCheck 160 71 302 resFam17_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 117` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_117_check :
    resFam17_117 = resFamRow 17 117 ∧ signedGuardCheck 160 71 302 resFam17_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 118` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_118_check :
    resFam17_118 = resFamRow 17 118 ∧ signedGuardCheck 160 71 302 resFam17_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 119` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_119_check :
    resFam17_119 = resFamRow 17 119 ∧ signedGuardCheck 160 71 302 resFam17_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 120` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_120_check :
    resFam17_120 = resFamRow 17 120 ∧ signedGuardCheck 160 71 302 resFam17_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 121` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_121_check :
    resFam17_121 = resFamRow 17 121 ∧ signedGuardCheck 160 71 302 resFam17_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 122` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_122_check :
    resFam17_122 = resFamRow 17 122 ∧ signedGuardCheck 160 71 302 resFam17_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 123` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_123_check :
    resFam17_123 = resFamRow 17 123 ∧ signedGuardCheck 160 71 302 resFam17_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 124` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_124_check :
    resFam17_124 = resFamRow 17 124 ∧ signedGuardCheck 160 71 302 resFam17_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 125` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_125_check :
    resFam17_125 = resFamRow 17 125 ∧ signedGuardCheck 160 71 302 resFam17_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 126` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_126_check :
    resFam17_126 = resFamRow 17 126 ∧ signedGuardCheck 160 71 302 resFam17_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 127` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_127_check :
    resFam17_127 = resFamRow 17 127 ∧ signedGuardCheck 160 71 302 resFam17_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 128` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_128_check :
    resFam17_128 = resFamRow 17 128 ∧ signedGuardCheck 160 71 302 resFam17_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 129` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_129_check :
    resFam17_129 = resFamRow 17 129 ∧ signedGuardCheck 160 71 302 resFam17_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 130` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_130_check :
    resFam17_130 = resFamRow 17 130 ∧ signedGuardCheck 160 71 302 resFam17_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 131` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_131_check :
    resFam17_131 = resFamRow 17 131 ∧ signedGuardCheck 160 71 302 resFam17_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 132` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_132_check :
    resFam17_132 = resFamRow 17 132 ∧ signedGuardCheck 160 71 302 resFam17_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 133` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_133_check :
    resFam17_133 = resFamRow 17 133 ∧ signedGuardCheck 160 71 302 resFam17_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 134` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_134_check :
    resFam17_134 = resFamRow 17 134 ∧ signedGuardCheck 160 71 302 resFam17_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 135` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_135_check :
    resFam17_135 = resFamRow 17 135 ∧ signedGuardCheck 160 71 302 resFam17_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 136` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_136_check :
    resFam17_136 = resFamRow 17 136 ∧ signedGuardCheck 160 71 302 resFam17_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 137` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_137_check :
    resFam17_137 = resFamRow 17 137 ∧ signedGuardCheck 160 71 302 resFam17_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 138` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_138_check :
    resFam17_138 = resFamRow 17 138 ∧ signedGuardCheck 160 71 302 resFam17_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 139` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_139_check :
    resFam17_139 = resFamRow 17 139 ∧ signedGuardCheck 160 71 302 resFam17_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 140` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_140_check :
    resFam17_140 = resFamRow 17 140 ∧ signedGuardCheck 160 71 302 resFam17_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 141` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_141_check :
    resFam17_141 = resFamRow 17 141 ∧ signedGuardCheck 160 71 302 resFam17_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 142` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_142_check :
    resFam17_142 = resFamRow 17 142 ∧ signedGuardCheck 160 71 302 resFam17_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 143` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_143_check :
    resFam17_143 = resFamRow 17 143 ∧ signedGuardCheck 160 71 302 resFam17_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 144` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_144_check :
    resFam17_144 = resFamRow 17 144 ∧ signedGuardCheck 160 71 302 resFam17_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 145` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_145_check :
    resFam17_145 = resFamRow 17 145 ∧ signedGuardCheck 160 71 302 resFam17_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 146` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_146_check :
    resFam17_146 = resFamRow 17 146 ∧ signedGuardCheck 160 71 302 resFam17_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 147` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_147_check :
    resFam17_147 = resFamRow 17 147 ∧ signedGuardCheck 160 71 302 resFam17_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 148` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_148_check :
    resFam17_148 = resFamRow 17 148 ∧ signedGuardCheck 160 71 302 resFam17_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `17` (the profile swirl quotients) equals
`resFamRow 17 149` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam17_149_check :
    resFam17_149 = resFamRow 17 149 ∧ signedGuardCheck 160 71 302 resFam17_149 = true := by
  decide +kernel

/-- The stored sum of residual family `17` (the profile swirl quotients) equals the packed row
sum of `resFamList17`. -/
theorem resFamSum17_check : resFamSum17 = listRowSum resFamList17 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

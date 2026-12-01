/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily12
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 12, indices 75 to 149

Every stored row of family `12` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 75` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_75_check :
    resFam12_75 = resFamRow 12 75 ∧ signedGuardCheck 160 71 302 resFam12_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 76` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_76_check :
    resFam12_76 = resFamRow 12 76 ∧ signedGuardCheck 160 71 302 resFam12_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 77` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_77_check :
    resFam12_77 = resFamRow 12 77 ∧ signedGuardCheck 160 71 302 resFam12_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 78` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_78_check :
    resFam12_78 = resFamRow 12 78 ∧ signedGuardCheck 160 71 302 resFam12_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 79` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_79_check :
    resFam12_79 = resFamRow 12 79 ∧ signedGuardCheck 160 71 302 resFam12_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 80` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_80_check :
    resFam12_80 = resFamRow 12 80 ∧ signedGuardCheck 160 71 302 resFam12_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 81` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_81_check :
    resFam12_81 = resFamRow 12 81 ∧ signedGuardCheck 160 71 302 resFam12_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 82` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_82_check :
    resFam12_82 = resFamRow 12 82 ∧ signedGuardCheck 160 71 302 resFam12_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 83` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_83_check :
    resFam12_83 = resFamRow 12 83 ∧ signedGuardCheck 160 71 302 resFam12_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 84` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_84_check :
    resFam12_84 = resFamRow 12 84 ∧ signedGuardCheck 160 71 302 resFam12_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 85` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_85_check :
    resFam12_85 = resFamRow 12 85 ∧ signedGuardCheck 160 71 302 resFam12_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 86` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_86_check :
    resFam12_86 = resFamRow 12 86 ∧ signedGuardCheck 160 71 302 resFam12_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 87` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_87_check :
    resFam12_87 = resFamRow 12 87 ∧ signedGuardCheck 160 71 302 resFam12_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 88` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_88_check :
    resFam12_88 = resFamRow 12 88 ∧ signedGuardCheck 160 71 302 resFam12_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 89` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_89_check :
    resFam12_89 = resFamRow 12 89 ∧ signedGuardCheck 160 71 302 resFam12_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 90` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_90_check :
    resFam12_90 = resFamRow 12 90 ∧ signedGuardCheck 160 71 302 resFam12_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 91` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_91_check :
    resFam12_91 = resFamRow 12 91 ∧ signedGuardCheck 160 71 302 resFam12_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 92` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_92_check :
    resFam12_92 = resFamRow 12 92 ∧ signedGuardCheck 160 71 302 resFam12_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 93` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_93_check :
    resFam12_93 = resFamRow 12 93 ∧ signedGuardCheck 160 71 302 resFam12_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 94` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_94_check :
    resFam12_94 = resFamRow 12 94 ∧ signedGuardCheck 160 71 302 resFam12_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 95` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_95_check :
    resFam12_95 = resFamRow 12 95 ∧ signedGuardCheck 160 71 302 resFam12_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 96` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_96_check :
    resFam12_96 = resFamRow 12 96 ∧ signedGuardCheck 160 71 302 resFam12_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 97` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_97_check :
    resFam12_97 = resFamRow 12 97 ∧ signedGuardCheck 160 71 302 resFam12_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 98` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_98_check :
    resFam12_98 = resFamRow 12 98 ∧ signedGuardCheck 160 71 302 resFam12_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 99` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam12_99_check :
    resFam12_99 = resFamRow 12 99 ∧ signedGuardCheck 160 71 302 resFam12_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 100` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_100_check :
    resFam12_100 = resFamRow 12 100 ∧ signedGuardCheck 160 71 302 resFam12_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 101` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_101_check :
    resFam12_101 = resFamRow 12 101 ∧ signedGuardCheck 160 71 302 resFam12_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 102` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_102_check :
    resFam12_102 = resFamRow 12 102 ∧ signedGuardCheck 160 71 302 resFam12_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 103` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_103_check :
    resFam12_103 = resFamRow 12 103 ∧ signedGuardCheck 160 71 302 resFam12_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 104` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_104_check :
    resFam12_104 = resFamRow 12 104 ∧ signedGuardCheck 160 71 302 resFam12_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 105` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_105_check :
    resFam12_105 = resFamRow 12 105 ∧ signedGuardCheck 160 71 302 resFam12_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 106` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_106_check :
    resFam12_106 = resFamRow 12 106 ∧ signedGuardCheck 160 71 302 resFam12_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 107` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_107_check :
    resFam12_107 = resFamRow 12 107 ∧ signedGuardCheck 160 71 302 resFam12_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 108` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_108_check :
    resFam12_108 = resFamRow 12 108 ∧ signedGuardCheck 160 71 302 resFam12_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 109` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_109_check :
    resFam12_109 = resFamRow 12 109 ∧ signedGuardCheck 160 71 302 resFam12_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 110` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_110_check :
    resFam12_110 = resFamRow 12 110 ∧ signedGuardCheck 160 71 302 resFam12_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 111` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_111_check :
    resFam12_111 = resFamRow 12 111 ∧ signedGuardCheck 160 71 302 resFam12_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 112` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_112_check :
    resFam12_112 = resFamRow 12 112 ∧ signedGuardCheck 160 71 302 resFam12_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 113` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_113_check :
    resFam12_113 = resFamRow 12 113 ∧ signedGuardCheck 160 71 302 resFam12_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 114` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_114_check :
    resFam12_114 = resFamRow 12 114 ∧ signedGuardCheck 160 71 302 resFam12_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 115` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_115_check :
    resFam12_115 = resFamRow 12 115 ∧ signedGuardCheck 160 71 302 resFam12_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 116` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_116_check :
    resFam12_116 = resFamRow 12 116 ∧ signedGuardCheck 160 71 302 resFam12_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 117` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_117_check :
    resFam12_117 = resFamRow 12 117 ∧ signedGuardCheck 160 71 302 resFam12_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 118` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_118_check :
    resFam12_118 = resFamRow 12 118 ∧ signedGuardCheck 160 71 302 resFam12_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 119` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_119_check :
    resFam12_119 = resFamRow 12 119 ∧ signedGuardCheck 160 71 302 resFam12_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 120` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_120_check :
    resFam12_120 = resFamRow 12 120 ∧ signedGuardCheck 160 71 302 resFam12_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 121` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_121_check :
    resFam12_121 = resFamRow 12 121 ∧ signedGuardCheck 160 71 302 resFam12_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 122` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_122_check :
    resFam12_122 = resFamRow 12 122 ∧ signedGuardCheck 160 71 302 resFam12_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 123` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_123_check :
    resFam12_123 = resFamRow 12 123 ∧ signedGuardCheck 160 71 302 resFam12_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 124` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_124_check :
    resFam12_124 = resFamRow 12 124 ∧ signedGuardCheck 160 71 302 resFam12_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 125` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_125_check :
    resFam12_125 = resFamRow 12 125 ∧ signedGuardCheck 160 71 302 resFam12_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 126` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_126_check :
    resFam12_126 = resFamRow 12 126 ∧ signedGuardCheck 160 71 302 resFam12_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 127` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_127_check :
    resFam12_127 = resFamRow 12 127 ∧ signedGuardCheck 160 71 302 resFam12_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 128` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_128_check :
    resFam12_128 = resFamRow 12 128 ∧ signedGuardCheck 160 71 302 resFam12_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 129` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_129_check :
    resFam12_129 = resFamRow 12 129 ∧ signedGuardCheck 160 71 302 resFam12_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 130` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_130_check :
    resFam12_130 = resFamRow 12 130 ∧ signedGuardCheck 160 71 302 resFam12_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 131` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_131_check :
    resFam12_131 = resFamRow 12 131 ∧ signedGuardCheck 160 71 302 resFam12_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 132` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_132_check :
    resFam12_132 = resFamRow 12 132 ∧ signedGuardCheck 160 71 302 resFam12_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 133` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_133_check :
    resFam12_133 = resFamRow 12 133 ∧ signedGuardCheck 160 71 302 resFam12_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 134` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_134_check :
    resFam12_134 = resFamRow 12 134 ∧ signedGuardCheck 160 71 302 resFam12_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 135` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_135_check :
    resFam12_135 = resFamRow 12 135 ∧ signedGuardCheck 160 71 302 resFam12_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 136` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_136_check :
    resFam12_136 = resFamRow 12 136 ∧ signedGuardCheck 160 71 302 resFam12_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 137` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_137_check :
    resFam12_137 = resFamRow 12 137 ∧ signedGuardCheck 160 71 302 resFam12_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 138` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_138_check :
    resFam12_138 = resFamRow 12 138 ∧ signedGuardCheck 160 71 302 resFam12_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 139` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_139_check :
    resFam12_139 = resFamRow 12 139 ∧ signedGuardCheck 160 71 302 resFam12_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 140` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_140_check :
    resFam12_140 = resFamRow 12 140 ∧ signedGuardCheck 160 71 302 resFam12_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 141` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_141_check :
    resFam12_141 = resFamRow 12 141 ∧ signedGuardCheck 160 71 302 resFam12_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 142` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_142_check :
    resFam12_142 = resFamRow 12 142 ∧ signedGuardCheck 160 71 302 resFam12_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 143` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_143_check :
    resFam12_143 = resFamRow 12 143 ∧ signedGuardCheck 160 71 302 resFam12_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 144` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_144_check :
    resFam12_144 = resFamRow 12 144 ∧ signedGuardCheck 160 71 302 resFam12_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 145` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_145_check :
    resFam12_145 = resFamRow 12 145 ∧ signedGuardCheck 160 71 302 resFam12_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 146` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_146_check :
    resFam12_146 = resFamRow 12 146 ∧ signedGuardCheck 160 71 302 resFam12_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 147` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_147_check :
    resFam12_147 = resFamRow 12 147 ∧ signedGuardCheck 160 71 302 resFam12_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 148` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_148_check :
    resFam12_148 = resFamRow 12 148 ∧ signedGuardCheck 160 71 302 resFam12_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `12` (the profile scalar derivative rows) equals
`resFamRow 12 149` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam12_149_check :
    resFam12_149 = resFamRow 12 149 ∧ signedGuardCheck 160 71 302 resFam12_149 = true := by
  decide +kernel

/-- The stored sum of residual family `12` (the profile scalar derivative rows) equals the packed
row sum of `resFamList12`. -/
theorem resFamSum12_check : resFamSum12 = listRowSum resFamList12 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

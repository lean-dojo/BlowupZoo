/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily15
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 15, indices 75 to 149

Every stored row of family `15` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 75` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_75_check :
    resFam15_75 = resFamRow 15 75 ∧ signedGuardCheck 160 71 301 resFam15_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 76` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_76_check :
    resFam15_76 = resFamRow 15 76 ∧ signedGuardCheck 160 71 301 resFam15_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 77` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_77_check :
    resFam15_77 = resFamRow 15 77 ∧ signedGuardCheck 160 71 301 resFam15_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 78` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_78_check :
    resFam15_78 = resFamRow 15 78 ∧ signedGuardCheck 160 71 301 resFam15_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 79` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_79_check :
    resFam15_79 = resFamRow 15 79 ∧ signedGuardCheck 160 71 301 resFam15_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 80` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_80_check :
    resFam15_80 = resFamRow 15 80 ∧ signedGuardCheck 160 71 301 resFam15_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 81` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_81_check :
    resFam15_81 = resFamRow 15 81 ∧ signedGuardCheck 160 71 301 resFam15_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 82` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_82_check :
    resFam15_82 = resFamRow 15 82 ∧ signedGuardCheck 160 71 301 resFam15_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 83` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_83_check :
    resFam15_83 = resFamRow 15 83 ∧ signedGuardCheck 160 71 301 resFam15_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 84` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_84_check :
    resFam15_84 = resFamRow 15 84 ∧ signedGuardCheck 160 71 301 resFam15_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 85` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_85_check :
    resFam15_85 = resFamRow 15 85 ∧ signedGuardCheck 160 71 301 resFam15_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 86` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_86_check :
    resFam15_86 = resFamRow 15 86 ∧ signedGuardCheck 160 71 301 resFam15_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 87` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_87_check :
    resFam15_87 = resFamRow 15 87 ∧ signedGuardCheck 160 71 301 resFam15_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 88` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_88_check :
    resFam15_88 = resFamRow 15 88 ∧ signedGuardCheck 160 71 301 resFam15_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 89` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_89_check :
    resFam15_89 = resFamRow 15 89 ∧ signedGuardCheck 160 71 301 resFam15_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 90` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_90_check :
    resFam15_90 = resFamRow 15 90 ∧ signedGuardCheck 160 71 301 resFam15_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 91` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_91_check :
    resFam15_91 = resFamRow 15 91 ∧ signedGuardCheck 160 71 301 resFam15_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 92` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_92_check :
    resFam15_92 = resFamRow 15 92 ∧ signedGuardCheck 160 71 301 resFam15_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 93` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_93_check :
    resFam15_93 = resFamRow 15 93 ∧ signedGuardCheck 160 71 301 resFam15_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 94` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_94_check :
    resFam15_94 = resFamRow 15 94 ∧ signedGuardCheck 160 71 301 resFam15_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 95` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_95_check :
    resFam15_95 = resFamRow 15 95 ∧ signedGuardCheck 160 71 301 resFam15_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 96` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_96_check :
    resFam15_96 = resFamRow 15 96 ∧ signedGuardCheck 160 71 301 resFam15_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 97` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_97_check :
    resFam15_97 = resFamRow 15 97 ∧ signedGuardCheck 160 71 301 resFam15_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 98` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_98_check :
    resFam15_98 = resFamRow 15 98 ∧ signedGuardCheck 160 71 301 resFam15_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 99` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam15_99_check :
    resFam15_99 = resFamRow 15 99 ∧ signedGuardCheck 160 71 301 resFam15_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 100` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_100_check :
    resFam15_100 = resFamRow 15 100 ∧ signedGuardCheck 160 71 301 resFam15_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 101` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_101_check :
    resFam15_101 = resFamRow 15 101 ∧ signedGuardCheck 160 71 301 resFam15_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 102` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_102_check :
    resFam15_102 = resFamRow 15 102 ∧ signedGuardCheck 160 71 301 resFam15_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 103` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_103_check :
    resFam15_103 = resFamRow 15 103 ∧ signedGuardCheck 160 71 301 resFam15_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 104` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_104_check :
    resFam15_104 = resFamRow 15 104 ∧ signedGuardCheck 160 71 301 resFam15_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 105` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_105_check :
    resFam15_105 = resFamRow 15 105 ∧ signedGuardCheck 160 71 301 resFam15_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 106` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_106_check :
    resFam15_106 = resFamRow 15 106 ∧ signedGuardCheck 160 71 301 resFam15_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 107` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_107_check :
    resFam15_107 = resFamRow 15 107 ∧ signedGuardCheck 160 71 301 resFam15_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 108` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_108_check :
    resFam15_108 = resFamRow 15 108 ∧ signedGuardCheck 160 71 301 resFam15_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 109` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_109_check :
    resFam15_109 = resFamRow 15 109 ∧ signedGuardCheck 160 71 301 resFam15_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 110` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_110_check :
    resFam15_110 = resFamRow 15 110 ∧ signedGuardCheck 160 71 301 resFam15_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 111` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_111_check :
    resFam15_111 = resFamRow 15 111 ∧ signedGuardCheck 160 71 301 resFam15_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 112` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_112_check :
    resFam15_112 = resFamRow 15 112 ∧ signedGuardCheck 160 71 301 resFam15_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 113` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_113_check :
    resFam15_113 = resFamRow 15 113 ∧ signedGuardCheck 160 71 301 resFam15_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 114` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_114_check :
    resFam15_114 = resFamRow 15 114 ∧ signedGuardCheck 160 71 301 resFam15_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 115` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_115_check :
    resFam15_115 = resFamRow 15 115 ∧ signedGuardCheck 160 71 301 resFam15_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 116` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_116_check :
    resFam15_116 = resFamRow 15 116 ∧ signedGuardCheck 160 71 301 resFam15_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 117` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_117_check :
    resFam15_117 = resFamRow 15 117 ∧ signedGuardCheck 160 71 301 resFam15_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 118` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_118_check :
    resFam15_118 = resFamRow 15 118 ∧ signedGuardCheck 160 71 301 resFam15_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 119` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_119_check :
    resFam15_119 = resFamRow 15 119 ∧ signedGuardCheck 160 71 301 resFam15_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 120` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_120_check :
    resFam15_120 = resFamRow 15 120 ∧ signedGuardCheck 160 71 301 resFam15_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 121` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_121_check :
    resFam15_121 = resFamRow 15 121 ∧ signedGuardCheck 160 71 301 resFam15_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 122` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_122_check :
    resFam15_122 = resFamRow 15 122 ∧ signedGuardCheck 160 71 301 resFam15_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 123` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_123_check :
    resFam15_123 = resFamRow 15 123 ∧ signedGuardCheck 160 71 301 resFam15_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 124` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_124_check :
    resFam15_124 = resFamRow 15 124 ∧ signedGuardCheck 160 71 301 resFam15_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 125` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_125_check :
    resFam15_125 = resFamRow 15 125 ∧ signedGuardCheck 160 71 301 resFam15_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 126` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_126_check :
    resFam15_126 = resFamRow 15 126 ∧ signedGuardCheck 160 71 301 resFam15_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 127` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_127_check :
    resFam15_127 = resFamRow 15 127 ∧ signedGuardCheck 160 71 301 resFam15_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 128` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_128_check :
    resFam15_128 = resFamRow 15 128 ∧ signedGuardCheck 160 71 301 resFam15_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 129` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_129_check :
    resFam15_129 = resFamRow 15 129 ∧ signedGuardCheck 160 71 301 resFam15_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 130` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_130_check :
    resFam15_130 = resFamRow 15 130 ∧ signedGuardCheck 160 71 301 resFam15_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 131` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_131_check :
    resFam15_131 = resFamRow 15 131 ∧ signedGuardCheck 160 71 301 resFam15_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 132` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_132_check :
    resFam15_132 = resFamRow 15 132 ∧ signedGuardCheck 160 71 301 resFam15_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 133` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_133_check :
    resFam15_133 = resFamRow 15 133 ∧ signedGuardCheck 160 71 301 resFam15_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 134` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_134_check :
    resFam15_134 = resFamRow 15 134 ∧ signedGuardCheck 160 71 301 resFam15_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 135` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_135_check :
    resFam15_135 = resFamRow 15 135 ∧ signedGuardCheck 160 71 301 resFam15_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 136` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_136_check :
    resFam15_136 = resFamRow 15 136 ∧ signedGuardCheck 160 71 301 resFam15_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 137` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_137_check :
    resFam15_137 = resFamRow 15 137 ∧ signedGuardCheck 160 71 301 resFam15_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 138` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_138_check :
    resFam15_138 = resFamRow 15 138 ∧ signedGuardCheck 160 71 301 resFam15_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 139` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_139_check :
    resFam15_139 = resFamRow 15 139 ∧ signedGuardCheck 160 71 301 resFam15_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 140` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_140_check :
    resFam15_140 = resFamRow 15 140 ∧ signedGuardCheck 160 71 301 resFam15_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 141` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_141_check :
    resFam15_141 = resFamRow 15 141 ∧ signedGuardCheck 160 71 301 resFam15_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 142` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_142_check :
    resFam15_142 = resFamRow 15 142 ∧ signedGuardCheck 160 71 301 resFam15_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 143` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_143_check :
    resFam15_143 = resFamRow 15 143 ∧ signedGuardCheck 160 71 301 resFam15_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 144` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_144_check :
    resFam15_144 = resFamRow 15 144 ∧ signedGuardCheck 160 71 301 resFam15_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 145` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_145_check :
    resFam15_145 = resFamRow 15 145 ∧ signedGuardCheck 160 71 301 resFam15_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 146` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_146_check :
    resFam15_146 = resFamRow 15 146 ∧ signedGuardCheck 160 71 301 resFam15_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 147` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_147_check :
    resFam15_147 = resFamRow 15 147 ∧ signedGuardCheck 160 71 301 resFam15_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 148` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_148_check :
    resFam15_148 = resFamRow 15 148 ∧ signedGuardCheck 160 71 301 resFam15_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `15` (the profile swirl rows) equals
`resFamRow 15 149` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam15_149_check :
    resFam15_149 = resFamRow 15 149 ∧ signedGuardCheck 160 71 301 resFam15_149 = true := by
  decide +kernel

/-- The stored sum of residual family `15` (the profile swirl rows) equals the packed row sum of
`resFamList15`. -/
theorem resFamSum15_check : resFamSum15 = listRowSum resFamList15 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

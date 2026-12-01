/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily6
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 6, indices 75 to 149

Every stored row of family `6` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `6` (the swirl quotients) equals `resFamRow 6 75`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_75_check :
    resFam6_75 = resFamRow 6 75 ∧ signedGuardCheck 160 71 301 resFam6_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `6` (the swirl quotients) equals `resFamRow 6 76`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_76_check :
    resFam6_76 = resFamRow 6 76 ∧ signedGuardCheck 160 71 301 resFam6_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `6` (the swirl quotients) equals `resFamRow 6 77`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_77_check :
    resFam6_77 = resFamRow 6 77 ∧ signedGuardCheck 160 71 301 resFam6_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `6` (the swirl quotients) equals `resFamRow 6 78`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_78_check :
    resFam6_78 = resFamRow 6 78 ∧ signedGuardCheck 160 71 301 resFam6_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `6` (the swirl quotients) equals `resFamRow 6 79`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_79_check :
    resFam6_79 = resFamRow 6 79 ∧ signedGuardCheck 160 71 301 resFam6_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `6` (the swirl quotients) equals `resFamRow 6 80`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_80_check :
    resFam6_80 = resFamRow 6 80 ∧ signedGuardCheck 160 71 301 resFam6_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `6` (the swirl quotients) equals `resFamRow 6 81`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_81_check :
    resFam6_81 = resFamRow 6 81 ∧ signedGuardCheck 160 71 301 resFam6_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `6` (the swirl quotients) equals `resFamRow 6 82`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_82_check :
    resFam6_82 = resFamRow 6 82 ∧ signedGuardCheck 160 71 301 resFam6_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `6` (the swirl quotients) equals `resFamRow 6 83`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_83_check :
    resFam6_83 = resFamRow 6 83 ∧ signedGuardCheck 160 71 301 resFam6_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `6` (the swirl quotients) equals `resFamRow 6 84`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_84_check :
    resFam6_84 = resFamRow 6 84 ∧ signedGuardCheck 160 71 301 resFam6_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `6` (the swirl quotients) equals `resFamRow 6 85`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_85_check :
    resFam6_85 = resFamRow 6 85 ∧ signedGuardCheck 160 71 301 resFam6_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `6` (the swirl quotients) equals `resFamRow 6 86`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_86_check :
    resFam6_86 = resFamRow 6 86 ∧ signedGuardCheck 160 71 301 resFam6_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `6` (the swirl quotients) equals `resFamRow 6 87`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_87_check :
    resFam6_87 = resFamRow 6 87 ∧ signedGuardCheck 160 71 301 resFam6_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `6` (the swirl quotients) equals `resFamRow 6 88`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_88_check :
    resFam6_88 = resFamRow 6 88 ∧ signedGuardCheck 160 71 301 resFam6_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `6` (the swirl quotients) equals `resFamRow 6 89`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_89_check :
    resFam6_89 = resFamRow 6 89 ∧ signedGuardCheck 160 71 301 resFam6_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `6` (the swirl quotients) equals `resFamRow 6 90`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_90_check :
    resFam6_90 = resFamRow 6 90 ∧ signedGuardCheck 160 71 301 resFam6_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `6` (the swirl quotients) equals `resFamRow 6 91`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_91_check :
    resFam6_91 = resFamRow 6 91 ∧ signedGuardCheck 160 71 301 resFam6_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `6` (the swirl quotients) equals `resFamRow 6 92`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_92_check :
    resFam6_92 = resFamRow 6 92 ∧ signedGuardCheck 160 71 301 resFam6_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `6` (the swirl quotients) equals `resFamRow 6 93`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_93_check :
    resFam6_93 = resFamRow 6 93 ∧ signedGuardCheck 160 71 301 resFam6_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `6` (the swirl quotients) equals `resFamRow 6 94`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_94_check :
    resFam6_94 = resFamRow 6 94 ∧ signedGuardCheck 160 71 301 resFam6_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `6` (the swirl quotients) equals `resFamRow 6 95`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_95_check :
    resFam6_95 = resFamRow 6 95 ∧ signedGuardCheck 160 71 301 resFam6_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `6` (the swirl quotients) equals `resFamRow 6 96`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_96_check :
    resFam6_96 = resFamRow 6 96 ∧ signedGuardCheck 160 71 301 resFam6_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `6` (the swirl quotients) equals `resFamRow 6 97`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_97_check :
    resFam6_97 = resFamRow 6 97 ∧ signedGuardCheck 160 71 301 resFam6_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `6` (the swirl quotients) equals `resFamRow 6 98`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_98_check :
    resFam6_98 = resFamRow 6 98 ∧ signedGuardCheck 160 71 301 resFam6_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `6` (the swirl quotients) equals `resFamRow 6 99`
and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam6_99_check :
    resFam6_99 = resFamRow 6 99 ∧ signedGuardCheck 160 71 301 resFam6_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `6` (the swirl quotients) equals
`resFamRow 6 100` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_100_check :
    resFam6_100 = resFamRow 6 100 ∧ signedGuardCheck 160 71 301 resFam6_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `6` (the swirl quotients) equals
`resFamRow 6 101` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_101_check :
    resFam6_101 = resFamRow 6 101 ∧ signedGuardCheck 160 71 301 resFam6_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `6` (the swirl quotients) equals
`resFamRow 6 102` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_102_check :
    resFam6_102 = resFamRow 6 102 ∧ signedGuardCheck 160 71 301 resFam6_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `6` (the swirl quotients) equals
`resFamRow 6 103` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_103_check :
    resFam6_103 = resFamRow 6 103 ∧ signedGuardCheck 160 71 301 resFam6_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `6` (the swirl quotients) equals
`resFamRow 6 104` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_104_check :
    resFam6_104 = resFamRow 6 104 ∧ signedGuardCheck 160 71 301 resFam6_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `6` (the swirl quotients) equals
`resFamRow 6 105` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_105_check :
    resFam6_105 = resFamRow 6 105 ∧ signedGuardCheck 160 71 301 resFam6_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `6` (the swirl quotients) equals
`resFamRow 6 106` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_106_check :
    resFam6_106 = resFamRow 6 106 ∧ signedGuardCheck 160 71 301 resFam6_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `6` (the swirl quotients) equals
`resFamRow 6 107` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_107_check :
    resFam6_107 = resFamRow 6 107 ∧ signedGuardCheck 160 71 301 resFam6_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `6` (the swirl quotients) equals
`resFamRow 6 108` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_108_check :
    resFam6_108 = resFamRow 6 108 ∧ signedGuardCheck 160 71 301 resFam6_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `6` (the swirl quotients) equals
`resFamRow 6 109` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_109_check :
    resFam6_109 = resFamRow 6 109 ∧ signedGuardCheck 160 71 301 resFam6_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `6` (the swirl quotients) equals
`resFamRow 6 110` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_110_check :
    resFam6_110 = resFamRow 6 110 ∧ signedGuardCheck 160 71 301 resFam6_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `6` (the swirl quotients) equals
`resFamRow 6 111` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_111_check :
    resFam6_111 = resFamRow 6 111 ∧ signedGuardCheck 160 71 301 resFam6_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `6` (the swirl quotients) equals
`resFamRow 6 112` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_112_check :
    resFam6_112 = resFamRow 6 112 ∧ signedGuardCheck 160 71 301 resFam6_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `6` (the swirl quotients) equals
`resFamRow 6 113` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_113_check :
    resFam6_113 = resFamRow 6 113 ∧ signedGuardCheck 160 71 301 resFam6_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `6` (the swirl quotients) equals
`resFamRow 6 114` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_114_check :
    resFam6_114 = resFamRow 6 114 ∧ signedGuardCheck 160 71 301 resFam6_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `6` (the swirl quotients) equals
`resFamRow 6 115` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_115_check :
    resFam6_115 = resFamRow 6 115 ∧ signedGuardCheck 160 71 301 resFam6_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `6` (the swirl quotients) equals
`resFamRow 6 116` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_116_check :
    resFam6_116 = resFamRow 6 116 ∧ signedGuardCheck 160 71 301 resFam6_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `6` (the swirl quotients) equals
`resFamRow 6 117` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_117_check :
    resFam6_117 = resFamRow 6 117 ∧ signedGuardCheck 160 71 301 resFam6_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `6` (the swirl quotients) equals
`resFamRow 6 118` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_118_check :
    resFam6_118 = resFamRow 6 118 ∧ signedGuardCheck 160 71 301 resFam6_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `6` (the swirl quotients) equals
`resFamRow 6 119` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_119_check :
    resFam6_119 = resFamRow 6 119 ∧ signedGuardCheck 160 71 301 resFam6_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `6` (the swirl quotients) equals
`resFamRow 6 120` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_120_check :
    resFam6_120 = resFamRow 6 120 ∧ signedGuardCheck 160 71 301 resFam6_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `6` (the swirl quotients) equals
`resFamRow 6 121` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_121_check :
    resFam6_121 = resFamRow 6 121 ∧ signedGuardCheck 160 71 301 resFam6_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `6` (the swirl quotients) equals
`resFamRow 6 122` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_122_check :
    resFam6_122 = resFamRow 6 122 ∧ signedGuardCheck 160 71 301 resFam6_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `6` (the swirl quotients) equals
`resFamRow 6 123` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_123_check :
    resFam6_123 = resFamRow 6 123 ∧ signedGuardCheck 160 71 301 resFam6_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `6` (the swirl quotients) equals
`resFamRow 6 124` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_124_check :
    resFam6_124 = resFamRow 6 124 ∧ signedGuardCheck 160 71 301 resFam6_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `6` (the swirl quotients) equals
`resFamRow 6 125` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_125_check :
    resFam6_125 = resFamRow 6 125 ∧ signedGuardCheck 160 71 301 resFam6_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `6` (the swirl quotients) equals
`resFamRow 6 126` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_126_check :
    resFam6_126 = resFamRow 6 126 ∧ signedGuardCheck 160 71 301 resFam6_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `6` (the swirl quotients) equals
`resFamRow 6 127` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_127_check :
    resFam6_127 = resFamRow 6 127 ∧ signedGuardCheck 160 71 301 resFam6_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `6` (the swirl quotients) equals
`resFamRow 6 128` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_128_check :
    resFam6_128 = resFamRow 6 128 ∧ signedGuardCheck 160 71 301 resFam6_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `6` (the swirl quotients) equals
`resFamRow 6 129` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_129_check :
    resFam6_129 = resFamRow 6 129 ∧ signedGuardCheck 160 71 301 resFam6_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `6` (the swirl quotients) equals
`resFamRow 6 130` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_130_check :
    resFam6_130 = resFamRow 6 130 ∧ signedGuardCheck 160 71 301 resFam6_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `6` (the swirl quotients) equals
`resFamRow 6 131` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_131_check :
    resFam6_131 = resFamRow 6 131 ∧ signedGuardCheck 160 71 301 resFam6_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `6` (the swirl quotients) equals
`resFamRow 6 132` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_132_check :
    resFam6_132 = resFamRow 6 132 ∧ signedGuardCheck 160 71 301 resFam6_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `6` (the swirl quotients) equals
`resFamRow 6 133` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_133_check :
    resFam6_133 = resFamRow 6 133 ∧ signedGuardCheck 160 71 301 resFam6_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `6` (the swirl quotients) equals
`resFamRow 6 134` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_134_check :
    resFam6_134 = resFamRow 6 134 ∧ signedGuardCheck 160 71 301 resFam6_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `6` (the swirl quotients) equals
`resFamRow 6 135` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_135_check :
    resFam6_135 = resFamRow 6 135 ∧ signedGuardCheck 160 71 301 resFam6_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `6` (the swirl quotients) equals
`resFamRow 6 136` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_136_check :
    resFam6_136 = resFamRow 6 136 ∧ signedGuardCheck 160 71 301 resFam6_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `6` (the swirl quotients) equals
`resFamRow 6 137` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_137_check :
    resFam6_137 = resFamRow 6 137 ∧ signedGuardCheck 160 71 301 resFam6_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `6` (the swirl quotients) equals
`resFamRow 6 138` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_138_check :
    resFam6_138 = resFamRow 6 138 ∧ signedGuardCheck 160 71 301 resFam6_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `6` (the swirl quotients) equals
`resFamRow 6 139` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_139_check :
    resFam6_139 = resFamRow 6 139 ∧ signedGuardCheck 160 71 301 resFam6_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `6` (the swirl quotients) equals
`resFamRow 6 140` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_140_check :
    resFam6_140 = resFamRow 6 140 ∧ signedGuardCheck 160 71 301 resFam6_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `6` (the swirl quotients) equals
`resFamRow 6 141` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_141_check :
    resFam6_141 = resFamRow 6 141 ∧ signedGuardCheck 160 71 301 resFam6_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `6` (the swirl quotients) equals
`resFamRow 6 142` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_142_check :
    resFam6_142 = resFamRow 6 142 ∧ signedGuardCheck 160 71 301 resFam6_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `6` (the swirl quotients) equals
`resFamRow 6 143` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_143_check :
    resFam6_143 = resFamRow 6 143 ∧ signedGuardCheck 160 71 301 resFam6_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `6` (the swirl quotients) equals
`resFamRow 6 144` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_144_check :
    resFam6_144 = resFamRow 6 144 ∧ signedGuardCheck 160 71 301 resFam6_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `6` (the swirl quotients) equals
`resFamRow 6 145` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_145_check :
    resFam6_145 = resFamRow 6 145 ∧ signedGuardCheck 160 71 301 resFam6_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `6` (the swirl quotients) equals
`resFamRow 6 146` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_146_check :
    resFam6_146 = resFamRow 6 146 ∧ signedGuardCheck 160 71 301 resFam6_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `6` (the swirl quotients) equals
`resFamRow 6 147` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_147_check :
    resFam6_147 = resFamRow 6 147 ∧ signedGuardCheck 160 71 301 resFam6_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `6` (the swirl quotients) equals
`resFamRow 6 148` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_148_check :
    resFam6_148 = resFamRow 6 148 ∧ signedGuardCheck 160 71 301 resFam6_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `6` (the swirl quotients) equals
`resFamRow 6 149` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam6_149_check :
    resFam6_149 = resFamRow 6 149 ∧ signedGuardCheck 160 71 301 resFam6_149 = true := by
  decide +kernel

/-- The stored sum of residual family `6` (the swirl quotients) equals the packed row sum of
`resFamList6`. -/
theorem resFamSum6_check : resFamSum6 = listRowSum resFamList6 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

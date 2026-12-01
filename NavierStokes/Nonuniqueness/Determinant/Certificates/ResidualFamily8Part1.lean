/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily8
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 8, indices 75 to 149

Every stored row of family `8` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 75` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_75_check :
    resFam8_75 = resFamRow 8 75 ∧ signedGuardCheck 160 71 301 resFam8_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 76` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_76_check :
    resFam8_76 = resFamRow 8 76 ∧ signedGuardCheck 160 71 301 resFam8_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 77` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_77_check :
    resFam8_77 = resFamRow 8 77 ∧ signedGuardCheck 160 71 301 resFam8_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 78` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_78_check :
    resFam8_78 = resFamRow 8 78 ∧ signedGuardCheck 160 71 301 resFam8_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 79` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_79_check :
    resFam8_79 = resFamRow 8 79 ∧ signedGuardCheck 160 71 301 resFam8_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 80` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_80_check :
    resFam8_80 = resFamRow 8 80 ∧ signedGuardCheck 160 71 301 resFam8_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 81` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_81_check :
    resFam8_81 = resFamRow 8 81 ∧ signedGuardCheck 160 71 301 resFam8_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 82` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_82_check :
    resFam8_82 = resFamRow 8 82 ∧ signedGuardCheck 160 71 301 resFam8_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 83` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_83_check :
    resFam8_83 = resFamRow 8 83 ∧ signedGuardCheck 160 71 301 resFam8_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 84` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_84_check :
    resFam8_84 = resFamRow 8 84 ∧ signedGuardCheck 160 71 301 resFam8_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 85` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_85_check :
    resFam8_85 = resFamRow 8 85 ∧ signedGuardCheck 160 71 301 resFam8_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 86` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_86_check :
    resFam8_86 = resFamRow 8 86 ∧ signedGuardCheck 160 71 301 resFam8_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 87` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_87_check :
    resFam8_87 = resFamRow 8 87 ∧ signedGuardCheck 160 71 301 resFam8_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 88` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_88_check :
    resFam8_88 = resFamRow 8 88 ∧ signedGuardCheck 160 71 301 resFam8_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 89` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_89_check :
    resFam8_89 = resFamRow 8 89 ∧ signedGuardCheck 160 71 301 resFam8_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 90` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_90_check :
    resFam8_90 = resFamRow 8 90 ∧ signedGuardCheck 160 71 301 resFam8_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 91` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_91_check :
    resFam8_91 = resFamRow 8 91 ∧ signedGuardCheck 160 71 301 resFam8_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 92` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_92_check :
    resFam8_92 = resFamRow 8 92 ∧ signedGuardCheck 160 71 301 resFam8_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 93` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_93_check :
    resFam8_93 = resFamRow 8 93 ∧ signedGuardCheck 160 71 301 resFam8_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 94` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_94_check :
    resFam8_94 = resFamRow 8 94 ∧ signedGuardCheck 160 71 301 resFam8_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 95` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_95_check :
    resFam8_95 = resFamRow 8 95 ∧ signedGuardCheck 160 71 301 resFam8_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 96` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_96_check :
    resFam8_96 = resFamRow 8 96 ∧ signedGuardCheck 160 71 301 resFam8_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 97` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_97_check :
    resFam8_97 = resFamRow 8 97 ∧ signedGuardCheck 160 71 301 resFam8_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 98` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_98_check :
    resFam8_98 = resFamRow 8 98 ∧ signedGuardCheck 160 71 301 resFam8_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 99` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_99_check :
    resFam8_99 = resFamRow 8 99 ∧ signedGuardCheck 160 71 301 resFam8_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 100` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_100_check :
    resFam8_100 = resFamRow 8 100 ∧ signedGuardCheck 160 71 301 resFam8_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 101` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_101_check :
    resFam8_101 = resFamRow 8 101 ∧ signedGuardCheck 160 71 301 resFam8_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 102` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_102_check :
    resFam8_102 = resFamRow 8 102 ∧ signedGuardCheck 160 71 301 resFam8_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 103` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_103_check :
    resFam8_103 = resFamRow 8 103 ∧ signedGuardCheck 160 71 301 resFam8_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 104` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_104_check :
    resFam8_104 = resFamRow 8 104 ∧ signedGuardCheck 160 71 301 resFam8_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 105` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_105_check :
    resFam8_105 = resFamRow 8 105 ∧ signedGuardCheck 160 71 301 resFam8_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 106` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_106_check :
    resFam8_106 = resFamRow 8 106 ∧ signedGuardCheck 160 71 301 resFam8_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 107` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_107_check :
    resFam8_107 = resFamRow 8 107 ∧ signedGuardCheck 160 71 301 resFam8_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 108` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_108_check :
    resFam8_108 = resFamRow 8 108 ∧ signedGuardCheck 160 71 301 resFam8_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 109` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_109_check :
    resFam8_109 = resFamRow 8 109 ∧ signedGuardCheck 160 71 301 resFam8_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 110` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_110_check :
    resFam8_110 = resFamRow 8 110 ∧ signedGuardCheck 160 71 301 resFam8_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 111` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_111_check :
    resFam8_111 = resFamRow 8 111 ∧ signedGuardCheck 160 71 301 resFam8_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 112` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_112_check :
    resFam8_112 = resFamRow 8 112 ∧ signedGuardCheck 160 71 301 resFam8_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 113` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_113_check :
    resFam8_113 = resFamRow 8 113 ∧ signedGuardCheck 160 71 301 resFam8_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 114` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_114_check :
    resFam8_114 = resFamRow 8 114 ∧ signedGuardCheck 160 71 301 resFam8_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 115` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_115_check :
    resFam8_115 = resFamRow 8 115 ∧ signedGuardCheck 160 71 301 resFam8_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 116` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_116_check :
    resFam8_116 = resFamRow 8 116 ∧ signedGuardCheck 160 71 301 resFam8_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 117` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_117_check :
    resFam8_117 = resFamRow 8 117 ∧ signedGuardCheck 160 71 301 resFam8_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 118` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_118_check :
    resFam8_118 = resFamRow 8 118 ∧ signedGuardCheck 160 71 301 resFam8_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 119` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_119_check :
    resFam8_119 = resFamRow 8 119 ∧ signedGuardCheck 160 71 301 resFam8_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 120` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_120_check :
    resFam8_120 = resFamRow 8 120 ∧ signedGuardCheck 160 71 301 resFam8_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 121` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_121_check :
    resFam8_121 = resFamRow 8 121 ∧ signedGuardCheck 160 71 301 resFam8_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 122` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_122_check :
    resFam8_122 = resFamRow 8 122 ∧ signedGuardCheck 160 71 301 resFam8_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 123` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_123_check :
    resFam8_123 = resFamRow 8 123 ∧ signedGuardCheck 160 71 301 resFam8_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 124` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_124_check :
    resFam8_124 = resFamRow 8 124 ∧ signedGuardCheck 160 71 301 resFam8_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 125` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_125_check :
    resFam8_125 = resFamRow 8 125 ∧ signedGuardCheck 160 71 301 resFam8_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 126` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_126_check :
    resFam8_126 = resFamRow 8 126 ∧ signedGuardCheck 160 71 301 resFam8_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 127` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_127_check :
    resFam8_127 = resFamRow 8 127 ∧ signedGuardCheck 160 71 301 resFam8_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 128` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_128_check :
    resFam8_128 = resFamRow 8 128 ∧ signedGuardCheck 160 71 301 resFam8_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 129` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_129_check :
    resFam8_129 = resFamRow 8 129 ∧ signedGuardCheck 160 71 301 resFam8_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 130` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_130_check :
    resFam8_130 = resFamRow 8 130 ∧ signedGuardCheck 160 71 301 resFam8_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 131` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_131_check :
    resFam8_131 = resFamRow 8 131 ∧ signedGuardCheck 160 71 301 resFam8_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 132` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_132_check :
    resFam8_132 = resFamRow 8 132 ∧ signedGuardCheck 160 71 301 resFam8_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 133` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_133_check :
    resFam8_133 = resFamRow 8 133 ∧ signedGuardCheck 160 71 301 resFam8_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 134` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_134_check :
    resFam8_134 = resFamRow 8 134 ∧ signedGuardCheck 160 71 301 resFam8_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 135` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_135_check :
    resFam8_135 = resFamRow 8 135 ∧ signedGuardCheck 160 71 301 resFam8_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 136` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_136_check :
    resFam8_136 = resFamRow 8 136 ∧ signedGuardCheck 160 71 301 resFam8_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 137` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_137_check :
    resFam8_137 = resFamRow 8 137 ∧ signedGuardCheck 160 71 301 resFam8_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 138` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_138_check :
    resFam8_138 = resFamRow 8 138 ∧ signedGuardCheck 160 71 301 resFam8_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 139` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_139_check :
    resFam8_139 = resFamRow 8 139 ∧ signedGuardCheck 160 71 301 resFam8_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 140` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_140_check :
    resFam8_140 = resFamRow 8 140 ∧ signedGuardCheck 160 71 301 resFam8_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 141` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_141_check :
    resFam8_141 = resFamRow 8 141 ∧ signedGuardCheck 160 71 301 resFam8_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 142` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_142_check :
    resFam8_142 = resFamRow 8 142 ∧ signedGuardCheck 160 71 301 resFam8_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 143` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_143_check :
    resFam8_143 = resFamRow 8 143 ∧ signedGuardCheck 160 71 301 resFam8_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 144` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_144_check :
    resFam8_144 = resFamRow 8 144 ∧ signedGuardCheck 160 71 301 resFam8_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 145` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_145_check :
    resFam8_145 = resFamRow 8 145 ∧ signedGuardCheck 160 71 301 resFam8_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 146` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_146_check :
    resFam8_146 = resFamRow 8 146 ∧ signedGuardCheck 160 71 301 resFam8_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 147` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_147_check :
    resFam8_147 = resFamRow 8 147 ∧ signedGuardCheck 160 71 301 resFam8_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 148` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_148_check :
    resFam8_148 = resFamRow 8 148 ∧ signedGuardCheck 160 71 301 resFam8_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `8` (the pressure derivative rows) equals
`resFamRow 8 149` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam8_149_check :
    resFam8_149 = resFamRow 8 149 ∧ signedGuardCheck 160 71 301 resFam8_149 = true := by
  decide +kernel

/-- The stored sum of residual family `8` (the pressure derivative rows) equals the packed row
sum of `resFamList8`. -/
theorem resFamSum8_check : resFamSum8 = listRowSum resFamList8 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

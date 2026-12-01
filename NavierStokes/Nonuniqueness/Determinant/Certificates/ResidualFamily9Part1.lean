/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily9
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 9, indices 75 to 149

Every stored row of family `9` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 75` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_75_check :
    resFam9_75 = resFamRow 9 75 ∧ signedGuardCheck 160 71 301 resFam9_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 76` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_76_check :
    resFam9_76 = resFamRow 9 76 ∧ signedGuardCheck 160 71 301 resFam9_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 77` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_77_check :
    resFam9_77 = resFamRow 9 77 ∧ signedGuardCheck 160 71 301 resFam9_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 78` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_78_check :
    resFam9_78 = resFamRow 9 78 ∧ signedGuardCheck 160 71 301 resFam9_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 79` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_79_check :
    resFam9_79 = resFamRow 9 79 ∧ signedGuardCheck 160 71 301 resFam9_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 80` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_80_check :
    resFam9_80 = resFamRow 9 80 ∧ signedGuardCheck 160 71 301 resFam9_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 81` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_81_check :
    resFam9_81 = resFamRow 9 81 ∧ signedGuardCheck 160 71 301 resFam9_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 82` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_82_check :
    resFam9_82 = resFamRow 9 82 ∧ signedGuardCheck 160 71 301 resFam9_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 83` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_83_check :
    resFam9_83 = resFamRow 9 83 ∧ signedGuardCheck 160 71 301 resFam9_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 84` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_84_check :
    resFam9_84 = resFamRow 9 84 ∧ signedGuardCheck 160 71 301 resFam9_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 85` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_85_check :
    resFam9_85 = resFamRow 9 85 ∧ signedGuardCheck 160 71 301 resFam9_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 86` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_86_check :
    resFam9_86 = resFamRow 9 86 ∧ signedGuardCheck 160 71 301 resFam9_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 87` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_87_check :
    resFam9_87 = resFamRow 9 87 ∧ signedGuardCheck 160 71 301 resFam9_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 88` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_88_check :
    resFam9_88 = resFamRow 9 88 ∧ signedGuardCheck 160 71 301 resFam9_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 89` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_89_check :
    resFam9_89 = resFamRow 9 89 ∧ signedGuardCheck 160 71 301 resFam9_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 90` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_90_check :
    resFam9_90 = resFamRow 9 90 ∧ signedGuardCheck 160 71 301 resFam9_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 91` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_91_check :
    resFam9_91 = resFamRow 9 91 ∧ signedGuardCheck 160 71 301 resFam9_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 92` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_92_check :
    resFam9_92 = resFamRow 9 92 ∧ signedGuardCheck 160 71 301 resFam9_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 93` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_93_check :
    resFam9_93 = resFamRow 9 93 ∧ signedGuardCheck 160 71 301 resFam9_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 94` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_94_check :
    resFam9_94 = resFamRow 9 94 ∧ signedGuardCheck 160 71 301 resFam9_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 95` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_95_check :
    resFam9_95 = resFamRow 9 95 ∧ signedGuardCheck 160 71 301 resFam9_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 96` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_96_check :
    resFam9_96 = resFamRow 9 96 ∧ signedGuardCheck 160 71 301 resFam9_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 97` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_97_check :
    resFam9_97 = resFamRow 9 97 ∧ signedGuardCheck 160 71 301 resFam9_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 98` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_98_check :
    resFam9_98 = resFamRow 9 98 ∧ signedGuardCheck 160 71 301 resFam9_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 99` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_99_check :
    resFam9_99 = resFamRow 9 99 ∧ signedGuardCheck 160 71 301 resFam9_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 100` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_100_check :
    resFam9_100 = resFamRow 9 100 ∧ signedGuardCheck 160 71 301 resFam9_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 101` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_101_check :
    resFam9_101 = resFamRow 9 101 ∧ signedGuardCheck 160 71 301 resFam9_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 102` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_102_check :
    resFam9_102 = resFamRow 9 102 ∧ signedGuardCheck 160 71 301 resFam9_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 103` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_103_check :
    resFam9_103 = resFamRow 9 103 ∧ signedGuardCheck 160 71 301 resFam9_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 104` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_104_check :
    resFam9_104 = resFamRow 9 104 ∧ signedGuardCheck 160 71 301 resFam9_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 105` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_105_check :
    resFam9_105 = resFamRow 9 105 ∧ signedGuardCheck 160 71 301 resFam9_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 106` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_106_check :
    resFam9_106 = resFamRow 9 106 ∧ signedGuardCheck 160 71 301 resFam9_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 107` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_107_check :
    resFam9_107 = resFamRow 9 107 ∧ signedGuardCheck 160 71 301 resFam9_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 108` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_108_check :
    resFam9_108 = resFamRow 9 108 ∧ signedGuardCheck 160 71 301 resFam9_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 109` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_109_check :
    resFam9_109 = resFamRow 9 109 ∧ signedGuardCheck 160 71 301 resFam9_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 110` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_110_check :
    resFam9_110 = resFamRow 9 110 ∧ signedGuardCheck 160 71 301 resFam9_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 111` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_111_check :
    resFam9_111 = resFamRow 9 111 ∧ signedGuardCheck 160 71 301 resFam9_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 112` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_112_check :
    resFam9_112 = resFamRow 9 112 ∧ signedGuardCheck 160 71 301 resFam9_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 113` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_113_check :
    resFam9_113 = resFamRow 9 113 ∧ signedGuardCheck 160 71 301 resFam9_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 114` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_114_check :
    resFam9_114 = resFamRow 9 114 ∧ signedGuardCheck 160 71 301 resFam9_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 115` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_115_check :
    resFam9_115 = resFamRow 9 115 ∧ signedGuardCheck 160 71 301 resFam9_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 116` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_116_check :
    resFam9_116 = resFamRow 9 116 ∧ signedGuardCheck 160 71 301 resFam9_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 117` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_117_check :
    resFam9_117 = resFamRow 9 117 ∧ signedGuardCheck 160 71 301 resFam9_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 118` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_118_check :
    resFam9_118 = resFamRow 9 118 ∧ signedGuardCheck 160 71 301 resFam9_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 119` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_119_check :
    resFam9_119 = resFamRow 9 119 ∧ signedGuardCheck 160 71 301 resFam9_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 120` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_120_check :
    resFam9_120 = resFamRow 9 120 ∧ signedGuardCheck 160 71 301 resFam9_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 121` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_121_check :
    resFam9_121 = resFamRow 9 121 ∧ signedGuardCheck 160 71 301 resFam9_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 122` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_122_check :
    resFam9_122 = resFamRow 9 122 ∧ signedGuardCheck 160 71 301 resFam9_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 123` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_123_check :
    resFam9_123 = resFamRow 9 123 ∧ signedGuardCheck 160 71 301 resFam9_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 124` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_124_check :
    resFam9_124 = resFamRow 9 124 ∧ signedGuardCheck 160 71 301 resFam9_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 125` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_125_check :
    resFam9_125 = resFamRow 9 125 ∧ signedGuardCheck 160 71 301 resFam9_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 126` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_126_check :
    resFam9_126 = resFamRow 9 126 ∧ signedGuardCheck 160 71 301 resFam9_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 127` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_127_check :
    resFam9_127 = resFamRow 9 127 ∧ signedGuardCheck 160 71 301 resFam9_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 128` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_128_check :
    resFam9_128 = resFamRow 9 128 ∧ signedGuardCheck 160 71 301 resFam9_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 129` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_129_check :
    resFam9_129 = resFamRow 9 129 ∧ signedGuardCheck 160 71 301 resFam9_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 130` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_130_check :
    resFam9_130 = resFamRow 9 130 ∧ signedGuardCheck 160 71 301 resFam9_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 131` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_131_check :
    resFam9_131 = resFamRow 9 131 ∧ signedGuardCheck 160 71 301 resFam9_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 132` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_132_check :
    resFam9_132 = resFamRow 9 132 ∧ signedGuardCheck 160 71 301 resFam9_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 133` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_133_check :
    resFam9_133 = resFamRow 9 133 ∧ signedGuardCheck 160 71 301 resFam9_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 134` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_134_check :
    resFam9_134 = resFamRow 9 134 ∧ signedGuardCheck 160 71 301 resFam9_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 135` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_135_check :
    resFam9_135 = resFamRow 9 135 ∧ signedGuardCheck 160 71 301 resFam9_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 136` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_136_check :
    resFam9_136 = resFamRow 9 136 ∧ signedGuardCheck 160 71 301 resFam9_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 137` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_137_check :
    resFam9_137 = resFamRow 9 137 ∧ signedGuardCheck 160 71 301 resFam9_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 138` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_138_check :
    resFam9_138 = resFamRow 9 138 ∧ signedGuardCheck 160 71 301 resFam9_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 139` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_139_check :
    resFam9_139 = resFamRow 9 139 ∧ signedGuardCheck 160 71 301 resFam9_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 140` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_140_check :
    resFam9_140 = resFamRow 9 140 ∧ signedGuardCheck 160 71 301 resFam9_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 141` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_141_check :
    resFam9_141 = resFamRow 9 141 ∧ signedGuardCheck 160 71 301 resFam9_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 142` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_142_check :
    resFam9_142 = resFamRow 9 142 ∧ signedGuardCheck 160 71 301 resFam9_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 143` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_143_check :
    resFam9_143 = resFamRow 9 143 ∧ signedGuardCheck 160 71 301 resFam9_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 144` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_144_check :
    resFam9_144 = resFamRow 9 144 ∧ signedGuardCheck 160 71 301 resFam9_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 145` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_145_check :
    resFam9_145 = resFamRow 9 145 ∧ signedGuardCheck 160 71 301 resFam9_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 146` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_146_check :
    resFam9_146 = resFamRow 9 146 ∧ signedGuardCheck 160 71 301 resFam9_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 147` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_147_check :
    resFam9_147 = resFamRow 9 147 ∧ signedGuardCheck 160 71 301 resFam9_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 148` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_148_check :
    resFam9_148 = resFamRow 9 148 ∧ signedGuardCheck 160 71 301 resFam9_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `9` (μ times the scalar rows) equals
`resFamRow 9 149` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam9_149_check :
    resFam9_149 = resFamRow 9 149 ∧ signedGuardCheck 160 71 301 resFam9_149 = true := by
  decide +kernel

/-- The stored sum of residual family `9` (μ times the scalar rows) equals the packed row sum of
`resFamList9`. -/
theorem resFamSum9_check : resFamSum9 = listRowSum resFamList9 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

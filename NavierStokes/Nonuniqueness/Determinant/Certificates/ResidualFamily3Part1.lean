/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily3
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 3, indices 75 to 149

Every stored row of family `3` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `3` (the swirl rows) equals `resFamRow 3 75` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_75_check :
    resFam3_75 = resFamRow 3 75 ∧ signedGuardCheck 160 71 302 resFam3_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `3` (the swirl rows) equals `resFamRow 3 76` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_76_check :
    resFam3_76 = resFamRow 3 76 ∧ signedGuardCheck 160 71 302 resFam3_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `3` (the swirl rows) equals `resFamRow 3 77` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_77_check :
    resFam3_77 = resFamRow 3 77 ∧ signedGuardCheck 160 71 302 resFam3_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `3` (the swirl rows) equals `resFamRow 3 78` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_78_check :
    resFam3_78 = resFamRow 3 78 ∧ signedGuardCheck 160 71 302 resFam3_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `3` (the swirl rows) equals `resFamRow 3 79` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_79_check :
    resFam3_79 = resFamRow 3 79 ∧ signedGuardCheck 160 71 302 resFam3_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `3` (the swirl rows) equals `resFamRow 3 80` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_80_check :
    resFam3_80 = resFamRow 3 80 ∧ signedGuardCheck 160 71 302 resFam3_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `3` (the swirl rows) equals `resFamRow 3 81` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_81_check :
    resFam3_81 = resFamRow 3 81 ∧ signedGuardCheck 160 71 302 resFam3_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `3` (the swirl rows) equals `resFamRow 3 82` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_82_check :
    resFam3_82 = resFamRow 3 82 ∧ signedGuardCheck 160 71 302 resFam3_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `3` (the swirl rows) equals `resFamRow 3 83` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_83_check :
    resFam3_83 = resFamRow 3 83 ∧ signedGuardCheck 160 71 302 resFam3_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `3` (the swirl rows) equals `resFamRow 3 84` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_84_check :
    resFam3_84 = resFamRow 3 84 ∧ signedGuardCheck 160 71 302 resFam3_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `3` (the swirl rows) equals `resFamRow 3 85` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_85_check :
    resFam3_85 = resFamRow 3 85 ∧ signedGuardCheck 160 71 302 resFam3_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `3` (the swirl rows) equals `resFamRow 3 86` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_86_check :
    resFam3_86 = resFamRow 3 86 ∧ signedGuardCheck 160 71 302 resFam3_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `3` (the swirl rows) equals `resFamRow 3 87` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_87_check :
    resFam3_87 = resFamRow 3 87 ∧ signedGuardCheck 160 71 302 resFam3_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `3` (the swirl rows) equals `resFamRow 3 88` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_88_check :
    resFam3_88 = resFamRow 3 88 ∧ signedGuardCheck 160 71 302 resFam3_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `3` (the swirl rows) equals `resFamRow 3 89` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_89_check :
    resFam3_89 = resFamRow 3 89 ∧ signedGuardCheck 160 71 302 resFam3_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `3` (the swirl rows) equals `resFamRow 3 90` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_90_check :
    resFam3_90 = resFamRow 3 90 ∧ signedGuardCheck 160 71 302 resFam3_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `3` (the swirl rows) equals `resFamRow 3 91` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_91_check :
    resFam3_91 = resFamRow 3 91 ∧ signedGuardCheck 160 71 302 resFam3_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `3` (the swirl rows) equals `resFamRow 3 92` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_92_check :
    resFam3_92 = resFamRow 3 92 ∧ signedGuardCheck 160 71 302 resFam3_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `3` (the swirl rows) equals `resFamRow 3 93` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_93_check :
    resFam3_93 = resFamRow 3 93 ∧ signedGuardCheck 160 71 302 resFam3_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `3` (the swirl rows) equals `resFamRow 3 94` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_94_check :
    resFam3_94 = resFamRow 3 94 ∧ signedGuardCheck 160 71 302 resFam3_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `3` (the swirl rows) equals `resFamRow 3 95` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_95_check :
    resFam3_95 = resFamRow 3 95 ∧ signedGuardCheck 160 71 302 resFam3_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `3` (the swirl rows) equals `resFamRow 3 96` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_96_check :
    resFam3_96 = resFamRow 3 96 ∧ signedGuardCheck 160 71 302 resFam3_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `3` (the swirl rows) equals `resFamRow 3 97` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_97_check :
    resFam3_97 = resFamRow 3 97 ∧ signedGuardCheck 160 71 302 resFam3_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `3` (the swirl rows) equals `resFamRow 3 98` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_98_check :
    resFam3_98 = resFamRow 3 98 ∧ signedGuardCheck 160 71 302 resFam3_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `3` (the swirl rows) equals `resFamRow 3 99` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_99_check :
    resFam3_99 = resFamRow 3 99 ∧ signedGuardCheck 160 71 302 resFam3_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `3` (the swirl rows) equals `resFamRow 3 100` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_100_check :
    resFam3_100 = resFamRow 3 100 ∧ signedGuardCheck 160 71 302 resFam3_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `3` (the swirl rows) equals `resFamRow 3 101` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_101_check :
    resFam3_101 = resFamRow 3 101 ∧ signedGuardCheck 160 71 302 resFam3_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `3` (the swirl rows) equals `resFamRow 3 102` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_102_check :
    resFam3_102 = resFamRow 3 102 ∧ signedGuardCheck 160 71 302 resFam3_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `3` (the swirl rows) equals `resFamRow 3 103` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_103_check :
    resFam3_103 = resFamRow 3 103 ∧ signedGuardCheck 160 71 302 resFam3_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `3` (the swirl rows) equals `resFamRow 3 104` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_104_check :
    resFam3_104 = resFamRow 3 104 ∧ signedGuardCheck 160 71 302 resFam3_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `3` (the swirl rows) equals `resFamRow 3 105` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_105_check :
    resFam3_105 = resFamRow 3 105 ∧ signedGuardCheck 160 71 302 resFam3_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `3` (the swirl rows) equals `resFamRow 3 106` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_106_check :
    resFam3_106 = resFamRow 3 106 ∧ signedGuardCheck 160 71 302 resFam3_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `3` (the swirl rows) equals `resFamRow 3 107` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_107_check :
    resFam3_107 = resFamRow 3 107 ∧ signedGuardCheck 160 71 302 resFam3_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `3` (the swirl rows) equals `resFamRow 3 108` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_108_check :
    resFam3_108 = resFamRow 3 108 ∧ signedGuardCheck 160 71 302 resFam3_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `3` (the swirl rows) equals `resFamRow 3 109` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_109_check :
    resFam3_109 = resFamRow 3 109 ∧ signedGuardCheck 160 71 302 resFam3_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `3` (the swirl rows) equals `resFamRow 3 110` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_110_check :
    resFam3_110 = resFamRow 3 110 ∧ signedGuardCheck 160 71 302 resFam3_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `3` (the swirl rows) equals `resFamRow 3 111` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_111_check :
    resFam3_111 = resFamRow 3 111 ∧ signedGuardCheck 160 71 302 resFam3_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `3` (the swirl rows) equals `resFamRow 3 112` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_112_check :
    resFam3_112 = resFamRow 3 112 ∧ signedGuardCheck 160 71 302 resFam3_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `3` (the swirl rows) equals `resFamRow 3 113` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_113_check :
    resFam3_113 = resFamRow 3 113 ∧ signedGuardCheck 160 71 302 resFam3_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `3` (the swirl rows) equals `resFamRow 3 114` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_114_check :
    resFam3_114 = resFamRow 3 114 ∧ signedGuardCheck 160 71 302 resFam3_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `3` (the swirl rows) equals `resFamRow 3 115` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_115_check :
    resFam3_115 = resFamRow 3 115 ∧ signedGuardCheck 160 71 302 resFam3_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `3` (the swirl rows) equals `resFamRow 3 116` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_116_check :
    resFam3_116 = resFamRow 3 116 ∧ signedGuardCheck 160 71 302 resFam3_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `3` (the swirl rows) equals `resFamRow 3 117` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_117_check :
    resFam3_117 = resFamRow 3 117 ∧ signedGuardCheck 160 71 302 resFam3_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `3` (the swirl rows) equals `resFamRow 3 118` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_118_check :
    resFam3_118 = resFamRow 3 118 ∧ signedGuardCheck 160 71 302 resFam3_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `3` (the swirl rows) equals `resFamRow 3 119` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_119_check :
    resFam3_119 = resFamRow 3 119 ∧ signedGuardCheck 160 71 302 resFam3_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `3` (the swirl rows) equals `resFamRow 3 120` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_120_check :
    resFam3_120 = resFamRow 3 120 ∧ signedGuardCheck 160 71 302 resFam3_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `3` (the swirl rows) equals `resFamRow 3 121` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_121_check :
    resFam3_121 = resFamRow 3 121 ∧ signedGuardCheck 160 71 302 resFam3_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `3` (the swirl rows) equals `resFamRow 3 122` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_122_check :
    resFam3_122 = resFamRow 3 122 ∧ signedGuardCheck 160 71 302 resFam3_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `3` (the swirl rows) equals `resFamRow 3 123` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_123_check :
    resFam3_123 = resFamRow 3 123 ∧ signedGuardCheck 160 71 302 resFam3_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `3` (the swirl rows) equals `resFamRow 3 124` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_124_check :
    resFam3_124 = resFamRow 3 124 ∧ signedGuardCheck 160 71 302 resFam3_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `3` (the swirl rows) equals `resFamRow 3 125` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_125_check :
    resFam3_125 = resFamRow 3 125 ∧ signedGuardCheck 160 71 302 resFam3_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `3` (the swirl rows) equals `resFamRow 3 126` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_126_check :
    resFam3_126 = resFamRow 3 126 ∧ signedGuardCheck 160 71 302 resFam3_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `3` (the swirl rows) equals `resFamRow 3 127` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_127_check :
    resFam3_127 = resFamRow 3 127 ∧ signedGuardCheck 160 71 302 resFam3_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `3` (the swirl rows) equals `resFamRow 3 128` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_128_check :
    resFam3_128 = resFamRow 3 128 ∧ signedGuardCheck 160 71 302 resFam3_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `3` (the swirl rows) equals `resFamRow 3 129` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_129_check :
    resFam3_129 = resFamRow 3 129 ∧ signedGuardCheck 160 71 302 resFam3_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `3` (the swirl rows) equals `resFamRow 3 130` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_130_check :
    resFam3_130 = resFamRow 3 130 ∧ signedGuardCheck 160 71 302 resFam3_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `3` (the swirl rows) equals `resFamRow 3 131` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_131_check :
    resFam3_131 = resFamRow 3 131 ∧ signedGuardCheck 160 71 302 resFam3_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `3` (the swirl rows) equals `resFamRow 3 132` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_132_check :
    resFam3_132 = resFamRow 3 132 ∧ signedGuardCheck 160 71 302 resFam3_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `3` (the swirl rows) equals `resFamRow 3 133` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_133_check :
    resFam3_133 = resFamRow 3 133 ∧ signedGuardCheck 160 71 302 resFam3_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `3` (the swirl rows) equals `resFamRow 3 134` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_134_check :
    resFam3_134 = resFamRow 3 134 ∧ signedGuardCheck 160 71 302 resFam3_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `3` (the swirl rows) equals `resFamRow 3 135` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_135_check :
    resFam3_135 = resFamRow 3 135 ∧ signedGuardCheck 160 71 302 resFam3_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `3` (the swirl rows) equals `resFamRow 3 136` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_136_check :
    resFam3_136 = resFamRow 3 136 ∧ signedGuardCheck 160 71 302 resFam3_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `3` (the swirl rows) equals `resFamRow 3 137` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_137_check :
    resFam3_137 = resFamRow 3 137 ∧ signedGuardCheck 160 71 302 resFam3_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `3` (the swirl rows) equals `resFamRow 3 138` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_138_check :
    resFam3_138 = resFamRow 3 138 ∧ signedGuardCheck 160 71 302 resFam3_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `3` (the swirl rows) equals `resFamRow 3 139` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_139_check :
    resFam3_139 = resFamRow 3 139 ∧ signedGuardCheck 160 71 302 resFam3_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `3` (the swirl rows) equals `resFamRow 3 140` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_140_check :
    resFam3_140 = resFamRow 3 140 ∧ signedGuardCheck 160 71 302 resFam3_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `3` (the swirl rows) equals `resFamRow 3 141` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_141_check :
    resFam3_141 = resFamRow 3 141 ∧ signedGuardCheck 160 71 302 resFam3_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `3` (the swirl rows) equals `resFamRow 3 142` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_142_check :
    resFam3_142 = resFamRow 3 142 ∧ signedGuardCheck 160 71 302 resFam3_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `3` (the swirl rows) equals `resFamRow 3 143` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_143_check :
    resFam3_143 = resFamRow 3 143 ∧ signedGuardCheck 160 71 302 resFam3_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `3` (the swirl rows) equals `resFamRow 3 144` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_144_check :
    resFam3_144 = resFamRow 3 144 ∧ signedGuardCheck 160 71 302 resFam3_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `3` (the swirl rows) equals `resFamRow 3 145` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_145_check :
    resFam3_145 = resFamRow 3 145 ∧ signedGuardCheck 160 71 302 resFam3_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `3` (the swirl rows) equals `resFamRow 3 146` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_146_check :
    resFam3_146 = resFamRow 3 146 ∧ signedGuardCheck 160 71 302 resFam3_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `3` (the swirl rows) equals `resFamRow 3 147` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_147_check :
    resFam3_147 = resFamRow 3 147 ∧ signedGuardCheck 160 71 302 resFam3_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `3` (the swirl rows) equals `resFamRow 3 148` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_148_check :
    resFam3_148 = resFamRow 3 148 ∧ signedGuardCheck 160 71 302 resFam3_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `3` (the swirl rows) equals `resFamRow 3 149` and
satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in `160`-bit slots. -/
theorem resFam3_149_check :
    resFam3_149 = resFamRow 3 149 ∧ signedGuardCheck 160 71 302 resFam3_149 = true := by
  decide +kernel

/-- The stored sum of residual family `3` (the swirl rows) equals the packed row sum of
`resFamList3`. -/
theorem resFamSum3_check : resFamSum3 = listRowSum resFamList3 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

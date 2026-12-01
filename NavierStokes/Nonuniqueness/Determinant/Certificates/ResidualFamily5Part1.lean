/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily5
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 5, indices 75 to 149

Every stored row of family `5` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 75` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_75_check :
    resFam5_75 = resFamRow 5 75 ∧ signedGuardCheck 160 71 302 resFam5_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 76` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_76_check :
    resFam5_76 = resFamRow 5 76 ∧ signedGuardCheck 160 71 302 resFam5_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 77` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_77_check :
    resFam5_77 = resFamRow 5 77 ∧ signedGuardCheck 160 71 302 resFam5_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 78` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_78_check :
    resFam5_78 = resFamRow 5 78 ∧ signedGuardCheck 160 71 302 resFam5_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 79` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_79_check :
    resFam5_79 = resFamRow 5 79 ∧ signedGuardCheck 160 71 302 resFam5_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 80` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_80_check :
    resFam5_80 = resFamRow 5 80 ∧ signedGuardCheck 160 71 302 resFam5_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 81` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_81_check :
    resFam5_81 = resFamRow 5 81 ∧ signedGuardCheck 160 71 302 resFam5_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 82` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_82_check :
    resFam5_82 = resFamRow 5 82 ∧ signedGuardCheck 160 71 302 resFam5_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 83` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_83_check :
    resFam5_83 = resFamRow 5 83 ∧ signedGuardCheck 160 71 302 resFam5_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 84` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_84_check :
    resFam5_84 = resFamRow 5 84 ∧ signedGuardCheck 160 71 302 resFam5_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 85` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_85_check :
    resFam5_85 = resFamRow 5 85 ∧ signedGuardCheck 160 71 302 resFam5_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 86` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_86_check :
    resFam5_86 = resFamRow 5 86 ∧ signedGuardCheck 160 71 302 resFam5_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 87` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_87_check :
    resFam5_87 = resFamRow 5 87 ∧ signedGuardCheck 160 71 302 resFam5_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 88` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_88_check :
    resFam5_88 = resFamRow 5 88 ∧ signedGuardCheck 160 71 302 resFam5_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 89` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_89_check :
    resFam5_89 = resFamRow 5 89 ∧ signedGuardCheck 160 71 302 resFam5_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 90` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_90_check :
    resFam5_90 = resFamRow 5 90 ∧ signedGuardCheck 160 71 302 resFam5_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 91` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_91_check :
    resFam5_91 = resFamRow 5 91 ∧ signedGuardCheck 160 71 302 resFam5_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 92` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_92_check :
    resFam5_92 = resFamRow 5 92 ∧ signedGuardCheck 160 71 302 resFam5_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 93` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_93_check :
    resFam5_93 = resFamRow 5 93 ∧ signedGuardCheck 160 71 302 resFam5_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 94` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_94_check :
    resFam5_94 = resFamRow 5 94 ∧ signedGuardCheck 160 71 302 resFam5_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 95` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_95_check :
    resFam5_95 = resFamRow 5 95 ∧ signedGuardCheck 160 71 302 resFam5_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 96` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_96_check :
    resFam5_96 = resFamRow 5 96 ∧ signedGuardCheck 160 71 302 resFam5_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 97` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_97_check :
    resFam5_97 = resFamRow 5 97 ∧ signedGuardCheck 160 71 302 resFam5_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 98` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_98_check :
    resFam5_98 = resFamRow 5 98 ∧ signedGuardCheck 160 71 302 resFam5_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 99` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_99_check :
    resFam5_99 = resFamRow 5 99 ∧ signedGuardCheck 160 71 302 resFam5_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 100` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_100_check :
    resFam5_100 = resFamRow 5 100 ∧ signedGuardCheck 160 71 302 resFam5_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 101` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_101_check :
    resFam5_101 = resFamRow 5 101 ∧ signedGuardCheck 160 71 302 resFam5_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 102` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_102_check :
    resFam5_102 = resFamRow 5 102 ∧ signedGuardCheck 160 71 302 resFam5_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 103` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_103_check :
    resFam5_103 = resFamRow 5 103 ∧ signedGuardCheck 160 71 302 resFam5_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 104` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_104_check :
    resFam5_104 = resFamRow 5 104 ∧ signedGuardCheck 160 71 302 resFam5_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 105` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_105_check :
    resFam5_105 = resFamRow 5 105 ∧ signedGuardCheck 160 71 302 resFam5_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 106` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_106_check :
    resFam5_106 = resFamRow 5 106 ∧ signedGuardCheck 160 71 302 resFam5_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 107` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_107_check :
    resFam5_107 = resFamRow 5 107 ∧ signedGuardCheck 160 71 302 resFam5_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 108` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_108_check :
    resFam5_108 = resFamRow 5 108 ∧ signedGuardCheck 160 71 302 resFam5_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 109` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_109_check :
    resFam5_109 = resFamRow 5 109 ∧ signedGuardCheck 160 71 302 resFam5_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 110` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_110_check :
    resFam5_110 = resFamRow 5 110 ∧ signedGuardCheck 160 71 302 resFam5_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 111` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_111_check :
    resFam5_111 = resFamRow 5 111 ∧ signedGuardCheck 160 71 302 resFam5_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 112` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_112_check :
    resFam5_112 = resFamRow 5 112 ∧ signedGuardCheck 160 71 302 resFam5_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 113` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_113_check :
    resFam5_113 = resFamRow 5 113 ∧ signedGuardCheck 160 71 302 resFam5_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 114` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_114_check :
    resFam5_114 = resFamRow 5 114 ∧ signedGuardCheck 160 71 302 resFam5_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 115` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_115_check :
    resFam5_115 = resFamRow 5 115 ∧ signedGuardCheck 160 71 302 resFam5_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 116` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_116_check :
    resFam5_116 = resFamRow 5 116 ∧ signedGuardCheck 160 71 302 resFam5_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 117` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_117_check :
    resFam5_117 = resFamRow 5 117 ∧ signedGuardCheck 160 71 302 resFam5_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 118` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_118_check :
    resFam5_118 = resFamRow 5 118 ∧ signedGuardCheck 160 71 302 resFam5_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 119` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_119_check :
    resFam5_119 = resFamRow 5 119 ∧ signedGuardCheck 160 71 302 resFam5_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 120` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_120_check :
    resFam5_120 = resFamRow 5 120 ∧ signedGuardCheck 160 71 302 resFam5_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 121` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_121_check :
    resFam5_121 = resFamRow 5 121 ∧ signedGuardCheck 160 71 302 resFam5_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 122` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_122_check :
    resFam5_122 = resFamRow 5 122 ∧ signedGuardCheck 160 71 302 resFam5_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 123` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_123_check :
    resFam5_123 = resFamRow 5 123 ∧ signedGuardCheck 160 71 302 resFam5_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 124` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_124_check :
    resFam5_124 = resFamRow 5 124 ∧ signedGuardCheck 160 71 302 resFam5_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 125` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_125_check :
    resFam5_125 = resFamRow 5 125 ∧ signedGuardCheck 160 71 302 resFam5_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 126` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_126_check :
    resFam5_126 = resFamRow 5 126 ∧ signedGuardCheck 160 71 302 resFam5_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 127` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_127_check :
    resFam5_127 = resFamRow 5 127 ∧ signedGuardCheck 160 71 302 resFam5_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 128` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_128_check :
    resFam5_128 = resFamRow 5 128 ∧ signedGuardCheck 160 71 302 resFam5_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 129` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_129_check :
    resFam5_129 = resFamRow 5 129 ∧ signedGuardCheck 160 71 302 resFam5_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 130` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_130_check :
    resFam5_130 = resFamRow 5 130 ∧ signedGuardCheck 160 71 302 resFam5_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 131` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_131_check :
    resFam5_131 = resFamRow 5 131 ∧ signedGuardCheck 160 71 302 resFam5_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 132` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_132_check :
    resFam5_132 = resFamRow 5 132 ∧ signedGuardCheck 160 71 302 resFam5_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 133` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_133_check :
    resFam5_133 = resFamRow 5 133 ∧ signedGuardCheck 160 71 302 resFam5_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 134` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_134_check :
    resFam5_134 = resFamRow 5 134 ∧ signedGuardCheck 160 71 302 resFam5_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 135` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_135_check :
    resFam5_135 = resFamRow 5 135 ∧ signedGuardCheck 160 71 302 resFam5_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 136` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_136_check :
    resFam5_136 = resFamRow 5 136 ∧ signedGuardCheck 160 71 302 resFam5_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 137` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_137_check :
    resFam5_137 = resFamRow 5 137 ∧ signedGuardCheck 160 71 302 resFam5_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 138` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_138_check :
    resFam5_138 = resFamRow 5 138 ∧ signedGuardCheck 160 71 302 resFam5_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 139` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_139_check :
    resFam5_139 = resFamRow 5 139 ∧ signedGuardCheck 160 71 302 resFam5_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 140` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_140_check :
    resFam5_140 = resFamRow 5 140 ∧ signedGuardCheck 160 71 302 resFam5_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 141` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_141_check :
    resFam5_141 = resFamRow 5 141 ∧ signedGuardCheck 160 71 302 resFam5_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 142` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_142_check :
    resFam5_142 = resFamRow 5 142 ∧ signedGuardCheck 160 71 302 resFam5_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 143` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_143_check :
    resFam5_143 = resFamRow 5 143 ∧ signedGuardCheck 160 71 302 resFam5_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 144` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_144_check :
    resFam5_144 = resFamRow 5 144 ∧ signedGuardCheck 160 71 302 resFam5_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 145` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_145_check :
    resFam5_145 = resFamRow 5 145 ∧ signedGuardCheck 160 71 302 resFam5_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 146` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_146_check :
    resFam5_146 = resFamRow 5 146 ∧ signedGuardCheck 160 71 302 resFam5_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 147` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_147_check :
    resFam5_147 = resFamRow 5 147 ∧ signedGuardCheck 160 71 302 resFam5_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 148` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_148_check :
    resFam5_148 = resFamRow 5 148 ∧ signedGuardCheck 160 71 302 resFam5_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `5` (the swirl derivative rows) equals
`resFamRow 5 149` and satisfies the `302`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam5_149_check :
    resFam5_149 = resFamRow 5 149 ∧ signedGuardCheck 160 71 302 resFam5_149 = true := by
  decide +kernel

/-- The stored sum of residual family `5` (the swirl derivative rows) equals the packed row sum
of `resFamList5`. -/
theorem resFamSum5_check : resFamSum5 = listRowSum resFamList5 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

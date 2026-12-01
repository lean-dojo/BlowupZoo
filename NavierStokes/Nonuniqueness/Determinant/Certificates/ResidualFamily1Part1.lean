/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily1
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 1, indices 75 to 149

Every stored row of family `1` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 75` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_75_check :
    resFam1_75 = resFamRow 1 75 ∧ signedGuardCheck 160 71 301 resFam1_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 76` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_76_check :
    resFam1_76 = resFamRow 1 76 ∧ signedGuardCheck 160 71 301 resFam1_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 77` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_77_check :
    resFam1_77 = resFamRow 1 77 ∧ signedGuardCheck 160 71 301 resFam1_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 78` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_78_check :
    resFam1_78 = resFamRow 1 78 ∧ signedGuardCheck 160 71 301 resFam1_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 79` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_79_check :
    resFam1_79 = resFamRow 1 79 ∧ signedGuardCheck 160 71 301 resFam1_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 80` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_80_check :
    resFam1_80 = resFamRow 1 80 ∧ signedGuardCheck 160 71 301 resFam1_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 81` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_81_check :
    resFam1_81 = resFamRow 1 81 ∧ signedGuardCheck 160 71 301 resFam1_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 82` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_82_check :
    resFam1_82 = resFamRow 1 82 ∧ signedGuardCheck 160 71 301 resFam1_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 83` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_83_check :
    resFam1_83 = resFamRow 1 83 ∧ signedGuardCheck 160 71 301 resFam1_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 84` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_84_check :
    resFam1_84 = resFamRow 1 84 ∧ signedGuardCheck 160 71 301 resFam1_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 85` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_85_check :
    resFam1_85 = resFamRow 1 85 ∧ signedGuardCheck 160 71 301 resFam1_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 86` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_86_check :
    resFam1_86 = resFamRow 1 86 ∧ signedGuardCheck 160 71 301 resFam1_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 87` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_87_check :
    resFam1_87 = resFamRow 1 87 ∧ signedGuardCheck 160 71 301 resFam1_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 88` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_88_check :
    resFam1_88 = resFamRow 1 88 ∧ signedGuardCheck 160 71 301 resFam1_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 89` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_89_check :
    resFam1_89 = resFamRow 1 89 ∧ signedGuardCheck 160 71 301 resFam1_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 90` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_90_check :
    resFam1_90 = resFamRow 1 90 ∧ signedGuardCheck 160 71 301 resFam1_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 91` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_91_check :
    resFam1_91 = resFamRow 1 91 ∧ signedGuardCheck 160 71 301 resFam1_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 92` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_92_check :
    resFam1_92 = resFamRow 1 92 ∧ signedGuardCheck 160 71 301 resFam1_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 93` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_93_check :
    resFam1_93 = resFamRow 1 93 ∧ signedGuardCheck 160 71 301 resFam1_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 94` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_94_check :
    resFam1_94 = resFamRow 1 94 ∧ signedGuardCheck 160 71 301 resFam1_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 95` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_95_check :
    resFam1_95 = resFamRow 1 95 ∧ signedGuardCheck 160 71 301 resFam1_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 96` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_96_check :
    resFam1_96 = resFamRow 1 96 ∧ signedGuardCheck 160 71 301 resFam1_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 97` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_97_check :
    resFam1_97 = resFamRow 1 97 ∧ signedGuardCheck 160 71 301 resFam1_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 98` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_98_check :
    resFam1_98 = resFamRow 1 98 ∧ signedGuardCheck 160 71 301 resFam1_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 99` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_99_check :
    resFam1_99 = resFamRow 1 99 ∧ signedGuardCheck 160 71 301 resFam1_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 100` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_100_check :
    resFam1_100 = resFamRow 1 100 ∧ signedGuardCheck 160 71 301 resFam1_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 101` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_101_check :
    resFam1_101 = resFamRow 1 101 ∧ signedGuardCheck 160 71 301 resFam1_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 102` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_102_check :
    resFam1_102 = resFamRow 1 102 ∧ signedGuardCheck 160 71 301 resFam1_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 103` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_103_check :
    resFam1_103 = resFamRow 1 103 ∧ signedGuardCheck 160 71 301 resFam1_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 104` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_104_check :
    resFam1_104 = resFamRow 1 104 ∧ signedGuardCheck 160 71 301 resFam1_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 105` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_105_check :
    resFam1_105 = resFamRow 1 105 ∧ signedGuardCheck 160 71 301 resFam1_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 106` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_106_check :
    resFam1_106 = resFamRow 1 106 ∧ signedGuardCheck 160 71 301 resFam1_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 107` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_107_check :
    resFam1_107 = resFamRow 1 107 ∧ signedGuardCheck 160 71 301 resFam1_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 108` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_108_check :
    resFam1_108 = resFamRow 1 108 ∧ signedGuardCheck 160 71 301 resFam1_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 109` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_109_check :
    resFam1_109 = resFamRow 1 109 ∧ signedGuardCheck 160 71 301 resFam1_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 110` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_110_check :
    resFam1_110 = resFamRow 1 110 ∧ signedGuardCheck 160 71 301 resFam1_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 111` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_111_check :
    resFam1_111 = resFamRow 1 111 ∧ signedGuardCheck 160 71 301 resFam1_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 112` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_112_check :
    resFam1_112 = resFamRow 1 112 ∧ signedGuardCheck 160 71 301 resFam1_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 113` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_113_check :
    resFam1_113 = resFamRow 1 113 ∧ signedGuardCheck 160 71 301 resFam1_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 114` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_114_check :
    resFam1_114 = resFamRow 1 114 ∧ signedGuardCheck 160 71 301 resFam1_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 115` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_115_check :
    resFam1_115 = resFamRow 1 115 ∧ signedGuardCheck 160 71 301 resFam1_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 116` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_116_check :
    resFam1_116 = resFamRow 1 116 ∧ signedGuardCheck 160 71 301 resFam1_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 117` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_117_check :
    resFam1_117 = resFamRow 1 117 ∧ signedGuardCheck 160 71 301 resFam1_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 118` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_118_check :
    resFam1_118 = resFamRow 1 118 ∧ signedGuardCheck 160 71 301 resFam1_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 119` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_119_check :
    resFam1_119 = resFamRow 1 119 ∧ signedGuardCheck 160 71 301 resFam1_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 120` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_120_check :
    resFam1_120 = resFamRow 1 120 ∧ signedGuardCheck 160 71 301 resFam1_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 121` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_121_check :
    resFam1_121 = resFamRow 1 121 ∧ signedGuardCheck 160 71 301 resFam1_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 122` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_122_check :
    resFam1_122 = resFamRow 1 122 ∧ signedGuardCheck 160 71 301 resFam1_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 123` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_123_check :
    resFam1_123 = resFamRow 1 123 ∧ signedGuardCheck 160 71 301 resFam1_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 124` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_124_check :
    resFam1_124 = resFamRow 1 124 ∧ signedGuardCheck 160 71 301 resFam1_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 125` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_125_check :
    resFam1_125 = resFamRow 1 125 ∧ signedGuardCheck 160 71 301 resFam1_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 126` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_126_check :
    resFam1_126 = resFamRow 1 126 ∧ signedGuardCheck 160 71 301 resFam1_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 127` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_127_check :
    resFam1_127 = resFamRow 1 127 ∧ signedGuardCheck 160 71 301 resFam1_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 128` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_128_check :
    resFam1_128 = resFamRow 1 128 ∧ signedGuardCheck 160 71 301 resFam1_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 129` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_129_check :
    resFam1_129 = resFamRow 1 129 ∧ signedGuardCheck 160 71 301 resFam1_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 130` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_130_check :
    resFam1_130 = resFamRow 1 130 ∧ signedGuardCheck 160 71 301 resFam1_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 131` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_131_check :
    resFam1_131 = resFamRow 1 131 ∧ signedGuardCheck 160 71 301 resFam1_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 132` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_132_check :
    resFam1_132 = resFamRow 1 132 ∧ signedGuardCheck 160 71 301 resFam1_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 133` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_133_check :
    resFam1_133 = resFamRow 1 133 ∧ signedGuardCheck 160 71 301 resFam1_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 134` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_134_check :
    resFam1_134 = resFamRow 1 134 ∧ signedGuardCheck 160 71 301 resFam1_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 135` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_135_check :
    resFam1_135 = resFamRow 1 135 ∧ signedGuardCheck 160 71 301 resFam1_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 136` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_136_check :
    resFam1_136 = resFamRow 1 136 ∧ signedGuardCheck 160 71 301 resFam1_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 137` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_137_check :
    resFam1_137 = resFamRow 1 137 ∧ signedGuardCheck 160 71 301 resFam1_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 138` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_138_check :
    resFam1_138 = resFamRow 1 138 ∧ signedGuardCheck 160 71 301 resFam1_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 139` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_139_check :
    resFam1_139 = resFamRow 1 139 ∧ signedGuardCheck 160 71 301 resFam1_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 140` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_140_check :
    resFam1_140 = resFamRow 1 140 ∧ signedGuardCheck 160 71 301 resFam1_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 141` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_141_check :
    resFam1_141 = resFamRow 1 141 ∧ signedGuardCheck 160 71 301 resFam1_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 142` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_142_check :
    resFam1_142 = resFamRow 1 142 ∧ signedGuardCheck 160 71 301 resFam1_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 143` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_143_check :
    resFam1_143 = resFamRow 1 143 ∧ signedGuardCheck 160 71 301 resFam1_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 144` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_144_check :
    resFam1_144 = resFamRow 1 144 ∧ signedGuardCheck 160 71 301 resFam1_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 145` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_145_check :
    resFam1_145 = resFamRow 1 145 ∧ signedGuardCheck 160 71 301 resFam1_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 146` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_146_check :
    resFam1_146 = resFamRow 1 146 ∧ signedGuardCheck 160 71 301 resFam1_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 147` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_147_check :
    resFam1_147 = resFamRow 1 147 ∧ signedGuardCheck 160 71 301 resFam1_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 148` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_148_check :
    resFam1_148 = resFamRow 1 148 ∧ signedGuardCheck 160 71 301 resFam1_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `1` (the polar rows over -2μ) equals
`resFamRow 1 149` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam1_149_check :
    resFam1_149 = resFamRow 1 149 ∧ signedGuardCheck 160 71 301 resFam1_149 = true := by
  decide +kernel

/-- The stored sum of residual family `1` (the polar rows over -2μ) equals the packed row sum of
`resFamList1`. -/
theorem resFamSum1_check : resFamSum1 = listRowSum resFamList1 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

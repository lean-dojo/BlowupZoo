/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily2
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 2, indices 75 to 149

Every stored row of family `2` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 75` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_75_check :
    resFam2_75 = resFamRow 2 75 ∧ signedGuardCheck 160 71 301 resFam2_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 76` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_76_check :
    resFam2_76 = resFamRow 2 76 ∧ signedGuardCheck 160 71 301 resFam2_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 77` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_77_check :
    resFam2_77 = resFamRow 2 77 ∧ signedGuardCheck 160 71 301 resFam2_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 78` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_78_check :
    resFam2_78 = resFamRow 2 78 ∧ signedGuardCheck 160 71 301 resFam2_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 79` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_79_check :
    resFam2_79 = resFamRow 2 79 ∧ signedGuardCheck 160 71 301 resFam2_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 80` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_80_check :
    resFam2_80 = resFamRow 2 80 ∧ signedGuardCheck 160 71 301 resFam2_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 81` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_81_check :
    resFam2_81 = resFamRow 2 81 ∧ signedGuardCheck 160 71 301 resFam2_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 82` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_82_check :
    resFam2_82 = resFamRow 2 82 ∧ signedGuardCheck 160 71 301 resFam2_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 83` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_83_check :
    resFam2_83 = resFamRow 2 83 ∧ signedGuardCheck 160 71 301 resFam2_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 84` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_84_check :
    resFam2_84 = resFamRow 2 84 ∧ signedGuardCheck 160 71 301 resFam2_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 85` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_85_check :
    resFam2_85 = resFamRow 2 85 ∧ signedGuardCheck 160 71 301 resFam2_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 86` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_86_check :
    resFam2_86 = resFamRow 2 86 ∧ signedGuardCheck 160 71 301 resFam2_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 87` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_87_check :
    resFam2_87 = resFamRow 2 87 ∧ signedGuardCheck 160 71 301 resFam2_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 88` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_88_check :
    resFam2_88 = resFamRow 2 88 ∧ signedGuardCheck 160 71 301 resFam2_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 89` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_89_check :
    resFam2_89 = resFamRow 2 89 ∧ signedGuardCheck 160 71 301 resFam2_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 90` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_90_check :
    resFam2_90 = resFamRow 2 90 ∧ signedGuardCheck 160 71 301 resFam2_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 91` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_91_check :
    resFam2_91 = resFamRow 2 91 ∧ signedGuardCheck 160 71 301 resFam2_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 92` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_92_check :
    resFam2_92 = resFamRow 2 92 ∧ signedGuardCheck 160 71 301 resFam2_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 93` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_93_check :
    resFam2_93 = resFamRow 2 93 ∧ signedGuardCheck 160 71 301 resFam2_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 94` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_94_check :
    resFam2_94 = resFamRow 2 94 ∧ signedGuardCheck 160 71 301 resFam2_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 95` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_95_check :
    resFam2_95 = resFamRow 2 95 ∧ signedGuardCheck 160 71 301 resFam2_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 96` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_96_check :
    resFam2_96 = resFamRow 2 96 ∧ signedGuardCheck 160 71 301 resFam2_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 97` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_97_check :
    resFam2_97 = resFamRow 2 97 ∧ signedGuardCheck 160 71 301 resFam2_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 98` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_98_check :
    resFam2_98 = resFamRow 2 98 ∧ signedGuardCheck 160 71 301 resFam2_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 99` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_99_check :
    resFam2_99 = resFamRow 2 99 ∧ signedGuardCheck 160 71 301 resFam2_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 100` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_100_check :
    resFam2_100 = resFamRow 2 100 ∧ signedGuardCheck 160 71 301 resFam2_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 101` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_101_check :
    resFam2_101 = resFamRow 2 101 ∧ signedGuardCheck 160 71 301 resFam2_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 102` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_102_check :
    resFam2_102 = resFamRow 2 102 ∧ signedGuardCheck 160 71 301 resFam2_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 103` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_103_check :
    resFam2_103 = resFamRow 2 103 ∧ signedGuardCheck 160 71 301 resFam2_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 104` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_104_check :
    resFam2_104 = resFamRow 2 104 ∧ signedGuardCheck 160 71 301 resFam2_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 105` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_105_check :
    resFam2_105 = resFamRow 2 105 ∧ signedGuardCheck 160 71 301 resFam2_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 106` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_106_check :
    resFam2_106 = resFamRow 2 106 ∧ signedGuardCheck 160 71 301 resFam2_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 107` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_107_check :
    resFam2_107 = resFamRow 2 107 ∧ signedGuardCheck 160 71 301 resFam2_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 108` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_108_check :
    resFam2_108 = resFamRow 2 108 ∧ signedGuardCheck 160 71 301 resFam2_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 109` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_109_check :
    resFam2_109 = resFamRow 2 109 ∧ signedGuardCheck 160 71 301 resFam2_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 110` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_110_check :
    resFam2_110 = resFamRow 2 110 ∧ signedGuardCheck 160 71 301 resFam2_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 111` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_111_check :
    resFam2_111 = resFamRow 2 111 ∧ signedGuardCheck 160 71 301 resFam2_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 112` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_112_check :
    resFam2_112 = resFamRow 2 112 ∧ signedGuardCheck 160 71 301 resFam2_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 113` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_113_check :
    resFam2_113 = resFamRow 2 113 ∧ signedGuardCheck 160 71 301 resFam2_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 114` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_114_check :
    resFam2_114 = resFamRow 2 114 ∧ signedGuardCheck 160 71 301 resFam2_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 115` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_115_check :
    resFam2_115 = resFamRow 2 115 ∧ signedGuardCheck 160 71 301 resFam2_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 116` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_116_check :
    resFam2_116 = resFamRow 2 116 ∧ signedGuardCheck 160 71 301 resFam2_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 117` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_117_check :
    resFam2_117 = resFamRow 2 117 ∧ signedGuardCheck 160 71 301 resFam2_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 118` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_118_check :
    resFam2_118 = resFamRow 2 118 ∧ signedGuardCheck 160 71 301 resFam2_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 119` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_119_check :
    resFam2_119 = resFamRow 2 119 ∧ signedGuardCheck 160 71 301 resFam2_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 120` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_120_check :
    resFam2_120 = resFamRow 2 120 ∧ signedGuardCheck 160 71 301 resFam2_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 121` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_121_check :
    resFam2_121 = resFamRow 2 121 ∧ signedGuardCheck 160 71 301 resFam2_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 122` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_122_check :
    resFam2_122 = resFamRow 2 122 ∧ signedGuardCheck 160 71 301 resFam2_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 123` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_123_check :
    resFam2_123 = resFamRow 2 123 ∧ signedGuardCheck 160 71 301 resFam2_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 124` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_124_check :
    resFam2_124 = resFamRow 2 124 ∧ signedGuardCheck 160 71 301 resFam2_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 125` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_125_check :
    resFam2_125 = resFamRow 2 125 ∧ signedGuardCheck 160 71 301 resFam2_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 126` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_126_check :
    resFam2_126 = resFamRow 2 126 ∧ signedGuardCheck 160 71 301 resFam2_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 127` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_127_check :
    resFam2_127 = resFamRow 2 127 ∧ signedGuardCheck 160 71 301 resFam2_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 128` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_128_check :
    resFam2_128 = resFamRow 2 128 ∧ signedGuardCheck 160 71 301 resFam2_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 129` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_129_check :
    resFam2_129 = resFamRow 2 129 ∧ signedGuardCheck 160 71 301 resFam2_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 130` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_130_check :
    resFam2_130 = resFamRow 2 130 ∧ signedGuardCheck 160 71 301 resFam2_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 131` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_131_check :
    resFam2_131 = resFamRow 2 131 ∧ signedGuardCheck 160 71 301 resFam2_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 132` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_132_check :
    resFam2_132 = resFamRow 2 132 ∧ signedGuardCheck 160 71 301 resFam2_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 133` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_133_check :
    resFam2_133 = resFamRow 2 133 ∧ signedGuardCheck 160 71 301 resFam2_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 134` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_134_check :
    resFam2_134 = resFamRow 2 134 ∧ signedGuardCheck 160 71 301 resFam2_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 135` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_135_check :
    resFam2_135 = resFamRow 2 135 ∧ signedGuardCheck 160 71 301 resFam2_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 136` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_136_check :
    resFam2_136 = resFamRow 2 136 ∧ signedGuardCheck 160 71 301 resFam2_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 137` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_137_check :
    resFam2_137 = resFamRow 2 137 ∧ signedGuardCheck 160 71 301 resFam2_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 138` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_138_check :
    resFam2_138 = resFamRow 2 138 ∧ signedGuardCheck 160 71 301 resFam2_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 139` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_139_check :
    resFam2_139 = resFamRow 2 139 ∧ signedGuardCheck 160 71 301 resFam2_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 140` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_140_check :
    resFam2_140 = resFamRow 2 140 ∧ signedGuardCheck 160 71 301 resFam2_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 141` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_141_check :
    resFam2_141 = resFamRow 2 141 ∧ signedGuardCheck 160 71 301 resFam2_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 142` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_142_check :
    resFam2_142 = resFamRow 2 142 ∧ signedGuardCheck 160 71 301 resFam2_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 143` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_143_check :
    resFam2_143 = resFamRow 2 143 ∧ signedGuardCheck 160 71 301 resFam2_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 144` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_144_check :
    resFam2_144 = resFamRow 2 144 ∧ signedGuardCheck 160 71 301 resFam2_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 145` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_145_check :
    resFam2_145 = resFamRow 2 145 ∧ signedGuardCheck 160 71 301 resFam2_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 146` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_146_check :
    resFam2_146 = resFamRow 2 146 ∧ signedGuardCheck 160 71 301 resFam2_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 147` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_147_check :
    resFam2_147 = resFamRow 2 147 ∧ signedGuardCheck 160 71 301 resFam2_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 148` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_148_check :
    resFam2_148 = resFamRow 2 148 ∧ signedGuardCheck 160 71 301 resFam2_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `2` (the polar derivative rows over -2μ) equals
`resFamRow 2 149` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam2_149_check :
    resFam2_149 = resFamRow 2 149 ∧ signedGuardCheck 160 71 301 resFam2_149 = true := by
  decide +kernel

/-- The stored sum of residual family `2` (the polar derivative rows over -2μ) equals the packed
row sum of `resFamList2`. -/
theorem resFamSum2_check : resFamSum2 = listRowSum resFamList2 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

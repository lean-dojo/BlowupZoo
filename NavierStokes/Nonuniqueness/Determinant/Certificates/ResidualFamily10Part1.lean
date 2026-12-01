/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily10
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 10, indices 75 to 149

Every stored row of family `10` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 75` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_75_check :
    resFam10_75 = resFamRow 10 75 ∧ signedGuardCheck 160 71 301 resFam10_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 76` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_76_check :
    resFam10_76 = resFamRow 10 76 ∧ signedGuardCheck 160 71 301 resFam10_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 77` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_77_check :
    resFam10_77 = resFamRow 10 77 ∧ signedGuardCheck 160 71 301 resFam10_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 78` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_78_check :
    resFam10_78 = resFamRow 10 78 ∧ signedGuardCheck 160 71 301 resFam10_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 79` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_79_check :
    resFam10_79 = resFamRow 10 79 ∧ signedGuardCheck 160 71 301 resFam10_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 80` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_80_check :
    resFam10_80 = resFamRow 10 80 ∧ signedGuardCheck 160 71 301 resFam10_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 81` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_81_check :
    resFam10_81 = resFamRow 10 81 ∧ signedGuardCheck 160 71 301 resFam10_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 82` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_82_check :
    resFam10_82 = resFamRow 10 82 ∧ signedGuardCheck 160 71 301 resFam10_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 83` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_83_check :
    resFam10_83 = resFamRow 10 83 ∧ signedGuardCheck 160 71 301 resFam10_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 84` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_84_check :
    resFam10_84 = resFamRow 10 84 ∧ signedGuardCheck 160 71 301 resFam10_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 85` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_85_check :
    resFam10_85 = resFamRow 10 85 ∧ signedGuardCheck 160 71 301 resFam10_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 86` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_86_check :
    resFam10_86 = resFamRow 10 86 ∧ signedGuardCheck 160 71 301 resFam10_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 87` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_87_check :
    resFam10_87 = resFamRow 10 87 ∧ signedGuardCheck 160 71 301 resFam10_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 88` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_88_check :
    resFam10_88 = resFamRow 10 88 ∧ signedGuardCheck 160 71 301 resFam10_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 89` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_89_check :
    resFam10_89 = resFamRow 10 89 ∧ signedGuardCheck 160 71 301 resFam10_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 90` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_90_check :
    resFam10_90 = resFamRow 10 90 ∧ signedGuardCheck 160 71 301 resFam10_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 91` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_91_check :
    resFam10_91 = resFamRow 10 91 ∧ signedGuardCheck 160 71 301 resFam10_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 92` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_92_check :
    resFam10_92 = resFamRow 10 92 ∧ signedGuardCheck 160 71 301 resFam10_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 93` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_93_check :
    resFam10_93 = resFamRow 10 93 ∧ signedGuardCheck 160 71 301 resFam10_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 94` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_94_check :
    resFam10_94 = resFamRow 10 94 ∧ signedGuardCheck 160 71 301 resFam10_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 95` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_95_check :
    resFam10_95 = resFamRow 10 95 ∧ signedGuardCheck 160 71 301 resFam10_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 96` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_96_check :
    resFam10_96 = resFamRow 10 96 ∧ signedGuardCheck 160 71 301 resFam10_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 97` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_97_check :
    resFam10_97 = resFamRow 10 97 ∧ signedGuardCheck 160 71 301 resFam10_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 98` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_98_check :
    resFam10_98 = resFamRow 10 98 ∧ signedGuardCheck 160 71 301 resFam10_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 99` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`) in
`160`-bit slots. -/
theorem resFam10_99_check :
    resFam10_99 = resFamRow 10 99 ∧ signedGuardCheck 160 71 301 resFam10_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 100` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_100_check :
    resFam10_100 = resFamRow 10 100 ∧ signedGuardCheck 160 71 301 resFam10_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 101` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_101_check :
    resFam10_101 = resFamRow 10 101 ∧ signedGuardCheck 160 71 301 resFam10_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 102` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_102_check :
    resFam10_102 = resFamRow 10 102 ∧ signedGuardCheck 160 71 301 resFam10_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 103` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_103_check :
    resFam10_103 = resFamRow 10 103 ∧ signedGuardCheck 160 71 301 resFam10_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 104` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_104_check :
    resFam10_104 = resFamRow 10 104 ∧ signedGuardCheck 160 71 301 resFam10_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 105` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_105_check :
    resFam10_105 = resFamRow 10 105 ∧ signedGuardCheck 160 71 301 resFam10_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 106` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_106_check :
    resFam10_106 = resFamRow 10 106 ∧ signedGuardCheck 160 71 301 resFam10_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 107` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_107_check :
    resFam10_107 = resFamRow 10 107 ∧ signedGuardCheck 160 71 301 resFam10_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 108` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_108_check :
    resFam10_108 = resFamRow 10 108 ∧ signedGuardCheck 160 71 301 resFam10_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 109` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_109_check :
    resFam10_109 = resFamRow 10 109 ∧ signedGuardCheck 160 71 301 resFam10_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 110` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_110_check :
    resFam10_110 = resFamRow 10 110 ∧ signedGuardCheck 160 71 301 resFam10_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 111` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_111_check :
    resFam10_111 = resFamRow 10 111 ∧ signedGuardCheck 160 71 301 resFam10_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 112` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_112_check :
    resFam10_112 = resFamRow 10 112 ∧ signedGuardCheck 160 71 301 resFam10_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 113` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_113_check :
    resFam10_113 = resFamRow 10 113 ∧ signedGuardCheck 160 71 301 resFam10_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 114` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_114_check :
    resFam10_114 = resFamRow 10 114 ∧ signedGuardCheck 160 71 301 resFam10_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 115` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_115_check :
    resFam10_115 = resFamRow 10 115 ∧ signedGuardCheck 160 71 301 resFam10_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 116` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_116_check :
    resFam10_116 = resFamRow 10 116 ∧ signedGuardCheck 160 71 301 resFam10_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 117` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_117_check :
    resFam10_117 = resFamRow 10 117 ∧ signedGuardCheck 160 71 301 resFam10_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 118` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_118_check :
    resFam10_118 = resFamRow 10 118 ∧ signedGuardCheck 160 71 301 resFam10_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 119` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_119_check :
    resFam10_119 = resFamRow 10 119 ∧ signedGuardCheck 160 71 301 resFam10_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 120` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_120_check :
    resFam10_120 = resFamRow 10 120 ∧ signedGuardCheck 160 71 301 resFam10_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 121` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_121_check :
    resFam10_121 = resFamRow 10 121 ∧ signedGuardCheck 160 71 301 resFam10_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 122` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_122_check :
    resFam10_122 = resFamRow 10 122 ∧ signedGuardCheck 160 71 301 resFam10_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 123` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_123_check :
    resFam10_123 = resFamRow 10 123 ∧ signedGuardCheck 160 71 301 resFam10_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 124` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_124_check :
    resFam10_124 = resFamRow 10 124 ∧ signedGuardCheck 160 71 301 resFam10_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 125` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_125_check :
    resFam10_125 = resFamRow 10 125 ∧ signedGuardCheck 160 71 301 resFam10_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 126` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_126_check :
    resFam10_126 = resFamRow 10 126 ∧ signedGuardCheck 160 71 301 resFam10_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 127` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_127_check :
    resFam10_127 = resFamRow 10 127 ∧ signedGuardCheck 160 71 301 resFam10_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 128` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_128_check :
    resFam10_128 = resFamRow 10 128 ∧ signedGuardCheck 160 71 301 resFam10_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 129` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_129_check :
    resFam10_129 = resFamRow 10 129 ∧ signedGuardCheck 160 71 301 resFam10_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 130` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_130_check :
    resFam10_130 = resFamRow 10 130 ∧ signedGuardCheck 160 71 301 resFam10_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 131` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_131_check :
    resFam10_131 = resFamRow 10 131 ∧ signedGuardCheck 160 71 301 resFam10_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 132` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_132_check :
    resFam10_132 = resFamRow 10 132 ∧ signedGuardCheck 160 71 301 resFam10_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 133` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_133_check :
    resFam10_133 = resFamRow 10 133 ∧ signedGuardCheck 160 71 301 resFam10_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 134` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_134_check :
    resFam10_134 = resFamRow 10 134 ∧ signedGuardCheck 160 71 301 resFam10_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 135` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_135_check :
    resFam10_135 = resFamRow 10 135 ∧ signedGuardCheck 160 71 301 resFam10_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 136` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_136_check :
    resFam10_136 = resFamRow 10 136 ∧ signedGuardCheck 160 71 301 resFam10_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 137` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_137_check :
    resFam10_137 = resFamRow 10 137 ∧ signedGuardCheck 160 71 301 resFam10_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 138` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_138_check :
    resFam10_138 = resFamRow 10 138 ∧ signedGuardCheck 160 71 301 resFam10_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 139` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_139_check :
    resFam10_139 = resFamRow 10 139 ∧ signedGuardCheck 160 71 301 resFam10_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 140` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_140_check :
    resFam10_140 = resFamRow 10 140 ∧ signedGuardCheck 160 71 301 resFam10_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 141` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_141_check :
    resFam10_141 = resFamRow 10 141 ∧ signedGuardCheck 160 71 301 resFam10_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 142` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_142_check :
    resFam10_142 = resFamRow 10 142 ∧ signedGuardCheck 160 71 301 resFam10_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 143` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_143_check :
    resFam10_143 = resFamRow 10 143 ∧ signedGuardCheck 160 71 301 resFam10_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 144` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_144_check :
    resFam10_144 = resFamRow 10 144 ∧ signedGuardCheck 160 71 301 resFam10_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 145` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_145_check :
    resFam10_145 = resFamRow 10 145 ∧ signedGuardCheck 160 71 301 resFam10_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 146` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_146_check :
    resFam10_146 = resFamRow 10 146 ∧ signedGuardCheck 160 71 301 resFam10_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 147` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_147_check :
    resFam10_147 = resFamRow 10 147 ∧ signedGuardCheck 160 71 301 resFam10_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 148` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_148_check :
    resFam10_148 = resFamRow 10 148 ∧ signedGuardCheck 160 71 301 resFam10_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `10` (μ times the polar rows over -2μ) equals
`resFamRow 10 149` and satisfies the `301`-slot signed guard with parameter `71` (bound `2^70`)
in `160`-bit slots. -/
theorem resFam10_149_check :
    resFam10_149 = resFamRow 10 149 ∧ signedGuardCheck 160 71 301 resFam10_149 = true := by
  decide +kernel

/-- The stored sum of residual family `10` (μ times the polar rows over -2μ) equals the packed
row sum of `resFamList10`. -/
theorem resFamSum10_check : resFamSum10 = listRowSum resFamList10 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

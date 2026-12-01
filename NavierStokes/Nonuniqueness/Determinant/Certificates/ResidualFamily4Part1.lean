/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily4
public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family 4, indices 75 to 149

Every stored row of family `4` in this range is its packed definition and every entry is at most
`2 ^ 70` in absolute value, and the stored sum is the sum of the rows.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- Stored angular row `75` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 75` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_75_check :
    resFam4_75 = resFamRow 4 75 ∧ signedGuardCheck 160 71 302 resFam4_75 = true := by
  decide +kernel

/-- Stored angular row `76` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 76` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_76_check :
    resFam4_76 = resFamRow 4 76 ∧ signedGuardCheck 160 71 302 resFam4_76 = true := by
  decide +kernel

/-- Stored angular row `77` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 77` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_77_check :
    resFam4_77 = resFamRow 4 77 ∧ signedGuardCheck 160 71 302 resFam4_77 = true := by
  decide +kernel

/-- Stored angular row `78` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 78` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_78_check :
    resFam4_78 = resFamRow 4 78 ∧ signedGuardCheck 160 71 302 resFam4_78 = true := by
  decide +kernel

/-- Stored angular row `79` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 79` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_79_check :
    resFam4_79 = resFamRow 4 79 ∧ signedGuardCheck 160 71 302 resFam4_79 = true := by
  decide +kernel

/-- Stored angular row `80` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 80` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_80_check :
    resFam4_80 = resFamRow 4 80 ∧ signedGuardCheck 160 71 302 resFam4_80 = true := by
  decide +kernel

/-- Stored angular row `81` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 81` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_81_check :
    resFam4_81 = resFamRow 4 81 ∧ signedGuardCheck 160 71 302 resFam4_81 = true := by
  decide +kernel

/-- Stored angular row `82` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 82` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_82_check :
    resFam4_82 = resFamRow 4 82 ∧ signedGuardCheck 160 71 302 resFam4_82 = true := by
  decide +kernel

/-- Stored angular row `83` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 83` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_83_check :
    resFam4_83 = resFamRow 4 83 ∧ signedGuardCheck 160 71 302 resFam4_83 = true := by
  decide +kernel

/-- Stored angular row `84` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 84` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_84_check :
    resFam4_84 = resFamRow 4 84 ∧ signedGuardCheck 160 71 302 resFam4_84 = true := by
  decide +kernel

/-- Stored angular row `85` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 85` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_85_check :
    resFam4_85 = resFamRow 4 85 ∧ signedGuardCheck 160 71 302 resFam4_85 = true := by
  decide +kernel

/-- Stored angular row `86` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 86` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_86_check :
    resFam4_86 = resFamRow 4 86 ∧ signedGuardCheck 160 71 302 resFam4_86 = true := by
  decide +kernel

/-- Stored angular row `87` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 87` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_87_check :
    resFam4_87 = resFamRow 4 87 ∧ signedGuardCheck 160 71 302 resFam4_87 = true := by
  decide +kernel

/-- Stored angular row `88` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 88` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_88_check :
    resFam4_88 = resFamRow 4 88 ∧ signedGuardCheck 160 71 302 resFam4_88 = true := by
  decide +kernel

/-- Stored angular row `89` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 89` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_89_check :
    resFam4_89 = resFamRow 4 89 ∧ signedGuardCheck 160 71 302 resFam4_89 = true := by
  decide +kernel

/-- Stored angular row `90` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 90` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_90_check :
    resFam4_90 = resFamRow 4 90 ∧ signedGuardCheck 160 71 302 resFam4_90 = true := by
  decide +kernel

/-- Stored angular row `91` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 91` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_91_check :
    resFam4_91 = resFamRow 4 91 ∧ signedGuardCheck 160 71 302 resFam4_91 = true := by
  decide +kernel

/-- Stored angular row `92` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 92` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_92_check :
    resFam4_92 = resFamRow 4 92 ∧ signedGuardCheck 160 71 302 resFam4_92 = true := by
  decide +kernel

/-- Stored angular row `93` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 93` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_93_check :
    resFam4_93 = resFamRow 4 93 ∧ signedGuardCheck 160 71 302 resFam4_93 = true := by
  decide +kernel

/-- Stored angular row `94` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 94` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_94_check :
    resFam4_94 = resFamRow 4 94 ∧ signedGuardCheck 160 71 302 resFam4_94 = true := by
  decide +kernel

/-- Stored angular row `95` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 95` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_95_check :
    resFam4_95 = resFamRow 4 95 ∧ signedGuardCheck 160 71 302 resFam4_95 = true := by
  decide +kernel

/-- Stored angular row `96` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 96` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_96_check :
    resFam4_96 = resFamRow 4 96 ∧ signedGuardCheck 160 71 302 resFam4_96 = true := by
  decide +kernel

/-- Stored angular row `97` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 97` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_97_check :
    resFam4_97 = resFamRow 4 97 ∧ signedGuardCheck 160 71 302 resFam4_97 = true := by
  decide +kernel

/-- Stored angular row `98` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 98` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_98_check :
    resFam4_98 = resFamRow 4 98 ∧ signedGuardCheck 160 71 302 resFam4_98 = true := by
  decide +kernel

/-- Stored angular row `99` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 99` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_99_check :
    resFam4_99 = resFamRow 4 99 ∧ signedGuardCheck 160 71 302 resFam4_99 = true := by
  decide +kernel

/-- Stored angular row `100` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 100` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_100_check :
    resFam4_100 = resFamRow 4 100 ∧ signedGuardCheck 160 71 302 resFam4_100 = true := by
  decide +kernel

/-- Stored angular row `101` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 101` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_101_check :
    resFam4_101 = resFamRow 4 101 ∧ signedGuardCheck 160 71 302 resFam4_101 = true := by
  decide +kernel

/-- Stored angular row `102` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 102` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_102_check :
    resFam4_102 = resFamRow 4 102 ∧ signedGuardCheck 160 71 302 resFam4_102 = true := by
  decide +kernel

/-- Stored angular row `103` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 103` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_103_check :
    resFam4_103 = resFamRow 4 103 ∧ signedGuardCheck 160 71 302 resFam4_103 = true := by
  decide +kernel

/-- Stored angular row `104` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 104` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_104_check :
    resFam4_104 = resFamRow 4 104 ∧ signedGuardCheck 160 71 302 resFam4_104 = true := by
  decide +kernel

/-- Stored angular row `105` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 105` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_105_check :
    resFam4_105 = resFamRow 4 105 ∧ signedGuardCheck 160 71 302 resFam4_105 = true := by
  decide +kernel

/-- Stored angular row `106` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 106` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_106_check :
    resFam4_106 = resFamRow 4 106 ∧ signedGuardCheck 160 71 302 resFam4_106 = true := by
  decide +kernel

/-- Stored angular row `107` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 107` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_107_check :
    resFam4_107 = resFamRow 4 107 ∧ signedGuardCheck 160 71 302 resFam4_107 = true := by
  decide +kernel

/-- Stored angular row `108` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 108` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_108_check :
    resFam4_108 = resFamRow 4 108 ∧ signedGuardCheck 160 71 302 resFam4_108 = true := by
  decide +kernel

/-- Stored angular row `109` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 109` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_109_check :
    resFam4_109 = resFamRow 4 109 ∧ signedGuardCheck 160 71 302 resFam4_109 = true := by
  decide +kernel

/-- Stored angular row `110` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 110` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_110_check :
    resFam4_110 = resFamRow 4 110 ∧ signedGuardCheck 160 71 302 resFam4_110 = true := by
  decide +kernel

/-- Stored angular row `111` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 111` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_111_check :
    resFam4_111 = resFamRow 4 111 ∧ signedGuardCheck 160 71 302 resFam4_111 = true := by
  decide +kernel

/-- Stored angular row `112` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 112` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_112_check :
    resFam4_112 = resFamRow 4 112 ∧ signedGuardCheck 160 71 302 resFam4_112 = true := by
  decide +kernel

/-- Stored angular row `113` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 113` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_113_check :
    resFam4_113 = resFamRow 4 113 ∧ signedGuardCheck 160 71 302 resFam4_113 = true := by
  decide +kernel

/-- Stored angular row `114` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 114` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_114_check :
    resFam4_114 = resFamRow 4 114 ∧ signedGuardCheck 160 71 302 resFam4_114 = true := by
  decide +kernel

/-- Stored angular row `115` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 115` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_115_check :
    resFam4_115 = resFamRow 4 115 ∧ signedGuardCheck 160 71 302 resFam4_115 = true := by
  decide +kernel

/-- Stored angular row `116` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 116` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_116_check :
    resFam4_116 = resFamRow 4 116 ∧ signedGuardCheck 160 71 302 resFam4_116 = true := by
  decide +kernel

/-- Stored angular row `117` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 117` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_117_check :
    resFam4_117 = resFamRow 4 117 ∧ signedGuardCheck 160 71 302 resFam4_117 = true := by
  decide +kernel

/-- Stored angular row `118` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 118` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_118_check :
    resFam4_118 = resFamRow 4 118 ∧ signedGuardCheck 160 71 302 resFam4_118 = true := by
  decide +kernel

/-- Stored angular row `119` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 119` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_119_check :
    resFam4_119 = resFamRow 4 119 ∧ signedGuardCheck 160 71 302 resFam4_119 = true := by
  decide +kernel

/-- Stored angular row `120` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 120` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_120_check :
    resFam4_120 = resFamRow 4 120 ∧ signedGuardCheck 160 71 302 resFam4_120 = true := by
  decide +kernel

/-- Stored angular row `121` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 121` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_121_check :
    resFam4_121 = resFamRow 4 121 ∧ signedGuardCheck 160 71 302 resFam4_121 = true := by
  decide +kernel

/-- Stored angular row `122` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 122` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_122_check :
    resFam4_122 = resFamRow 4 122 ∧ signedGuardCheck 160 71 302 resFam4_122 = true := by
  decide +kernel

/-- Stored angular row `123` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 123` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_123_check :
    resFam4_123 = resFamRow 4 123 ∧ signedGuardCheck 160 71 302 resFam4_123 = true := by
  decide +kernel

/-- Stored angular row `124` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 124` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_124_check :
    resFam4_124 = resFamRow 4 124 ∧ signedGuardCheck 160 71 302 resFam4_124 = true := by
  decide +kernel

/-- Stored angular row `125` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 125` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_125_check :
    resFam4_125 = resFamRow 4 125 ∧ signedGuardCheck 160 71 302 resFam4_125 = true := by
  decide +kernel

/-- Stored angular row `126` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 126` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_126_check :
    resFam4_126 = resFamRow 4 126 ∧ signedGuardCheck 160 71 302 resFam4_126 = true := by
  decide +kernel

/-- Stored angular row `127` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 127` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_127_check :
    resFam4_127 = resFamRow 4 127 ∧ signedGuardCheck 160 71 302 resFam4_127 = true := by
  decide +kernel

/-- Stored angular row `128` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 128` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_128_check :
    resFam4_128 = resFamRow 4 128 ∧ signedGuardCheck 160 71 302 resFam4_128 = true := by
  decide +kernel

/-- Stored angular row `129` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 129` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_129_check :
    resFam4_129 = resFamRow 4 129 ∧ signedGuardCheck 160 71 302 resFam4_129 = true := by
  decide +kernel

/-- Stored angular row `130` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 130` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_130_check :
    resFam4_130 = resFamRow 4 130 ∧ signedGuardCheck 160 71 302 resFam4_130 = true := by
  decide +kernel

/-- Stored angular row `131` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 131` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_131_check :
    resFam4_131 = resFamRow 4 131 ∧ signedGuardCheck 160 71 302 resFam4_131 = true := by
  decide +kernel

/-- Stored angular row `132` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 132` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_132_check :
    resFam4_132 = resFamRow 4 132 ∧ signedGuardCheck 160 71 302 resFam4_132 = true := by
  decide +kernel

/-- Stored angular row `133` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 133` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_133_check :
    resFam4_133 = resFamRow 4 133 ∧ signedGuardCheck 160 71 302 resFam4_133 = true := by
  decide +kernel

/-- Stored angular row `134` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 134` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_134_check :
    resFam4_134 = resFamRow 4 134 ∧ signedGuardCheck 160 71 302 resFam4_134 = true := by
  decide +kernel

/-- Stored angular row `135` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 135` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_135_check :
    resFam4_135 = resFamRow 4 135 ∧ signedGuardCheck 160 71 302 resFam4_135 = true := by
  decide +kernel

/-- Stored angular row `136` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 136` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_136_check :
    resFam4_136 = resFamRow 4 136 ∧ signedGuardCheck 160 71 302 resFam4_136 = true := by
  decide +kernel

/-- Stored angular row `137` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 137` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_137_check :
    resFam4_137 = resFamRow 4 137 ∧ signedGuardCheck 160 71 302 resFam4_137 = true := by
  decide +kernel

/-- Stored angular row `138` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 138` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_138_check :
    resFam4_138 = resFamRow 4 138 ∧ signedGuardCheck 160 71 302 resFam4_138 = true := by
  decide +kernel

/-- Stored angular row `139` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 139` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_139_check :
    resFam4_139 = resFamRow 4 139 ∧ signedGuardCheck 160 71 302 resFam4_139 = true := by
  decide +kernel

/-- Stored angular row `140` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 140` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_140_check :
    resFam4_140 = resFamRow 4 140 ∧ signedGuardCheck 160 71 302 resFam4_140 = true := by
  decide +kernel

/-- Stored angular row `141` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 141` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_141_check :
    resFam4_141 = resFamRow 4 141 ∧ signedGuardCheck 160 71 302 resFam4_141 = true := by
  decide +kernel

/-- Stored angular row `142` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 142` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_142_check :
    resFam4_142 = resFamRow 4 142 ∧ signedGuardCheck 160 71 302 resFam4_142 = true := by
  decide +kernel

/-- Stored angular row `143` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 143` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_143_check :
    resFam4_143 = resFamRow 4 143 ∧ signedGuardCheck 160 71 302 resFam4_143 = true := by
  decide +kernel

/-- Stored angular row `144` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 144` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_144_check :
    resFam4_144 = resFamRow 4 144 ∧ signedGuardCheck 160 71 302 resFam4_144 = true := by
  decide +kernel

/-- Stored angular row `145` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 145` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_145_check :
    resFam4_145 = resFamRow 4 145 ∧ signedGuardCheck 160 71 302 resFam4_145 = true := by
  decide +kernel

/-- Stored angular row `146` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 146` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_146_check :
    resFam4_146 = resFamRow 4 146 ∧ signedGuardCheck 160 71 302 resFam4_146 = true := by
  decide +kernel

/-- Stored angular row `147` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 147` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_147_check :
    resFam4_147 = resFamRow 4 147 ∧ signedGuardCheck 160 71 302 resFam4_147 = true := by
  decide +kernel

/-- Stored angular row `148` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 148` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_148_check :
    resFam4_148 = resFamRow 4 148 ∧ signedGuardCheck 160 71 302 resFam4_148 = true := by
  decide +kernel

/-- Stored angular row `149` of residual family `4` (the angular Laplacian rows of the swirl)
equals `resFamRow 4 149` and satisfies the `302`-slot signed guard with parameter `71` (bound
`2^70`) in `160`-bit slots. -/
theorem resFam4_149_check :
    resFam4_149 = resFamRow 4 149 ∧ signedGuardCheck 160 71 302 resFam4_149 = true := by
  decide +kernel

/-- The stored sum of residual family `4` (the angular Laplacian rows of the swirl) equals the
packed row sum of `resFamList4`. -/
theorem resFamSum4_check : resFamSum4 = listRowSum resFamList4 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant

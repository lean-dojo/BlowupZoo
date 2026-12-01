/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family0
public import NavierStokes.Nonuniqueness.EvenResidual.Families
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of the even family 0, indices 75 to 149

Every stored row of the even family `0` in this range is its packed definition and every entry is at
most `2 ^ 70` in absolute value, and the stored sum is the sum of the rows. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored angular row `75` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 75`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_75_check :
    evFam0_75 = evenFamRow 0 75 ∧ signedGuardCheck 160 71 302 evFam0_75 = true := by
  decide +kernel

/-- Stored angular row `76` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 76`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_76_check :
    evFam0_76 = evenFamRow 0 76 ∧ signedGuardCheck 160 71 302 evFam0_76 = true := by
  decide +kernel

/-- Stored angular row `77` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 77`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_77_check :
    evFam0_77 = evenFamRow 0 77 ∧ signedGuardCheck 160 71 302 evFam0_77 = true := by
  decide +kernel

/-- Stored angular row `78` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 78`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_78_check :
    evFam0_78 = evenFamRow 0 78 ∧ signedGuardCheck 160 71 302 evFam0_78 = true := by
  decide +kernel

/-- Stored angular row `79` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 79`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_79_check :
    evFam0_79 = evenFamRow 0 79 ∧ signedGuardCheck 160 71 302 evFam0_79 = true := by
  decide +kernel

/-- Stored angular row `80` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 80`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_80_check :
    evFam0_80 = evenFamRow 0 80 ∧ signedGuardCheck 160 71 302 evFam0_80 = true := by
  decide +kernel

/-- Stored angular row `81` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 81`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_81_check :
    evFam0_81 = evenFamRow 0 81 ∧ signedGuardCheck 160 71 302 evFam0_81 = true := by
  decide +kernel

/-- Stored angular row `82` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 82`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_82_check :
    evFam0_82 = evenFamRow 0 82 ∧ signedGuardCheck 160 71 302 evFam0_82 = true := by
  decide +kernel

/-- Stored angular row `83` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 83`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_83_check :
    evFam0_83 = evenFamRow 0 83 ∧ signedGuardCheck 160 71 302 evFam0_83 = true := by
  decide +kernel

/-- Stored angular row `84` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 84`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_84_check :
    evFam0_84 = evenFamRow 0 84 ∧ signedGuardCheck 160 71 302 evFam0_84 = true := by
  decide +kernel

/-- Stored angular row `85` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 85`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_85_check :
    evFam0_85 = evenFamRow 0 85 ∧ signedGuardCheck 160 71 302 evFam0_85 = true := by
  decide +kernel

/-- Stored angular row `86` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 86`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_86_check :
    evFam0_86 = evenFamRow 0 86 ∧ signedGuardCheck 160 71 302 evFam0_86 = true := by
  decide +kernel

/-- Stored angular row `87` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 87`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_87_check :
    evFam0_87 = evenFamRow 0 87 ∧ signedGuardCheck 160 71 302 evFam0_87 = true := by
  decide +kernel

/-- Stored angular row `88` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 88`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_88_check :
    evFam0_88 = evenFamRow 0 88 ∧ signedGuardCheck 160 71 302 evFam0_88 = true := by
  decide +kernel

/-- Stored angular row `89` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 89`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_89_check :
    evFam0_89 = evenFamRow 0 89 ∧ signedGuardCheck 160 71 302 evFam0_89 = true := by
  decide +kernel

/-- Stored angular row `90` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 90`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_90_check :
    evFam0_90 = evenFamRow 0 90 ∧ signedGuardCheck 160 71 302 evFam0_90 = true := by
  decide +kernel

/-- Stored angular row `91` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 91`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_91_check :
    evFam0_91 = evenFamRow 0 91 ∧ signedGuardCheck 160 71 302 evFam0_91 = true := by
  decide +kernel

/-- Stored angular row `92` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 92`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_92_check :
    evFam0_92 = evenFamRow 0 92 ∧ signedGuardCheck 160 71 302 evFam0_92 = true := by
  decide +kernel

/-- Stored angular row `93` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 93`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_93_check :
    evFam0_93 = evenFamRow 0 93 ∧ signedGuardCheck 160 71 302 evFam0_93 = true := by
  decide +kernel

/-- Stored angular row `94` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 94`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_94_check :
    evFam0_94 = evenFamRow 0 94 ∧ signedGuardCheck 160 71 302 evFam0_94 = true := by
  decide +kernel

/-- Stored angular row `95` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 95`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_95_check :
    evFam0_95 = evenFamRow 0 95 ∧ signedGuardCheck 160 71 302 evFam0_95 = true := by
  decide +kernel

/-- Stored angular row `96` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 96`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_96_check :
    evFam0_96 = evenFamRow 0 96 ∧ signedGuardCheck 160 71 302 evFam0_96 = true := by
  decide +kernel

/-- Stored angular row `97` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 97`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_97_check :
    evFam0_97 = evenFamRow 0 97 ∧ signedGuardCheck 160 71 302 evFam0_97 = true := by
  decide +kernel

/-- Stored angular row `98` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 98`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_98_check :
    evFam0_98 = evenFamRow 0 98 ∧ signedGuardCheck 160 71 302 evFam0_98 = true := by
  decide +kernel

/-- Stored angular row `99` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 99`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_99_check :
    evFam0_99 = evenFamRow 0 99 ∧ signedGuardCheck 160 71 302 evFam0_99 = true := by
  decide +kernel

/-- Stored angular row `100` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 100`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_100_check :
    evFam0_100 = evenFamRow 0 100 ∧ signedGuardCheck 160 71 302 evFam0_100 = true := by
  decide +kernel

/-- Stored angular row `101` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 101`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_101_check :
    evFam0_101 = evenFamRow 0 101 ∧ signedGuardCheck 160 71 302 evFam0_101 = true := by
  decide +kernel

/-- Stored angular row `102` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 102`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_102_check :
    evFam0_102 = evenFamRow 0 102 ∧ signedGuardCheck 160 71 302 evFam0_102 = true := by
  decide +kernel

/-- Stored angular row `103` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 103`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_103_check :
    evFam0_103 = evenFamRow 0 103 ∧ signedGuardCheck 160 71 302 evFam0_103 = true := by
  decide +kernel

/-- Stored angular row `104` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 104`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_104_check :
    evFam0_104 = evenFamRow 0 104 ∧ signedGuardCheck 160 71 302 evFam0_104 = true := by
  decide +kernel

/-- Stored angular row `105` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 105`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_105_check :
    evFam0_105 = evenFamRow 0 105 ∧ signedGuardCheck 160 71 302 evFam0_105 = true := by
  decide +kernel

/-- Stored angular row `106` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 106`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_106_check :
    evFam0_106 = evenFamRow 0 106 ∧ signedGuardCheck 160 71 302 evFam0_106 = true := by
  decide +kernel

/-- Stored angular row `107` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 107`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_107_check :
    evFam0_107 = evenFamRow 0 107 ∧ signedGuardCheck 160 71 302 evFam0_107 = true := by
  decide +kernel

/-- Stored angular row `108` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 108`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_108_check :
    evFam0_108 = evenFamRow 0 108 ∧ signedGuardCheck 160 71 302 evFam0_108 = true := by
  decide +kernel

/-- Stored angular row `109` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 109`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_109_check :
    evFam0_109 = evenFamRow 0 109 ∧ signedGuardCheck 160 71 302 evFam0_109 = true := by
  decide +kernel

/-- Stored angular row `110` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 110`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_110_check :
    evFam0_110 = evenFamRow 0 110 ∧ signedGuardCheck 160 71 302 evFam0_110 = true := by
  decide +kernel

/-- Stored angular row `111` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 111`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_111_check :
    evFam0_111 = evenFamRow 0 111 ∧ signedGuardCheck 160 71 302 evFam0_111 = true := by
  decide +kernel

/-- Stored angular row `112` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 112`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_112_check :
    evFam0_112 = evenFamRow 0 112 ∧ signedGuardCheck 160 71 302 evFam0_112 = true := by
  decide +kernel

/-- Stored angular row `113` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 113`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_113_check :
    evFam0_113 = evenFamRow 0 113 ∧ signedGuardCheck 160 71 302 evFam0_113 = true := by
  decide +kernel

/-- Stored angular row `114` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 114`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_114_check :
    evFam0_114 = evenFamRow 0 114 ∧ signedGuardCheck 160 71 302 evFam0_114 = true := by
  decide +kernel

/-- Stored angular row `115` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 115`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_115_check :
    evFam0_115 = evenFamRow 0 115 ∧ signedGuardCheck 160 71 302 evFam0_115 = true := by
  decide +kernel

/-- Stored angular row `116` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 116`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_116_check :
    evFam0_116 = evenFamRow 0 116 ∧ signedGuardCheck 160 71 302 evFam0_116 = true := by
  decide +kernel

/-- Stored angular row `117` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 117`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_117_check :
    evFam0_117 = evenFamRow 0 117 ∧ signedGuardCheck 160 71 302 evFam0_117 = true := by
  decide +kernel

/-- Stored angular row `118` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 118`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_118_check :
    evFam0_118 = evenFamRow 0 118 ∧ signedGuardCheck 160 71 302 evFam0_118 = true := by
  decide +kernel

/-- Stored angular row `119` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 119`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_119_check :
    evFam0_119 = evenFamRow 0 119 ∧ signedGuardCheck 160 71 302 evFam0_119 = true := by
  decide +kernel

/-- Stored angular row `120` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 120`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_120_check :
    evFam0_120 = evenFamRow 0 120 ∧ signedGuardCheck 160 71 302 evFam0_120 = true := by
  decide +kernel

/-- Stored angular row `121` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 121`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_121_check :
    evFam0_121 = evenFamRow 0 121 ∧ signedGuardCheck 160 71 302 evFam0_121 = true := by
  decide +kernel

/-- Stored angular row `122` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 122`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_122_check :
    evFam0_122 = evenFamRow 0 122 ∧ signedGuardCheck 160 71 302 evFam0_122 = true := by
  decide +kernel

/-- Stored angular row `123` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 123`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_123_check :
    evFam0_123 = evenFamRow 0 123 ∧ signedGuardCheck 160 71 302 evFam0_123 = true := by
  decide +kernel

/-- Stored angular row `124` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 124`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_124_check :
    evFam0_124 = evenFamRow 0 124 ∧ signedGuardCheck 160 71 302 evFam0_124 = true := by
  decide +kernel

/-- Stored angular row `125` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 125`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_125_check :
    evFam0_125 = evenFamRow 0 125 ∧ signedGuardCheck 160 71 302 evFam0_125 = true := by
  decide +kernel

/-- Stored angular row `126` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 126`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_126_check :
    evFam0_126 = evenFamRow 0 126 ∧ signedGuardCheck 160 71 302 evFam0_126 = true := by
  decide +kernel

/-- Stored angular row `127` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 127`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_127_check :
    evFam0_127 = evenFamRow 0 127 ∧ signedGuardCheck 160 71 302 evFam0_127 = true := by
  decide +kernel

/-- Stored angular row `128` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 128`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_128_check :
    evFam0_128 = evenFamRow 0 128 ∧ signedGuardCheck 160 71 302 evFam0_128 = true := by
  decide +kernel

/-- Stored angular row `129` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 129`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_129_check :
    evFam0_129 = evenFamRow 0 129 ∧ signedGuardCheck 160 71 302 evFam0_129 = true := by
  decide +kernel

/-- Stored angular row `130` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 130`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_130_check :
    evFam0_130 = evenFamRow 0 130 ∧ signedGuardCheck 160 71 302 evFam0_130 = true := by
  decide +kernel

/-- Stored angular row `131` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 131`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_131_check :
    evFam0_131 = evenFamRow 0 131 ∧ signedGuardCheck 160 71 302 evFam0_131 = true := by
  decide +kernel

/-- Stored angular row `132` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 132`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_132_check :
    evFam0_132 = evenFamRow 0 132 ∧ signedGuardCheck 160 71 302 evFam0_132 = true := by
  decide +kernel

/-- Stored angular row `133` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 133`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_133_check :
    evFam0_133 = evenFamRow 0 133 ∧ signedGuardCheck 160 71 302 evFam0_133 = true := by
  decide +kernel

/-- Stored angular row `134` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 134`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_134_check :
    evFam0_134 = evenFamRow 0 134 ∧ signedGuardCheck 160 71 302 evFam0_134 = true := by
  decide +kernel

/-- Stored angular row `135` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 135`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_135_check :
    evFam0_135 = evenFamRow 0 135 ∧ signedGuardCheck 160 71 302 evFam0_135 = true := by
  decide +kernel

/-- Stored angular row `136` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 136`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_136_check :
    evFam0_136 = evenFamRow 0 136 ∧ signedGuardCheck 160 71 302 evFam0_136 = true := by
  decide +kernel

/-- Stored angular row `137` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 137`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_137_check :
    evFam0_137 = evenFamRow 0 137 ∧ signedGuardCheck 160 71 302 evFam0_137 = true := by
  decide +kernel

/-- Stored angular row `138` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 138`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_138_check :
    evFam0_138 = evenFamRow 0 138 ∧ signedGuardCheck 160 71 302 evFam0_138 = true := by
  decide +kernel

/-- Stored angular row `139` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 139`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_139_check :
    evFam0_139 = evenFamRow 0 139 ∧ signedGuardCheck 160 71 302 evFam0_139 = true := by
  decide +kernel

/-- Stored angular row `140` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 140`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_140_check :
    evFam0_140 = evenFamRow 0 140 ∧ signedGuardCheck 160 71 302 evFam0_140 = true := by
  decide +kernel

/-- Stored angular row `141` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 141`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_141_check :
    evFam0_141 = evenFamRow 0 141 ∧ signedGuardCheck 160 71 302 evFam0_141 = true := by
  decide +kernel

/-- Stored angular row `142` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 142`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_142_check :
    evFam0_142 = evenFamRow 0 142 ∧ signedGuardCheck 160 71 302 evFam0_142 = true := by
  decide +kernel

/-- Stored angular row `143` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 143`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_143_check :
    evFam0_143 = evenFamRow 0 143 ∧ signedGuardCheck 160 71 302 evFam0_143 = true := by
  decide +kernel

/-- Stored angular row `144` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 144`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_144_check :
    evFam0_144 = evenFamRow 0 144 ∧ signedGuardCheck 160 71 302 evFam0_144 = true := by
  decide +kernel

/-- Stored angular row `145` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 145`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_145_check :
    evFam0_145 = evenFamRow 0 145 ∧ signedGuardCheck 160 71 302 evFam0_145 = true := by
  decide +kernel

/-- Stored angular row `146` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 146`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_146_check :
    evFam0_146 = evenFamRow 0 146 ∧ signedGuardCheck 160 71 302 evFam0_146 = true := by
  decide +kernel

/-- Stored angular row `147` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 147`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_147_check :
    evFam0_147 = evenFamRow 0 147 ∧ signedGuardCheck 160 71 302 evFam0_147 = true := by
  decide +kernel

/-- Stored angular row `148` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 148`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_148_check :
    evFam0_148 = evenFamRow 0 148 ∧ signedGuardCheck 160 71 302 evFam0_148 = true := by
  decide +kernel

/-- Stored angular row `149` of even family `0` (μ times the scalar rows) agrees with
`evenFamRow 0 149`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam0_149_check :
    evFam0_149 = evenFamRow 0 149 ∧ signedGuardCheck 160 71 302 evFam0_149 = true := by
  decide +kernel

/-- The stored sum of even family `0` (μ times the scalar rows) is the sum of the packed rows in
`evFamList0`. -/
theorem evFamSum0_check : evFamSum0 = listRowSum evFamList0 := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual

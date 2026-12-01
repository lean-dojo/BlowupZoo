/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family1
public import NavierStokes.Nonuniqueness.EvenResidual.Families
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of the even family 1, indices 75 to 149

Every stored row of the even family `1` in this range is its packed definition and every entry is at
most `2 ^ 70` in absolute value, and the stored sum is the sum of the rows. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored angular row `75` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 75`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_75_check :
    evFam1_75 = evenFamRow 1 75 ∧ signedGuardCheck 160 71 302 evFam1_75 = true := by
  decide +kernel

/-- Stored angular row `76` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 76`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_76_check :
    evFam1_76 = evenFamRow 1 76 ∧ signedGuardCheck 160 71 302 evFam1_76 = true := by
  decide +kernel

/-- Stored angular row `77` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 77`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_77_check :
    evFam1_77 = evenFamRow 1 77 ∧ signedGuardCheck 160 71 302 evFam1_77 = true := by
  decide +kernel

/-- Stored angular row `78` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 78`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_78_check :
    evFam1_78 = evenFamRow 1 78 ∧ signedGuardCheck 160 71 302 evFam1_78 = true := by
  decide +kernel

/-- Stored angular row `79` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 79`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_79_check :
    evFam1_79 = evenFamRow 1 79 ∧ signedGuardCheck 160 71 302 evFam1_79 = true := by
  decide +kernel

/-- Stored angular row `80` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 80`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_80_check :
    evFam1_80 = evenFamRow 1 80 ∧ signedGuardCheck 160 71 302 evFam1_80 = true := by
  decide +kernel

/-- Stored angular row `81` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 81`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_81_check :
    evFam1_81 = evenFamRow 1 81 ∧ signedGuardCheck 160 71 302 evFam1_81 = true := by
  decide +kernel

/-- Stored angular row `82` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 82`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_82_check :
    evFam1_82 = evenFamRow 1 82 ∧ signedGuardCheck 160 71 302 evFam1_82 = true := by
  decide +kernel

/-- Stored angular row `83` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 83`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_83_check :
    evFam1_83 = evenFamRow 1 83 ∧ signedGuardCheck 160 71 302 evFam1_83 = true := by
  decide +kernel

/-- Stored angular row `84` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 84`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_84_check :
    evFam1_84 = evenFamRow 1 84 ∧ signedGuardCheck 160 71 302 evFam1_84 = true := by
  decide +kernel

/-- Stored angular row `85` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 85`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_85_check :
    evFam1_85 = evenFamRow 1 85 ∧ signedGuardCheck 160 71 302 evFam1_85 = true := by
  decide +kernel

/-- Stored angular row `86` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 86`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_86_check :
    evFam1_86 = evenFamRow 1 86 ∧ signedGuardCheck 160 71 302 evFam1_86 = true := by
  decide +kernel

/-- Stored angular row `87` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 87`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_87_check :
    evFam1_87 = evenFamRow 1 87 ∧ signedGuardCheck 160 71 302 evFam1_87 = true := by
  decide +kernel

/-- Stored angular row `88` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 88`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_88_check :
    evFam1_88 = evenFamRow 1 88 ∧ signedGuardCheck 160 71 302 evFam1_88 = true := by
  decide +kernel

/-- Stored angular row `89` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 89`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_89_check :
    evFam1_89 = evenFamRow 1 89 ∧ signedGuardCheck 160 71 302 evFam1_89 = true := by
  decide +kernel

/-- Stored angular row `90` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 90`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_90_check :
    evFam1_90 = evenFamRow 1 90 ∧ signedGuardCheck 160 71 302 evFam1_90 = true := by
  decide +kernel

/-- Stored angular row `91` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 91`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_91_check :
    evFam1_91 = evenFamRow 1 91 ∧ signedGuardCheck 160 71 302 evFam1_91 = true := by
  decide +kernel

/-- Stored angular row `92` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 92`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_92_check :
    evFam1_92 = evenFamRow 1 92 ∧ signedGuardCheck 160 71 302 evFam1_92 = true := by
  decide +kernel

/-- Stored angular row `93` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 93`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_93_check :
    evFam1_93 = evenFamRow 1 93 ∧ signedGuardCheck 160 71 302 evFam1_93 = true := by
  decide +kernel

/-- Stored angular row `94` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 94`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_94_check :
    evFam1_94 = evenFamRow 1 94 ∧ signedGuardCheck 160 71 302 evFam1_94 = true := by
  decide +kernel

/-- Stored angular row `95` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 95`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_95_check :
    evFam1_95 = evenFamRow 1 95 ∧ signedGuardCheck 160 71 302 evFam1_95 = true := by
  decide +kernel

/-- Stored angular row `96` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 96`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_96_check :
    evFam1_96 = evenFamRow 1 96 ∧ signedGuardCheck 160 71 302 evFam1_96 = true := by
  decide +kernel

/-- Stored angular row `97` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 97`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_97_check :
    evFam1_97 = evenFamRow 1 97 ∧ signedGuardCheck 160 71 302 evFam1_97 = true := by
  decide +kernel

/-- Stored angular row `98` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 98`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_98_check :
    evFam1_98 = evenFamRow 1 98 ∧ signedGuardCheck 160 71 302 evFam1_98 = true := by
  decide +kernel

/-- Stored angular row `99` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 99`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_99_check :
    evFam1_99 = evenFamRow 1 99 ∧ signedGuardCheck 160 71 302 evFam1_99 = true := by
  decide +kernel

/-- Stored angular row `100` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 100`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_100_check :
    evFam1_100 = evenFamRow 1 100 ∧ signedGuardCheck 160 71 302 evFam1_100 = true := by
  decide +kernel

/-- Stored angular row `101` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 101`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_101_check :
    evFam1_101 = evenFamRow 1 101 ∧ signedGuardCheck 160 71 302 evFam1_101 = true := by
  decide +kernel

/-- Stored angular row `102` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 102`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_102_check :
    evFam1_102 = evenFamRow 1 102 ∧ signedGuardCheck 160 71 302 evFam1_102 = true := by
  decide +kernel

/-- Stored angular row `103` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 103`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_103_check :
    evFam1_103 = evenFamRow 1 103 ∧ signedGuardCheck 160 71 302 evFam1_103 = true := by
  decide +kernel

/-- Stored angular row `104` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 104`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_104_check :
    evFam1_104 = evenFamRow 1 104 ∧ signedGuardCheck 160 71 302 evFam1_104 = true := by
  decide +kernel

/-- Stored angular row `105` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 105`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_105_check :
    evFam1_105 = evenFamRow 1 105 ∧ signedGuardCheck 160 71 302 evFam1_105 = true := by
  decide +kernel

/-- Stored angular row `106` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 106`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_106_check :
    evFam1_106 = evenFamRow 1 106 ∧ signedGuardCheck 160 71 302 evFam1_106 = true := by
  decide +kernel

/-- Stored angular row `107` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 107`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_107_check :
    evFam1_107 = evenFamRow 1 107 ∧ signedGuardCheck 160 71 302 evFam1_107 = true := by
  decide +kernel

/-- Stored angular row `108` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 108`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_108_check :
    evFam1_108 = evenFamRow 1 108 ∧ signedGuardCheck 160 71 302 evFam1_108 = true := by
  decide +kernel

/-- Stored angular row `109` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 109`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_109_check :
    evFam1_109 = evenFamRow 1 109 ∧ signedGuardCheck 160 71 302 evFam1_109 = true := by
  decide +kernel

/-- Stored angular row `110` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 110`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_110_check :
    evFam1_110 = evenFamRow 1 110 ∧ signedGuardCheck 160 71 302 evFam1_110 = true := by
  decide +kernel

/-- Stored angular row `111` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 111`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_111_check :
    evFam1_111 = evenFamRow 1 111 ∧ signedGuardCheck 160 71 302 evFam1_111 = true := by
  decide +kernel

/-- Stored angular row `112` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 112`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_112_check :
    evFam1_112 = evenFamRow 1 112 ∧ signedGuardCheck 160 71 302 evFam1_112 = true := by
  decide +kernel

/-- Stored angular row `113` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 113`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_113_check :
    evFam1_113 = evenFamRow 1 113 ∧ signedGuardCheck 160 71 302 evFam1_113 = true := by
  decide +kernel

/-- Stored angular row `114` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 114`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_114_check :
    evFam1_114 = evenFamRow 1 114 ∧ signedGuardCheck 160 71 302 evFam1_114 = true := by
  decide +kernel

/-- Stored angular row `115` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 115`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_115_check :
    evFam1_115 = evenFamRow 1 115 ∧ signedGuardCheck 160 71 302 evFam1_115 = true := by
  decide +kernel

/-- Stored angular row `116` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 116`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_116_check :
    evFam1_116 = evenFamRow 1 116 ∧ signedGuardCheck 160 71 302 evFam1_116 = true := by
  decide +kernel

/-- Stored angular row `117` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 117`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_117_check :
    evFam1_117 = evenFamRow 1 117 ∧ signedGuardCheck 160 71 302 evFam1_117 = true := by
  decide +kernel

/-- Stored angular row `118` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 118`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_118_check :
    evFam1_118 = evenFamRow 1 118 ∧ signedGuardCheck 160 71 302 evFam1_118 = true := by
  decide +kernel

/-- Stored angular row `119` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 119`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_119_check :
    evFam1_119 = evenFamRow 1 119 ∧ signedGuardCheck 160 71 302 evFam1_119 = true := by
  decide +kernel

/-- Stored angular row `120` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 120`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_120_check :
    evFam1_120 = evenFamRow 1 120 ∧ signedGuardCheck 160 71 302 evFam1_120 = true := by
  decide +kernel

/-- Stored angular row `121` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 121`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_121_check :
    evFam1_121 = evenFamRow 1 121 ∧ signedGuardCheck 160 71 302 evFam1_121 = true := by
  decide +kernel

/-- Stored angular row `122` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 122`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_122_check :
    evFam1_122 = evenFamRow 1 122 ∧ signedGuardCheck 160 71 302 evFam1_122 = true := by
  decide +kernel

/-- Stored angular row `123` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 123`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_123_check :
    evFam1_123 = evenFamRow 1 123 ∧ signedGuardCheck 160 71 302 evFam1_123 = true := by
  decide +kernel

/-- Stored angular row `124` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 124`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_124_check :
    evFam1_124 = evenFamRow 1 124 ∧ signedGuardCheck 160 71 302 evFam1_124 = true := by
  decide +kernel

/-- Stored angular row `125` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 125`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_125_check :
    evFam1_125 = evenFamRow 1 125 ∧ signedGuardCheck 160 71 302 evFam1_125 = true := by
  decide +kernel

/-- Stored angular row `126` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 126`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_126_check :
    evFam1_126 = evenFamRow 1 126 ∧ signedGuardCheck 160 71 302 evFam1_126 = true := by
  decide +kernel

/-- Stored angular row `127` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 127`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_127_check :
    evFam1_127 = evenFamRow 1 127 ∧ signedGuardCheck 160 71 302 evFam1_127 = true := by
  decide +kernel

/-- Stored angular row `128` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 128`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_128_check :
    evFam1_128 = evenFamRow 1 128 ∧ signedGuardCheck 160 71 302 evFam1_128 = true := by
  decide +kernel

/-- Stored angular row `129` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 129`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_129_check :
    evFam1_129 = evenFamRow 1 129 ∧ signedGuardCheck 160 71 302 evFam1_129 = true := by
  decide +kernel

/-- Stored angular row `130` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 130`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_130_check :
    evFam1_130 = evenFamRow 1 130 ∧ signedGuardCheck 160 71 302 evFam1_130 = true := by
  decide +kernel

/-- Stored angular row `131` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 131`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_131_check :
    evFam1_131 = evenFamRow 1 131 ∧ signedGuardCheck 160 71 302 evFam1_131 = true := by
  decide +kernel

/-- Stored angular row `132` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 132`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_132_check :
    evFam1_132 = evenFamRow 1 132 ∧ signedGuardCheck 160 71 302 evFam1_132 = true := by
  decide +kernel

/-- Stored angular row `133` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 133`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_133_check :
    evFam1_133 = evenFamRow 1 133 ∧ signedGuardCheck 160 71 302 evFam1_133 = true := by
  decide +kernel

/-- Stored angular row `134` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 134`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_134_check :
    evFam1_134 = evenFamRow 1 134 ∧ signedGuardCheck 160 71 302 evFam1_134 = true := by
  decide +kernel

/-- Stored angular row `135` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 135`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_135_check :
    evFam1_135 = evenFamRow 1 135 ∧ signedGuardCheck 160 71 302 evFam1_135 = true := by
  decide +kernel

/-- Stored angular row `136` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 136`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_136_check :
    evFam1_136 = evenFamRow 1 136 ∧ signedGuardCheck 160 71 302 evFam1_136 = true := by
  decide +kernel

/-- Stored angular row `137` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 137`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_137_check :
    evFam1_137 = evenFamRow 1 137 ∧ signedGuardCheck 160 71 302 evFam1_137 = true := by
  decide +kernel

/-- Stored angular row `138` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 138`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_138_check :
    evFam1_138 = evenFamRow 1 138 ∧ signedGuardCheck 160 71 302 evFam1_138 = true := by
  decide +kernel

/-- Stored angular row `139` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 139`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_139_check :
    evFam1_139 = evenFamRow 1 139 ∧ signedGuardCheck 160 71 302 evFam1_139 = true := by
  decide +kernel

/-- Stored angular row `140` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 140`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_140_check :
    evFam1_140 = evenFamRow 1 140 ∧ signedGuardCheck 160 71 302 evFam1_140 = true := by
  decide +kernel

/-- Stored angular row `141` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 141`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_141_check :
    evFam1_141 = evenFamRow 1 141 ∧ signedGuardCheck 160 71 302 evFam1_141 = true := by
  decide +kernel

/-- Stored angular row `142` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 142`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_142_check :
    evFam1_142 = evenFamRow 1 142 ∧ signedGuardCheck 160 71 302 evFam1_142 = true := by
  decide +kernel

/-- Stored angular row `143` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 143`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_143_check :
    evFam1_143 = evenFamRow 1 143 ∧ signedGuardCheck 160 71 302 evFam1_143 = true := by
  decide +kernel

/-- Stored angular row `144` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 144`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_144_check :
    evFam1_144 = evenFamRow 1 144 ∧ signedGuardCheck 160 71 302 evFam1_144 = true := by
  decide +kernel

/-- Stored angular row `145` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 145`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_145_check :
    evFam1_145 = evenFamRow 1 145 ∧ signedGuardCheck 160 71 302 evFam1_145 = true := by
  decide +kernel

/-- Stored angular row `146` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 146`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_146_check :
    evFam1_146 = evenFamRow 1 146 ∧ signedGuardCheck 160 71 302 evFam1_146 = true := by
  decide +kernel

/-- Stored angular row `147` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 147`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_147_check :
    evFam1_147 = evenFamRow 1 147 ∧ signedGuardCheck 160 71 302 evFam1_147 = true := by
  decide +kernel

/-- Stored angular row `148` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 148`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_148_check :
    evFam1_148 = evenFamRow 1 148 ∧ signedGuardCheck 160 71 302 evFam1_148 = true := by
  decide +kernel

/-- Stored angular row `149` of even family `1` (μ times the polar rows over -2μ) agrees with
`evenFamRow 1 149`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam1_149_check :
    evFam1_149 = evenFamRow 1 149 ∧ signedGuardCheck 160 71 302 evFam1_149 = true := by
  decide +kernel

/-- The stored sum of even family `1` (μ times the polar rows over -2μ) is the sum of the packed
rows in `evFamList1`. -/
theorem evFamSum1_check : evFamSum1 = listRowSum evFamList1 := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual

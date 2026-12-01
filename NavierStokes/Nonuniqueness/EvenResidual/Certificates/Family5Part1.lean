/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family5
public import NavierStokes.Nonuniqueness.EvenResidual.Families
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of the even family 5, indices 75 to 149

Every stored row of the even family `5` in this range is its packed definition and every entry is at
most `2 ^ 70` in absolute value, and the stored sum is the sum of the rows. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored angular row `75` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 75`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_75_check :
    evFam5_75 = evenFamRow 5 75 ∧ signedGuardCheck 160 71 302 evFam5_75 = true := by
  decide +kernel

/-- Stored angular row `76` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 76`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_76_check :
    evFam5_76 = evenFamRow 5 76 ∧ signedGuardCheck 160 71 302 evFam5_76 = true := by
  decide +kernel

/-- Stored angular row `77` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 77`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_77_check :
    evFam5_77 = evenFamRow 5 77 ∧ signedGuardCheck 160 71 302 evFam5_77 = true := by
  decide +kernel

/-- Stored angular row `78` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 78`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_78_check :
    evFam5_78 = evenFamRow 5 78 ∧ signedGuardCheck 160 71 302 evFam5_78 = true := by
  decide +kernel

/-- Stored angular row `79` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 79`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_79_check :
    evFam5_79 = evenFamRow 5 79 ∧ signedGuardCheck 160 71 302 evFam5_79 = true := by
  decide +kernel

/-- Stored angular row `80` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 80`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_80_check :
    evFam5_80 = evenFamRow 5 80 ∧ signedGuardCheck 160 71 302 evFam5_80 = true := by
  decide +kernel

/-- Stored angular row `81` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 81`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_81_check :
    evFam5_81 = evenFamRow 5 81 ∧ signedGuardCheck 160 71 302 evFam5_81 = true := by
  decide +kernel

/-- Stored angular row `82` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 82`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_82_check :
    evFam5_82 = evenFamRow 5 82 ∧ signedGuardCheck 160 71 302 evFam5_82 = true := by
  decide +kernel

/-- Stored angular row `83` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 83`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_83_check :
    evFam5_83 = evenFamRow 5 83 ∧ signedGuardCheck 160 71 302 evFam5_83 = true := by
  decide +kernel

/-- Stored angular row `84` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 84`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_84_check :
    evFam5_84 = evenFamRow 5 84 ∧ signedGuardCheck 160 71 302 evFam5_84 = true := by
  decide +kernel

/-- Stored angular row `85` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 85`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_85_check :
    evFam5_85 = evenFamRow 5 85 ∧ signedGuardCheck 160 71 302 evFam5_85 = true := by
  decide +kernel

/-- Stored angular row `86` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 86`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_86_check :
    evFam5_86 = evenFamRow 5 86 ∧ signedGuardCheck 160 71 302 evFam5_86 = true := by
  decide +kernel

/-- Stored angular row `87` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 87`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_87_check :
    evFam5_87 = evenFamRow 5 87 ∧ signedGuardCheck 160 71 302 evFam5_87 = true := by
  decide +kernel

/-- Stored angular row `88` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 88`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_88_check :
    evFam5_88 = evenFamRow 5 88 ∧ signedGuardCheck 160 71 302 evFam5_88 = true := by
  decide +kernel

/-- Stored angular row `89` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 89`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_89_check :
    evFam5_89 = evenFamRow 5 89 ∧ signedGuardCheck 160 71 302 evFam5_89 = true := by
  decide +kernel

/-- Stored angular row `90` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 90`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_90_check :
    evFam5_90 = evenFamRow 5 90 ∧ signedGuardCheck 160 71 302 evFam5_90 = true := by
  decide +kernel

/-- Stored angular row `91` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 91`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_91_check :
    evFam5_91 = evenFamRow 5 91 ∧ signedGuardCheck 160 71 302 evFam5_91 = true := by
  decide +kernel

/-- Stored angular row `92` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 92`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_92_check :
    evFam5_92 = evenFamRow 5 92 ∧ signedGuardCheck 160 71 302 evFam5_92 = true := by
  decide +kernel

/-- Stored angular row `93` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 93`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_93_check :
    evFam5_93 = evenFamRow 5 93 ∧ signedGuardCheck 160 71 302 evFam5_93 = true := by
  decide +kernel

/-- Stored angular row `94` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 94`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_94_check :
    evFam5_94 = evenFamRow 5 94 ∧ signedGuardCheck 160 71 302 evFam5_94 = true := by
  decide +kernel

/-- Stored angular row `95` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 95`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_95_check :
    evFam5_95 = evenFamRow 5 95 ∧ signedGuardCheck 160 71 302 evFam5_95 = true := by
  decide +kernel

/-- Stored angular row `96` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 96`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_96_check :
    evFam5_96 = evenFamRow 5 96 ∧ signedGuardCheck 160 71 302 evFam5_96 = true := by
  decide +kernel

/-- Stored angular row `97` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 97`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_97_check :
    evFam5_97 = evenFamRow 5 97 ∧ signedGuardCheck 160 71 302 evFam5_97 = true := by
  decide +kernel

/-- Stored angular row `98` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 98`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_98_check :
    evFam5_98 = evenFamRow 5 98 ∧ signedGuardCheck 160 71 302 evFam5_98 = true := by
  decide +kernel

/-- Stored angular row `99` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 99`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_99_check :
    evFam5_99 = evenFamRow 5 99 ∧ signedGuardCheck 160 71 302 evFam5_99 = true := by
  decide +kernel

/-- Stored angular row `100` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 100`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_100_check :
    evFam5_100 = evenFamRow 5 100 ∧ signedGuardCheck 160 71 302 evFam5_100 = true := by
  decide +kernel

/-- Stored angular row `101` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 101`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_101_check :
    evFam5_101 = evenFamRow 5 101 ∧ signedGuardCheck 160 71 302 evFam5_101 = true := by
  decide +kernel

/-- Stored angular row `102` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 102`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_102_check :
    evFam5_102 = evenFamRow 5 102 ∧ signedGuardCheck 160 71 302 evFam5_102 = true := by
  decide +kernel

/-- Stored angular row `103` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 103`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_103_check :
    evFam5_103 = evenFamRow 5 103 ∧ signedGuardCheck 160 71 302 evFam5_103 = true := by
  decide +kernel

/-- Stored angular row `104` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 104`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_104_check :
    evFam5_104 = evenFamRow 5 104 ∧ signedGuardCheck 160 71 302 evFam5_104 = true := by
  decide +kernel

/-- Stored angular row `105` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 105`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_105_check :
    evFam5_105 = evenFamRow 5 105 ∧ signedGuardCheck 160 71 302 evFam5_105 = true := by
  decide +kernel

/-- Stored angular row `106` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 106`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_106_check :
    evFam5_106 = evenFamRow 5 106 ∧ signedGuardCheck 160 71 302 evFam5_106 = true := by
  decide +kernel

/-- Stored angular row `107` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 107`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_107_check :
    evFam5_107 = evenFamRow 5 107 ∧ signedGuardCheck 160 71 302 evFam5_107 = true := by
  decide +kernel

/-- Stored angular row `108` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 108`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_108_check :
    evFam5_108 = evenFamRow 5 108 ∧ signedGuardCheck 160 71 302 evFam5_108 = true := by
  decide +kernel

/-- Stored angular row `109` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 109`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_109_check :
    evFam5_109 = evenFamRow 5 109 ∧ signedGuardCheck 160 71 302 evFam5_109 = true := by
  decide +kernel

/-- Stored angular row `110` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 110`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_110_check :
    evFam5_110 = evenFamRow 5 110 ∧ signedGuardCheck 160 71 302 evFam5_110 = true := by
  decide +kernel

/-- Stored angular row `111` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 111`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_111_check :
    evFam5_111 = evenFamRow 5 111 ∧ signedGuardCheck 160 71 302 evFam5_111 = true := by
  decide +kernel

/-- Stored angular row `112` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 112`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_112_check :
    evFam5_112 = evenFamRow 5 112 ∧ signedGuardCheck 160 71 302 evFam5_112 = true := by
  decide +kernel

/-- Stored angular row `113` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 113`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_113_check :
    evFam5_113 = evenFamRow 5 113 ∧ signedGuardCheck 160 71 302 evFam5_113 = true := by
  decide +kernel

/-- Stored angular row `114` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 114`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_114_check :
    evFam5_114 = evenFamRow 5 114 ∧ signedGuardCheck 160 71 302 evFam5_114 = true := by
  decide +kernel

/-- Stored angular row `115` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 115`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_115_check :
    evFam5_115 = evenFamRow 5 115 ∧ signedGuardCheck 160 71 302 evFam5_115 = true := by
  decide +kernel

/-- Stored angular row `116` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 116`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_116_check :
    evFam5_116 = evenFamRow 5 116 ∧ signedGuardCheck 160 71 302 evFam5_116 = true := by
  decide +kernel

/-- Stored angular row `117` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 117`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_117_check :
    evFam5_117 = evenFamRow 5 117 ∧ signedGuardCheck 160 71 302 evFam5_117 = true := by
  decide +kernel

/-- Stored angular row `118` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 118`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_118_check :
    evFam5_118 = evenFamRow 5 118 ∧ signedGuardCheck 160 71 302 evFam5_118 = true := by
  decide +kernel

/-- Stored angular row `119` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 119`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_119_check :
    evFam5_119 = evenFamRow 5 119 ∧ signedGuardCheck 160 71 302 evFam5_119 = true := by
  decide +kernel

/-- Stored angular row `120` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 120`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_120_check :
    evFam5_120 = evenFamRow 5 120 ∧ signedGuardCheck 160 71 302 evFam5_120 = true := by
  decide +kernel

/-- Stored angular row `121` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 121`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_121_check :
    evFam5_121 = evenFamRow 5 121 ∧ signedGuardCheck 160 71 302 evFam5_121 = true := by
  decide +kernel

/-- Stored angular row `122` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 122`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_122_check :
    evFam5_122 = evenFamRow 5 122 ∧ signedGuardCheck 160 71 302 evFam5_122 = true := by
  decide +kernel

/-- Stored angular row `123` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 123`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_123_check :
    evFam5_123 = evenFamRow 5 123 ∧ signedGuardCheck 160 71 302 evFam5_123 = true := by
  decide +kernel

/-- Stored angular row `124` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 124`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_124_check :
    evFam5_124 = evenFamRow 5 124 ∧ signedGuardCheck 160 71 302 evFam5_124 = true := by
  decide +kernel

/-- Stored angular row `125` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 125`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_125_check :
    evFam5_125 = evenFamRow 5 125 ∧ signedGuardCheck 160 71 302 evFam5_125 = true := by
  decide +kernel

/-- Stored angular row `126` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 126`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_126_check :
    evFam5_126 = evenFamRow 5 126 ∧ signedGuardCheck 160 71 302 evFam5_126 = true := by
  decide +kernel

/-- Stored angular row `127` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 127`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_127_check :
    evFam5_127 = evenFamRow 5 127 ∧ signedGuardCheck 160 71 302 evFam5_127 = true := by
  decide +kernel

/-- Stored angular row `128` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 128`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_128_check :
    evFam5_128 = evenFamRow 5 128 ∧ signedGuardCheck 160 71 302 evFam5_128 = true := by
  decide +kernel

/-- Stored angular row `129` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 129`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_129_check :
    evFam5_129 = evenFamRow 5 129 ∧ signedGuardCheck 160 71 302 evFam5_129 = true := by
  decide +kernel

/-- Stored angular row `130` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 130`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_130_check :
    evFam5_130 = evenFamRow 5 130 ∧ signedGuardCheck 160 71 302 evFam5_130 = true := by
  decide +kernel

/-- Stored angular row `131` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 131`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_131_check :
    evFam5_131 = evenFamRow 5 131 ∧ signedGuardCheck 160 71 302 evFam5_131 = true := by
  decide +kernel

/-- Stored angular row `132` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 132`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_132_check :
    evFam5_132 = evenFamRow 5 132 ∧ signedGuardCheck 160 71 302 evFam5_132 = true := by
  decide +kernel

/-- Stored angular row `133` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 133`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_133_check :
    evFam5_133 = evenFamRow 5 133 ∧ signedGuardCheck 160 71 302 evFam5_133 = true := by
  decide +kernel

/-- Stored angular row `134` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 134`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_134_check :
    evFam5_134 = evenFamRow 5 134 ∧ signedGuardCheck 160 71 302 evFam5_134 = true := by
  decide +kernel

/-- Stored angular row `135` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 135`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_135_check :
    evFam5_135 = evenFamRow 5 135 ∧ signedGuardCheck 160 71 302 evFam5_135 = true := by
  decide +kernel

/-- Stored angular row `136` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 136`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_136_check :
    evFam5_136 = evenFamRow 5 136 ∧ signedGuardCheck 160 71 302 evFam5_136 = true := by
  decide +kernel

/-- Stored angular row `137` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 137`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_137_check :
    evFam5_137 = evenFamRow 5 137 ∧ signedGuardCheck 160 71 302 evFam5_137 = true := by
  decide +kernel

/-- Stored angular row `138` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 138`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_138_check :
    evFam5_138 = evenFamRow 5 138 ∧ signedGuardCheck 160 71 302 evFam5_138 = true := by
  decide +kernel

/-- Stored angular row `139` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 139`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_139_check :
    evFam5_139 = evenFamRow 5 139 ∧ signedGuardCheck 160 71 302 evFam5_139 = true := by
  decide +kernel

/-- Stored angular row `140` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 140`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_140_check :
    evFam5_140 = evenFamRow 5 140 ∧ signedGuardCheck 160 71 302 evFam5_140 = true := by
  decide +kernel

/-- Stored angular row `141` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 141`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_141_check :
    evFam5_141 = evenFamRow 5 141 ∧ signedGuardCheck 160 71 302 evFam5_141 = true := by
  decide +kernel

/-- Stored angular row `142` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 142`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_142_check :
    evFam5_142 = evenFamRow 5 142 ∧ signedGuardCheck 160 71 302 evFam5_142 = true := by
  decide +kernel

/-- Stored angular row `143` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 143`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_143_check :
    evFam5_143 = evenFamRow 5 143 ∧ signedGuardCheck 160 71 302 evFam5_143 = true := by
  decide +kernel

/-- Stored angular row `144` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 144`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_144_check :
    evFam5_144 = evenFamRow 5 144 ∧ signedGuardCheck 160 71 302 evFam5_144 = true := by
  decide +kernel

/-- Stored angular row `145` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 145`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_145_check :
    evFam5_145 = evenFamRow 5 145 ∧ signedGuardCheck 160 71 302 evFam5_145 = true := by
  decide +kernel

/-- Stored angular row `146` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 146`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_146_check :
    evFam5_146 = evenFamRow 5 146 ∧ signedGuardCheck 160 71 302 evFam5_146 = true := by
  decide +kernel

/-- Stored angular row `147` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 147`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_147_check :
    evFam5_147 = evenFamRow 5 147 ∧ signedGuardCheck 160 71 302 evFam5_147 = true := by
  decide +kernel

/-- Stored angular row `148` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 148`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_148_check :
    evFam5_148 = evenFamRow 5 148 ∧ signedGuardCheck 160 71 302 evFam5_148 = true := by
  decide +kernel

/-- Stored angular row `149` of even family `5` (the polar rows of the table) agrees with
`evenFamRow 5 149`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam5_149_check :
    evFam5_149 = evenFamRow 5 149 ∧ signedGuardCheck 160 71 302 evFam5_149 = true := by
  decide +kernel

/-- The stored sum of even family `5` (the polar rows of the table) is the sum of the packed rows in
`evFamList5`. -/
theorem evFamSum5_check : evFamSum5 = listRowSum evFamList5 := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual

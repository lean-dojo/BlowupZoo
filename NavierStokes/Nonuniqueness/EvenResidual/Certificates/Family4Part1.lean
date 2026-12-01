/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family4
public import NavierStokes.Nonuniqueness.EvenResidual.Families
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of the even family 4, indices 75 to 149

Every stored row of the even family `4` in this range is its packed definition and every entry is at
most `2 ^ 70` in absolute value, and the stored sum is the sum of the rows. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored angular row `75` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 75`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_75_check :
    evFam4_75 = evenFamRow 4 75 ∧ signedGuardCheck 160 71 302 evFam4_75 = true := by
  decide +kernel

/-- Stored angular row `76` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 76`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_76_check :
    evFam4_76 = evenFamRow 4 76 ∧ signedGuardCheck 160 71 302 evFam4_76 = true := by
  decide +kernel

/-- Stored angular row `77` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 77`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_77_check :
    evFam4_77 = evenFamRow 4 77 ∧ signedGuardCheck 160 71 302 evFam4_77 = true := by
  decide +kernel

/-- Stored angular row `78` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 78`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_78_check :
    evFam4_78 = evenFamRow 4 78 ∧ signedGuardCheck 160 71 302 evFam4_78 = true := by
  decide +kernel

/-- Stored angular row `79` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 79`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_79_check :
    evFam4_79 = evenFamRow 4 79 ∧ signedGuardCheck 160 71 302 evFam4_79 = true := by
  decide +kernel

/-- Stored angular row `80` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 80`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_80_check :
    evFam4_80 = evenFamRow 4 80 ∧ signedGuardCheck 160 71 302 evFam4_80 = true := by
  decide +kernel

/-- Stored angular row `81` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 81`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_81_check :
    evFam4_81 = evenFamRow 4 81 ∧ signedGuardCheck 160 71 302 evFam4_81 = true := by
  decide +kernel

/-- Stored angular row `82` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 82`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_82_check :
    evFam4_82 = evenFamRow 4 82 ∧ signedGuardCheck 160 71 302 evFam4_82 = true := by
  decide +kernel

/-- Stored angular row `83` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 83`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_83_check :
    evFam4_83 = evenFamRow 4 83 ∧ signedGuardCheck 160 71 302 evFam4_83 = true := by
  decide +kernel

/-- Stored angular row `84` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 84`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_84_check :
    evFam4_84 = evenFamRow 4 84 ∧ signedGuardCheck 160 71 302 evFam4_84 = true := by
  decide +kernel

/-- Stored angular row `85` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 85`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_85_check :
    evFam4_85 = evenFamRow 4 85 ∧ signedGuardCheck 160 71 302 evFam4_85 = true := by
  decide +kernel

/-- Stored angular row `86` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 86`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_86_check :
    evFam4_86 = evenFamRow 4 86 ∧ signedGuardCheck 160 71 302 evFam4_86 = true := by
  decide +kernel

/-- Stored angular row `87` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 87`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_87_check :
    evFam4_87 = evenFamRow 4 87 ∧ signedGuardCheck 160 71 302 evFam4_87 = true := by
  decide +kernel

/-- Stored angular row `88` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 88`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_88_check :
    evFam4_88 = evenFamRow 4 88 ∧ signedGuardCheck 160 71 302 evFam4_88 = true := by
  decide +kernel

/-- Stored angular row `89` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 89`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_89_check :
    evFam4_89 = evenFamRow 4 89 ∧ signedGuardCheck 160 71 302 evFam4_89 = true := by
  decide +kernel

/-- Stored angular row `90` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 90`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_90_check :
    evFam4_90 = evenFamRow 4 90 ∧ signedGuardCheck 160 71 302 evFam4_90 = true := by
  decide +kernel

/-- Stored angular row `91` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 91`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_91_check :
    evFam4_91 = evenFamRow 4 91 ∧ signedGuardCheck 160 71 302 evFam4_91 = true := by
  decide +kernel

/-- Stored angular row `92` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 92`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_92_check :
    evFam4_92 = evenFamRow 4 92 ∧ signedGuardCheck 160 71 302 evFam4_92 = true := by
  decide +kernel

/-- Stored angular row `93` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 93`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_93_check :
    evFam4_93 = evenFamRow 4 93 ∧ signedGuardCheck 160 71 302 evFam4_93 = true := by
  decide +kernel

/-- Stored angular row `94` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 94`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_94_check :
    evFam4_94 = evenFamRow 4 94 ∧ signedGuardCheck 160 71 302 evFam4_94 = true := by
  decide +kernel

/-- Stored angular row `95` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 95`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_95_check :
    evFam4_95 = evenFamRow 4 95 ∧ signedGuardCheck 160 71 302 evFam4_95 = true := by
  decide +kernel

/-- Stored angular row `96` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 96`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_96_check :
    evFam4_96 = evenFamRow 4 96 ∧ signedGuardCheck 160 71 302 evFam4_96 = true := by
  decide +kernel

/-- Stored angular row `97` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 97`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_97_check :
    evFam4_97 = evenFamRow 4 97 ∧ signedGuardCheck 160 71 302 evFam4_97 = true := by
  decide +kernel

/-- Stored angular row `98` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 98`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_98_check :
    evFam4_98 = evenFamRow 4 98 ∧ signedGuardCheck 160 71 302 evFam4_98 = true := by
  decide +kernel

/-- Stored angular row `99` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 99`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_99_check :
    evFam4_99 = evenFamRow 4 99 ∧ signedGuardCheck 160 71 302 evFam4_99 = true := by
  decide +kernel

/-- Stored angular row `100` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 100`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_100_check :
    evFam4_100 = evenFamRow 4 100 ∧ signedGuardCheck 160 71 302 evFam4_100 = true := by
  decide +kernel

/-- Stored angular row `101` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 101`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_101_check :
    evFam4_101 = evenFamRow 4 101 ∧ signedGuardCheck 160 71 302 evFam4_101 = true := by
  decide +kernel

/-- Stored angular row `102` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 102`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_102_check :
    evFam4_102 = evenFamRow 4 102 ∧ signedGuardCheck 160 71 302 evFam4_102 = true := by
  decide +kernel

/-- Stored angular row `103` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 103`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_103_check :
    evFam4_103 = evenFamRow 4 103 ∧ signedGuardCheck 160 71 302 evFam4_103 = true := by
  decide +kernel

/-- Stored angular row `104` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 104`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_104_check :
    evFam4_104 = evenFamRow 4 104 ∧ signedGuardCheck 160 71 302 evFam4_104 = true := by
  decide +kernel

/-- Stored angular row `105` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 105`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_105_check :
    evFam4_105 = evenFamRow 4 105 ∧ signedGuardCheck 160 71 302 evFam4_105 = true := by
  decide +kernel

/-- Stored angular row `106` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 106`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_106_check :
    evFam4_106 = evenFamRow 4 106 ∧ signedGuardCheck 160 71 302 evFam4_106 = true := by
  decide +kernel

/-- Stored angular row `107` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 107`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_107_check :
    evFam4_107 = evenFamRow 4 107 ∧ signedGuardCheck 160 71 302 evFam4_107 = true := by
  decide +kernel

/-- Stored angular row `108` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 108`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_108_check :
    evFam4_108 = evenFamRow 4 108 ∧ signedGuardCheck 160 71 302 evFam4_108 = true := by
  decide +kernel

/-- Stored angular row `109` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 109`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_109_check :
    evFam4_109 = evenFamRow 4 109 ∧ signedGuardCheck 160 71 302 evFam4_109 = true := by
  decide +kernel

/-- Stored angular row `110` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 110`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_110_check :
    evFam4_110 = evenFamRow 4 110 ∧ signedGuardCheck 160 71 302 evFam4_110 = true := by
  decide +kernel

/-- Stored angular row `111` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 111`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_111_check :
    evFam4_111 = evenFamRow 4 111 ∧ signedGuardCheck 160 71 302 evFam4_111 = true := by
  decide +kernel

/-- Stored angular row `112` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 112`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_112_check :
    evFam4_112 = evenFamRow 4 112 ∧ signedGuardCheck 160 71 302 evFam4_112 = true := by
  decide +kernel

/-- Stored angular row `113` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 113`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_113_check :
    evFam4_113 = evenFamRow 4 113 ∧ signedGuardCheck 160 71 302 evFam4_113 = true := by
  decide +kernel

/-- Stored angular row `114` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 114`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_114_check :
    evFam4_114 = evenFamRow 4 114 ∧ signedGuardCheck 160 71 302 evFam4_114 = true := by
  decide +kernel

/-- Stored angular row `115` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 115`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_115_check :
    evFam4_115 = evenFamRow 4 115 ∧ signedGuardCheck 160 71 302 evFam4_115 = true := by
  decide +kernel

/-- Stored angular row `116` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 116`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_116_check :
    evFam4_116 = evenFamRow 4 116 ∧ signedGuardCheck 160 71 302 evFam4_116 = true := by
  decide +kernel

/-- Stored angular row `117` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 117`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_117_check :
    evFam4_117 = evenFamRow 4 117 ∧ signedGuardCheck 160 71 302 evFam4_117 = true := by
  decide +kernel

/-- Stored angular row `118` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 118`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_118_check :
    evFam4_118 = evenFamRow 4 118 ∧ signedGuardCheck 160 71 302 evFam4_118 = true := by
  decide +kernel

/-- Stored angular row `119` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 119`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_119_check :
    evFam4_119 = evenFamRow 4 119 ∧ signedGuardCheck 160 71 302 evFam4_119 = true := by
  decide +kernel

/-- Stored angular row `120` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 120`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_120_check :
    evFam4_120 = evenFamRow 4 120 ∧ signedGuardCheck 160 71 302 evFam4_120 = true := by
  decide +kernel

/-- Stored angular row `121` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 121`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_121_check :
    evFam4_121 = evenFamRow 4 121 ∧ signedGuardCheck 160 71 302 evFam4_121 = true := by
  decide +kernel

/-- Stored angular row `122` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 122`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_122_check :
    evFam4_122 = evenFamRow 4 122 ∧ signedGuardCheck 160 71 302 evFam4_122 = true := by
  decide +kernel

/-- Stored angular row `123` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 123`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_123_check :
    evFam4_123 = evenFamRow 4 123 ∧ signedGuardCheck 160 71 302 evFam4_123 = true := by
  decide +kernel

/-- Stored angular row `124` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 124`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_124_check :
    evFam4_124 = evenFamRow 4 124 ∧ signedGuardCheck 160 71 302 evFam4_124 = true := by
  decide +kernel

/-- Stored angular row `125` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 125`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_125_check :
    evFam4_125 = evenFamRow 4 125 ∧ signedGuardCheck 160 71 302 evFam4_125 = true := by
  decide +kernel

/-- Stored angular row `126` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 126`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_126_check :
    evFam4_126 = evenFamRow 4 126 ∧ signedGuardCheck 160 71 302 evFam4_126 = true := by
  decide +kernel

/-- Stored angular row `127` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 127`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_127_check :
    evFam4_127 = evenFamRow 4 127 ∧ signedGuardCheck 160 71 302 evFam4_127 = true := by
  decide +kernel

/-- Stored angular row `128` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 128`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_128_check :
    evFam4_128 = evenFamRow 4 128 ∧ signedGuardCheck 160 71 302 evFam4_128 = true := by
  decide +kernel

/-- Stored angular row `129` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 129`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_129_check :
    evFam4_129 = evenFamRow 4 129 ∧ signedGuardCheck 160 71 302 evFam4_129 = true := by
  decide +kernel

/-- Stored angular row `130` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 130`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_130_check :
    evFam4_130 = evenFamRow 4 130 ∧ signedGuardCheck 160 71 302 evFam4_130 = true := by
  decide +kernel

/-- Stored angular row `131` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 131`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_131_check :
    evFam4_131 = evenFamRow 4 131 ∧ signedGuardCheck 160 71 302 evFam4_131 = true := by
  decide +kernel

/-- Stored angular row `132` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 132`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_132_check :
    evFam4_132 = evenFamRow 4 132 ∧ signedGuardCheck 160 71 302 evFam4_132 = true := by
  decide +kernel

/-- Stored angular row `133` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 133`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_133_check :
    evFam4_133 = evenFamRow 4 133 ∧ signedGuardCheck 160 71 302 evFam4_133 = true := by
  decide +kernel

/-- Stored angular row `134` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 134`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_134_check :
    evFam4_134 = evenFamRow 4 134 ∧ signedGuardCheck 160 71 302 evFam4_134 = true := by
  decide +kernel

/-- Stored angular row `135` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 135`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_135_check :
    evFam4_135 = evenFamRow 4 135 ∧ signedGuardCheck 160 71 302 evFam4_135 = true := by
  decide +kernel

/-- Stored angular row `136` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 136`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_136_check :
    evFam4_136 = evenFamRow 4 136 ∧ signedGuardCheck 160 71 302 evFam4_136 = true := by
  decide +kernel

/-- Stored angular row `137` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 137`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_137_check :
    evFam4_137 = evenFamRow 4 137 ∧ signedGuardCheck 160 71 302 evFam4_137 = true := by
  decide +kernel

/-- Stored angular row `138` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 138`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_138_check :
    evFam4_138 = evenFamRow 4 138 ∧ signedGuardCheck 160 71 302 evFam4_138 = true := by
  decide +kernel

/-- Stored angular row `139` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 139`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_139_check :
    evFam4_139 = evenFamRow 4 139 ∧ signedGuardCheck 160 71 302 evFam4_139 = true := by
  decide +kernel

/-- Stored angular row `140` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 140`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_140_check :
    evFam4_140 = evenFamRow 4 140 ∧ signedGuardCheck 160 71 302 evFam4_140 = true := by
  decide +kernel

/-- Stored angular row `141` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 141`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_141_check :
    evFam4_141 = evenFamRow 4 141 ∧ signedGuardCheck 160 71 302 evFam4_141 = true := by
  decide +kernel

/-- Stored angular row `142` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 142`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_142_check :
    evFam4_142 = evenFamRow 4 142 ∧ signedGuardCheck 160 71 302 evFam4_142 = true := by
  decide +kernel

/-- Stored angular row `143` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 143`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_143_check :
    evFam4_143 = evenFamRow 4 143 ∧ signedGuardCheck 160 71 302 evFam4_143 = true := by
  decide +kernel

/-- Stored angular row `144` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 144`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_144_check :
    evFam4_144 = evenFamRow 4 144 ∧ signedGuardCheck 160 71 302 evFam4_144 = true := by
  decide +kernel

/-- Stored angular row `145` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 145`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_145_check :
    evFam4_145 = evenFamRow 4 145 ∧ signedGuardCheck 160 71 302 evFam4_145 = true := by
  decide +kernel

/-- Stored angular row `146` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 146`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_146_check :
    evFam4_146 = evenFamRow 4 146 ∧ signedGuardCheck 160 71 302 evFam4_146 = true := by
  decide +kernel

/-- Stored angular row `147` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 147`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_147_check :
    evFam4_147 = evenFamRow 4 147 ∧ signedGuardCheck 160 71 302 evFam4_147 = true := by
  decide +kernel

/-- Stored angular row `148` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 148`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_148_check :
    evFam4_148 = evenFamRow 4 148 ∧ signedGuardCheck 160 71 302 evFam4_148 = true := by
  decide +kernel

/-- Stored angular row `149` of even family `4` (the pressure derivative rows) agrees with
`evenFamRow 4 149`; its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam4_149_check :
    evFam4_149 = evenFamRow 4 149 ∧ signedGuardCheck 160 71 302 evFam4_149 = true := by
  decide +kernel

/-- The stored sum of even family `4` (the pressure derivative rows) is the sum of the packed rows
in `evFamList4`. -/
theorem evFamSum4_check : evFamSum4 = listRowSum evFamList4 := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual

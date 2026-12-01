/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family3
public import NavierStokes.Nonuniqueness.EvenResidual.Families
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of the even family 3, indices 75 to 149

Every stored row of the even family `3` in this range is its packed definition and every entry is at
most `2 ^ 70` in absolute value, and the stored sum is the sum of the rows. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored angular row `75` of even family `3` (the pressure rows) agrees with `evenFamRow 3 75`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_75_check :
    evFam3_75 = evenFamRow 3 75 ∧ signedGuardCheck 160 71 302 evFam3_75 = true := by
  decide +kernel

/-- Stored angular row `76` of even family `3` (the pressure rows) agrees with `evenFamRow 3 76`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_76_check :
    evFam3_76 = evenFamRow 3 76 ∧ signedGuardCheck 160 71 302 evFam3_76 = true := by
  decide +kernel

/-- Stored angular row `77` of even family `3` (the pressure rows) agrees with `evenFamRow 3 77`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_77_check :
    evFam3_77 = evenFamRow 3 77 ∧ signedGuardCheck 160 71 302 evFam3_77 = true := by
  decide +kernel

/-- Stored angular row `78` of even family `3` (the pressure rows) agrees with `evenFamRow 3 78`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_78_check :
    evFam3_78 = evenFamRow 3 78 ∧ signedGuardCheck 160 71 302 evFam3_78 = true := by
  decide +kernel

/-- Stored angular row `79` of even family `3` (the pressure rows) agrees with `evenFamRow 3 79`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_79_check :
    evFam3_79 = evenFamRow 3 79 ∧ signedGuardCheck 160 71 302 evFam3_79 = true := by
  decide +kernel

/-- Stored angular row `80` of even family `3` (the pressure rows) agrees with `evenFamRow 3 80`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_80_check :
    evFam3_80 = evenFamRow 3 80 ∧ signedGuardCheck 160 71 302 evFam3_80 = true := by
  decide +kernel

/-- Stored angular row `81` of even family `3` (the pressure rows) agrees with `evenFamRow 3 81`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_81_check :
    evFam3_81 = evenFamRow 3 81 ∧ signedGuardCheck 160 71 302 evFam3_81 = true := by
  decide +kernel

/-- Stored angular row `82` of even family `3` (the pressure rows) agrees with `evenFamRow 3 82`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_82_check :
    evFam3_82 = evenFamRow 3 82 ∧ signedGuardCheck 160 71 302 evFam3_82 = true := by
  decide +kernel

/-- Stored angular row `83` of even family `3` (the pressure rows) agrees with `evenFamRow 3 83`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_83_check :
    evFam3_83 = evenFamRow 3 83 ∧ signedGuardCheck 160 71 302 evFam3_83 = true := by
  decide +kernel

/-- Stored angular row `84` of even family `3` (the pressure rows) agrees with `evenFamRow 3 84`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_84_check :
    evFam3_84 = evenFamRow 3 84 ∧ signedGuardCheck 160 71 302 evFam3_84 = true := by
  decide +kernel

/-- Stored angular row `85` of even family `3` (the pressure rows) agrees with `evenFamRow 3 85`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_85_check :
    evFam3_85 = evenFamRow 3 85 ∧ signedGuardCheck 160 71 302 evFam3_85 = true := by
  decide +kernel

/-- Stored angular row `86` of even family `3` (the pressure rows) agrees with `evenFamRow 3 86`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_86_check :
    evFam3_86 = evenFamRow 3 86 ∧ signedGuardCheck 160 71 302 evFam3_86 = true := by
  decide +kernel

/-- Stored angular row `87` of even family `3` (the pressure rows) agrees with `evenFamRow 3 87`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_87_check :
    evFam3_87 = evenFamRow 3 87 ∧ signedGuardCheck 160 71 302 evFam3_87 = true := by
  decide +kernel

/-- Stored angular row `88` of even family `3` (the pressure rows) agrees with `evenFamRow 3 88`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_88_check :
    evFam3_88 = evenFamRow 3 88 ∧ signedGuardCheck 160 71 302 evFam3_88 = true := by
  decide +kernel

/-- Stored angular row `89` of even family `3` (the pressure rows) agrees with `evenFamRow 3 89`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_89_check :
    evFam3_89 = evenFamRow 3 89 ∧ signedGuardCheck 160 71 302 evFam3_89 = true := by
  decide +kernel

/-- Stored angular row `90` of even family `3` (the pressure rows) agrees with `evenFamRow 3 90`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_90_check :
    evFam3_90 = evenFamRow 3 90 ∧ signedGuardCheck 160 71 302 evFam3_90 = true := by
  decide +kernel

/-- Stored angular row `91` of even family `3` (the pressure rows) agrees with `evenFamRow 3 91`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_91_check :
    evFam3_91 = evenFamRow 3 91 ∧ signedGuardCheck 160 71 302 evFam3_91 = true := by
  decide +kernel

/-- Stored angular row `92` of even family `3` (the pressure rows) agrees with `evenFamRow 3 92`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_92_check :
    evFam3_92 = evenFamRow 3 92 ∧ signedGuardCheck 160 71 302 evFam3_92 = true := by
  decide +kernel

/-- Stored angular row `93` of even family `3` (the pressure rows) agrees with `evenFamRow 3 93`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_93_check :
    evFam3_93 = evenFamRow 3 93 ∧ signedGuardCheck 160 71 302 evFam3_93 = true := by
  decide +kernel

/-- Stored angular row `94` of even family `3` (the pressure rows) agrees with `evenFamRow 3 94`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_94_check :
    evFam3_94 = evenFamRow 3 94 ∧ signedGuardCheck 160 71 302 evFam3_94 = true := by
  decide +kernel

/-- Stored angular row `95` of even family `3` (the pressure rows) agrees with `evenFamRow 3 95`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_95_check :
    evFam3_95 = evenFamRow 3 95 ∧ signedGuardCheck 160 71 302 evFam3_95 = true := by
  decide +kernel

/-- Stored angular row `96` of even family `3` (the pressure rows) agrees with `evenFamRow 3 96`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_96_check :
    evFam3_96 = evenFamRow 3 96 ∧ signedGuardCheck 160 71 302 evFam3_96 = true := by
  decide +kernel

/-- Stored angular row `97` of even family `3` (the pressure rows) agrees with `evenFamRow 3 97`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_97_check :
    evFam3_97 = evenFamRow 3 97 ∧ signedGuardCheck 160 71 302 evFam3_97 = true := by
  decide +kernel

/-- Stored angular row `98` of even family `3` (the pressure rows) agrees with `evenFamRow 3 98`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_98_check :
    evFam3_98 = evenFamRow 3 98 ∧ signedGuardCheck 160 71 302 evFam3_98 = true := by
  decide +kernel

/-- Stored angular row `99` of even family `3` (the pressure rows) agrees with `evenFamRow 3 99`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_99_check :
    evFam3_99 = evenFamRow 3 99 ∧ signedGuardCheck 160 71 302 evFam3_99 = true := by
  decide +kernel

/-- Stored angular row `100` of even family `3` (the pressure rows) agrees with `evenFamRow 3 100`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_100_check :
    evFam3_100 = evenFamRow 3 100 ∧ signedGuardCheck 160 71 302 evFam3_100 = true := by
  decide +kernel

/-- Stored angular row `101` of even family `3` (the pressure rows) agrees with `evenFamRow 3 101`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_101_check :
    evFam3_101 = evenFamRow 3 101 ∧ signedGuardCheck 160 71 302 evFam3_101 = true := by
  decide +kernel

/-- Stored angular row `102` of even family `3` (the pressure rows) agrees with `evenFamRow 3 102`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_102_check :
    evFam3_102 = evenFamRow 3 102 ∧ signedGuardCheck 160 71 302 evFam3_102 = true := by
  decide +kernel

/-- Stored angular row `103` of even family `3` (the pressure rows) agrees with `evenFamRow 3 103`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_103_check :
    evFam3_103 = evenFamRow 3 103 ∧ signedGuardCheck 160 71 302 evFam3_103 = true := by
  decide +kernel

/-- Stored angular row `104` of even family `3` (the pressure rows) agrees with `evenFamRow 3 104`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_104_check :
    evFam3_104 = evenFamRow 3 104 ∧ signedGuardCheck 160 71 302 evFam3_104 = true := by
  decide +kernel

/-- Stored angular row `105` of even family `3` (the pressure rows) agrees with `evenFamRow 3 105`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_105_check :
    evFam3_105 = evenFamRow 3 105 ∧ signedGuardCheck 160 71 302 evFam3_105 = true := by
  decide +kernel

/-- Stored angular row `106` of even family `3` (the pressure rows) agrees with `evenFamRow 3 106`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_106_check :
    evFam3_106 = evenFamRow 3 106 ∧ signedGuardCheck 160 71 302 evFam3_106 = true := by
  decide +kernel

/-- Stored angular row `107` of even family `3` (the pressure rows) agrees with `evenFamRow 3 107`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_107_check :
    evFam3_107 = evenFamRow 3 107 ∧ signedGuardCheck 160 71 302 evFam3_107 = true := by
  decide +kernel

/-- Stored angular row `108` of even family `3` (the pressure rows) agrees with `evenFamRow 3 108`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_108_check :
    evFam3_108 = evenFamRow 3 108 ∧ signedGuardCheck 160 71 302 evFam3_108 = true := by
  decide +kernel

/-- Stored angular row `109` of even family `3` (the pressure rows) agrees with `evenFamRow 3 109`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_109_check :
    evFam3_109 = evenFamRow 3 109 ∧ signedGuardCheck 160 71 302 evFam3_109 = true := by
  decide +kernel

/-- Stored angular row `110` of even family `3` (the pressure rows) agrees with `evenFamRow 3 110`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_110_check :
    evFam3_110 = evenFamRow 3 110 ∧ signedGuardCheck 160 71 302 evFam3_110 = true := by
  decide +kernel

/-- Stored angular row `111` of even family `3` (the pressure rows) agrees with `evenFamRow 3 111`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_111_check :
    evFam3_111 = evenFamRow 3 111 ∧ signedGuardCheck 160 71 302 evFam3_111 = true := by
  decide +kernel

/-- Stored angular row `112` of even family `3` (the pressure rows) agrees with `evenFamRow 3 112`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_112_check :
    evFam3_112 = evenFamRow 3 112 ∧ signedGuardCheck 160 71 302 evFam3_112 = true := by
  decide +kernel

/-- Stored angular row `113` of even family `3` (the pressure rows) agrees with `evenFamRow 3 113`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_113_check :
    evFam3_113 = evenFamRow 3 113 ∧ signedGuardCheck 160 71 302 evFam3_113 = true := by
  decide +kernel

/-- Stored angular row `114` of even family `3` (the pressure rows) agrees with `evenFamRow 3 114`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_114_check :
    evFam3_114 = evenFamRow 3 114 ∧ signedGuardCheck 160 71 302 evFam3_114 = true := by
  decide +kernel

/-- Stored angular row `115` of even family `3` (the pressure rows) agrees with `evenFamRow 3 115`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_115_check :
    evFam3_115 = evenFamRow 3 115 ∧ signedGuardCheck 160 71 302 evFam3_115 = true := by
  decide +kernel

/-- Stored angular row `116` of even family `3` (the pressure rows) agrees with `evenFamRow 3 116`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_116_check :
    evFam3_116 = evenFamRow 3 116 ∧ signedGuardCheck 160 71 302 evFam3_116 = true := by
  decide +kernel

/-- Stored angular row `117` of even family `3` (the pressure rows) agrees with `evenFamRow 3 117`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_117_check :
    evFam3_117 = evenFamRow 3 117 ∧ signedGuardCheck 160 71 302 evFam3_117 = true := by
  decide +kernel

/-- Stored angular row `118` of even family `3` (the pressure rows) agrees with `evenFamRow 3 118`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_118_check :
    evFam3_118 = evenFamRow 3 118 ∧ signedGuardCheck 160 71 302 evFam3_118 = true := by
  decide +kernel

/-- Stored angular row `119` of even family `3` (the pressure rows) agrees with `evenFamRow 3 119`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_119_check :
    evFam3_119 = evenFamRow 3 119 ∧ signedGuardCheck 160 71 302 evFam3_119 = true := by
  decide +kernel

/-- Stored angular row `120` of even family `3` (the pressure rows) agrees with `evenFamRow 3 120`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_120_check :
    evFam3_120 = evenFamRow 3 120 ∧ signedGuardCheck 160 71 302 evFam3_120 = true := by
  decide +kernel

/-- Stored angular row `121` of even family `3` (the pressure rows) agrees with `evenFamRow 3 121`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_121_check :
    evFam3_121 = evenFamRow 3 121 ∧ signedGuardCheck 160 71 302 evFam3_121 = true := by
  decide +kernel

/-- Stored angular row `122` of even family `3` (the pressure rows) agrees with `evenFamRow 3 122`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_122_check :
    evFam3_122 = evenFamRow 3 122 ∧ signedGuardCheck 160 71 302 evFam3_122 = true := by
  decide +kernel

/-- Stored angular row `123` of even family `3` (the pressure rows) agrees with `evenFamRow 3 123`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_123_check :
    evFam3_123 = evenFamRow 3 123 ∧ signedGuardCheck 160 71 302 evFam3_123 = true := by
  decide +kernel

/-- Stored angular row `124` of even family `3` (the pressure rows) agrees with `evenFamRow 3 124`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_124_check :
    evFam3_124 = evenFamRow 3 124 ∧ signedGuardCheck 160 71 302 evFam3_124 = true := by
  decide +kernel

/-- Stored angular row `125` of even family `3` (the pressure rows) agrees with `evenFamRow 3 125`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_125_check :
    evFam3_125 = evenFamRow 3 125 ∧ signedGuardCheck 160 71 302 evFam3_125 = true := by
  decide +kernel

/-- Stored angular row `126` of even family `3` (the pressure rows) agrees with `evenFamRow 3 126`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_126_check :
    evFam3_126 = evenFamRow 3 126 ∧ signedGuardCheck 160 71 302 evFam3_126 = true := by
  decide +kernel

/-- Stored angular row `127` of even family `3` (the pressure rows) agrees with `evenFamRow 3 127`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_127_check :
    evFam3_127 = evenFamRow 3 127 ∧ signedGuardCheck 160 71 302 evFam3_127 = true := by
  decide +kernel

/-- Stored angular row `128` of even family `3` (the pressure rows) agrees with `evenFamRow 3 128`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_128_check :
    evFam3_128 = evenFamRow 3 128 ∧ signedGuardCheck 160 71 302 evFam3_128 = true := by
  decide +kernel

/-- Stored angular row `129` of even family `3` (the pressure rows) agrees with `evenFamRow 3 129`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_129_check :
    evFam3_129 = evenFamRow 3 129 ∧ signedGuardCheck 160 71 302 evFam3_129 = true := by
  decide +kernel

/-- Stored angular row `130` of even family `3` (the pressure rows) agrees with `evenFamRow 3 130`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_130_check :
    evFam3_130 = evenFamRow 3 130 ∧ signedGuardCheck 160 71 302 evFam3_130 = true := by
  decide +kernel

/-- Stored angular row `131` of even family `3` (the pressure rows) agrees with `evenFamRow 3 131`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_131_check :
    evFam3_131 = evenFamRow 3 131 ∧ signedGuardCheck 160 71 302 evFam3_131 = true := by
  decide +kernel

/-- Stored angular row `132` of even family `3` (the pressure rows) agrees with `evenFamRow 3 132`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_132_check :
    evFam3_132 = evenFamRow 3 132 ∧ signedGuardCheck 160 71 302 evFam3_132 = true := by
  decide +kernel

/-- Stored angular row `133` of even family `3` (the pressure rows) agrees with `evenFamRow 3 133`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_133_check :
    evFam3_133 = evenFamRow 3 133 ∧ signedGuardCheck 160 71 302 evFam3_133 = true := by
  decide +kernel

/-- Stored angular row `134` of even family `3` (the pressure rows) agrees with `evenFamRow 3 134`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_134_check :
    evFam3_134 = evenFamRow 3 134 ∧ signedGuardCheck 160 71 302 evFam3_134 = true := by
  decide +kernel

/-- Stored angular row `135` of even family `3` (the pressure rows) agrees with `evenFamRow 3 135`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_135_check :
    evFam3_135 = evenFamRow 3 135 ∧ signedGuardCheck 160 71 302 evFam3_135 = true := by
  decide +kernel

/-- Stored angular row `136` of even family `3` (the pressure rows) agrees with `evenFamRow 3 136`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_136_check :
    evFam3_136 = evenFamRow 3 136 ∧ signedGuardCheck 160 71 302 evFam3_136 = true := by
  decide +kernel

/-- Stored angular row `137` of even family `3` (the pressure rows) agrees with `evenFamRow 3 137`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_137_check :
    evFam3_137 = evenFamRow 3 137 ∧ signedGuardCheck 160 71 302 evFam3_137 = true := by
  decide +kernel

/-- Stored angular row `138` of even family `3` (the pressure rows) agrees with `evenFamRow 3 138`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_138_check :
    evFam3_138 = evenFamRow 3 138 ∧ signedGuardCheck 160 71 302 evFam3_138 = true := by
  decide +kernel

/-- Stored angular row `139` of even family `3` (the pressure rows) agrees with `evenFamRow 3 139`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_139_check :
    evFam3_139 = evenFamRow 3 139 ∧ signedGuardCheck 160 71 302 evFam3_139 = true := by
  decide +kernel

/-- Stored angular row `140` of even family `3` (the pressure rows) agrees with `evenFamRow 3 140`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_140_check :
    evFam3_140 = evenFamRow 3 140 ∧ signedGuardCheck 160 71 302 evFam3_140 = true := by
  decide +kernel

/-- Stored angular row `141` of even family `3` (the pressure rows) agrees with `evenFamRow 3 141`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_141_check :
    evFam3_141 = evenFamRow 3 141 ∧ signedGuardCheck 160 71 302 evFam3_141 = true := by
  decide +kernel

/-- Stored angular row `142` of even family `3` (the pressure rows) agrees with `evenFamRow 3 142`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_142_check :
    evFam3_142 = evenFamRow 3 142 ∧ signedGuardCheck 160 71 302 evFam3_142 = true := by
  decide +kernel

/-- Stored angular row `143` of even family `3` (the pressure rows) agrees with `evenFamRow 3 143`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_143_check :
    evFam3_143 = evenFamRow 3 143 ∧ signedGuardCheck 160 71 302 evFam3_143 = true := by
  decide +kernel

/-- Stored angular row `144` of even family `3` (the pressure rows) agrees with `evenFamRow 3 144`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_144_check :
    evFam3_144 = evenFamRow 3 144 ∧ signedGuardCheck 160 71 302 evFam3_144 = true := by
  decide +kernel

/-- Stored angular row `145` of even family `3` (the pressure rows) agrees with `evenFamRow 3 145`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_145_check :
    evFam3_145 = evenFamRow 3 145 ∧ signedGuardCheck 160 71 302 evFam3_145 = true := by
  decide +kernel

/-- Stored angular row `146` of even family `3` (the pressure rows) agrees with `evenFamRow 3 146`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_146_check :
    evFam3_146 = evenFamRow 3 146 ∧ signedGuardCheck 160 71 302 evFam3_146 = true := by
  decide +kernel

/-- Stored angular row `147` of even family `3` (the pressure rows) agrees with `evenFamRow 3 147`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_147_check :
    evFam3_147 = evenFamRow 3 147 ∧ signedGuardCheck 160 71 302 evFam3_147 = true := by
  decide +kernel

/-- Stored angular row `148` of even family `3` (the pressure rows) agrees with `evenFamRow 3 148`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_148_check :
    evFam3_148 = evenFamRow 3 148 ∧ signedGuardCheck 160 71 302 evFam3_148 = true := by
  decide +kernel

/-- Stored angular row `149` of even family `3` (the pressure rows) agrees with `evenFamRow 3 149`;
its 302 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam3_149_check :
    evFam3_149 = evenFamRow 3 149 ∧ signedGuardCheck 160 71 302 evFam3_149 = true := by
  decide +kernel

/-- The stored sum of even family `3` (the pressure rows) is the sum of the packed rows in
`evFamList3`. -/
theorem evFamSum3_check : evFamSum3 = listRowSum evFamList3 := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual

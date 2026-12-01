/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family2
public import NavierStokes.Nonuniqueness.EvenResidual.Families
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of the even family 2, indices 75 to 149

Every stored row of the even family `2` in this range is its packed definition and every entry is at
most `2 ^ 70` in absolute value, and the stored sum is the sum of the rows. Written by
`Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- Stored angular row `75` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 75`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_75_check :
    evFam2_75 = evenFamRow 2 75 ∧ signedGuardCheck 160 71 301 evFam2_75 = true := by
  decide +kernel

/-- Stored angular row `76` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 76`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_76_check :
    evFam2_76 = evenFamRow 2 76 ∧ signedGuardCheck 160 71 301 evFam2_76 = true := by
  decide +kernel

/-- Stored angular row `77` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 77`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_77_check :
    evFam2_77 = evenFamRow 2 77 ∧ signedGuardCheck 160 71 301 evFam2_77 = true := by
  decide +kernel

/-- Stored angular row `78` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 78`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_78_check :
    evFam2_78 = evenFamRow 2 78 ∧ signedGuardCheck 160 71 301 evFam2_78 = true := by
  decide +kernel

/-- Stored angular row `79` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 79`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_79_check :
    evFam2_79 = evenFamRow 2 79 ∧ signedGuardCheck 160 71 301 evFam2_79 = true := by
  decide +kernel

/-- Stored angular row `80` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 80`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_80_check :
    evFam2_80 = evenFamRow 2 80 ∧ signedGuardCheck 160 71 301 evFam2_80 = true := by
  decide +kernel

/-- Stored angular row `81` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 81`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_81_check :
    evFam2_81 = evenFamRow 2 81 ∧ signedGuardCheck 160 71 301 evFam2_81 = true := by
  decide +kernel

/-- Stored angular row `82` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 82`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_82_check :
    evFam2_82 = evenFamRow 2 82 ∧ signedGuardCheck 160 71 301 evFam2_82 = true := by
  decide +kernel

/-- Stored angular row `83` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 83`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_83_check :
    evFam2_83 = evenFamRow 2 83 ∧ signedGuardCheck 160 71 301 evFam2_83 = true := by
  decide +kernel

/-- Stored angular row `84` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 84`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_84_check :
    evFam2_84 = evenFamRow 2 84 ∧ signedGuardCheck 160 71 301 evFam2_84 = true := by
  decide +kernel

/-- Stored angular row `85` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 85`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_85_check :
    evFam2_85 = evenFamRow 2 85 ∧ signedGuardCheck 160 71 301 evFam2_85 = true := by
  decide +kernel

/-- Stored angular row `86` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 86`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_86_check :
    evFam2_86 = evenFamRow 2 86 ∧ signedGuardCheck 160 71 301 evFam2_86 = true := by
  decide +kernel

/-- Stored angular row `87` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 87`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_87_check :
    evFam2_87 = evenFamRow 2 87 ∧ signedGuardCheck 160 71 301 evFam2_87 = true := by
  decide +kernel

/-- Stored angular row `88` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 88`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_88_check :
    evFam2_88 = evenFamRow 2 88 ∧ signedGuardCheck 160 71 301 evFam2_88 = true := by
  decide +kernel

/-- Stored angular row `89` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 89`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_89_check :
    evFam2_89 = evenFamRow 2 89 ∧ signedGuardCheck 160 71 301 evFam2_89 = true := by
  decide +kernel

/-- Stored angular row `90` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 90`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_90_check :
    evFam2_90 = evenFamRow 2 90 ∧ signedGuardCheck 160 71 301 evFam2_90 = true := by
  decide +kernel

/-- Stored angular row `91` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 91`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_91_check :
    evFam2_91 = evenFamRow 2 91 ∧ signedGuardCheck 160 71 301 evFam2_91 = true := by
  decide +kernel

/-- Stored angular row `92` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 92`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_92_check :
    evFam2_92 = evenFamRow 2 92 ∧ signedGuardCheck 160 71 301 evFam2_92 = true := by
  decide +kernel

/-- Stored angular row `93` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 93`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_93_check :
    evFam2_93 = evenFamRow 2 93 ∧ signedGuardCheck 160 71 301 evFam2_93 = true := by
  decide +kernel

/-- Stored angular row `94` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 94`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_94_check :
    evFam2_94 = evenFamRow 2 94 ∧ signedGuardCheck 160 71 301 evFam2_94 = true := by
  decide +kernel

/-- Stored angular row `95` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 95`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_95_check :
    evFam2_95 = evenFamRow 2 95 ∧ signedGuardCheck 160 71 301 evFam2_95 = true := by
  decide +kernel

/-- Stored angular row `96` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 96`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_96_check :
    evFam2_96 = evenFamRow 2 96 ∧ signedGuardCheck 160 71 301 evFam2_96 = true := by
  decide +kernel

/-- Stored angular row `97` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 97`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_97_check :
    evFam2_97 = evenFamRow 2 97 ∧ signedGuardCheck 160 71 301 evFam2_97 = true := by
  decide +kernel

/-- Stored angular row `98` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 98`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_98_check :
    evFam2_98 = evenFamRow 2 98 ∧ signedGuardCheck 160 71 301 evFam2_98 = true := by
  decide +kernel

/-- Stored angular row `99` of even family `2` (the angular Laplacian rows of the swirl) agrees with
`evenFamRow 2 99`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_99_check :
    evFam2_99 = evenFamRow 2 99 ∧ signedGuardCheck 160 71 301 evFam2_99 = true := by
  decide +kernel

/-- Stored angular row `100` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 100`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_100_check :
    evFam2_100 = evenFamRow 2 100 ∧ signedGuardCheck 160 71 301 evFam2_100 = true := by
  decide +kernel

/-- Stored angular row `101` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 101`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_101_check :
    evFam2_101 = evenFamRow 2 101 ∧ signedGuardCheck 160 71 301 evFam2_101 = true := by
  decide +kernel

/-- Stored angular row `102` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 102`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_102_check :
    evFam2_102 = evenFamRow 2 102 ∧ signedGuardCheck 160 71 301 evFam2_102 = true := by
  decide +kernel

/-- Stored angular row `103` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 103`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_103_check :
    evFam2_103 = evenFamRow 2 103 ∧ signedGuardCheck 160 71 301 evFam2_103 = true := by
  decide +kernel

/-- Stored angular row `104` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 104`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_104_check :
    evFam2_104 = evenFamRow 2 104 ∧ signedGuardCheck 160 71 301 evFam2_104 = true := by
  decide +kernel

/-- Stored angular row `105` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 105`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_105_check :
    evFam2_105 = evenFamRow 2 105 ∧ signedGuardCheck 160 71 301 evFam2_105 = true := by
  decide +kernel

/-- Stored angular row `106` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 106`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_106_check :
    evFam2_106 = evenFamRow 2 106 ∧ signedGuardCheck 160 71 301 evFam2_106 = true := by
  decide +kernel

/-- Stored angular row `107` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 107`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_107_check :
    evFam2_107 = evenFamRow 2 107 ∧ signedGuardCheck 160 71 301 evFam2_107 = true := by
  decide +kernel

/-- Stored angular row `108` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 108`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_108_check :
    evFam2_108 = evenFamRow 2 108 ∧ signedGuardCheck 160 71 301 evFam2_108 = true := by
  decide +kernel

/-- Stored angular row `109` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 109`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_109_check :
    evFam2_109 = evenFamRow 2 109 ∧ signedGuardCheck 160 71 301 evFam2_109 = true := by
  decide +kernel

/-- Stored angular row `110` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 110`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_110_check :
    evFam2_110 = evenFamRow 2 110 ∧ signedGuardCheck 160 71 301 evFam2_110 = true := by
  decide +kernel

/-- Stored angular row `111` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 111`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_111_check :
    evFam2_111 = evenFamRow 2 111 ∧ signedGuardCheck 160 71 301 evFam2_111 = true := by
  decide +kernel

/-- Stored angular row `112` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 112`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_112_check :
    evFam2_112 = evenFamRow 2 112 ∧ signedGuardCheck 160 71 301 evFam2_112 = true := by
  decide +kernel

/-- Stored angular row `113` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 113`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_113_check :
    evFam2_113 = evenFamRow 2 113 ∧ signedGuardCheck 160 71 301 evFam2_113 = true := by
  decide +kernel

/-- Stored angular row `114` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 114`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_114_check :
    evFam2_114 = evenFamRow 2 114 ∧ signedGuardCheck 160 71 301 evFam2_114 = true := by
  decide +kernel

/-- Stored angular row `115` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 115`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_115_check :
    evFam2_115 = evenFamRow 2 115 ∧ signedGuardCheck 160 71 301 evFam2_115 = true := by
  decide +kernel

/-- Stored angular row `116` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 116`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_116_check :
    evFam2_116 = evenFamRow 2 116 ∧ signedGuardCheck 160 71 301 evFam2_116 = true := by
  decide +kernel

/-- Stored angular row `117` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 117`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_117_check :
    evFam2_117 = evenFamRow 2 117 ∧ signedGuardCheck 160 71 301 evFam2_117 = true := by
  decide +kernel

/-- Stored angular row `118` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 118`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_118_check :
    evFam2_118 = evenFamRow 2 118 ∧ signedGuardCheck 160 71 301 evFam2_118 = true := by
  decide +kernel

/-- Stored angular row `119` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 119`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_119_check :
    evFam2_119 = evenFamRow 2 119 ∧ signedGuardCheck 160 71 301 evFam2_119 = true := by
  decide +kernel

/-- Stored angular row `120` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 120`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_120_check :
    evFam2_120 = evenFamRow 2 120 ∧ signedGuardCheck 160 71 301 evFam2_120 = true := by
  decide +kernel

/-- Stored angular row `121` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 121`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_121_check :
    evFam2_121 = evenFamRow 2 121 ∧ signedGuardCheck 160 71 301 evFam2_121 = true := by
  decide +kernel

/-- Stored angular row `122` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 122`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_122_check :
    evFam2_122 = evenFamRow 2 122 ∧ signedGuardCheck 160 71 301 evFam2_122 = true := by
  decide +kernel

/-- Stored angular row `123` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 123`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_123_check :
    evFam2_123 = evenFamRow 2 123 ∧ signedGuardCheck 160 71 301 evFam2_123 = true := by
  decide +kernel

/-- Stored angular row `124` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 124`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_124_check :
    evFam2_124 = evenFamRow 2 124 ∧ signedGuardCheck 160 71 301 evFam2_124 = true := by
  decide +kernel

/-- Stored angular row `125` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 125`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_125_check :
    evFam2_125 = evenFamRow 2 125 ∧ signedGuardCheck 160 71 301 evFam2_125 = true := by
  decide +kernel

/-- Stored angular row `126` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 126`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_126_check :
    evFam2_126 = evenFamRow 2 126 ∧ signedGuardCheck 160 71 301 evFam2_126 = true := by
  decide +kernel

/-- Stored angular row `127` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 127`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_127_check :
    evFam2_127 = evenFamRow 2 127 ∧ signedGuardCheck 160 71 301 evFam2_127 = true := by
  decide +kernel

/-- Stored angular row `128` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 128`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_128_check :
    evFam2_128 = evenFamRow 2 128 ∧ signedGuardCheck 160 71 301 evFam2_128 = true := by
  decide +kernel

/-- Stored angular row `129` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 129`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_129_check :
    evFam2_129 = evenFamRow 2 129 ∧ signedGuardCheck 160 71 301 evFam2_129 = true := by
  decide +kernel

/-- Stored angular row `130` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 130`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_130_check :
    evFam2_130 = evenFamRow 2 130 ∧ signedGuardCheck 160 71 301 evFam2_130 = true := by
  decide +kernel

/-- Stored angular row `131` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 131`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_131_check :
    evFam2_131 = evenFamRow 2 131 ∧ signedGuardCheck 160 71 301 evFam2_131 = true := by
  decide +kernel

/-- Stored angular row `132` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 132`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_132_check :
    evFam2_132 = evenFamRow 2 132 ∧ signedGuardCheck 160 71 301 evFam2_132 = true := by
  decide +kernel

/-- Stored angular row `133` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 133`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_133_check :
    evFam2_133 = evenFamRow 2 133 ∧ signedGuardCheck 160 71 301 evFam2_133 = true := by
  decide +kernel

/-- Stored angular row `134` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 134`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_134_check :
    evFam2_134 = evenFamRow 2 134 ∧ signedGuardCheck 160 71 301 evFam2_134 = true := by
  decide +kernel

/-- Stored angular row `135` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 135`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_135_check :
    evFam2_135 = evenFamRow 2 135 ∧ signedGuardCheck 160 71 301 evFam2_135 = true := by
  decide +kernel

/-- Stored angular row `136` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 136`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_136_check :
    evFam2_136 = evenFamRow 2 136 ∧ signedGuardCheck 160 71 301 evFam2_136 = true := by
  decide +kernel

/-- Stored angular row `137` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 137`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_137_check :
    evFam2_137 = evenFamRow 2 137 ∧ signedGuardCheck 160 71 301 evFam2_137 = true := by
  decide +kernel

/-- Stored angular row `138` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 138`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_138_check :
    evFam2_138 = evenFamRow 2 138 ∧ signedGuardCheck 160 71 301 evFam2_138 = true := by
  decide +kernel

/-- Stored angular row `139` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 139`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_139_check :
    evFam2_139 = evenFamRow 2 139 ∧ signedGuardCheck 160 71 301 evFam2_139 = true := by
  decide +kernel

/-- Stored angular row `140` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 140`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_140_check :
    evFam2_140 = evenFamRow 2 140 ∧ signedGuardCheck 160 71 301 evFam2_140 = true := by
  decide +kernel

/-- Stored angular row `141` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 141`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_141_check :
    evFam2_141 = evenFamRow 2 141 ∧ signedGuardCheck 160 71 301 evFam2_141 = true := by
  decide +kernel

/-- Stored angular row `142` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 142`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_142_check :
    evFam2_142 = evenFamRow 2 142 ∧ signedGuardCheck 160 71 301 evFam2_142 = true := by
  decide +kernel

/-- Stored angular row `143` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 143`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_143_check :
    evFam2_143 = evenFamRow 2 143 ∧ signedGuardCheck 160 71 301 evFam2_143 = true := by
  decide +kernel

/-- Stored angular row `144` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 144`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_144_check :
    evFam2_144 = evenFamRow 2 144 ∧ signedGuardCheck 160 71 301 evFam2_144 = true := by
  decide +kernel

/-- Stored angular row `145` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 145`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_145_check :
    evFam2_145 = evenFamRow 2 145 ∧ signedGuardCheck 160 71 301 evFam2_145 = true := by
  decide +kernel

/-- Stored angular row `146` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 146`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_146_check :
    evFam2_146 = evenFamRow 2 146 ∧ signedGuardCheck 160 71 301 evFam2_146 = true := by
  decide +kernel

/-- Stored angular row `147` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 147`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_147_check :
    evFam2_147 = evenFamRow 2 147 ∧ signedGuardCheck 160 71 301 evFam2_147 = true := by
  decide +kernel

/-- Stored angular row `148` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 148`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_148_check :
    evFam2_148 = evenFamRow 2 148 ∧ signedGuardCheck 160 71 301 evFam2_148 = true := by
  decide +kernel

/-- Stored angular row `149` of even family `2` (the angular Laplacian rows of the swirl) agrees
with `evenFamRow 2 149`; its 301 signed slots of 160 bits have absolute value at most `2^70`. -/
theorem evFam2_149_check :
    evFam2_149 = evenFamRow 2 149 ∧ signedGuardCheck 160 71 301 evFam2_149 = true := by
  decide +kernel

/-- The stored sum of even family `2` (the angular Laplacian rows of the swirl) is the sum of the
packed rows in `evFamList2`. -/
theorem evFamSum2_check : evFamSum2 = listRowSum evFamList2 := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual

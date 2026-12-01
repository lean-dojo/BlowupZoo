/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.NatLiteralPrivate

-- Private compiled producers used by nat_literal_priv% while elaborating these tables.
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The table `Q` of the lower family, component 2, rows 80 to 159

The component `2` of the tables `Q` subtracted from the residuals of the shifted fields of the lower
endpoint: row `m` holds the coefficients of the `β` mode `m`, slot `150 a + l` of 128 bits for the
field `a` and the angular index `l`, at `2^37`, read from the compact files
`Computation/Determinant/Data/residual-p-lower` (written by `Computation/Shifted/shifted-tables.py`;
any table is valid, the remainder check bounds it). Written by
`Computation/Shifted/remainder-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics

/-- The rows `80` to `89` of the component `2` of `Q`. -/
def qBlock2_8 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c2-08.hex")

/-- The rows `90` to `99` of the component `2` of `Q`. -/
def qBlock2_9 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c2-09.hex")

/-- The rows `100` to `109` of the component `2` of `Q`. -/
def qBlock2_10 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c2-10.hex")

/-- The rows `110` to `119` of the component `2` of `Q`. -/
def qBlock2_11 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c2-11.hex")

/-- The rows `120` to `129` of the component `2` of `Q`. -/
def qBlock2_12 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c2-12.hex")

/-- The rows `130` to `139` of the component `2` of `Q`. -/
def qBlock2_13 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c2-13.hex")

/-- The rows `140` to `149` of the component `2` of `Q`. -/
def qBlock2_14 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c2-14.hex")

/-- The rows `150` to `159` of the component `2` of `Q`. -/
def qBlock2_15 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c2-15.hex")

/-- Row `80` of the component `2` of `Q`. -/
def qRow2_80 : ℕ :=
  nat_literal_priv% (qBlock2_8.getNat 0)

/-- Row `81` of the component `2` of `Q`. -/
def qRow2_81 : ℕ :=
  nat_literal_priv% (qBlock2_8.getNat 1)

/-- Row `82` of the component `2` of `Q`. -/
def qRow2_82 : ℕ :=
  nat_literal_priv% (qBlock2_8.getNat 2)

/-- Row `83` of the component `2` of `Q`. -/
def qRow2_83 : ℕ :=
  nat_literal_priv% (qBlock2_8.getNat 3)

/-- Row `84` of the component `2` of `Q`. -/
def qRow2_84 : ℕ :=
  nat_literal_priv% (qBlock2_8.getNat 4)

/-- Row `85` of the component `2` of `Q`. -/
def qRow2_85 : ℕ :=
  nat_literal_priv% (qBlock2_8.getNat 5)

/-- Row `86` of the component `2` of `Q`. -/
def qRow2_86 : ℕ :=
  nat_literal_priv% (qBlock2_8.getNat 6)

/-- Row `87` of the component `2` of `Q`. -/
def qRow2_87 : ℕ :=
  nat_literal_priv% (qBlock2_8.getNat 7)

/-- Row `88` of the component `2` of `Q`. -/
def qRow2_88 : ℕ :=
  nat_literal_priv% (qBlock2_8.getNat 8)

/-- Row `89` of the component `2` of `Q`. -/
def qRow2_89 : ℕ :=
  nat_literal_priv% (qBlock2_8.getNat 9)

/-- Row `90` of the component `2` of `Q`. -/
def qRow2_90 : ℕ :=
  nat_literal_priv% (qBlock2_9.getNat 0)

/-- Row `91` of the component `2` of `Q`. -/
def qRow2_91 : ℕ :=
  nat_literal_priv% (qBlock2_9.getNat 1)

/-- Row `92` of the component `2` of `Q`. -/
def qRow2_92 : ℕ :=
  nat_literal_priv% (qBlock2_9.getNat 2)

/-- Row `93` of the component `2` of `Q`. -/
def qRow2_93 : ℕ :=
  nat_literal_priv% (qBlock2_9.getNat 3)

/-- Row `94` of the component `2` of `Q`. -/
def qRow2_94 : ℕ :=
  nat_literal_priv% (qBlock2_9.getNat 4)

/-- Row `95` of the component `2` of `Q`. -/
def qRow2_95 : ℕ :=
  nat_literal_priv% (qBlock2_9.getNat 5)

/-- Row `96` of the component `2` of `Q`. -/
def qRow2_96 : ℕ :=
  nat_literal_priv% (qBlock2_9.getNat 6)

/-- Row `97` of the component `2` of `Q`. -/
def qRow2_97 : ℕ :=
  nat_literal_priv% (qBlock2_9.getNat 7)

/-- Row `98` of the component `2` of `Q`. -/
def qRow2_98 : ℕ :=
  nat_literal_priv% (qBlock2_9.getNat 8)

/-- Row `99` of the component `2` of `Q`. -/
def qRow2_99 : ℕ :=
  nat_literal_priv% (qBlock2_9.getNat 9)

/-- Row `100` of the component `2` of `Q`. -/
def qRow2_100 : ℕ :=
  nat_literal_priv% (qBlock2_10.getNat 0)

/-- Row `101` of the component `2` of `Q`. -/
def qRow2_101 : ℕ :=
  nat_literal_priv% (qBlock2_10.getNat 1)

/-- Row `102` of the component `2` of `Q`. -/
def qRow2_102 : ℕ :=
  nat_literal_priv% (qBlock2_10.getNat 2)

/-- Row `103` of the component `2` of `Q`. -/
def qRow2_103 : ℕ :=
  nat_literal_priv% (qBlock2_10.getNat 3)

/-- Row `104` of the component `2` of `Q`. -/
def qRow2_104 : ℕ :=
  nat_literal_priv% (qBlock2_10.getNat 4)

/-- Row `105` of the component `2` of `Q`. -/
def qRow2_105 : ℕ :=
  nat_literal_priv% (qBlock2_10.getNat 5)

/-- Row `106` of the component `2` of `Q`. -/
def qRow2_106 : ℕ :=
  nat_literal_priv% (qBlock2_10.getNat 6)

/-- Row `107` of the component `2` of `Q`. -/
def qRow2_107 : ℕ :=
  nat_literal_priv% (qBlock2_10.getNat 7)

/-- Row `108` of the component `2` of `Q`. -/
def qRow2_108 : ℕ :=
  nat_literal_priv% (qBlock2_10.getNat 8)

/-- Row `109` of the component `2` of `Q`. -/
def qRow2_109 : ℕ :=
  nat_literal_priv% (qBlock2_10.getNat 9)

/-- Row `110` of the component `2` of `Q`. -/
def qRow2_110 : ℕ :=
  nat_literal_priv% (qBlock2_11.getNat 0)

/-- Row `111` of the component `2` of `Q`. -/
def qRow2_111 : ℕ :=
  nat_literal_priv% (qBlock2_11.getNat 1)

/-- Row `112` of the component `2` of `Q`. -/
def qRow2_112 : ℕ :=
  nat_literal_priv% (qBlock2_11.getNat 2)

/-- Row `113` of the component `2` of `Q`. -/
def qRow2_113 : ℕ :=
  nat_literal_priv% (qBlock2_11.getNat 3)

/-- Row `114` of the component `2` of `Q`. -/
def qRow2_114 : ℕ :=
  nat_literal_priv% (qBlock2_11.getNat 4)

/-- Row `115` of the component `2` of `Q`. -/
def qRow2_115 : ℕ :=
  nat_literal_priv% (qBlock2_11.getNat 5)

/-- Row `116` of the component `2` of `Q`. -/
def qRow2_116 : ℕ :=
  nat_literal_priv% (qBlock2_11.getNat 6)

/-- Row `117` of the component `2` of `Q`. -/
def qRow2_117 : ℕ :=
  nat_literal_priv% (qBlock2_11.getNat 7)

/-- Row `118` of the component `2` of `Q`. -/
def qRow2_118 : ℕ :=
  nat_literal_priv% (qBlock2_11.getNat 8)

/-- Row `119` of the component `2` of `Q`. -/
def qRow2_119 : ℕ :=
  nat_literal_priv% (qBlock2_11.getNat 9)

/-- Row `120` of the component `2` of `Q`. -/
def qRow2_120 : ℕ :=
  nat_literal_priv% (qBlock2_12.getNat 0)

/-- Row `121` of the component `2` of `Q`. -/
def qRow2_121 : ℕ :=
  nat_literal_priv% (qBlock2_12.getNat 1)

/-- Row `122` of the component `2` of `Q`. -/
def qRow2_122 : ℕ :=
  nat_literal_priv% (qBlock2_12.getNat 2)

/-- Row `123` of the component `2` of `Q`. -/
def qRow2_123 : ℕ :=
  nat_literal_priv% (qBlock2_12.getNat 3)

/-- Row `124` of the component `2` of `Q`. -/
def qRow2_124 : ℕ :=
  nat_literal_priv% (qBlock2_12.getNat 4)

/-- Row `125` of the component `2` of `Q`. -/
def qRow2_125 : ℕ :=
  nat_literal_priv% (qBlock2_12.getNat 5)

/-- Row `126` of the component `2` of `Q`. -/
def qRow2_126 : ℕ :=
  nat_literal_priv% (qBlock2_12.getNat 6)

/-- Row `127` of the component `2` of `Q`. -/
def qRow2_127 : ℕ :=
  nat_literal_priv% (qBlock2_12.getNat 7)

/-- Row `128` of the component `2` of `Q`. -/
def qRow2_128 : ℕ :=
  nat_literal_priv% (qBlock2_12.getNat 8)

/-- Row `129` of the component `2` of `Q`. -/
def qRow2_129 : ℕ :=
  nat_literal_priv% (qBlock2_12.getNat 9)

/-- Row `130` of the component `2` of `Q`. -/
def qRow2_130 : ℕ :=
  nat_literal_priv% (qBlock2_13.getNat 0)

/-- Row `131` of the component `2` of `Q`. -/
def qRow2_131 : ℕ :=
  nat_literal_priv% (qBlock2_13.getNat 1)

/-- Row `132` of the component `2` of `Q`. -/
def qRow2_132 : ℕ :=
  nat_literal_priv% (qBlock2_13.getNat 2)

/-- Row `133` of the component `2` of `Q`. -/
def qRow2_133 : ℕ :=
  nat_literal_priv% (qBlock2_13.getNat 3)

/-- Row `134` of the component `2` of `Q`. -/
def qRow2_134 : ℕ :=
  nat_literal_priv% (qBlock2_13.getNat 4)

/-- Row `135` of the component `2` of `Q`. -/
def qRow2_135 : ℕ :=
  nat_literal_priv% (qBlock2_13.getNat 5)

/-- Row `136` of the component `2` of `Q`. -/
def qRow2_136 : ℕ :=
  nat_literal_priv% (qBlock2_13.getNat 6)

/-- Row `137` of the component `2` of `Q`. -/
def qRow2_137 : ℕ :=
  nat_literal_priv% (qBlock2_13.getNat 7)

/-- Row `138` of the component `2` of `Q`. -/
def qRow2_138 : ℕ :=
  nat_literal_priv% (qBlock2_13.getNat 8)

/-- Row `139` of the component `2` of `Q`. -/
def qRow2_139 : ℕ :=
  nat_literal_priv% (qBlock2_13.getNat 9)

/-- Row `140` of the component `2` of `Q`. -/
def qRow2_140 : ℕ :=
  nat_literal_priv% (qBlock2_14.getNat 0)

/-- Row `141` of the component `2` of `Q`. -/
def qRow2_141 : ℕ :=
  nat_literal_priv% (qBlock2_14.getNat 1)

/-- Row `142` of the component `2` of `Q`. -/
def qRow2_142 : ℕ :=
  nat_literal_priv% (qBlock2_14.getNat 2)

/-- Row `143` of the component `2` of `Q`. -/
def qRow2_143 : ℕ :=
  nat_literal_priv% (qBlock2_14.getNat 3)

/-- Row `144` of the component `2` of `Q`. -/
def qRow2_144 : ℕ :=
  nat_literal_priv% (qBlock2_14.getNat 4)

/-- Row `145` of the component `2` of `Q`. -/
def qRow2_145 : ℕ :=
  nat_literal_priv% (qBlock2_14.getNat 5)

/-- Row `146` of the component `2` of `Q`. -/
def qRow2_146 : ℕ :=
  nat_literal_priv% (qBlock2_14.getNat 6)

/-- Row `147` of the component `2` of `Q`. -/
def qRow2_147 : ℕ :=
  nat_literal_priv% (qBlock2_14.getNat 7)

/-- Row `148` of the component `2` of `Q`. -/
def qRow2_148 : ℕ :=
  nat_literal_priv% (qBlock2_14.getNat 8)

/-- Row `149` of the component `2` of `Q`. -/
def qRow2_149 : ℕ :=
  nat_literal_priv% (qBlock2_14.getNat 9)

/-- Row `150` of the component `2` of `Q`. -/
def qRow2_150 : ℕ :=
  nat_literal_priv% (qBlock2_15.getNat 0)

/-- Row `151` of the component `2` of `Q`. -/
def qRow2_151 : ℕ :=
  nat_literal_priv% (qBlock2_15.getNat 1)

/-- Row `152` of the component `2` of `Q`. -/
def qRow2_152 : ℕ :=
  nat_literal_priv% (qBlock2_15.getNat 2)

/-- Row `153` of the component `2` of `Q`. -/
def qRow2_153 : ℕ :=
  nat_literal_priv% (qBlock2_15.getNat 3)

/-- Row `154` of the component `2` of `Q`. -/
def qRow2_154 : ℕ :=
  nat_literal_priv% (qBlock2_15.getNat 4)

/-- Row `155` of the component `2` of `Q`. -/
def qRow2_155 : ℕ :=
  nat_literal_priv% (qBlock2_15.getNat 5)

/-- Row `156` of the component `2` of `Q`. -/
def qRow2_156 : ℕ :=
  nat_literal_priv% (qBlock2_15.getNat 6)

/-- Row `157` of the component `2` of `Q`. -/
def qRow2_157 : ℕ :=
  nat_literal_priv% (qBlock2_15.getNat 7)

/-- Row `158` of the component `2` of `Q`. -/
def qRow2_158 : ℕ :=
  nat_literal_priv% (qBlock2_15.getNat 8)

/-- Row `159` of the component `2` of `Q`. -/
def qRow2_159 : ℕ :=
  nat_literal_priv% (qBlock2_15.getNat 9)

end NavierStokes.Nonuniqueness.Shifted.Lower

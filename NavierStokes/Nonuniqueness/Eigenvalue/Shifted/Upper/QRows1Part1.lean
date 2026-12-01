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
# The table `Q` of the upper family, component 1, rows 80 to 159

The component `1` of the tables `Q` subtracted from the residuals of the shifted fields of the upper
endpoint: row `m` holds the coefficients of the `β` mode `m`, slot `150 a + l` of 128 bits for the
field `a` and the angular index `l`, at `2^37`, read from the compact files
`Computation/Determinant/Data/residual-p-upper` (written by `Computation/Shifted/shifted-tables.py`;
any table is valid, the remainder check bounds it). Written by
`Computation/Shifted/remainder-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics

/-- The rows `80` to `89` of the component `1` of `Q`. -/
def qBlock1_8 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-08.hex")

/-- The rows `90` to `99` of the component `1` of `Q`. -/
def qBlock1_9 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-09.hex")

/-- The rows `100` to `109` of the component `1` of `Q`. -/
def qBlock1_10 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-10.hex")

/-- The rows `110` to `119` of the component `1` of `Q`. -/
def qBlock1_11 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-11.hex")

/-- The rows `120` to `129` of the component `1` of `Q`. -/
def qBlock1_12 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-12.hex")

/-- The rows `130` to `139` of the component `1` of `Q`. -/
def qBlock1_13 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-13.hex")

/-- The rows `140` to `149` of the component `1` of `Q`. -/
def qBlock1_14 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-14.hex")

/-- The rows `150` to `159` of the component `1` of `Q`. -/
def qBlock1_15 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c1-15.hex")

/-- Row `80` of the component `1` of `Q`. -/
def qRow1_80 : ℕ :=
  nat_literal_priv% (qBlock1_8.getNat 0)

/-- Row `81` of the component `1` of `Q`. -/
def qRow1_81 : ℕ :=
  nat_literal_priv% (qBlock1_8.getNat 1)

/-- Row `82` of the component `1` of `Q`. -/
def qRow1_82 : ℕ :=
  nat_literal_priv% (qBlock1_8.getNat 2)

/-- Row `83` of the component `1` of `Q`. -/
def qRow1_83 : ℕ :=
  nat_literal_priv% (qBlock1_8.getNat 3)

/-- Row `84` of the component `1` of `Q`. -/
def qRow1_84 : ℕ :=
  nat_literal_priv% (qBlock1_8.getNat 4)

/-- Row `85` of the component `1` of `Q`. -/
def qRow1_85 : ℕ :=
  nat_literal_priv% (qBlock1_8.getNat 5)

/-- Row `86` of the component `1` of `Q`. -/
def qRow1_86 : ℕ :=
  nat_literal_priv% (qBlock1_8.getNat 6)

/-- Row `87` of the component `1` of `Q`. -/
def qRow1_87 : ℕ :=
  nat_literal_priv% (qBlock1_8.getNat 7)

/-- Row `88` of the component `1` of `Q`. -/
def qRow1_88 : ℕ :=
  nat_literal_priv% (qBlock1_8.getNat 8)

/-- Row `89` of the component `1` of `Q`. -/
def qRow1_89 : ℕ :=
  nat_literal_priv% (qBlock1_8.getNat 9)

/-- Row `90` of the component `1` of `Q`. -/
def qRow1_90 : ℕ :=
  nat_literal_priv% (qBlock1_9.getNat 0)

/-- Row `91` of the component `1` of `Q`. -/
def qRow1_91 : ℕ :=
  nat_literal_priv% (qBlock1_9.getNat 1)

/-- Row `92` of the component `1` of `Q`. -/
def qRow1_92 : ℕ :=
  nat_literal_priv% (qBlock1_9.getNat 2)

/-- Row `93` of the component `1` of `Q`. -/
def qRow1_93 : ℕ :=
  nat_literal_priv% (qBlock1_9.getNat 3)

/-- Row `94` of the component `1` of `Q`. -/
def qRow1_94 : ℕ :=
  nat_literal_priv% (qBlock1_9.getNat 4)

/-- Row `95` of the component `1` of `Q`. -/
def qRow1_95 : ℕ :=
  nat_literal_priv% (qBlock1_9.getNat 5)

/-- Row `96` of the component `1` of `Q`. -/
def qRow1_96 : ℕ :=
  nat_literal_priv% (qBlock1_9.getNat 6)

/-- Row `97` of the component `1` of `Q`. -/
def qRow1_97 : ℕ :=
  nat_literal_priv% (qBlock1_9.getNat 7)

/-- Row `98` of the component `1` of `Q`. -/
def qRow1_98 : ℕ :=
  nat_literal_priv% (qBlock1_9.getNat 8)

/-- Row `99` of the component `1` of `Q`. -/
def qRow1_99 : ℕ :=
  nat_literal_priv% (qBlock1_9.getNat 9)

/-- Row `100` of the component `1` of `Q`. -/
def qRow1_100 : ℕ :=
  nat_literal_priv% (qBlock1_10.getNat 0)

/-- Row `101` of the component `1` of `Q`. -/
def qRow1_101 : ℕ :=
  nat_literal_priv% (qBlock1_10.getNat 1)

/-- Row `102` of the component `1` of `Q`. -/
def qRow1_102 : ℕ :=
  nat_literal_priv% (qBlock1_10.getNat 2)

/-- Row `103` of the component `1` of `Q`. -/
def qRow1_103 : ℕ :=
  nat_literal_priv% (qBlock1_10.getNat 3)

/-- Row `104` of the component `1` of `Q`. -/
def qRow1_104 : ℕ :=
  nat_literal_priv% (qBlock1_10.getNat 4)

/-- Row `105` of the component `1` of `Q`. -/
def qRow1_105 : ℕ :=
  nat_literal_priv% (qBlock1_10.getNat 5)

/-- Row `106` of the component `1` of `Q`. -/
def qRow1_106 : ℕ :=
  nat_literal_priv% (qBlock1_10.getNat 6)

/-- Row `107` of the component `1` of `Q`. -/
def qRow1_107 : ℕ :=
  nat_literal_priv% (qBlock1_10.getNat 7)

/-- Row `108` of the component `1` of `Q`. -/
def qRow1_108 : ℕ :=
  nat_literal_priv% (qBlock1_10.getNat 8)

/-- Row `109` of the component `1` of `Q`. -/
def qRow1_109 : ℕ :=
  nat_literal_priv% (qBlock1_10.getNat 9)

/-- Row `110` of the component `1` of `Q`. -/
def qRow1_110 : ℕ :=
  nat_literal_priv% (qBlock1_11.getNat 0)

/-- Row `111` of the component `1` of `Q`. -/
def qRow1_111 : ℕ :=
  nat_literal_priv% (qBlock1_11.getNat 1)

/-- Row `112` of the component `1` of `Q`. -/
def qRow1_112 : ℕ :=
  nat_literal_priv% (qBlock1_11.getNat 2)

/-- Row `113` of the component `1` of `Q`. -/
def qRow1_113 : ℕ :=
  nat_literal_priv% (qBlock1_11.getNat 3)

/-- Row `114` of the component `1` of `Q`. -/
def qRow1_114 : ℕ :=
  nat_literal_priv% (qBlock1_11.getNat 4)

/-- Row `115` of the component `1` of `Q`. -/
def qRow1_115 : ℕ :=
  nat_literal_priv% (qBlock1_11.getNat 5)

/-- Row `116` of the component `1` of `Q`. -/
def qRow1_116 : ℕ :=
  nat_literal_priv% (qBlock1_11.getNat 6)

/-- Row `117` of the component `1` of `Q`. -/
def qRow1_117 : ℕ :=
  nat_literal_priv% (qBlock1_11.getNat 7)

/-- Row `118` of the component `1` of `Q`. -/
def qRow1_118 : ℕ :=
  nat_literal_priv% (qBlock1_11.getNat 8)

/-- Row `119` of the component `1` of `Q`. -/
def qRow1_119 : ℕ :=
  nat_literal_priv% (qBlock1_11.getNat 9)

/-- Row `120` of the component `1` of `Q`. -/
def qRow1_120 : ℕ :=
  nat_literal_priv% (qBlock1_12.getNat 0)

/-- Row `121` of the component `1` of `Q`. -/
def qRow1_121 : ℕ :=
  nat_literal_priv% (qBlock1_12.getNat 1)

/-- Row `122` of the component `1` of `Q`. -/
def qRow1_122 : ℕ :=
  nat_literal_priv% (qBlock1_12.getNat 2)

/-- Row `123` of the component `1` of `Q`. -/
def qRow1_123 : ℕ :=
  nat_literal_priv% (qBlock1_12.getNat 3)

/-- Row `124` of the component `1` of `Q`. -/
def qRow1_124 : ℕ :=
  nat_literal_priv% (qBlock1_12.getNat 4)

/-- Row `125` of the component `1` of `Q`. -/
def qRow1_125 : ℕ :=
  nat_literal_priv% (qBlock1_12.getNat 5)

/-- Row `126` of the component `1` of `Q`. -/
def qRow1_126 : ℕ :=
  nat_literal_priv% (qBlock1_12.getNat 6)

/-- Row `127` of the component `1` of `Q`. -/
def qRow1_127 : ℕ :=
  nat_literal_priv% (qBlock1_12.getNat 7)

/-- Row `128` of the component `1` of `Q`. -/
def qRow1_128 : ℕ :=
  nat_literal_priv% (qBlock1_12.getNat 8)

/-- Row `129` of the component `1` of `Q`. -/
def qRow1_129 : ℕ :=
  nat_literal_priv% (qBlock1_12.getNat 9)

/-- Row `130` of the component `1` of `Q`. -/
def qRow1_130 : ℕ :=
  nat_literal_priv% (qBlock1_13.getNat 0)

/-- Row `131` of the component `1` of `Q`. -/
def qRow1_131 : ℕ :=
  nat_literal_priv% (qBlock1_13.getNat 1)

/-- Row `132` of the component `1` of `Q`. -/
def qRow1_132 : ℕ :=
  nat_literal_priv% (qBlock1_13.getNat 2)

/-- Row `133` of the component `1` of `Q`. -/
def qRow1_133 : ℕ :=
  nat_literal_priv% (qBlock1_13.getNat 3)

/-- Row `134` of the component `1` of `Q`. -/
def qRow1_134 : ℕ :=
  nat_literal_priv% (qBlock1_13.getNat 4)

/-- Row `135` of the component `1` of `Q`. -/
def qRow1_135 : ℕ :=
  nat_literal_priv% (qBlock1_13.getNat 5)

/-- Row `136` of the component `1` of `Q`. -/
def qRow1_136 : ℕ :=
  nat_literal_priv% (qBlock1_13.getNat 6)

/-- Row `137` of the component `1` of `Q`. -/
def qRow1_137 : ℕ :=
  nat_literal_priv% (qBlock1_13.getNat 7)

/-- Row `138` of the component `1` of `Q`. -/
def qRow1_138 : ℕ :=
  nat_literal_priv% (qBlock1_13.getNat 8)

/-- Row `139` of the component `1` of `Q`. -/
def qRow1_139 : ℕ :=
  nat_literal_priv% (qBlock1_13.getNat 9)

/-- Row `140` of the component `1` of `Q`. -/
def qRow1_140 : ℕ :=
  nat_literal_priv% (qBlock1_14.getNat 0)

/-- Row `141` of the component `1` of `Q`. -/
def qRow1_141 : ℕ :=
  nat_literal_priv% (qBlock1_14.getNat 1)

/-- Row `142` of the component `1` of `Q`. -/
def qRow1_142 : ℕ :=
  nat_literal_priv% (qBlock1_14.getNat 2)

/-- Row `143` of the component `1` of `Q`. -/
def qRow1_143 : ℕ :=
  nat_literal_priv% (qBlock1_14.getNat 3)

/-- Row `144` of the component `1` of `Q`. -/
def qRow1_144 : ℕ :=
  nat_literal_priv% (qBlock1_14.getNat 4)

/-- Row `145` of the component `1` of `Q`. -/
def qRow1_145 : ℕ :=
  nat_literal_priv% (qBlock1_14.getNat 5)

/-- Row `146` of the component `1` of `Q`. -/
def qRow1_146 : ℕ :=
  nat_literal_priv% (qBlock1_14.getNat 6)

/-- Row `147` of the component `1` of `Q`. -/
def qRow1_147 : ℕ :=
  nat_literal_priv% (qBlock1_14.getNat 7)

/-- Row `148` of the component `1` of `Q`. -/
def qRow1_148 : ℕ :=
  nat_literal_priv% (qBlock1_14.getNat 8)

/-- Row `149` of the component `1` of `Q`. -/
def qRow1_149 : ℕ :=
  nat_literal_priv% (qBlock1_14.getNat 9)

/-- Row `150` of the component `1` of `Q`. -/
def qRow1_150 : ℕ :=
  nat_literal_priv% (qBlock1_15.getNat 0)

/-- Row `151` of the component `1` of `Q`. -/
def qRow1_151 : ℕ :=
  nat_literal_priv% (qBlock1_15.getNat 1)

/-- Row `152` of the component `1` of `Q`. -/
def qRow1_152 : ℕ :=
  nat_literal_priv% (qBlock1_15.getNat 2)

/-- Row `153` of the component `1` of `Q`. -/
def qRow1_153 : ℕ :=
  nat_literal_priv% (qBlock1_15.getNat 3)

/-- Row `154` of the component `1` of `Q`. -/
def qRow1_154 : ℕ :=
  nat_literal_priv% (qBlock1_15.getNat 4)

/-- Row `155` of the component `1` of `Q`. -/
def qRow1_155 : ℕ :=
  nat_literal_priv% (qBlock1_15.getNat 5)

/-- Row `156` of the component `1` of `Q`. -/
def qRow1_156 : ℕ :=
  nat_literal_priv% (qBlock1_15.getNat 6)

/-- Row `157` of the component `1` of `Q`. -/
def qRow1_157 : ℕ :=
  nat_literal_priv% (qBlock1_15.getNat 7)

/-- Row `158` of the component `1` of `Q`. -/
def qRow1_158 : ℕ :=
  nat_literal_priv% (qBlock1_15.getNat 8)

/-- Row `159` of the component `1` of `Q`. -/
def qRow1_159 : ℕ :=
  nat_literal_priv% (qBlock1_15.getNat 9)

end NavierStokes.Nonuniqueness.Shifted.Upper

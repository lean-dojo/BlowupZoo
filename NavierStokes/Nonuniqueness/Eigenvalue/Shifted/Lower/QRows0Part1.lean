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
# The table `Q` of the lower family, component 0, rows 80 to 159

The component `0` of the tables `Q` subtracted from the residuals of the shifted fields of the lower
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

/-- The rows `80` to `89` of the component `0` of `Q`. -/
def qBlock0_8 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c0-08.hex")

/-- The rows `90` to `99` of the component `0` of `Q`. -/
def qBlock0_9 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c0-09.hex")

/-- The rows `100` to `109` of the component `0` of `Q`. -/
def qBlock0_10 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c0-10.hex")

/-- The rows `110` to `119` of the component `0` of `Q`. -/
def qBlock0_11 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c0-11.hex")

/-- The rows `120` to `129` of the component `0` of `Q`. -/
def qBlock0_12 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c0-12.hex")

/-- The rows `130` to `139` of the component `0` of `Q`. -/
def qBlock0_13 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c0-13.hex")

/-- The rows `140` to `149` of the component `0` of `Q`. -/
def qBlock0_14 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c0-14.hex")

/-- The rows `150` to `159` of the component `0` of `Q`. -/
def qBlock0_15 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-lower/c0-15.hex")

/-- Row `80` of the component `0` of `Q`. -/
def qRow0_80 : ℕ :=
  nat_literal_priv% (qBlock0_8.getNat 0)

/-- Row `81` of the component `0` of `Q`. -/
def qRow0_81 : ℕ :=
  nat_literal_priv% (qBlock0_8.getNat 1)

/-- Row `82` of the component `0` of `Q`. -/
def qRow0_82 : ℕ :=
  nat_literal_priv% (qBlock0_8.getNat 2)

/-- Row `83` of the component `0` of `Q`. -/
def qRow0_83 : ℕ :=
  nat_literal_priv% (qBlock0_8.getNat 3)

/-- Row `84` of the component `0` of `Q`. -/
def qRow0_84 : ℕ :=
  nat_literal_priv% (qBlock0_8.getNat 4)

/-- Row `85` of the component `0` of `Q`. -/
def qRow0_85 : ℕ :=
  nat_literal_priv% (qBlock0_8.getNat 5)

/-- Row `86` of the component `0` of `Q`. -/
def qRow0_86 : ℕ :=
  nat_literal_priv% (qBlock0_8.getNat 6)

/-- Row `87` of the component `0` of `Q`. -/
def qRow0_87 : ℕ :=
  nat_literal_priv% (qBlock0_8.getNat 7)

/-- Row `88` of the component `0` of `Q`. -/
def qRow0_88 : ℕ :=
  nat_literal_priv% (qBlock0_8.getNat 8)

/-- Row `89` of the component `0` of `Q`. -/
def qRow0_89 : ℕ :=
  nat_literal_priv% (qBlock0_8.getNat 9)

/-- Row `90` of the component `0` of `Q`. -/
def qRow0_90 : ℕ :=
  nat_literal_priv% (qBlock0_9.getNat 0)

/-- Row `91` of the component `0` of `Q`. -/
def qRow0_91 : ℕ :=
  nat_literal_priv% (qBlock0_9.getNat 1)

/-- Row `92` of the component `0` of `Q`. -/
def qRow0_92 : ℕ :=
  nat_literal_priv% (qBlock0_9.getNat 2)

/-- Row `93` of the component `0` of `Q`. -/
def qRow0_93 : ℕ :=
  nat_literal_priv% (qBlock0_9.getNat 3)

/-- Row `94` of the component `0` of `Q`. -/
def qRow0_94 : ℕ :=
  nat_literal_priv% (qBlock0_9.getNat 4)

/-- Row `95` of the component `0` of `Q`. -/
def qRow0_95 : ℕ :=
  nat_literal_priv% (qBlock0_9.getNat 5)

/-- Row `96` of the component `0` of `Q`. -/
def qRow0_96 : ℕ :=
  nat_literal_priv% (qBlock0_9.getNat 6)

/-- Row `97` of the component `0` of `Q`. -/
def qRow0_97 : ℕ :=
  nat_literal_priv% (qBlock0_9.getNat 7)

/-- Row `98` of the component `0` of `Q`. -/
def qRow0_98 : ℕ :=
  nat_literal_priv% (qBlock0_9.getNat 8)

/-- Row `99` of the component `0` of `Q`. -/
def qRow0_99 : ℕ :=
  nat_literal_priv% (qBlock0_9.getNat 9)

/-- Row `100` of the component `0` of `Q`. -/
def qRow0_100 : ℕ :=
  nat_literal_priv% (qBlock0_10.getNat 0)

/-- Row `101` of the component `0` of `Q`. -/
def qRow0_101 : ℕ :=
  nat_literal_priv% (qBlock0_10.getNat 1)

/-- Row `102` of the component `0` of `Q`. -/
def qRow0_102 : ℕ :=
  nat_literal_priv% (qBlock0_10.getNat 2)

/-- Row `103` of the component `0` of `Q`. -/
def qRow0_103 : ℕ :=
  nat_literal_priv% (qBlock0_10.getNat 3)

/-- Row `104` of the component `0` of `Q`. -/
def qRow0_104 : ℕ :=
  nat_literal_priv% (qBlock0_10.getNat 4)

/-- Row `105` of the component `0` of `Q`. -/
def qRow0_105 : ℕ :=
  nat_literal_priv% (qBlock0_10.getNat 5)

/-- Row `106` of the component `0` of `Q`. -/
def qRow0_106 : ℕ :=
  nat_literal_priv% (qBlock0_10.getNat 6)

/-- Row `107` of the component `0` of `Q`. -/
def qRow0_107 : ℕ :=
  nat_literal_priv% (qBlock0_10.getNat 7)

/-- Row `108` of the component `0` of `Q`. -/
def qRow0_108 : ℕ :=
  nat_literal_priv% (qBlock0_10.getNat 8)

/-- Row `109` of the component `0` of `Q`. -/
def qRow0_109 : ℕ :=
  nat_literal_priv% (qBlock0_10.getNat 9)

/-- Row `110` of the component `0` of `Q`. -/
def qRow0_110 : ℕ :=
  nat_literal_priv% (qBlock0_11.getNat 0)

/-- Row `111` of the component `0` of `Q`. -/
def qRow0_111 : ℕ :=
  nat_literal_priv% (qBlock0_11.getNat 1)

/-- Row `112` of the component `0` of `Q`. -/
def qRow0_112 : ℕ :=
  nat_literal_priv% (qBlock0_11.getNat 2)

/-- Row `113` of the component `0` of `Q`. -/
def qRow0_113 : ℕ :=
  nat_literal_priv% (qBlock0_11.getNat 3)

/-- Row `114` of the component `0` of `Q`. -/
def qRow0_114 : ℕ :=
  nat_literal_priv% (qBlock0_11.getNat 4)

/-- Row `115` of the component `0` of `Q`. -/
def qRow0_115 : ℕ :=
  nat_literal_priv% (qBlock0_11.getNat 5)

/-- Row `116` of the component `0` of `Q`. -/
def qRow0_116 : ℕ :=
  nat_literal_priv% (qBlock0_11.getNat 6)

/-- Row `117` of the component `0` of `Q`. -/
def qRow0_117 : ℕ :=
  nat_literal_priv% (qBlock0_11.getNat 7)

/-- Row `118` of the component `0` of `Q`. -/
def qRow0_118 : ℕ :=
  nat_literal_priv% (qBlock0_11.getNat 8)

/-- Row `119` of the component `0` of `Q`. -/
def qRow0_119 : ℕ :=
  nat_literal_priv% (qBlock0_11.getNat 9)

/-- Row `120` of the component `0` of `Q`. -/
def qRow0_120 : ℕ :=
  nat_literal_priv% (qBlock0_12.getNat 0)

/-- Row `121` of the component `0` of `Q`. -/
def qRow0_121 : ℕ :=
  nat_literal_priv% (qBlock0_12.getNat 1)

/-- Row `122` of the component `0` of `Q`. -/
def qRow0_122 : ℕ :=
  nat_literal_priv% (qBlock0_12.getNat 2)

/-- Row `123` of the component `0` of `Q`. -/
def qRow0_123 : ℕ :=
  nat_literal_priv% (qBlock0_12.getNat 3)

/-- Row `124` of the component `0` of `Q`. -/
def qRow0_124 : ℕ :=
  nat_literal_priv% (qBlock0_12.getNat 4)

/-- Row `125` of the component `0` of `Q`. -/
def qRow0_125 : ℕ :=
  nat_literal_priv% (qBlock0_12.getNat 5)

/-- Row `126` of the component `0` of `Q`. -/
def qRow0_126 : ℕ :=
  nat_literal_priv% (qBlock0_12.getNat 6)

/-- Row `127` of the component `0` of `Q`. -/
def qRow0_127 : ℕ :=
  nat_literal_priv% (qBlock0_12.getNat 7)

/-- Row `128` of the component `0` of `Q`. -/
def qRow0_128 : ℕ :=
  nat_literal_priv% (qBlock0_12.getNat 8)

/-- Row `129` of the component `0` of `Q`. -/
def qRow0_129 : ℕ :=
  nat_literal_priv% (qBlock0_12.getNat 9)

/-- Row `130` of the component `0` of `Q`. -/
def qRow0_130 : ℕ :=
  nat_literal_priv% (qBlock0_13.getNat 0)

/-- Row `131` of the component `0` of `Q`. -/
def qRow0_131 : ℕ :=
  nat_literal_priv% (qBlock0_13.getNat 1)

/-- Row `132` of the component `0` of `Q`. -/
def qRow0_132 : ℕ :=
  nat_literal_priv% (qBlock0_13.getNat 2)

/-- Row `133` of the component `0` of `Q`. -/
def qRow0_133 : ℕ :=
  nat_literal_priv% (qBlock0_13.getNat 3)

/-- Row `134` of the component `0` of `Q`. -/
def qRow0_134 : ℕ :=
  nat_literal_priv% (qBlock0_13.getNat 4)

/-- Row `135` of the component `0` of `Q`. -/
def qRow0_135 : ℕ :=
  nat_literal_priv% (qBlock0_13.getNat 5)

/-- Row `136` of the component `0` of `Q`. -/
def qRow0_136 : ℕ :=
  nat_literal_priv% (qBlock0_13.getNat 6)

/-- Row `137` of the component `0` of `Q`. -/
def qRow0_137 : ℕ :=
  nat_literal_priv% (qBlock0_13.getNat 7)

/-- Row `138` of the component `0` of `Q`. -/
def qRow0_138 : ℕ :=
  nat_literal_priv% (qBlock0_13.getNat 8)

/-- Row `139` of the component `0` of `Q`. -/
def qRow0_139 : ℕ :=
  nat_literal_priv% (qBlock0_13.getNat 9)

/-- Row `140` of the component `0` of `Q`. -/
def qRow0_140 : ℕ :=
  nat_literal_priv% (qBlock0_14.getNat 0)

/-- Row `141` of the component `0` of `Q`. -/
def qRow0_141 : ℕ :=
  nat_literal_priv% (qBlock0_14.getNat 1)

/-- Row `142` of the component `0` of `Q`. -/
def qRow0_142 : ℕ :=
  nat_literal_priv% (qBlock0_14.getNat 2)

/-- Row `143` of the component `0` of `Q`. -/
def qRow0_143 : ℕ :=
  nat_literal_priv% (qBlock0_14.getNat 3)

/-- Row `144` of the component `0` of `Q`. -/
def qRow0_144 : ℕ :=
  nat_literal_priv% (qBlock0_14.getNat 4)

/-- Row `145` of the component `0` of `Q`. -/
def qRow0_145 : ℕ :=
  nat_literal_priv% (qBlock0_14.getNat 5)

/-- Row `146` of the component `0` of `Q`. -/
def qRow0_146 : ℕ :=
  nat_literal_priv% (qBlock0_14.getNat 6)

/-- Row `147` of the component `0` of `Q`. -/
def qRow0_147 : ℕ :=
  nat_literal_priv% (qBlock0_14.getNat 7)

/-- Row `148` of the component `0` of `Q`. -/
def qRow0_148 : ℕ :=
  nat_literal_priv% (qBlock0_14.getNat 8)

/-- Row `149` of the component `0` of `Q`. -/
def qRow0_149 : ℕ :=
  nat_literal_priv% (qBlock0_14.getNat 9)

/-- Row `150` of the component `0` of `Q`. -/
def qRow0_150 : ℕ :=
  nat_literal_priv% (qBlock0_15.getNat 0)

/-- Row `151` of the component `0` of `Q`. -/
def qRow0_151 : ℕ :=
  nat_literal_priv% (qBlock0_15.getNat 1)

/-- Row `152` of the component `0` of `Q`. -/
def qRow0_152 : ℕ :=
  nat_literal_priv% (qBlock0_15.getNat 2)

/-- Row `153` of the component `0` of `Q`. -/
def qRow0_153 : ℕ :=
  nat_literal_priv% (qBlock0_15.getNat 3)

/-- Row `154` of the component `0` of `Q`. -/
def qRow0_154 : ℕ :=
  nat_literal_priv% (qBlock0_15.getNat 4)

/-- Row `155` of the component `0` of `Q`. -/
def qRow0_155 : ℕ :=
  nat_literal_priv% (qBlock0_15.getNat 5)

/-- Row `156` of the component `0` of `Q`. -/
def qRow0_156 : ℕ :=
  nat_literal_priv% (qBlock0_15.getNat 6)

/-- Row `157` of the component `0` of `Q`. -/
def qRow0_157 : ℕ :=
  nat_literal_priv% (qBlock0_15.getNat 7)

/-- Row `158` of the component `0` of `Q`. -/
def qRow0_158 : ℕ :=
  nat_literal_priv% (qBlock0_15.getNat 8)

/-- Row `159` of the component `0` of `Q`. -/
def qRow0_159 : ℕ :=
  nat_literal_priv% (qBlock0_15.getNat 9)

end NavierStokes.Nonuniqueness.Shifted.Lower

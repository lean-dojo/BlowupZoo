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
# The table `Q` of the upper family, component 2, rows 0 to 79

The component `2` of the tables `Q` subtracted from the residuals of the shifted fields of the upper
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

/-- The rows `0` to `9` of the component `2` of `Q`. -/
def qBlock2_0 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c2-00.hex")

/-- The rows `10` to `19` of the component `2` of `Q`. -/
def qBlock2_1 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c2-01.hex")

/-- The rows `20` to `29` of the component `2` of `Q`. -/
def qBlock2_2 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c2-02.hex")

/-- The rows `30` to `39` of the component `2` of `Q`. -/
def qBlock2_3 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c2-03.hex")

/-- The rows `40` to `49` of the component `2` of `Q`. -/
def qBlock2_4 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c2-04.hex")

/-- The rows `50` to `59` of the component `2` of `Q`. -/
def qBlock2_5 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c2-05.hex")

/-- The rows `60` to `69` of the component `2` of `Q`. -/
def qBlock2_6 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c2-06.hex")

/-- The rows `70` to `79` of the component `2` of `Q`. -/
def qBlock2_7 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c2-07.hex")

/-- Row `0` of the component `2` of `Q`. -/
def qRow2_0 : ℕ :=
  nat_literal_priv% (qBlock2_0.getNat 0)

/-- Row `1` of the component `2` of `Q`. -/
def qRow2_1 : ℕ :=
  nat_literal_priv% (qBlock2_0.getNat 1)

/-- Row `2` of the component `2` of `Q`. -/
def qRow2_2 : ℕ :=
  nat_literal_priv% (qBlock2_0.getNat 2)

/-- Row `3` of the component `2` of `Q`. -/
def qRow2_3 : ℕ :=
  nat_literal_priv% (qBlock2_0.getNat 3)

/-- Row `4` of the component `2` of `Q`. -/
def qRow2_4 : ℕ :=
  nat_literal_priv% (qBlock2_0.getNat 4)

/-- Row `5` of the component `2` of `Q`. -/
def qRow2_5 : ℕ :=
  nat_literal_priv% (qBlock2_0.getNat 5)

/-- Row `6` of the component `2` of `Q`. -/
def qRow2_6 : ℕ :=
  nat_literal_priv% (qBlock2_0.getNat 6)

/-- Row `7` of the component `2` of `Q`. -/
def qRow2_7 : ℕ :=
  nat_literal_priv% (qBlock2_0.getNat 7)

/-- Row `8` of the component `2` of `Q`. -/
def qRow2_8 : ℕ :=
  nat_literal_priv% (qBlock2_0.getNat 8)

/-- Row `9` of the component `2` of `Q`. -/
def qRow2_9 : ℕ :=
  nat_literal_priv% (qBlock2_0.getNat 9)

/-- Row `10` of the component `2` of `Q`. -/
def qRow2_10 : ℕ :=
  nat_literal_priv% (qBlock2_1.getNat 0)

/-- Row `11` of the component `2` of `Q`. -/
def qRow2_11 : ℕ :=
  nat_literal_priv% (qBlock2_1.getNat 1)

/-- Row `12` of the component `2` of `Q`. -/
def qRow2_12 : ℕ :=
  nat_literal_priv% (qBlock2_1.getNat 2)

/-- Row `13` of the component `2` of `Q`. -/
def qRow2_13 : ℕ :=
  nat_literal_priv% (qBlock2_1.getNat 3)

/-- Row `14` of the component `2` of `Q`. -/
def qRow2_14 : ℕ :=
  nat_literal_priv% (qBlock2_1.getNat 4)

/-- Row `15` of the component `2` of `Q`. -/
def qRow2_15 : ℕ :=
  nat_literal_priv% (qBlock2_1.getNat 5)

/-- Row `16` of the component `2` of `Q`. -/
def qRow2_16 : ℕ :=
  nat_literal_priv% (qBlock2_1.getNat 6)

/-- Row `17` of the component `2` of `Q`. -/
def qRow2_17 : ℕ :=
  nat_literal_priv% (qBlock2_1.getNat 7)

/-- Row `18` of the component `2` of `Q`. -/
def qRow2_18 : ℕ :=
  nat_literal_priv% (qBlock2_1.getNat 8)

/-- Row `19` of the component `2` of `Q`. -/
def qRow2_19 : ℕ :=
  nat_literal_priv% (qBlock2_1.getNat 9)

/-- Row `20` of the component `2` of `Q`. -/
def qRow2_20 : ℕ :=
  nat_literal_priv% (qBlock2_2.getNat 0)

/-- Row `21` of the component `2` of `Q`. -/
def qRow2_21 : ℕ :=
  nat_literal_priv% (qBlock2_2.getNat 1)

/-- Row `22` of the component `2` of `Q`. -/
def qRow2_22 : ℕ :=
  nat_literal_priv% (qBlock2_2.getNat 2)

/-- Row `23` of the component `2` of `Q`. -/
def qRow2_23 : ℕ :=
  nat_literal_priv% (qBlock2_2.getNat 3)

/-- Row `24` of the component `2` of `Q`. -/
def qRow2_24 : ℕ :=
  nat_literal_priv% (qBlock2_2.getNat 4)

/-- Row `25` of the component `2` of `Q`. -/
def qRow2_25 : ℕ :=
  nat_literal_priv% (qBlock2_2.getNat 5)

/-- Row `26` of the component `2` of `Q`. -/
def qRow2_26 : ℕ :=
  nat_literal_priv% (qBlock2_2.getNat 6)

/-- Row `27` of the component `2` of `Q`. -/
def qRow2_27 : ℕ :=
  nat_literal_priv% (qBlock2_2.getNat 7)

/-- Row `28` of the component `2` of `Q`. -/
def qRow2_28 : ℕ :=
  nat_literal_priv% (qBlock2_2.getNat 8)

/-- Row `29` of the component `2` of `Q`. -/
def qRow2_29 : ℕ :=
  nat_literal_priv% (qBlock2_2.getNat 9)

/-- Row `30` of the component `2` of `Q`. -/
def qRow2_30 : ℕ :=
  nat_literal_priv% (qBlock2_3.getNat 0)

/-- Row `31` of the component `2` of `Q`. -/
def qRow2_31 : ℕ :=
  nat_literal_priv% (qBlock2_3.getNat 1)

/-- Row `32` of the component `2` of `Q`. -/
def qRow2_32 : ℕ :=
  nat_literal_priv% (qBlock2_3.getNat 2)

/-- Row `33` of the component `2` of `Q`. -/
def qRow2_33 : ℕ :=
  nat_literal_priv% (qBlock2_3.getNat 3)

/-- Row `34` of the component `2` of `Q`. -/
def qRow2_34 : ℕ :=
  nat_literal_priv% (qBlock2_3.getNat 4)

/-- Row `35` of the component `2` of `Q`. -/
def qRow2_35 : ℕ :=
  nat_literal_priv% (qBlock2_3.getNat 5)

/-- Row `36` of the component `2` of `Q`. -/
def qRow2_36 : ℕ :=
  nat_literal_priv% (qBlock2_3.getNat 6)

/-- Row `37` of the component `2` of `Q`. -/
def qRow2_37 : ℕ :=
  nat_literal_priv% (qBlock2_3.getNat 7)

/-- Row `38` of the component `2` of `Q`. -/
def qRow2_38 : ℕ :=
  nat_literal_priv% (qBlock2_3.getNat 8)

/-- Row `39` of the component `2` of `Q`. -/
def qRow2_39 : ℕ :=
  nat_literal_priv% (qBlock2_3.getNat 9)

/-- Row `40` of the component `2` of `Q`. -/
def qRow2_40 : ℕ :=
  nat_literal_priv% (qBlock2_4.getNat 0)

/-- Row `41` of the component `2` of `Q`. -/
def qRow2_41 : ℕ :=
  nat_literal_priv% (qBlock2_4.getNat 1)

/-- Row `42` of the component `2` of `Q`. -/
def qRow2_42 : ℕ :=
  nat_literal_priv% (qBlock2_4.getNat 2)

/-- Row `43` of the component `2` of `Q`. -/
def qRow2_43 : ℕ :=
  nat_literal_priv% (qBlock2_4.getNat 3)

/-- Row `44` of the component `2` of `Q`. -/
def qRow2_44 : ℕ :=
  nat_literal_priv% (qBlock2_4.getNat 4)

/-- Row `45` of the component `2` of `Q`. -/
def qRow2_45 : ℕ :=
  nat_literal_priv% (qBlock2_4.getNat 5)

/-- Row `46` of the component `2` of `Q`. -/
def qRow2_46 : ℕ :=
  nat_literal_priv% (qBlock2_4.getNat 6)

/-- Row `47` of the component `2` of `Q`. -/
def qRow2_47 : ℕ :=
  nat_literal_priv% (qBlock2_4.getNat 7)

/-- Row `48` of the component `2` of `Q`. -/
def qRow2_48 : ℕ :=
  nat_literal_priv% (qBlock2_4.getNat 8)

/-- Row `49` of the component `2` of `Q`. -/
def qRow2_49 : ℕ :=
  nat_literal_priv% (qBlock2_4.getNat 9)

/-- Row `50` of the component `2` of `Q`. -/
def qRow2_50 : ℕ :=
  nat_literal_priv% (qBlock2_5.getNat 0)

/-- Row `51` of the component `2` of `Q`. -/
def qRow2_51 : ℕ :=
  nat_literal_priv% (qBlock2_5.getNat 1)

/-- Row `52` of the component `2` of `Q`. -/
def qRow2_52 : ℕ :=
  nat_literal_priv% (qBlock2_5.getNat 2)

/-- Row `53` of the component `2` of `Q`. -/
def qRow2_53 : ℕ :=
  nat_literal_priv% (qBlock2_5.getNat 3)

/-- Row `54` of the component `2` of `Q`. -/
def qRow2_54 : ℕ :=
  nat_literal_priv% (qBlock2_5.getNat 4)

/-- Row `55` of the component `2` of `Q`. -/
def qRow2_55 : ℕ :=
  nat_literal_priv% (qBlock2_5.getNat 5)

/-- Row `56` of the component `2` of `Q`. -/
def qRow2_56 : ℕ :=
  nat_literal_priv% (qBlock2_5.getNat 6)

/-- Row `57` of the component `2` of `Q`. -/
def qRow2_57 : ℕ :=
  nat_literal_priv% (qBlock2_5.getNat 7)

/-- Row `58` of the component `2` of `Q`. -/
def qRow2_58 : ℕ :=
  nat_literal_priv% (qBlock2_5.getNat 8)

/-- Row `59` of the component `2` of `Q`. -/
def qRow2_59 : ℕ :=
  nat_literal_priv% (qBlock2_5.getNat 9)

/-- Row `60` of the component `2` of `Q`. -/
def qRow2_60 : ℕ :=
  nat_literal_priv% (qBlock2_6.getNat 0)

/-- Row `61` of the component `2` of `Q`. -/
def qRow2_61 : ℕ :=
  nat_literal_priv% (qBlock2_6.getNat 1)

/-- Row `62` of the component `2` of `Q`. -/
def qRow2_62 : ℕ :=
  nat_literal_priv% (qBlock2_6.getNat 2)

/-- Row `63` of the component `2` of `Q`. -/
def qRow2_63 : ℕ :=
  nat_literal_priv% (qBlock2_6.getNat 3)

/-- Row `64` of the component `2` of `Q`. -/
def qRow2_64 : ℕ :=
  nat_literal_priv% (qBlock2_6.getNat 4)

/-- Row `65` of the component `2` of `Q`. -/
def qRow2_65 : ℕ :=
  nat_literal_priv% (qBlock2_6.getNat 5)

/-- Row `66` of the component `2` of `Q`. -/
def qRow2_66 : ℕ :=
  nat_literal_priv% (qBlock2_6.getNat 6)

/-- Row `67` of the component `2` of `Q`. -/
def qRow2_67 : ℕ :=
  nat_literal_priv% (qBlock2_6.getNat 7)

/-- Row `68` of the component `2` of `Q`. -/
def qRow2_68 : ℕ :=
  nat_literal_priv% (qBlock2_6.getNat 8)

/-- Row `69` of the component `2` of `Q`. -/
def qRow2_69 : ℕ :=
  nat_literal_priv% (qBlock2_6.getNat 9)

/-- Row `70` of the component `2` of `Q`. -/
def qRow2_70 : ℕ :=
  nat_literal_priv% (qBlock2_7.getNat 0)

/-- Row `71` of the component `2` of `Q`. -/
def qRow2_71 : ℕ :=
  nat_literal_priv% (qBlock2_7.getNat 1)

/-- Row `72` of the component `2` of `Q`. -/
def qRow2_72 : ℕ :=
  nat_literal_priv% (qBlock2_7.getNat 2)

/-- Row `73` of the component `2` of `Q`. -/
def qRow2_73 : ℕ :=
  nat_literal_priv% (qBlock2_7.getNat 3)

/-- Row `74` of the component `2` of `Q`. -/
def qRow2_74 : ℕ :=
  nat_literal_priv% (qBlock2_7.getNat 4)

/-- Row `75` of the component `2` of `Q`. -/
def qRow2_75 : ℕ :=
  nat_literal_priv% (qBlock2_7.getNat 5)

/-- Row `76` of the component `2` of `Q`. -/
def qRow2_76 : ℕ :=
  nat_literal_priv% (qBlock2_7.getNat 6)

/-- Row `77` of the component `2` of `Q`. -/
def qRow2_77 : ℕ :=
  nat_literal_priv% (qBlock2_7.getNat 7)

/-- Row `78` of the component `2` of `Q`. -/
def qRow2_78 : ℕ :=
  nat_literal_priv% (qBlock2_7.getNat 8)

/-- Row `79` of the component `2` of `Q`. -/
def qRow2_79 : ℕ :=
  nat_literal_priv% (qBlock2_7.getNat 9)

end NavierStokes.Nonuniqueness.Shifted.Upper

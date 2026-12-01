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
# The table `Q` of the upper family, component 0, rows 0 to 79

The component `0` of the tables `Q` subtracted from the residuals of the shifted fields of the upper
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

/-- The rows `0` to `9` of the component `0` of `Q`. -/
def qBlock0_0 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c0-00.hex")

/-- The rows `10` to `19` of the component `0` of `Q`. -/
def qBlock0_1 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c0-01.hex")

/-- The rows `20` to `29` of the component `0` of `Q`. -/
def qBlock0_2 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c0-02.hex")

/-- The rows `30` to `39` of the component `0` of `Q`. -/
def qBlock0_3 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c0-03.hex")

/-- The rows `40` to `49` of the component `0` of `Q`. -/
def qBlock0_4 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c0-04.hex")

/-- The rows `50` to `59` of the component `0` of `Q`. -/
def qBlock0_5 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c0-05.hex")

/-- The rows `60` to `69` of the component `0` of `Q`. -/
def qBlock0_6 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c0-06.hex")

/-- The rows `70` to `79` of the component `0` of `Q`. -/
def qBlock0_7 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../../Computation/Determinant/Data/residual-p-upper/c0-07.hex")

/-- Row `0` of the component `0` of `Q`. -/
def qRow0_0 : ℕ :=
  nat_literal_priv% (qBlock0_0.getNat 0)

/-- Row `1` of the component `0` of `Q`. -/
def qRow0_1 : ℕ :=
  nat_literal_priv% (qBlock0_0.getNat 1)

/-- Row `2` of the component `0` of `Q`. -/
def qRow0_2 : ℕ :=
  nat_literal_priv% (qBlock0_0.getNat 2)

/-- Row `3` of the component `0` of `Q`. -/
def qRow0_3 : ℕ :=
  nat_literal_priv% (qBlock0_0.getNat 3)

/-- Row `4` of the component `0` of `Q`. -/
def qRow0_4 : ℕ :=
  nat_literal_priv% (qBlock0_0.getNat 4)

/-- Row `5` of the component `0` of `Q`. -/
def qRow0_5 : ℕ :=
  nat_literal_priv% (qBlock0_0.getNat 5)

/-- Row `6` of the component `0` of `Q`. -/
def qRow0_6 : ℕ :=
  nat_literal_priv% (qBlock0_0.getNat 6)

/-- Row `7` of the component `0` of `Q`. -/
def qRow0_7 : ℕ :=
  nat_literal_priv% (qBlock0_0.getNat 7)

/-- Row `8` of the component `0` of `Q`. -/
def qRow0_8 : ℕ :=
  nat_literal_priv% (qBlock0_0.getNat 8)

/-- Row `9` of the component `0` of `Q`. -/
def qRow0_9 : ℕ :=
  nat_literal_priv% (qBlock0_0.getNat 9)

/-- Row `10` of the component `0` of `Q`. -/
def qRow0_10 : ℕ :=
  nat_literal_priv% (qBlock0_1.getNat 0)

/-- Row `11` of the component `0` of `Q`. -/
def qRow0_11 : ℕ :=
  nat_literal_priv% (qBlock0_1.getNat 1)

/-- Row `12` of the component `0` of `Q`. -/
def qRow0_12 : ℕ :=
  nat_literal_priv% (qBlock0_1.getNat 2)

/-- Row `13` of the component `0` of `Q`. -/
def qRow0_13 : ℕ :=
  nat_literal_priv% (qBlock0_1.getNat 3)

/-- Row `14` of the component `0` of `Q`. -/
def qRow0_14 : ℕ :=
  nat_literal_priv% (qBlock0_1.getNat 4)

/-- Row `15` of the component `0` of `Q`. -/
def qRow0_15 : ℕ :=
  nat_literal_priv% (qBlock0_1.getNat 5)

/-- Row `16` of the component `0` of `Q`. -/
def qRow0_16 : ℕ :=
  nat_literal_priv% (qBlock0_1.getNat 6)

/-- Row `17` of the component `0` of `Q`. -/
def qRow0_17 : ℕ :=
  nat_literal_priv% (qBlock0_1.getNat 7)

/-- Row `18` of the component `0` of `Q`. -/
def qRow0_18 : ℕ :=
  nat_literal_priv% (qBlock0_1.getNat 8)

/-- Row `19` of the component `0` of `Q`. -/
def qRow0_19 : ℕ :=
  nat_literal_priv% (qBlock0_1.getNat 9)

/-- Row `20` of the component `0` of `Q`. -/
def qRow0_20 : ℕ :=
  nat_literal_priv% (qBlock0_2.getNat 0)

/-- Row `21` of the component `0` of `Q`. -/
def qRow0_21 : ℕ :=
  nat_literal_priv% (qBlock0_2.getNat 1)

/-- Row `22` of the component `0` of `Q`. -/
def qRow0_22 : ℕ :=
  nat_literal_priv% (qBlock0_2.getNat 2)

/-- Row `23` of the component `0` of `Q`. -/
def qRow0_23 : ℕ :=
  nat_literal_priv% (qBlock0_2.getNat 3)

/-- Row `24` of the component `0` of `Q`. -/
def qRow0_24 : ℕ :=
  nat_literal_priv% (qBlock0_2.getNat 4)

/-- Row `25` of the component `0` of `Q`. -/
def qRow0_25 : ℕ :=
  nat_literal_priv% (qBlock0_2.getNat 5)

/-- Row `26` of the component `0` of `Q`. -/
def qRow0_26 : ℕ :=
  nat_literal_priv% (qBlock0_2.getNat 6)

/-- Row `27` of the component `0` of `Q`. -/
def qRow0_27 : ℕ :=
  nat_literal_priv% (qBlock0_2.getNat 7)

/-- Row `28` of the component `0` of `Q`. -/
def qRow0_28 : ℕ :=
  nat_literal_priv% (qBlock0_2.getNat 8)

/-- Row `29` of the component `0` of `Q`. -/
def qRow0_29 : ℕ :=
  nat_literal_priv% (qBlock0_2.getNat 9)

/-- Row `30` of the component `0` of `Q`. -/
def qRow0_30 : ℕ :=
  nat_literal_priv% (qBlock0_3.getNat 0)

/-- Row `31` of the component `0` of `Q`. -/
def qRow0_31 : ℕ :=
  nat_literal_priv% (qBlock0_3.getNat 1)

/-- Row `32` of the component `0` of `Q`. -/
def qRow0_32 : ℕ :=
  nat_literal_priv% (qBlock0_3.getNat 2)

/-- Row `33` of the component `0` of `Q`. -/
def qRow0_33 : ℕ :=
  nat_literal_priv% (qBlock0_3.getNat 3)

/-- Row `34` of the component `0` of `Q`. -/
def qRow0_34 : ℕ :=
  nat_literal_priv% (qBlock0_3.getNat 4)

/-- Row `35` of the component `0` of `Q`. -/
def qRow0_35 : ℕ :=
  nat_literal_priv% (qBlock0_3.getNat 5)

/-- Row `36` of the component `0` of `Q`. -/
def qRow0_36 : ℕ :=
  nat_literal_priv% (qBlock0_3.getNat 6)

/-- Row `37` of the component `0` of `Q`. -/
def qRow0_37 : ℕ :=
  nat_literal_priv% (qBlock0_3.getNat 7)

/-- Row `38` of the component `0` of `Q`. -/
def qRow0_38 : ℕ :=
  nat_literal_priv% (qBlock0_3.getNat 8)

/-- Row `39` of the component `0` of `Q`. -/
def qRow0_39 : ℕ :=
  nat_literal_priv% (qBlock0_3.getNat 9)

/-- Row `40` of the component `0` of `Q`. -/
def qRow0_40 : ℕ :=
  nat_literal_priv% (qBlock0_4.getNat 0)

/-- Row `41` of the component `0` of `Q`. -/
def qRow0_41 : ℕ :=
  nat_literal_priv% (qBlock0_4.getNat 1)

/-- Row `42` of the component `0` of `Q`. -/
def qRow0_42 : ℕ :=
  nat_literal_priv% (qBlock0_4.getNat 2)

/-- Row `43` of the component `0` of `Q`. -/
def qRow0_43 : ℕ :=
  nat_literal_priv% (qBlock0_4.getNat 3)

/-- Row `44` of the component `0` of `Q`. -/
def qRow0_44 : ℕ :=
  nat_literal_priv% (qBlock0_4.getNat 4)

/-- Row `45` of the component `0` of `Q`. -/
def qRow0_45 : ℕ :=
  nat_literal_priv% (qBlock0_4.getNat 5)

/-- Row `46` of the component `0` of `Q`. -/
def qRow0_46 : ℕ :=
  nat_literal_priv% (qBlock0_4.getNat 6)

/-- Row `47` of the component `0` of `Q`. -/
def qRow0_47 : ℕ :=
  nat_literal_priv% (qBlock0_4.getNat 7)

/-- Row `48` of the component `0` of `Q`. -/
def qRow0_48 : ℕ :=
  nat_literal_priv% (qBlock0_4.getNat 8)

/-- Row `49` of the component `0` of `Q`. -/
def qRow0_49 : ℕ :=
  nat_literal_priv% (qBlock0_4.getNat 9)

/-- Row `50` of the component `0` of `Q`. -/
def qRow0_50 : ℕ :=
  nat_literal_priv% (qBlock0_5.getNat 0)

/-- Row `51` of the component `0` of `Q`. -/
def qRow0_51 : ℕ :=
  nat_literal_priv% (qBlock0_5.getNat 1)

/-- Row `52` of the component `0` of `Q`. -/
def qRow0_52 : ℕ :=
  nat_literal_priv% (qBlock0_5.getNat 2)

/-- Row `53` of the component `0` of `Q`. -/
def qRow0_53 : ℕ :=
  nat_literal_priv% (qBlock0_5.getNat 3)

/-- Row `54` of the component `0` of `Q`. -/
def qRow0_54 : ℕ :=
  nat_literal_priv% (qBlock0_5.getNat 4)

/-- Row `55` of the component `0` of `Q`. -/
def qRow0_55 : ℕ :=
  nat_literal_priv% (qBlock0_5.getNat 5)

/-- Row `56` of the component `0` of `Q`. -/
def qRow0_56 : ℕ :=
  nat_literal_priv% (qBlock0_5.getNat 6)

/-- Row `57` of the component `0` of `Q`. -/
def qRow0_57 : ℕ :=
  nat_literal_priv% (qBlock0_5.getNat 7)

/-- Row `58` of the component `0` of `Q`. -/
def qRow0_58 : ℕ :=
  nat_literal_priv% (qBlock0_5.getNat 8)

/-- Row `59` of the component `0` of `Q`. -/
def qRow0_59 : ℕ :=
  nat_literal_priv% (qBlock0_5.getNat 9)

/-- Row `60` of the component `0` of `Q`. -/
def qRow0_60 : ℕ :=
  nat_literal_priv% (qBlock0_6.getNat 0)

/-- Row `61` of the component `0` of `Q`. -/
def qRow0_61 : ℕ :=
  nat_literal_priv% (qBlock0_6.getNat 1)

/-- Row `62` of the component `0` of `Q`. -/
def qRow0_62 : ℕ :=
  nat_literal_priv% (qBlock0_6.getNat 2)

/-- Row `63` of the component `0` of `Q`. -/
def qRow0_63 : ℕ :=
  nat_literal_priv% (qBlock0_6.getNat 3)

/-- Row `64` of the component `0` of `Q`. -/
def qRow0_64 : ℕ :=
  nat_literal_priv% (qBlock0_6.getNat 4)

/-- Row `65` of the component `0` of `Q`. -/
def qRow0_65 : ℕ :=
  nat_literal_priv% (qBlock0_6.getNat 5)

/-- Row `66` of the component `0` of `Q`. -/
def qRow0_66 : ℕ :=
  nat_literal_priv% (qBlock0_6.getNat 6)

/-- Row `67` of the component `0` of `Q`. -/
def qRow0_67 : ℕ :=
  nat_literal_priv% (qBlock0_6.getNat 7)

/-- Row `68` of the component `0` of `Q`. -/
def qRow0_68 : ℕ :=
  nat_literal_priv% (qBlock0_6.getNat 8)

/-- Row `69` of the component `0` of `Q`. -/
def qRow0_69 : ℕ :=
  nat_literal_priv% (qBlock0_6.getNat 9)

/-- Row `70` of the component `0` of `Q`. -/
def qRow0_70 : ℕ :=
  nat_literal_priv% (qBlock0_7.getNat 0)

/-- Row `71` of the component `0` of `Q`. -/
def qRow0_71 : ℕ :=
  nat_literal_priv% (qBlock0_7.getNat 1)

/-- Row `72` of the component `0` of `Q`. -/
def qRow0_72 : ℕ :=
  nat_literal_priv% (qBlock0_7.getNat 2)

/-- Row `73` of the component `0` of `Q`. -/
def qRow0_73 : ℕ :=
  nat_literal_priv% (qBlock0_7.getNat 3)

/-- Row `74` of the component `0` of `Q`. -/
def qRow0_74 : ℕ :=
  nat_literal_priv% (qBlock0_7.getNat 4)

/-- Row `75` of the component `0` of `Q`. -/
def qRow0_75 : ℕ :=
  nat_literal_priv% (qBlock0_7.getNat 5)

/-- Row `76` of the component `0` of `Q`. -/
def qRow0_76 : ℕ :=
  nat_literal_priv% (qBlock0_7.getNat 6)

/-- Row `77` of the component `0` of `Q`. -/
def qRow0_77 : ℕ :=
  nat_literal_priv% (qBlock0_7.getNat 7)

/-- Row `78` of the component `0` of `Q`. -/
def qRow0_78 : ℕ :=
  nat_literal_priv% (qBlock0_7.getNat 8)

/-- Row `79` of the component `0` of `Q`. -/
def qRow0_79 : ℕ :=
  nat_literal_priv% (qBlock0_7.getNat 9)

end NavierStokes.Nonuniqueness.Shifted.Upper

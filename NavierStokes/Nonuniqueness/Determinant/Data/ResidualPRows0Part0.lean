/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.NatLiteralPrivate
public import CAS.Numerics.PackedLinearAlgebra

-- Private compiled producers used by nat_literal_priv% while elaborating these tables.
meta import CAS.Numerics.PackedLinearAlgebra -- shake: keep

/-!
# The subtracted table `P` of the residual kernel, component 0, rows 0 to 79

The component `0` of the table `P` subtracted from the velocity residual of the 25 stored odd
fields, the radial (odd sines in β, cos ((2l+1)θ)) part: row `m` holds the coefficients of the `β`
mode `m`, slot `150 a + l` of 128 bits for the field `a` and the angular index `l`. The rows are
read ten at a time at `2^28` from the compact files `Computation/Determinant/Data/residual-p`
(written by `Computation/Determinant/residual-p-fit.py`; any table is valid) and stored at `2^37`,
the precision of the field data, as `2^9` times the signed slots. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The rows `0` to `9` of the component `0` of `P` at `2^28`. -/
def resPBlock0_0 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-00.hex")

/-- Row `0` of the component `0` of `P` at `2^37`. -/
def resPRow0_0 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_0.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `1` of the component `0` of `P` at `2^37`. -/
def resPRow0_1 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_0.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `2` of the component `0` of `P` at `2^37`. -/
def resPRow0_2 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_0.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `3` of the component `0` of `P` at `2^37`. -/
def resPRow0_3 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_0.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `4` of the component `0` of `P` at `2^37`. -/
def resPRow0_4 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_0.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `5` of the component `0` of `P` at `2^37`. -/
def resPRow0_5 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_0.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `6` of the component `0` of `P` at `2^37`. -/
def resPRow0_6 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_0.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `7` of the component `0` of `P` at `2^37`. -/
def resPRow0_7 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_0.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `8` of the component `0` of `P` at `2^37`. -/
def resPRow0_8 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_0.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `9` of the component `0` of `P` at `2^37`. -/
def resPRow0_9 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_0.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `10` to `19` of the component `0` of `P` at `2^28`. -/
def resPBlock0_1 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-01.hex")

/-- Row `10` of the component `0` of `P` at `2^37`. -/
def resPRow0_10 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_1.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `11` of the component `0` of `P` at `2^37`. -/
def resPRow0_11 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_1.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `12` of the component `0` of `P` at `2^37`. -/
def resPRow0_12 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_1.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `13` of the component `0` of `P` at `2^37`. -/
def resPRow0_13 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_1.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `14` of the component `0` of `P` at `2^37`. -/
def resPRow0_14 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_1.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `15` of the component `0` of `P` at `2^37`. -/
def resPRow0_15 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_1.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `16` of the component `0` of `P` at `2^37`. -/
def resPRow0_16 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_1.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `17` of the component `0` of `P` at `2^37`. -/
def resPRow0_17 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_1.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `18` of the component `0` of `P` at `2^37`. -/
def resPRow0_18 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_1.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `19` of the component `0` of `P` at `2^37`. -/
def resPRow0_19 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_1.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `20` to `29` of the component `0` of `P` at `2^28`. -/
def resPBlock0_2 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-02.hex")

/-- Row `20` of the component `0` of `P` at `2^37`. -/
def resPRow0_20 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_2.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `21` of the component `0` of `P` at `2^37`. -/
def resPRow0_21 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_2.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `22` of the component `0` of `P` at `2^37`. -/
def resPRow0_22 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_2.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `23` of the component `0` of `P` at `2^37`. -/
def resPRow0_23 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_2.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `24` of the component `0` of `P` at `2^37`. -/
def resPRow0_24 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_2.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `25` of the component `0` of `P` at `2^37`. -/
def resPRow0_25 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_2.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `26` of the component `0` of `P` at `2^37`. -/
def resPRow0_26 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_2.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `27` of the component `0` of `P` at `2^37`. -/
def resPRow0_27 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_2.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `28` of the component `0` of `P` at `2^37`. -/
def resPRow0_28 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_2.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `29` of the component `0` of `P` at `2^37`. -/
def resPRow0_29 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_2.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `30` to `39` of the component `0` of `P` at `2^28`. -/
def resPBlock0_3 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-03.hex")

/-- Row `30` of the component `0` of `P` at `2^37`. -/
def resPRow0_30 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_3.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `31` of the component `0` of `P` at `2^37`. -/
def resPRow0_31 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_3.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `32` of the component `0` of `P` at `2^37`. -/
def resPRow0_32 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_3.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `33` of the component `0` of `P` at `2^37`. -/
def resPRow0_33 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_3.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `34` of the component `0` of `P` at `2^37`. -/
def resPRow0_34 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_3.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `35` of the component `0` of `P` at `2^37`. -/
def resPRow0_35 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_3.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `36` of the component `0` of `P` at `2^37`. -/
def resPRow0_36 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_3.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `37` of the component `0` of `P` at `2^37`. -/
def resPRow0_37 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_3.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `38` of the component `0` of `P` at `2^37`. -/
def resPRow0_38 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_3.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `39` of the component `0` of `P` at `2^37`. -/
def resPRow0_39 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_3.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `40` to `49` of the component `0` of `P` at `2^28`. -/
def resPBlock0_4 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-04.hex")

/-- Row `40` of the component `0` of `P` at `2^37`. -/
def resPRow0_40 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_4.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `41` of the component `0` of `P` at `2^37`. -/
def resPRow0_41 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_4.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `42` of the component `0` of `P` at `2^37`. -/
def resPRow0_42 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_4.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `43` of the component `0` of `P` at `2^37`. -/
def resPRow0_43 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_4.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `44` of the component `0` of `P` at `2^37`. -/
def resPRow0_44 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_4.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `45` of the component `0` of `P` at `2^37`. -/
def resPRow0_45 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_4.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `46` of the component `0` of `P` at `2^37`. -/
def resPRow0_46 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_4.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `47` of the component `0` of `P` at `2^37`. -/
def resPRow0_47 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_4.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `48` of the component `0` of `P` at `2^37`. -/
def resPRow0_48 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_4.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `49` of the component `0` of `P` at `2^37`. -/
def resPRow0_49 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_4.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `50` to `59` of the component `0` of `P` at `2^28`. -/
def resPBlock0_5 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-05.hex")

/-- Row `50` of the component `0` of `P` at `2^37`. -/
def resPRow0_50 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_5.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `51` of the component `0` of `P` at `2^37`. -/
def resPRow0_51 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_5.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `52` of the component `0` of `P` at `2^37`. -/
def resPRow0_52 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_5.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `53` of the component `0` of `P` at `2^37`. -/
def resPRow0_53 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_5.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `54` of the component `0` of `P` at `2^37`. -/
def resPRow0_54 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_5.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `55` of the component `0` of `P` at `2^37`. -/
def resPRow0_55 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_5.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `56` of the component `0` of `P` at `2^37`. -/
def resPRow0_56 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_5.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `57` of the component `0` of `P` at `2^37`. -/
def resPRow0_57 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_5.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `58` of the component `0` of `P` at `2^37`. -/
def resPRow0_58 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_5.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `59` of the component `0` of `P` at `2^37`. -/
def resPRow0_59 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_5.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `60` to `69` of the component `0` of `P` at `2^28`. -/
def resPBlock0_6 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-06.hex")

/-- Row `60` of the component `0` of `P` at `2^37`. -/
def resPRow0_60 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_6.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `61` of the component `0` of `P` at `2^37`. -/
def resPRow0_61 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_6.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `62` of the component `0` of `P` at `2^37`. -/
def resPRow0_62 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_6.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `63` of the component `0` of `P` at `2^37`. -/
def resPRow0_63 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_6.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `64` of the component `0` of `P` at `2^37`. -/
def resPRow0_64 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_6.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `65` of the component `0` of `P` at `2^37`. -/
def resPRow0_65 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_6.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `66` of the component `0` of `P` at `2^37`. -/
def resPRow0_66 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_6.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `67` of the component `0` of `P` at `2^37`. -/
def resPRow0_67 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_6.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `68` of the component `0` of `P` at `2^37`. -/
def resPRow0_68 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_6.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `69` of the component `0` of `P` at `2^37`. -/
def resPRow0_69 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_6.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `70` to `79` of the component `0` of `P` at `2^28`. -/
def resPBlock0_7 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c0-07.hex")

/-- Row `70` of the component `0` of `P` at `2^37`. -/
def resPRow0_70 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_7.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `71` of the component `0` of `P` at `2^37`. -/
def resPRow0_71 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_7.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `72` of the component `0` of `P` at `2^37`. -/
def resPRow0_72 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_7.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `73` of the component `0` of `P` at `2^37`. -/
def resPRow0_73 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_7.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `74` of the component `0` of `P` at `2^37`. -/
def resPRow0_74 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_7.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `75` of the component `0` of `P` at `2^37`. -/
def resPRow0_75 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_7.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `76` of the component `0` of `P` at `2^37`. -/
def resPRow0_76 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_7.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `77` of the component `0` of `P` at `2^37`. -/
def resPRow0_77 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_7.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `78` of the component `0` of `P` at `2^37`. -/
def resPRow0_78 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_7.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `79` of the component `0` of `P` at `2^37`. -/
def resPRow0_79 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock0_7.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

end NavierStokes.Nonuniqueness.Determinant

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
# The subtracted table `P` of the residual kernel, component 2, rows 80 to 159

The component `2` of the table `P` subtracted from the velocity residual of the 25 stored odd
fields, the swirl (odd sines in β, sin ((2l+2)θ)) part: row `m` holds the coefficients of the `β`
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

/-- The rows `80` to `89` of the component `2` of `P` at `2^28`. -/
def resPBlock2_8 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c2-08.hex")

/-- Row `80` of the component `2` of `P` at `2^37`. -/
def resPRow2_80 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_8.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `81` of the component `2` of `P` at `2^37`. -/
def resPRow2_81 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_8.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `82` of the component `2` of `P` at `2^37`. -/
def resPRow2_82 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_8.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `83` of the component `2` of `P` at `2^37`. -/
def resPRow2_83 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_8.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `84` of the component `2` of `P` at `2^37`. -/
def resPRow2_84 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_8.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `85` of the component `2` of `P` at `2^37`. -/
def resPRow2_85 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_8.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `86` of the component `2` of `P` at `2^37`. -/
def resPRow2_86 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_8.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `87` of the component `2` of `P` at `2^37`. -/
def resPRow2_87 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_8.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `88` of the component `2` of `P` at `2^37`. -/
def resPRow2_88 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_8.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `89` of the component `2` of `P` at `2^37`. -/
def resPRow2_89 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_8.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `90` to `99` of the component `2` of `P` at `2^28`. -/
def resPBlock2_9 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c2-09.hex")

/-- Row `90` of the component `2` of `P` at `2^37`. -/
def resPRow2_90 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_9.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `91` of the component `2` of `P` at `2^37`. -/
def resPRow2_91 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_9.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `92` of the component `2` of `P` at `2^37`. -/
def resPRow2_92 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_9.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `93` of the component `2` of `P` at `2^37`. -/
def resPRow2_93 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_9.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `94` of the component `2` of `P` at `2^37`. -/
def resPRow2_94 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_9.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `95` of the component `2` of `P` at `2^37`. -/
def resPRow2_95 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_9.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `96` of the component `2` of `P` at `2^37`. -/
def resPRow2_96 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_9.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `97` of the component `2` of `P` at `2^37`. -/
def resPRow2_97 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_9.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `98` of the component `2` of `P` at `2^37`. -/
def resPRow2_98 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_9.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `99` of the component `2` of `P` at `2^37`. -/
def resPRow2_99 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_9.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `100` to `109` of the component `2` of `P` at `2^28`. -/
def resPBlock2_10 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c2-10.hex")

/-- Row `100` of the component `2` of `P` at `2^37`. -/
def resPRow2_100 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_10.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `101` of the component `2` of `P` at `2^37`. -/
def resPRow2_101 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_10.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `102` of the component `2` of `P` at `2^37`. -/
def resPRow2_102 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_10.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `103` of the component `2` of `P` at `2^37`. -/
def resPRow2_103 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_10.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `104` of the component `2` of `P` at `2^37`. -/
def resPRow2_104 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_10.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `105` of the component `2` of `P` at `2^37`. -/
def resPRow2_105 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_10.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `106` of the component `2` of `P` at `2^37`. -/
def resPRow2_106 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_10.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `107` of the component `2` of `P` at `2^37`. -/
def resPRow2_107 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_10.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `108` of the component `2` of `P` at `2^37`. -/
def resPRow2_108 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_10.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `109` of the component `2` of `P` at `2^37`. -/
def resPRow2_109 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_10.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `110` to `119` of the component `2` of `P` at `2^28`. -/
def resPBlock2_11 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c2-11.hex")

/-- Row `110` of the component `2` of `P` at `2^37`. -/
def resPRow2_110 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_11.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `111` of the component `2` of `P` at `2^37`. -/
def resPRow2_111 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_11.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `112` of the component `2` of `P` at `2^37`. -/
def resPRow2_112 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_11.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `113` of the component `2` of `P` at `2^37`. -/
def resPRow2_113 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_11.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `114` of the component `2` of `P` at `2^37`. -/
def resPRow2_114 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_11.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `115` of the component `2` of `P` at `2^37`. -/
def resPRow2_115 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_11.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `116` of the component `2` of `P` at `2^37`. -/
def resPRow2_116 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_11.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `117` of the component `2` of `P` at `2^37`. -/
def resPRow2_117 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_11.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `118` of the component `2` of `P` at `2^37`. -/
def resPRow2_118 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_11.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `119` of the component `2` of `P` at `2^37`. -/
def resPRow2_119 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_11.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `120` to `129` of the component `2` of `P` at `2^28`. -/
def resPBlock2_12 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c2-12.hex")

/-- Row `120` of the component `2` of `P` at `2^37`. -/
def resPRow2_120 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_12.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `121` of the component `2` of `P` at `2^37`. -/
def resPRow2_121 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_12.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `122` of the component `2` of `P` at `2^37`. -/
def resPRow2_122 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_12.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `123` of the component `2` of `P` at `2^37`. -/
def resPRow2_123 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_12.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `124` of the component `2` of `P` at `2^37`. -/
def resPRow2_124 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_12.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `125` of the component `2` of `P` at `2^37`. -/
def resPRow2_125 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_12.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `126` of the component `2` of `P` at `2^37`. -/
def resPRow2_126 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_12.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `127` of the component `2` of `P` at `2^37`. -/
def resPRow2_127 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_12.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `128` of the component `2` of `P` at `2^37`. -/
def resPRow2_128 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_12.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `129` of the component `2` of `P` at `2^37`. -/
def resPRow2_129 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_12.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `130` to `139` of the component `2` of `P` at `2^28`. -/
def resPBlock2_13 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c2-13.hex")

/-- Row `130` of the component `2` of `P` at `2^37`. -/
def resPRow2_130 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_13.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `131` of the component `2` of `P` at `2^37`. -/
def resPRow2_131 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_13.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `132` of the component `2` of `P` at `2^37`. -/
def resPRow2_132 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_13.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `133` of the component `2` of `P` at `2^37`. -/
def resPRow2_133 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_13.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `134` of the component `2` of `P` at `2^37`. -/
def resPRow2_134 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_13.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `135` of the component `2` of `P` at `2^37`. -/
def resPRow2_135 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_13.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `136` of the component `2` of `P` at `2^37`. -/
def resPRow2_136 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_13.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `137` of the component `2` of `P` at `2^37`. -/
def resPRow2_137 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_13.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `138` of the component `2` of `P` at `2^37`. -/
def resPRow2_138 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_13.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `139` of the component `2` of `P` at `2^37`. -/
def resPRow2_139 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_13.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `140` to `149` of the component `2` of `P` at `2^28`. -/
def resPBlock2_14 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c2-14.hex")

/-- Row `140` of the component `2` of `P` at `2^37`. -/
def resPRow2_140 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_14.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `141` of the component `2` of `P` at `2^37`. -/
def resPRow2_141 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_14.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `142` of the component `2` of `P` at `2^37`. -/
def resPRow2_142 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_14.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `143` of the component `2` of `P` at `2^37`. -/
def resPRow2_143 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_14.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `144` of the component `2` of `P` at `2^37`. -/
def resPRow2_144 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_14.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `145` of the component `2` of `P` at `2^37`. -/
def resPRow2_145 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_14.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `146` of the component `2` of `P` at `2^37`. -/
def resPRow2_146 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_14.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `147` of the component `2` of `P` at `2^37`. -/
def resPRow2_147 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_14.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `148` of the component `2` of `P` at `2^37`. -/
def resPRow2_148 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_14.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `149` of the component `2` of `P` at `2^37`. -/
def resPRow2_149 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_14.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- The rows `150` to `159` of the component `2` of `P` at `2^28`. -/
def resPBlock2_15 : Binary64WordTree 10 :=
  hex_rows% 128 3750
    (include_str "../../Computation/Determinant/Data/residual-p/c2-15.hex")

/-- Row `150` of the component `2` of `P` at `2^37`. -/
def resPRow2_150 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_15.getNat 0) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `151` of the component `2` of `P` at `2^37`. -/
def resPRow2_151 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_15.getNat 1) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `152` of the component `2` of `P` at `2^37`. -/
def resPRow2_152 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_15.getNat 2) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `153` of the component `2` of `P` at `2^37`. -/
def resPRow2_153 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_15.getNat 3) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `154` of the component `2` of `P` at `2^37`. -/
def resPRow2_154 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_15.getNat 4) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `155` of the component `2` of `P` at `2^37`. -/
def resPRow2_155 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_15.getNat 5) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `156` of the component `2` of `P` at `2^37`. -/
def resPRow2_156 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_15.getNat 6) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `157` of the component `2` of `P` at `2^37`. -/
def resPRow2_157 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_15.getNat 7) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `158` of the component `2` of `P` at `2^37`. -/
def resPRow2_158 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_15.getNat 8) 9)
    (Nat.mul 511 (biasRow 128 3750)))

/-- Row `159` of the component `2` of `P` at `2^37`. -/
def resPRow2_159 : ℕ :=
  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock2_15.getNat 9) 9)
    (Nat.mul 511 (biasRow 128 3750)))

end NavierStokes.Nonuniqueness.Determinant

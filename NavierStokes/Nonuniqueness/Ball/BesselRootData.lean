/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.Binary64Grid
public import CAS.Numerics.PackedJson
public import CAS.Numerics.Tactic
public import CAS.Numerics.VectorLookup
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Root tables of the ball modes

The authors' file `bessel_zeros.mat` (repository HouGroup2026/3d-navier-stokes-nonuniqueness, commit
`615ee6f3eca3abad7b5814fe9334bcd80bea0328`, SHA-256
`731f0c56ece56e736d5e16dd00c8503755cc22a1e86d47bb9ca59f038fb84a54`, recorded with the digests of the
word files in `Data/BesselZeros/provenance.json`) lists approximations of the roots below `100` of
the two boundary functions of the Neumann-type Stokes modes on the unit ball. Row `i` of `Y_zeros`
(`96 × 32`) holds the roots of the meridional equation (6.4) of degree `i + 1`, row `i` of `Z_zeros`
(`95 × 31`) those of the azimuthal equation (6.3), in increasing order and padded with zeros. The
first entry of the row of degree one of `Y_zeros` is the root `0` of the zero mode `e_z`.

Every entry is stored as its numerator on the grid with `96` fractional bits in signed slots of
`104` bits (`packed_int_rows%`, from `Data/BesselZeros/grid.json`), and certificates compute with
these numerators.

The rows have the shape the authors' loader `mat_to_lst` assumes: row `i` holds `besselRootCountY i`
(resp. `besselRootCountZ i`) entries followed by zeros. The module imports
`CAS.Numerics.VectorLookup`, so that compiled code reads the row counts by direct lookups. The
tables count `1276 = 1275 + 1` and `1241` entries. Whether the entries approximate roots of the
boundary equations, and whether every root below `100` appears, are separate statements.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics FloatLib.Numerics.Interval

/-- The numerators of `Y_zeros` on the grid with `96` fractional bits, in rows of signed
`104`-bit slots. -/
def besselRootGridY : Binary64WordTree 96 :=
  packed_int_rows% 104 32 (include_str "Data/BesselZeros/grid.json") "Y_zeros"

/-- The numerators of `Z_zeros` on the grid with `96` fractional bits, in rows of signed
`104`-bit slots. -/
def besselRootGridZ : Binary64WordTree 95 :=
  packed_int_rows% 104 31 (include_str "Data/BesselZeros/grid.json") "Z_zeros"

/-- The grid numerator of entry `(i, j)` of `Y_zeros`. -/
def besselRootNumeratorY (i : Fin 96) (j : Fin 32) : ℤ := signedSlot 104 j (besselRootGridY.get i)

/-- The grid numerator of entry `(i, j)` of `Z_zeros`. -/
def besselRootNumeratorZ (i : Fin 95) (j : Fin 31) : ℤ := signedSlot 104 j (besselRootGridZ.get i)

/-- Entry `(i, j)` of `Y_zeros`: the stored root `j` of the meridional boundary equation of
degree `i + 1`, or `0` past the end of the row. -/
def besselRootTableY (i : Fin 96) (j : Fin 32) : ℚ := BinaryGrid.toRat 96 (besselRootNumeratorY i j)

/-- Entry `(i, j)` of `Z_zeros`: the stored root `j` of the azimuthal boundary equation of
degree `i + 1`, or `0` past the end of the row. -/
def besselRootTableZ (i : Fin 95) (j : Fin 31) : ℚ := BinaryGrid.toRat 96 (besselRootNumeratorZ i j)

/-- The number of stored entries in row `i` of `Y_zeros`, the roots of degree `i + 1`
counting the zero root of degree one. -/
def besselRootCountY : Fin 96 → ℕ :=
  ![32, 31, 31, 30, 30, 29, 29, 28, 28, 28, 27, 27, 26, 26, 25, 25, 24, 24, 23, 23, 23, 22, 22,
    21, 21, 20, 20, 20, 19, 19, 18, 18, 18, 17, 17, 16, 16, 16, 15, 15, 15, 14, 14, 14, 13, 13,
    12, 12, 12, 11, 11, 11, 10, 10, 10, 9, 9, 9, 9, 8, 8, 8, 7, 7, 7, 6, 6, 6, 6, 5, 5, 5, 5, 4,
    4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The number of stored roots in row `i` of `Z_zeros`, the roots of degree `i + 1`. -/
def besselRootCountZ : Fin 95 → ℕ :=
  ![31, 31, 30, 30, 29, 29, 28, 28, 27, 27, 27, 26, 26, 25, 25, 24, 24, 23, 23, 23, 22, 22, 21,
    21, 20, 20, 20, 19, 19, 18, 18, 18, 17, 17, 16, 16, 16, 15, 15, 14, 14, 14, 13, 13, 13, 12,
    12, 12, 11, 11, 11, 10, 10, 10, 9, 9, 9, 8, 8, 8, 8, 7, 7, 7, 6, 6, 6, 6, 5, 5, 5, 5, 4, 4,
    4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]

/-! ### Decoding -/

/-! ### Shape of the rows -/

end NavierStokes.Nonuniqueness.Ball

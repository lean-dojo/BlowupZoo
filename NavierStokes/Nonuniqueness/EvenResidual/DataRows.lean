/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredEvenFields
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateTableData
public import CAS.Numerics.PackedSpreadSteps

/-!
# The data rows of the even residual kernel by packed operations

The even residual kernel reads the coefficients of the 19 stored even fields at the precision
`2^37`, side by side: slot `150 a + l` of `128` bits of the row `m` of a source holds the
coefficient of the field `a` at the angular index `l` and the radial index `m`, biased by `2^127`.
`evenDataFast src m` computes these rows from the stored numerator rows (150 slots of 32 bits,
spread to 128 bits and scaled to `2^37`):

* `0` the radial coefficients (`m < 300`), modes `sin ((2m+2)β)`;
* `1` the doubled polar stencil `3 c_m + (2m+1)/2 c_{m-1} - (2m+3)/2 c_{m+1}` of the radial
  coefficients (`m ≤ 300`), the overwritten polar coefficients times `-2μ_l`;
* `2` the swirl coefficients (`m < 300`);
* `3` the pressure coefficients in the sign of Assumption 1, the negatives of the stored ones
  (`m < 300`), modes `cos ((2m+1)β)`.

`evenPDataFast c m` is the row `m` of the component `c` of the subtracted table, minus the
coefficients of the intermediate table at `2^37` (`m ≤ 300`, modes `cos (2mβ)`), from its rows
of 2850 slots of 25 bits.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- The stored even tables by a natural index. -/
def evenTablesN (a : ℕ) : StoredTables 32 300 150 :=
  match a with
  | 0 => storedEvenTables00
  | 1 => storedEvenTables01
  | 2 => storedEvenTables02
  | 3 => storedEvenTables03
  | 4 => storedEvenTables04
  | 5 => storedEvenTables05
  | 6 => storedEvenTables06
  | 7 => storedEvenTables07
  | 8 => storedEvenTables08
  | 9 => storedEvenTables09
  | 10 => storedEvenTables10
  | 11 => storedEvenTables11
  | 12 => storedEvenTables12
  | 13 => storedEvenTables13
  | 14 => storedEvenTables14
  | 15 => storedEvenTables15
  | 16 => storedEvenTables16
  | 17 => storedEvenTables17
  | _ => storedEvenTables18

/-- The stored row of zeros. -/
def zeroRow32 : ℕ := packSlots 32 150 fun _ ↦ 2 ^ 31

/-- The radial row `m` of field `a`, the row of zeros past `300`. -/
def evRowR (a m : ℕ) : ℕ :=
  if m < 300 then (evenTablesN a).radial.getNat m % 2 ^ (32 * 150) else zeroRow32

/-- The radial row below `m`, the row of zeros at `m = 0`. -/
def evRowRPrev (a m : ℕ) : ℕ := if m = 0 then zeroRow32 else evRowR a (m - 1)

/-- The swirl row `m` of field `a`, the row of zeros past `300`. -/
def evRowS (a m : ℕ) : ℕ :=
  if m < 300 then (evenTablesN a).swirl.getNat m % 2 ^ (32 * 150) else zeroRow32

/-- The pressure row `m` of field `a`, the row of zeros past `300`. -/
def evRowP (a m : ℕ) : ℕ :=
  if m < 300 then (evenTablesN a).pressure.getNat m % 2 ^ (32 * 150) else zeroRow32

/-- The precision shift of the radial array of field `a`. -/
def evShR (a : ℕ) : ℕ := 37 - (evenTablesN a).radialPrecision

/-- The precision shift of the swirl array of field `a`. -/
def evShS (a : ℕ) : ℕ := 37 - (evenTablesN a).swirlPrecision

/-- The precision shift of the pressure array of field `a`. -/
def evShP (a : ℕ) : ℕ := 37 - (evenTablesN a).pressurePrecision

/-- A stored row spread to 128 bits and scaled by `2^s`. -/
def evSpread (s x : ℕ) : ℕ := Nat.mul (spread 32 128 8 x) (2 ^ s)

/-- The radial coefficients of field `a` at radial index `m`, slots at `2^127`. -/
def evSeg0 (a m : ℕ) : ℕ :=
  Nat.add (evSpread (evShR a) (evRowR a m))
    (constSlots 128 150 (Nat.sub (2 ^ 127) (2 ^ (31 + evShR a))))

/-- The doubled polar stencil of field `a` at radial index `m`, slots at `2^127`:
`3 c_m 2^37 + (2m+1) c_{m-1} 2^36 - (2m+3) c_{m+1} 2^36` from the spread rows (the radial
precision is at most `35`, so every term is an integer). -/
def evSeg1 (a m : ℕ) : ℕ :=
  Nat.sub
    (Nat.add (Nat.add (Nat.mul 3 (evSpread (evShR a) (evRowR a m)))
        (Nat.mul (2 * m + 1) (evSpread (evShR a - 1) (evRowRPrev a m))))
      (constSlots 128 150 (Nat.sub (2 ^ 127) (2 ^ (32 + evShR a)))))
    (Nat.mul (2 * m + 3) (evSpread (evShR a - 1) (evRowR a (m + 1))))

/-- The swirl coefficients of field `a` at radial index `m`, slots at `2^127`. -/
def evSeg2 (a m : ℕ) : ℕ :=
  Nat.add (evSpread (evShS a) (evRowS a m))
    (constSlots 128 150 (Nat.sub (2 ^ 127) (2 ^ (31 + evShS a))))

/-- The negated pressure coefficients of field `a` at radial index `m`, slots at `2^127`. -/
def evSeg3 (a m : ℕ) : ℕ :=
  Nat.sub (constSlots 128 150 (Nat.add (2 ^ 127) (2 ^ (31 + evShP a))))
    (evSpread (evShP a) (evRowP a m))

/-- The segment of field `a` in the row `m` of the source `src < 4`. -/
def evSegOf (src a m : ℕ) : ℕ :=
  cond (Nat.beq src 0) (evSeg0 a m) <|
  cond (Nat.beq src 1) (evSeg1 a m) <|
  cond (Nat.beq src 2) (evSeg2 a m) (evSeg3 a m)

/-- The packed data row of the source `src < 4` at radial index `m`. -/
def evenDataFast (src m : ℕ) : ℕ := packSlots (128 * 150) 19 fun a ↦ evSegOf src a m

/-- The row `m` of the component `c` of the subtracted table: minus the coefficients of the
intermediate table at `2^37`, slots at `2^127`. -/
def evenPDataFast (c m : ℕ) : ℕ :=
  Nat.sub (constSlots 128 2850 (2 ^ 127 + 2 ^ 31))
    (Nat.mul (spread 25 128 12 (intermediateTableRow (Fin.ofNat 3 c) m)) (2 ^ 7))

/-- The data guard: every one of the 2850 signed slots of 128 bits is at most `2^44` in
absolute value. -/
def evDataGuard (x : ℕ) : Bool := signedGuardCheck 128 45 2850 x

end NavierStokes.Nonuniqueness.EvenResidual

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualKernelRows
public import NavierStokes.Nonuniqueness.Determinant.ResidualMoments
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFieldLists
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPLists
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualProfileLists
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualTrig
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily0
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily1
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily2
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily3
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily4
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily5
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily6
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily7
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily8
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily9
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily10
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily11
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily12
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily13
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily14
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily15
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily16
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily17

/-!
# The residual kernel of the 25 stored odd fields and the refined profile

`residualKernel` holds the stored data of the residual checks: the trigonometric table of the
nodes `jπ/3612` (`resTrigLit`), the field data rows of the four sources (`resData0` to
`resData3`) and the three components of the subtracted table `P` (`resData4` to `resData6`), the
field families (`resFamList0` to `resFamList10`, and `resFamList15` of `sin ((2l+1)θ)` as family
`11`), the profile data rows
(`resPData0` to `resPData2`) and the profile families (`resFamList11` to `resFamList17`), with
their stored sums and lengths, and the
widths and offsets of the first half of the node program. `residualRows` adds the widths,
roundings, offsets, guard bounds and moment rows of the products and pairings.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The field families. -/
def resFamAt (f : ℕ) : List ℕ :=
  cond (Nat.beq f 0) (resFamList0) <|
  cond (Nat.beq f 1) (resFamList1) <|
  cond (Nat.beq f 2) (resFamList2) <|
  cond (Nat.beq f 3) (resFamList3) <|
  cond (Nat.beq f 4) (resFamList4) <|
  cond (Nat.beq f 5) (resFamList5) <|
  cond (Nat.beq f 6) (resFamList6) <|
  cond (Nat.beq f 7) (resFamList7) <|
  cond (Nat.beq f 8) (resFamList8) <|
  cond (Nat.beq f 9) (resFamList9) <|
  cond (Nat.beq f 10) (resFamList10) <|
  resFamList15

/-- The sums of the field families. -/
def resFamSumAt (f : ℕ) : ℕ :=
  cond (Nat.beq f 0) (resFamSum0) <|
  cond (Nat.beq f 1) (resFamSum1) <|
  cond (Nat.beq f 2) (resFamSum2) <|
  cond (Nat.beq f 3) (resFamSum3) <|
  cond (Nat.beq f 4) (resFamSum4) <|
  cond (Nat.beq f 5) (resFamSum5) <|
  cond (Nat.beq f 6) (resFamSum6) <|
  cond (Nat.beq f 7) (resFamSum7) <|
  cond (Nat.beq f 8) (resFamSum8) <|
  cond (Nat.beq f 9) (resFamSum9) <|
  cond (Nat.beq f 10) (resFamSum10) <|
  resFamSum15

/-- The profile families. -/
def resPFamAt (f : ℕ) : List ℕ :=
  cond (Nat.beq f 0) (resFamList11) <|
  cond (Nat.beq f 1) (resFamList12) <|
  cond (Nat.beq f 2) (resFamList13) <|
  cond (Nat.beq f 3) (resFamList14) <|
  cond (Nat.beq f 4) (resFamList15) <|
  cond (Nat.beq f 5) (resFamList16) <|
  resFamList17

/-- The sums of the profile families. -/
def resPFamSumAt (f : ℕ) : ℕ :=
  cond (Nat.beq f 0) (resFamSum11) <|
  cond (Nat.beq f 1) (resFamSum12) <|
  cond (Nat.beq f 2) (resFamSum13) <|
  cond (Nat.beq f 3) (resFamSum14) <|
  cond (Nat.beq f 4) (resFamSum15) <|
  cond (Nat.beq f 5) (resFamSum16) <|
  resFamSum17

/-- The first half of the residual program for the stored odd fields and the refined profile. -/
def residualKernel : ResidualKernel where
  N := 1806
  lit := resTrigLit
  F := 25
  M := 300
  L := 150
  MA := 1200
  w₁ := 128
  wA := 232
  W := 160
  α := 2 ^ 82
  αA := 2 ^ 76
  β₀ := 2 ^ 84
  β₀A := 2 ^ 90
  Ws := 192
  WsA := 288
  lg := 8
  data src :=
    cond (Nat.beq src 0) (resData0) <|
    cond (Nat.beq src 1) (resData1) <|
    cond (Nat.beq src 2) (resData2) <|
    cond (Nat.beq src 3) (resData3) <|
    cond (Nat.beq src 4) (resData4) <|
    cond (Nat.beq src 5) (resData5) <|
    resData6
  fam := resFamAt
  pdata src :=
    cond (Nat.beq src 0) (resPData0) <|
    cond (Nat.beq src 1) (resPData1) <|
    resPData2
  pfam := resPFamAt
  famLen f := cond (Nat.ble 3 f && Nat.ble f 5) 301 300
  pfamLen f := cond (Nat.beq f 4 || Nat.beq f 5) 300 301
  dataSum src :=
    cond (Nat.beq src 0) (resDataSum0) <|
    cond (Nat.beq src 1) (resDataSum1) <|
    cond (Nat.beq src 2) (resDataSum2) <|
    cond (Nat.beq src 3) (resDataSum3) <|
    cond (Nat.beq src 4) (resDataSum4) <|
    cond (Nat.beq src 5) (resDataSum5) <|
    resDataSum6
  famSum := resFamSumAt
  pdataSum src :=
    cond (Nat.beq src 0) (resPDataSum0) <|
    cond (Nat.beq src 1) (resPDataSum1) <|
    resPDataSum2
  pfamSum := resPFamSumAt

/-- The products and pairings of the residual program. -/
def residualRows : ResidualRows where
  K := residualKernel
  Wp := 168
  lgP := 9
  kf := 44
  βf := 2 ^ 116
  cf := 2 ^ 66
  kg := 45
  βg := 2 ^ 118
  cg := 2 ^ 63
  sF := 16
  cF := 2 ^ 110
  wR := 144
  kr := 68
  βr := 2 ^ 76
  cr := 2 ^ 54
  kp := 52
  βp := 2 ^ 108
  cp := 2 ^ 55
  bXi := 56
  c0 := 2 ^ 40
  nuR := momentRowR
  nuE := momentRowE
  nuP := momentRowP
  cstR := momentCst 168 602 (2 ^ 40) momentRowR (2 ^ 54) (2 ^ 97)
  cstE := momentCst 168 601 (2 ^ 40) momentRowE (2 ^ 54) (2 ^ 97)
  cstM := momentCst 168 602 (2 ^ 40) momentRowR (2 ^ 55) (2 ^ 97)
  cstP := momentCst 168 300 (2 ^ 40) momentRowP (2 ^ 55) (2 ^ 97)
  dR := 2 ^ 97
  dM := 2 ^ 97
  dP := 2 ^ 97
  Wo := 168

end NavierStokes.Nonuniqueness.Determinant

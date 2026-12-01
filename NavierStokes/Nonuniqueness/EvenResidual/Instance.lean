/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.KernelRows
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Lists
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family0
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family1
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family2
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family3
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family4
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Family5
public import NavierStokes.Nonuniqueness.EvenResidual.Moments
public import NavierStokes.Nonuniqueness.Determinant.ResidualMoments
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualTrig
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualProfileLists
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily11
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily12
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily13
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily14
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily15
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily16
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualFamily17


/-!
# The even residual kernel of the 19 stored even fields and the refined profile

`evenKernel` holds the stored data of the even residual checks: the trigonometric table of the
nodes `jπ/3612` (`resTrigLit`), the field data rows of the seven sources (`evData0` to
`evData6`), the field families (the profile families `resFamList11` to `resFamList17` of the
residual kernel and the even families `evFamList0` to `evFamList5`), and the profile data rows
and families of the residual kernel, with their stored sums and lengths and the widths and offsets
of the residual kernel but the offset `β₀ = 2^98` of the field scalars, rounded to `2^64`.
`evenRows` adds the widths, roundings, offsets and guard bounds of the products (those of the
residual kernel, with the field series at `2^116` rounded by `2^60` to the product scale and the
reduced pressure rows by `2^68`) and of the pairings, which the even program forms in slots of
`Wo = 192` bits with the moment rows at `2^56` (`evMomentRowR`, `evMomentRowE`, `evMomentRowP`)
and the offsets `2^114` of the applied rows.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics NavierStokes.Nonuniqueness.Determinant

/-- The field families of the even program (the indices of `evFieldProgram`). -/
def evFamAt (f : ℕ) : List ℕ :=
  cond (Nat.beq f 0) (resFamList11) <|
  cond (Nat.beq f 1) (resFamList13) <|
  cond (Nat.beq f 2) (resFamList14) <|
  cond (Nat.beq f 3) (resFamList15) <|
  cond (Nat.beq f 4) (evFamList2) <|
  cond (Nat.beq f 5) (resFamList16) <|
  cond (Nat.beq f 6) (resFamList17) <|
  cond (Nat.beq f 7) (evFamList3) <|
  cond (Nat.beq f 8) (evFamList4) <|
  cond (Nat.beq f 9) (evFamList0) <|
  cond (Nat.beq f 10) (evFamList1) <|
  evFamList5

/-- The sums of the field families of the even program. -/
def evFamSumAt (f : ℕ) : ℕ :=
  cond (Nat.beq f 0) (resFamSum11) <|
  cond (Nat.beq f 1) (resFamSum13) <|
  cond (Nat.beq f 2) (resFamSum14) <|
  cond (Nat.beq f 3) (resFamSum15) <|
  cond (Nat.beq f 4) (evFamSum2) <|
  cond (Nat.beq f 5) (resFamSum16) <|
  cond (Nat.beq f 6) (resFamSum17) <|
  cond (Nat.beq f 7) (evFamSum3) <|
  cond (Nat.beq f 8) (evFamSum4) <|
  cond (Nat.beq f 9) (evFamSum0) <|
  cond (Nat.beq f 10) (evFamSum1) <|
  evFamSum5

/-- The profile families. -/
def evPFamAt (f : ℕ) : List ℕ :=
  cond (Nat.beq f 0) (resFamList11) <|
  cond (Nat.beq f 1) (resFamList12) <|
  cond (Nat.beq f 2) (resFamList13) <|
  cond (Nat.beq f 3) (resFamList14) <|
  cond (Nat.beq f 4) (resFamList15) <|
  cond (Nat.beq f 5) (resFamList16) <|
  resFamList17

/-- The sums of the profile families. -/
def evPFamSumAt (f : ℕ) : ℕ :=
  cond (Nat.beq f 0) (resFamSum11) <|
  cond (Nat.beq f 1) (resFamSum12) <|
  cond (Nat.beq f 2) (resFamSum13) <|
  cond (Nat.beq f 3) (resFamSum14) <|
  cond (Nat.beq f 4) (resFamSum15) <|
  cond (Nat.beq f 5) (resFamSum16) <|
  resFamSum17

/-- The first half of the even residual program for the stored even fields and the refined
profile. -/
def evenKernel : ResidualKernel where
  N := 1806
  lit := resTrigLit
  F := 19
  M := 300
  L := 150
  MA := 1200
  w₁ := 128
  wA := 232
  W := 160
  α := 2 ^ 82
  αA := 2 ^ 76
  β₀ := 2 ^ 98
  β₀A := 2 ^ 90
  Ws := 192
  WsA := 288
  lg := 8
  data src :=
    cond (Nat.beq src 0) (evData0) <|
    cond (Nat.beq src 1) (evData1) <|
    cond (Nat.beq src 2) (evData2) <|
    cond (Nat.beq src 3) (evData3) <|
    cond (Nat.beq src 4) (evData4) <|
    cond (Nat.beq src 5) (evData5) <|
    evData6
  fam := evFamAt
  pdata src :=
    cond (Nat.beq src 0) (resPData0) <|
    cond (Nat.beq src 1) (resPData1) <|
    resPData2
  pfam := evPFamAt
  famLen f := cond (Nat.ble 3 f && Nat.ble f 5) 300 301
  pfamLen f := cond (Nat.beq f 4 || Nat.beq f 5) 300 301
  dataSum src :=
    cond (Nat.beq src 0) (evDataSum0) <|
    cond (Nat.beq src 1) (evDataSum1) <|
    cond (Nat.beq src 2) (evDataSum2) <|
    cond (Nat.beq src 3) (evDataSum3) <|
    cond (Nat.beq src 4) (evDataSum4) <|
    cond (Nat.beq src 5) (evDataSum5) <|
    evDataSum6
  famSum := evFamSumAt
  pdataSum src :=
    cond (Nat.beq src 0) (resPDataSum0) <|
    cond (Nat.beq src 1) (resPDataSum1) <|
    resPDataSum2
  pfamSum := evPFamSumAt

/-- The products and pairings of the even residual program. -/
def evenRows : ResidualRows where
  K := evenKernel
  Wp := 168
  lgP := 9
  kf := 60
  βf := 2 ^ 100
  cf := 2 ^ 66
  kg := 45
  βg := 2 ^ 118
  cg := 2 ^ 63
  sF := 0
  cF := 2 ^ 127
  wR := 144
  kr := 68
  βr := 2 ^ 76
  cr := 2 ^ 54
  kp := 68
  βp := 2 ^ 92
  cp := 2 ^ 55
  bXi := 56
  c0 := 2 ^ 56
  nuR := evMomentRowR
  nuE := evMomentRowE
  nuP := evMomentRowP
  cstR := momentCst 192 602 (2 ^ 56) evMomentRowR (2 ^ 54) (2 ^ 114)
  cstE := momentCst 192 601 (2 ^ 56) evMomentRowE (2 ^ 54) (2 ^ 114)
  cstM := momentCst 192 601 (2 ^ 56) evMomentRowE (2 ^ 55) (2 ^ 114)
  cstP := momentCst 192 301 (2 ^ 56) evMomentRowP (2 ^ 55) (2 ^ 114)
  dR := 2 ^ 114
  dM := 2 ^ 114
  dP := 2 ^ 114
  Wo := 192

end NavierStokes.Nonuniqueness.EvenResidual

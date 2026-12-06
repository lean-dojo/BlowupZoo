/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualKernel

/-!
# The residual kernel: products, residual rows and pairings at one node

`ResidualRows` adds to a `ResidualKernel` the widths, roundings and moment rows of the second half
of the node program. Every row holds the coefficients of one frequency parity only: a series on
the window `2L = 300` has `300` (odd) or `301` (even) of them, a profile combination on the window
`301` has `302` (odd) or `301` (even), a residual row on the window `601` has `602` (odd) or `601`
(even). The products are made uniform by padding: the field rows to `301` coefficients (an odd row
with a zero coefficient below its first, for the odd residual rows, or above its last, for the even
one) and the combinations to `302`, so that every product has the `602` coefficients of the
residual window in the right places. From the field series and the profile series of
`ResidualKernel` it forms

* the fourteen profile combinations, each one rounded combination of spread profile series,
  widened or multiplied by `2 cos θ` (shifts by one coefficient), and padded (`comboOf`,
  `comboP`);
* the field series rounded to the product scale (`fieldX`) and padded (`fieldXp`);
* the three velocity residual rows as sums of packed products, corrected for the offsets of the
  factors and rounded to the pairing scale (`resXi`), and the two reduced pressure gradient rows
  (`pressY`) with their widening to the residual window (`pressYw`);
* the applied rows of the moment kernels (`laurentApply`) and the pairings of every two fields
  (`velPair`, `pressPair`, `mixPair`), packed into one number (`nodePack`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The parameters of the products, residual rows and pairings. -/
structure ResidualRows where
  /-- The first half of the node program. -/
  K : ResidualKernel
  /-- The slot width of the products, residual rows and pairings. -/
  Wp : ℕ
  /-- `2 ^ lgP` slots hold a series with its low slot. -/
  lgP : ℕ
  /-- The rounding of the field series to the product scale, the offset of the rounding and the
  offset the rows are brought down to. -/
  kf : ℕ
  /-- See `kf`. -/
  βf : ℕ
  /-- See `kf`. -/
  cf : ℕ
  /-- The same for the profile combinations. -/
  kg : ℕ
  /-- See `kg`. -/
  βg : ℕ
  /-- See `kg`. -/
  cg : ℕ
  /-- The shift of the field-only parts to the product scale, and the offset they are brought
  down to before it. -/
  sF : ℕ
  /-- See `sF`. -/
  cF : ℕ
  /-- The residual rows have slots `2^(wR - 1) + value`. -/
  wR : ℕ
  /-- The same for the residual rows rounded to the pairing scale. -/
  kr : ℕ
  /-- See `kr`. -/
  βr : ℕ
  /-- See `kr`. -/
  cr : ℕ
  /-- The same for the reduced pressure rows. -/
  kp : ℕ
  /-- See `kp`. -/
  βp : ℕ
  /-- See `kp`. -/
  cp : ℕ
  /-- The bound `2^bXi` of the slots of the rounded residual rows, checked by a guard. -/
  bXi : ℕ
  /-- The value of the moment kernels at `0`. -/
  c0 : ℕ
  /-- The packed rows of minus the moment kernels: the odd residual rows (`602` coefficients), the
  even one (`601`) and the pressure rows (`300`). -/
  nuR : ℕ
  /-- See `nuR`. -/
  nuE : ℕ
  /-- See `nuR`. -/
  nuP : ℕ
  /-- The constant rows of the applied rows: odd and even residual rows (offset `cr`), widened
  pressure rows (offset `cp`) and pressure rows; and the offsets of the applied rows. -/
  cstR : ℕ
  /-- See `cstR`. -/
  cstE : ℕ
  /-- See `cstR`. -/
  cstM : ℕ
  /-- See `cstR`. -/
  cstP : ℕ
  /-- See `cstR`. -/
  dR : ℕ
  /-- See `cstR`. -/
  dM : ℕ
  /-- See `cstR`. -/
  dP : ℕ
  /-- The width of the packed pairings. -/
  Wo : ℕ

namespace ResidualRows

variable (R : ResidualRows)

/-- A series of slots of width `W` spread to slots of width `Wp`. -/
def spreadS (x : ℕ) : ℕ := spread R.K.W R.Wp R.lgP x

/-- The row of `n` slots `c`. -/
def cst (n c : ℕ) : ℕ := constSlots R.Wp n c

/-! ### Profile combinations -/

/-- The number of coefficients of the profile series `p`: `300` for the odd series `3, 9, 10`,
`301` for the even ones. -/
def pLen (p : ℕ) : ℕ := cond (Nat.beq p 3 || Nat.beq p 9 || Nat.beq p 10) 300 301

/-- The spread profile series `p` at the node `j` without its low slot, by literal indices. -/
def profSAt (pst : ℕ → ℕ) (j p : ℕ) : ℕ :=
  cond (Nat.beq p 0) (Nat.shiftRight (R.spreadS (R.K.profSeriesOf pst j 0)) R.Wp) <|
  cond (Nat.beq p 1) (Nat.shiftRight (R.spreadS (R.K.profSeriesOf pst j 1)) R.Wp) <|
  cond (Nat.beq p 2) (Nat.shiftRight (R.spreadS (R.K.profSeriesOf pst j 2)) R.Wp) <|
  cond (Nat.beq p 3) (Nat.shiftRight (R.spreadS (R.K.profSeriesOf pst j 3)) R.Wp) <|
  cond (Nat.beq p 4) (Nat.shiftRight (R.spreadS (R.K.profSeriesOf pst j 4)) R.Wp) <|
  cond (Nat.beq p 5) (Nat.shiftRight (R.spreadS (R.K.profSeriesOf pst j 5)) R.Wp) <|
  cond (Nat.beq p 6) (Nat.shiftRight (R.spreadS (R.K.profSeriesOf pst j 6)) R.Wp) <|
  cond (Nat.beq p 7) (Nat.shiftRight (R.spreadS (R.K.profSeriesOf pst j 7)) R.Wp) <|
  cond (Nat.beq p 8) (Nat.shiftRight (R.spreadS (R.K.profSeriesOf pst j 8)) R.Wp) <|
  cond (Nat.beq p 9) (Nat.shiftRight (R.spreadS (R.K.profSeriesOf pst j 9)) R.Wp) <|
  Nat.shiftRight (R.spreadS (R.K.profSeriesOf pst j 10)) R.Wp

/-- The profile series `p` read from `ps`, shifted by `s` coefficients in a row of `n`
coefficients, the empty slots filled with the bias. -/
def profXOf (ps : ℕ → ℕ) (p s n : ℕ) : ℕ :=
  Nat.add (Nat.mul (ps p) (2 ^ (R.Wp * s)))
    (Nat.add (R.cst s (slotBias R.K.W))
      (Nat.mul (R.cst (n - pLen p - s) (slotBias R.K.W)) (2 ^ (R.Wp * (pLen p + s)))))

/-- The number of coefficients of the combination `g`: `302` odd, `301` even. -/
def gLen (g : ℕ) : ℕ :=
  cond (Nat.beq g 3 || Nat.beq g 9 || Nat.beq g 10 || Nat.beq g 11 || Nat.beq g 13) 302 301

/-- The terms `(c, p, s)` of the profile combination `g`: the coefficient `c` on the profile
series `p` shifted by `s` coefficients. The widened combinations are doubled (an odd series is
shifted by one coefficient on the window `301`, an even one not); `2 cos θ` times a series is the
sum of its shifts by `0` and `1`. -/
def comboTerms (g : ℕ) : List (ℤ × ℕ × ℕ) :=
  cond (Nat.beq g 0) [(2, 0, 0)] <|
  cond (Nat.beq g 1) [(-2, 1, 0)] <|
  cond (Nat.beq g 2) [(4, 1, 0), (2, 2, 0)] <|
  cond (Nat.beq g 3) [(4, 3, 1)] <|
  cond (Nat.beq g 4) [(2, 4, 0)] <|
  cond (Nat.beq g 5) [(2, 1, 0)] <|
  cond (Nat.beq g 6) [(2, 1, 0), (2, 5, 0)] <|
  cond (Nat.beq g 7) [(2, 6, 0), (2, 7, 0)] <|
  cond (Nat.beq g 8) [(-1, 3, 0), (-1, 3, 1)] <|
  cond (Nat.beq g 9) [(-1, 8, 0), (-1, 8, 1)] <|
  cond (Nat.beq g 10) [(2, 3, 1), (2, 9, 1)] <|
  cond (Nat.beq g 11) [(2, 10, 1), (1, 8, 0), (1, 8, 1)] <|
  cond (Nat.beq g 12) [(2, 7, 0)] <|
  [(1, 1, 0), (1, 1, 1)]

/-- The profile combination `g` of the spread profile series `ps`, rounded by `2^kg`, offset by
`cg`. -/
def comboOf (ps : ℕ → ℕ) (g : ℕ) : ℕ :=
  Nat.sub (packedRoundComb R.Wp R.K.W (gLen g) R.kg R.βg
    ((comboTerms g).map fun t ↦ (t.1.toNat, (-t.1).toNat, R.profXOf ps t.2.1 t.2.2 (gLen g))))
    (R.cst (gLen g) (R.βg - R.cg))

/-- The combination padded to `302` coefficients, the even ones by a zero coefficient above. -/
def comboPOf (ps : ℕ → ℕ) (g : ℕ) : ℕ :=
  cond (Nat.beq (gLen g) 302) (R.comboOf ps g)
    (Nat.add (R.comboOf ps g) (Nat.mul R.cg (2 ^ (R.Wp * 301))))

/-- The padded profile combination `g` at the node `j`. -/
def comboP (pst : ℕ → ℕ) (j g : ℕ) : ℕ := R.comboPOf (R.profSAt pst j) g

/-- The padded profile combination `g` at the node `j`, by literal indices. -/
def comboAt (pst : ℕ → ℕ) (j g : ℕ) : ℕ :=
  cond (Nat.beq g 0) (R.comboP pst j 0) <|
  cond (Nat.beq g 1) (R.comboP pst j 1) <|
  cond (Nat.beq g 2) (R.comboP pst j 2) <|
  cond (Nat.beq g 3) (R.comboP pst j 3) <|
  cond (Nat.beq g 4) (R.comboP pst j 4) <|
  cond (Nat.beq g 5) (R.comboP pst j 5) <|
  cond (Nat.beq g 6) (R.comboP pst j 6) <|
  cond (Nat.beq g 7) (R.comboP pst j 7) <|
  cond (Nat.beq g 8) (R.comboP pst j 8) <|
  cond (Nat.beq g 9) (R.comboP pst j 9) <|
  cond (Nat.beq g 10) (R.comboP pst j 10) <|
  cond (Nat.beq g 11) (R.comboP pst j 11) <|
  cond (Nat.beq g 12) (R.comboP pst j 12) <|
  R.comboP pst j 13

/-! ### Field rows and products -/

/-- The number of coefficients of the field series `p`: `301` for the even series `8` to `12`,
`300` for the others. -/
def fLen (p : ℕ) : ℕ := cond (Nat.ble 8 p && Nat.ble p 12) 301 300

/-- The spread field series `p` of the field `a` with its low slot, by literal indices. -/
def fieldSAt (st : ℕ → ℕ) (a j p : ℕ) : ℕ :=
  cond (Nat.beq p 0) (R.spreadS (R.K.fieldSeriesOf st a j 0)) <|
  cond (Nat.beq p 1) (R.spreadS (R.K.fieldSeriesOf st a j 1)) <|
  cond (Nat.beq p 2) (R.spreadS (R.K.fieldSeriesOf st a j 2)) <|
  cond (Nat.beq p 3) (R.spreadS (R.K.fieldSeriesOf st a j 3)) <|
  cond (Nat.beq p 4) (R.spreadS (R.K.fieldSeriesOf st a j 4)) <|
  cond (Nat.beq p 5) (R.spreadS (R.K.fieldSeriesOf st a j 5)) <|
  cond (Nat.beq p 6) (R.spreadS (R.K.fieldSeriesOf st a j 6)) <|
  cond (Nat.beq p 7) (R.spreadS (R.K.fieldSeriesOf st a j 7)) <|
  cond (Nat.beq p 8) (R.spreadS (R.K.fieldSeriesOf st a j 8)) <|
  cond (Nat.beq p 9) (R.spreadS (R.K.fieldSeriesOf st a j 9)) <|
  cond (Nat.beq p 10) (R.spreadS (R.K.fieldSeriesOf st a j 10)) <|
  cond (Nat.beq p 11) (R.spreadS (R.K.fieldSeriesOf st a j 11)) <|
  cond (Nat.beq p 12) (R.spreadS (R.K.fieldSeriesOf st a j 12)) <|
  cond (Nat.beq p 13) (R.spreadS (R.K.fieldSeriesOf st a j 13)) <|
  cond (Nat.beq p 14) (R.spreadS (R.K.fieldSeriesOf st a j 14)) <|
  R.spreadS (R.K.fieldSeriesOf st a j 15)

/-- The spread field series `fs` (of index `p`, with its low slot) rounded by `2^kf`, offset by
`cf`. -/
def fieldXOf (fs p : ℕ) : ℕ :=
  Nat.sub (packedRoundComb R.Wp R.K.W (fLen p + 1) R.kf R.βf [(1, 0, fs)])
    (R.cst (fLen p + 1) (R.βf - R.cf))

/-- The field series `p` of the field `a` with its low slot, spread and rounded. -/
def fieldX (st : ℕ → ℕ) (a j p : ℕ) : ℕ := R.fieldXOf (R.fieldSAt st a j p) p

/-- `fieldX` by literal indices. -/
def fieldXAt (st : ℕ → ℕ) (a j p : ℕ) : ℕ :=
  cond (Nat.beq p 0) (R.fieldX st a j 0) <|
  cond (Nat.beq p 1) (R.fieldX st a j 1) <|
  cond (Nat.beq p 2) (R.fieldX st a j 2) <|
  cond (Nat.beq p 3) (R.fieldX st a j 3) <|
  cond (Nat.beq p 4) (R.fieldX st a j 4) <|
  cond (Nat.beq p 5) (R.fieldX st a j 5) <|
  cond (Nat.beq p 6) (R.fieldX st a j 6) <|
  cond (Nat.beq p 7) (R.fieldX st a j 7) <|
  cond (Nat.beq p 8) (R.fieldX st a j 8) <|
  cond (Nat.beq p 9) (R.fieldX st a j 9) <|
  cond (Nat.beq p 10) (R.fieldX st a j 10) <|
  cond (Nat.beq p 11) (R.fieldX st a j 11) <|
  cond (Nat.beq p 12) (R.fieldX st a j 12) <|
  cond (Nat.beq p 13) (R.fieldX st a j 13) <|
  cond (Nat.beq p 14) (R.fieldX st a j 14) <|
  R.fieldX st a j 15

/-- The rounded field series `x` of index `p` without its low slot, padded to `301` coefficients:
an odd series by a zero coefficient below (`top = false`, the odd residual rows) or above
(`top = true`, the even one). -/
def padX (x p : ℕ) (top : Bool) : ℕ :=
  cond (Nat.beq (fLen p) 301) (Nat.shiftRight x R.Wp)
    (cond top (Nat.add (Nat.shiftRight x R.Wp) (Nat.mul R.cf (2 ^ (R.Wp * 300))))
      (Nat.add (Nat.mul (Nat.shiftRight x R.Wp) (2 ^ R.Wp)) R.cf))

/-- The rounded and padded field series `p` of the field `a`. -/
def fieldXp (st : ℕ → ℕ) (a j p : ℕ) (top : Bool) : ℕ := R.padX (R.fieldXAt st a j p) p top

/-- The products `(p, g)` of the residual component `k`: the field series `p` times the
combination `g`. -/
def prodTerms (k : ℕ) : List (ℕ × ℕ) :=
  cond (Nat.beq k 0) [(2, 0), (6, 1), (4, 2), (10, 3), (1, 4)] <|
  cond (Nat.beq k 1) [(5, 0), (7, 5), (1, 6), (4, 7), (13, 8), (10, 9)] <|
  [(11, 0), (12, 5), (1, 10), (4, 11), (10, 12), (13, 13)]

/-- The field-only series of the residual component `k`. -/
def onlyTerms (k : ℕ) : List ℕ :=
  cond (Nat.beq k 0) [0] <|
  cond (Nat.beq k 1) [3] <|
  [8, 9]

/-- `∑ X_p G_g` over the products of the component `k`, the padded field rows read from `xp` and
the combinations from `cb`. -/
def prodSumOf (xp : ℕ → Bool → ℕ) (cb : ℕ → ℕ) (k : ℕ) : ℕ :=
  listRowSum ((prodTerms k).map fun t ↦ Nat.mul (xp t.1 (Nat.beq k 2)) (cb t.2))

/-- `∑ X_p` over the products of the component `k`. -/
def prodFieldSumOf (xp : ℕ → Bool → ℕ) (k : ℕ) : ℕ :=
  listRowSum ((prodTerms k).map fun t ↦ xp t.1 (Nat.beq k 2))

/-- `∑ 𝟙 G_g` over the products of the component `k`: the node part of the offsets. -/
def prodComboOnesOf (cb : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.mul (R.cst 301 1) (listRowSum ((prodTerms k).map fun t ↦ cb t.2))

/-- The field-only series of index `p` from its spread row `fs` (with its low slot), without the
low slot, its offset brought down to `cF`. -/
def onlyFOf (fs p : ℕ) : ℕ :=
  Nat.sub (Nat.shiftRight fs R.Wp) (R.cst (fLen p) (slotBias R.K.W - R.cF))

/-- The position of the field-only part of the component `k` in the residual row: `151` for the
odd components, `150` for the even one. -/
def onlyOff (k : ℕ) : ℕ := cond (Nat.beq k 2) 150 151

/-- The field-only series of the component `k` at the product scale, in its place, the spread
series read from `fs`. -/
def onlyRowOf (fs : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.mul (listRowSum ((onlyTerms k).map fun p ↦ R.onlyFOf (fs p) p))
    (2 ^ (R.sF + R.Wp * onlyOff k))

/-- The residual row of the component `k` at the product scale, `602` slots
`2^(wR - 1) + value` (the top one zero for the even component), from the padded field rows `xp`,
the spread field series `fs` and the combinations `cb`. -/
def resRowOf (xp : ℕ → Bool → ℕ) (fs cb : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.sub
    (Nat.add (Nat.add (prodSumOf xp cb k) (R.onlyRowOf fs k))
      (Nat.add (Nat.mul ((prodTerms k).length * R.cf * R.cg)
        (Nat.mul (R.cst 301 1) (R.cst 302 1))) (R.cst 602 (2 ^ (R.wR - 1)))))
    (Nat.add (Nat.add (Nat.mul R.cg (Nat.mul (prodFieldSumOf xp k) (R.cst 302 1)))
      (Nat.mul R.cf (R.prodComboOnesOf cb k)))
      (Nat.mul ((onlyTerms k).length * R.cF)
        (Nat.mul (R.cst (fLen ((onlyTerms k).headD 0)) 1) (2 ^ (R.sF + R.Wp * onlyOff k)))))

/-- The residual row of the component `k` of the field `a` at the node `j`. -/
def resRow (st pst : ℕ → ℕ) (a j k : ℕ) : ℕ :=
  R.resRowOf (R.fieldXp st a j) (R.fieldSAt st a j) (R.comboAt pst j) k

/-- The number of coefficients of the residual row of the component `k`. -/
def rLen (k : ℕ) : ℕ := cond (Nat.beq k 2) 601 602

/-- A residual row rounded to the pairing scale, offset by `βr`. -/
def resXiRawOf (r : ℕ) : ℕ := packedRoundComb R.Wp R.wR 602 R.kr R.βr [(1, 0, r)]

/-- A residual row of the component `k` rounded to the pairing scale, offset by `cr`, its
`rLen k` coefficients. -/
def resXiOf (r k : ℕ) : ℕ :=
  Nat.mod (Nat.sub (R.resXiRawOf r) (R.cst 602 (R.βr - R.cr))) (2 ^ (R.Wp * rLen k))

/-- The rounded residual row of the component `k` of the field `a`. -/
def resXi (st pst : ℕ → ℕ) (a j k : ℕ) : ℕ := R.resXiOf (R.resRow st pst a j k) k

/-- A spread reduced pressure gradient row (with its low slot) rounded, offset by `cp`, without
its low slot: `300` coefficients. -/
def pressYOf (fs : ℕ) : ℕ :=
  Nat.shiftRight (Nat.sub (packedRoundComb R.Wp R.K.W 301 R.kp R.βp [(1, 0, fs)])
    (R.cst 301 (R.βp - R.cp))) R.Wp

/-- The reduced pressure gradient row `k` of the field `a`. -/
def pressY (st : ℕ → ℕ) (a j k : ℕ) : ℕ := R.pressYOf (R.fieldSAt st a j (14 + k))

/-- A reduced pressure row in the odd residual layout (`602` coefficients from `151`), the other
slots offset by `cp`. -/
def pressYwOf (y : ℕ) : ℕ :=
  Nat.add (Nat.mul y (2 ^ (R.Wp * 151)))
    (Nat.add (R.cst 151 R.cp) (Nat.mul (R.cst 151 R.cp) (2 ^ (R.Wp * 451))))

/-- The widened reduced pressure row `k` of the field `a`. -/
def pressYw (st : ℕ → ℕ) (a j k : ℕ) : ℕ := R.pressYwOf (R.pressY st a j k)

/-! ### Pairings -/

/-- The applied row of a rounded residual row of the component `k`. -/
def resUOf (xi k : ℕ) : ℕ :=
  cond (Nat.beq k 2) (laurentApply R.Wp 601 R.c0 R.nuE R.cstE xi)
    (laurentApply R.Wp 602 R.c0 R.nuR R.cstR xi)

/-- The applied velocity row of the component `k`. -/
def resU (st pst : ℕ → ℕ) (a j k : ℕ) : ℕ := R.resUOf (R.resXi st pst a j k) k

/-- The applied reduced pressure row `k` on the pressure window. -/
def pressV (st : ℕ → ℕ) (a j k : ℕ) : ℕ :=
  laurentApply R.Wp 300 R.c0 R.nuP R.cstP (R.pressY st a j k)

/-- The applied widened reduced pressure row `k` on the residual window. -/
def pressVw (st : ℕ → ℕ) (a j k : ℕ) : ℕ :=
  laurentApply R.Wp 602 R.c0 R.nuR R.cstM (R.pressYw st a j k)

/-- `laurentGramValue W q c d X U + 2^(Wo-2)` in natural numbers. -/
def gramN (q c d X U : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (laurentPairSlot R.Wp q X U) (Nat.mul (Nat.mul q c) d))
      (2 ^ (R.Wo - 2)))
    (Nat.add (Nat.mul d (laurentRowSum R.Wp q X)) (Nat.mul c (laurentRowSum R.Wp q U)))

/-- The velocity pairing (the cosine component minus the sine ones) of the rounded residual rows
`xi` and the applied rows `u`, plus `2^(Wo-2)`. -/
def velPairOf (xi u : ℕ → ℕ) : ℕ :=
  Nat.sub (Nat.add (R.gramN 602 R.cr R.dR (xi 0) (u 0)) (2 ^ (R.Wo - 1)))
    (Nat.add (R.gramN 602 R.cr R.dR (xi 1) (u 1)) (R.gramN 601 R.cr R.dR (xi 2) (u 2)))

/-- The pressure pairing of the rounded rows `y` and the applied rows `v`, without the factor
`cos² β`, plus `2^(Wo-2)`. -/
def pressPairOf (y v : ℕ → ℕ) : ℕ :=
  Nat.sub (Nat.add (R.gramN 300 R.cp R.dP (y 0) (v 0)) (2 ^ (R.Wo - 2)))
    (R.gramN 300 R.cp R.dP (y 1) (v 1))

/-- The mixed pairing of the rounded residual rows `xi` and the applied widened pressure rows
`vw`, plus `2^(Wo-2)`. -/
def mixPairOf (xi vw : ℕ → ℕ) : ℕ :=
  Nat.sub (Nat.add (R.gramN 602 R.cr R.dM (xi 0) (vw 0)) (2 ^ (R.Wo - 2)))
    (R.gramN 602 R.cr R.dM (xi 1) (vw 1))

/-- The velocity pairing of the fields `a`, `b` at the node `j`. -/
def velPair (st pst : ℕ → ℕ) (j a b : ℕ) : ℕ :=
  R.velPairOf (R.resXi st pst a j) (R.resU st pst b j)

/-- The pressure pairing of the fields `a`, `b` at the node `j`. -/
def pressPair (st : ℕ → ℕ) (j a b : ℕ) : ℕ := R.pressPairOf (R.pressY st a j) (R.pressV st b j)

/-- The mixed pairing of the fields `a`, `b` at the node `j`. -/
def mixPair (st pst : ℕ → ℕ) (j a b : ℕ) : ℕ :=
  R.mixPairOf (R.resXi st pst a j) (R.pressVw st b j)

/-- The pairings of `F` fields from the pairing functions: the velocity and pressure pairings of
`a ≤ b` and the mixed pairings of all `a`, `b`. -/
def nodeValsOf (F : ℕ) (vel press mix : ℕ → ℕ → ℕ) : List ℕ :=
  ((List.range F).flatMap fun b ↦ (List.range (b + 1)).map fun a ↦ vel a b) ++
    ((List.range F).flatMap fun b ↦ (List.range (b + 1)).map fun a ↦ press a b) ++
    ((List.range F).flatMap fun b ↦ (List.range F).map fun a ↦ mix a b)

/-- The pairings at the node `j`, each plus `2^(Wo-2)`. -/
def nodeVals (st pst : ℕ → ℕ) (j : ℕ) : List ℕ :=
  nodeValsOf R.K.F (R.velPair st pst j) (R.pressPair st j) (R.mixPair st pst j)

/-- The values of a list packed into slots of width `w`, the first in the lowest slot. -/
def packNats (w : ℕ) (vs : List ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ) 0 (fun v _ ih ↦ Nat.add v (Nat.shiftLeft ih w)) vs

/-! ### The compiled code of the node

`nodePack` is evaluated during elaboration to store the pairings of a node; compiled code shares no
subterm and recomputes the masks of every spreading, so `nodePackImpl` computes every row once,
with the spreading masks computed once (`spreadFast`). Only the kernel check of `nodeCheck`
against the stored value proves anything about it. -/

/-- `spread w W p x` with its masks read from `masks`. -/
def spreadFast (w W p : ℕ) (masks : Array ℕ) (x : ℕ) : ℕ :=
  (List.range p).foldl (fun y d ↦
    Nat.add (Nat.land y masks[d]!)
      (Nat.mul (Nat.sub y (Nat.land y masks[d]!)) (2 ^ (2 ^ (p - d - 1) * (W - w))))) x

/-- The masks of `spread w W p`. -/
def spreadMasks (w W p : ℕ) : Array ℕ := (List.range p).toArray.map (spreadMask w W p)

/-- The series of the program `prog` (a field or profile program) from the spread first-stage
vectors `vec`, as `fieldSeriesOf` and `profSeriesOf` compute them. -/
def seriesFast (W Ws L β₀ k w : ℕ) (vec : ℕ → ℕ) (fam : ℕ → List ℕ) (famSum famLen : ℕ → ℕ)
    (prog : List ResidualKernel.PassGroup) : ℕ :=
  biasedRowsSum W (famLen (prog.headD ([], 0)).2 + 1) (prog.map fun g ↦
    packedSlotComb W (famLen g.2 + 1) L β₀ Ws
      (packedRoundComb Ws w L k β₀ (g.1.map fun c ↦ (c.1.toNat, (-c.1).toNat, vec c.2)))
      (fam g.2) (famSum g.2))

/-- `gramN` from the stored sums `rsX`, `rsU` of the slots of the two rows. -/
def gramFast (q c d X U rsX rsU : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (laurentPairSlot R.Wp q X U) (Nat.mul (Nat.mul q c) d))
      (2 ^ (R.Wo - 2)))
    (Nat.add (Nat.mul d rsX) (Nat.mul c rsU))

/-- The mode values `K.modeNat tr j m`, `m < n`, the quotient recursion (`tr = 5`) run once. -/
def modeArray (tr j n : ℕ) : Array ℕ :=
  cond (Nat.beq tr 5)
    ((List.range n).foldl (fun (acc : Array ℕ × ℕ) m ↦
      let q := cond (Nat.beq m 0) (R.K.modeNat 5 j 0)
        (Nat.sub (Nat.add (Nat.mul 2 R.K.α) (Nat.mul 2 (R.K.rawTrig 1 (2 * (m - 1) + 3) j)))
          (Nat.add acc.2 (2 ^ 64)))
      (acc.1.push q, q)) (#[], 0)).1
    ((List.range n).toArray.map (R.K.modeNat tr j))

/-- The packed pairings at the node `j` with every intermediate row computed once: the compiled
code of `nodePack`. It computes the first-stage vectors of the node itself, so it agrees with
`nodePack st pst j` for `st = fun v ↦ K.stage1 v j` and `pst = fun v ↦ K.profStage1 v j`, the
arguments of the node checks. It ignores `st` and `pst`, so it is valid only for these arguments.
The kernel never runs it: kernel checks reduce `nodePack` itself. -/
def nodePackImpl (_st _pst : ℕ → ℕ) (j : ℕ) : ℕ :=
  let K := R.K
  let mF := spreadMasks K.w₁ K.Ws K.lg
  let mA := spreadMasks K.wA K.WsA K.lg
  let mS := spreadMasks K.W R.Wp R.lgP
  let modeA := (List.range 7).toArray.map fun tr ↦ R.modeArray tr j (K.M + 2)
  let pmodeA := (List.range 2).toArray.map fun tr ↦
    (List.range (K.MA + 1)).toArray.map (K.profModeNat tr j)
  let stage := fun (src tr : ℕ) ↦ packedRevComb K.w₁ (K.F * K.L) (K.nrows src) K.α
    (fun m ↦ (modeA[tr]!)[m]!) (K.data src) (K.dataSum src)
  let stA : Array ℕ := #[stage 0 0, stage 0 1, stage 0 2, stage 1 0, stage 1 1, stage 1 2,
    stage 2 0, stage 2 1, stage 2 2, stage 3 3, stage 3 4, stage 3 5, stage 4 6, stage 5 6,
    stage 6 6]
  let pstage := fun (src tr : ℕ) ↦ packedRevComb K.wA K.L (K.pnrows src) K.αA
    (fun m ↦ (pmodeA[tr]!)[m]!) (K.pdata src) (K.pdataSum src)
  let pstA := #[pstage 0 0, pstage 0 1, pstage 1 0, pstage 1 1, pstage 2 0, pstage 2 1].map
    (spreadFast K.wA K.WsA K.lg mA)
  let psA := (List.range 11).toArray.map fun p ↦
    Nat.shiftRight (spreadFast K.W R.Wp R.lgP mS
      (seriesFast K.W K.WsA K.L K.β₀A 194 K.wA (fun v ↦ pstA[v]!) K.pfam K.pfamSum K.pfamLen
        [K.profProgram j p])) R.Wp
  let cbA := (List.range 14).toArray.map fun g ↦ R.comboPOf (fun p ↦ psA[p]!) g
  let rows := (List.range K.F).toArray.map fun a ↦
    let segA := (List.range 15).toArray.map fun v ↦
      spreadFast K.w₁ K.Ws K.lg mF (slot (K.w₁ * K.L) a stA[v]!)
    let fsA := (List.range 16).toArray.map fun p ↦
      spreadFast K.W R.Wp R.lgP mS
        (seriesFast K.W K.Ws K.L K.β₀ 99 K.w₁ (fun v ↦ segA[v]!) K.fam K.famSum K.famLen
          (K.fieldProgram j p))
    let xA := (List.range 16).toArray.map fun p ↦ R.fieldXOf fsA[p]! p
    let xi := (List.range 3).toArray.map fun k ↦
      R.resXiOf (R.resRowOf (fun p top ↦ R.padX xA[p]! p top) (fun p ↦ fsA[p]!)
        (fun g ↦ cbA[g]!) k) k
    let u := (List.range 3).toArray.map fun k ↦ R.resUOf xi[k]! k
    let y := (List.range 2).toArray.map fun k ↦ R.pressYOf fsA[14 + k]!
    let v := (List.range 2).toArray.map fun k ↦ laurentApply R.Wp 300 R.c0 R.nuP R.cstP y[k]!
    let vw := (List.range 2).toArray.map fun k ↦
      laurentApply R.Wp 602 R.c0 R.nuR R.cstM (R.pressYwOf y[k]!)
    let q3 := #[602, 602, 601]
    let sXi := (List.range 3).toArray.map fun k ↦ laurentRowSum R.Wp q3[k]! xi[k]!
    let sU := (List.range 3).toArray.map fun k ↦ laurentRowSum R.Wp q3[k]! u[k]!
    let sY := y.map (laurentRowSum R.Wp 300)
    let sV := v.map (laurentRowSum R.Wp 300)
    let sXm := (List.range 2).toArray.map fun k ↦ laurentRowSum R.Wp 602 xi[k]!
    let sVw := vw.map (laurentRowSum R.Wp 602)
    (#[xi, u, y, v, vw], #[sXi, sU, sY, sV, sXm, sVw])
  let r := fun (a i k : ℕ) ↦ ((rows[a]!).1[i]!)[k]!
  let s := fun (a i k : ℕ) ↦ ((rows[a]!).2[i]!)[k]!
  packNats R.Wo (nodeValsOf K.F
    (fun a b ↦ Nat.sub (Nat.add (R.gramFast 602 R.cr R.dR (r a 0 0) (r b 1 0) (s a 0 0) (s b 1 0))
        (2 ^ (R.Wo - 1)))
      (Nat.add (R.gramFast 602 R.cr R.dR (r a 0 1) (r b 1 1) (s a 0 1) (s b 1 1))
        (R.gramFast 601 R.cr R.dR (r a 0 2) (r b 1 2) (s a 0 2) (s b 1 2))))
    (fun a b ↦ Nat.sub (Nat.add (R.gramFast 300 R.cp R.dP (r a 2 0) (r b 3 0) (s a 2 0) (s b 3 0))
        (2 ^ (R.Wo - 2)))
      (R.gramFast 300 R.cp R.dP (r a 2 1) (r b 3 1) (s a 2 1) (s b 3 1)))
    (fun a b ↦ Nat.sub (Nat.add (R.gramFast 602 R.cr R.dM (r a 0 0) (r b 4 0) (s a 4 0) (s b 5 0))
        (2 ^ (R.Wo - 2)))
      (R.gramFast 602 R.cr R.dM (r a 0 1) (r b 4 1) (s a 4 1) (s b 5 1))))

/-- The packed pairings at the node `j`. Compiled code runs `nodePackImpl`, which agrees with this
definition only for the arguments of the node checks; the kernel reduces this definition. -/
@[implemented_by nodePackImpl]
def nodePack (st pst : ℕ → ℕ) (j : ℕ) : ℕ := packNats R.Wo (R.nodeVals st pst j)

/-- Every one of the `n` slots of width `Wp` of `x` is below `2^b`. -/
def slotsBelow (n b x : ℕ) : Bool := Nat.land x (guardMask R.Wp b n) == 0

/-- The guard bound of the field series `p`: `2^110` (the reduced pressure rows `14`, `15`:
`2^106`), as a number of bits of a signed slot. -/
def seriesBits (p : ℕ) : ℕ := cond (Nat.ble 14 p) 107 111

/-- The guards of the field `a` at the node `j`: every field series below its bound (so that its
roundings and their offsets need no other check), and every rounded residual row at least its
offset row before the offset is removed, with every slot of the result below `2^bXi`. -/
def fieldGuards (st pst : ℕ → ℕ) (a j : ℕ) : Bool :=
  ((List.range 16).all fun p ↦
      signedGuardCheck R.K.W (seriesBits p) (fLen p + 1) (R.K.fieldSeriesOf st a j p)) &&
    (List.range 3).all fun k ↦
      Nat.ble (R.cst 602 (R.βr - R.cr)) (R.resXiRawOf (R.resRow st pst a j k)) &&
        R.slotsBelow (rLen k) R.bXi (R.resXi st pst a j k)

/-- **The check at the node `j`**: the bounds of the coefficients, every profile series below
`2^105`, the guards of every field, and the packed pairings equal to `lit`. -/
def nodeCheck (st pst : ℕ → ℕ) (j lit : ℕ) : Bool :=
  R.K.coefsOK j && ((List.range 11).all fun p ↦
      signedGuardCheck R.K.W 106 (pLen p + 1) (R.K.profSeriesOf pst j p)) &&
    ((List.range R.K.F).all fun a ↦ R.fieldGuards st pst a j) && R.nodePack st pst j == lit

end ResidualRows

end NavierStokes.Nonuniqueness.Determinant

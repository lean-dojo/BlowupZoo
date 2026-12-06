/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Kernel
public import NavierStokes.Nonuniqueness.Determinant.ResidualKernelRows

/-!
# The even residual kernel: products, residual rows and pairings at one node

The second half of the node program of the even fields, with the widths, roundings and moment
rows of a `ResidualRows`. The profile combinations (`comboAt`) and the products of a field series
with a combination (`prodTerms`) are those of the odd fields, since the residual has the same
form; the layouts have the parities exchanged. A field series has `301` coefficients (even
frequencies) or `300` (odd: the swirl series `8` to `12`); the residual rows of the radial and
polar components have the even frequencies of the window `601` (`601` coefficients, the field-only
part from the slot `150`) and the swirl row the odd ones (`602`, from `151`). The products are
made uniform as in the odd program: the field rows padded to `301` coefficients (an odd series by a
zero coefficient above it for the even residual rows and below it for the odd one) and the
combinations to `302`, so that every product has `602` slots, the top one zero for the even rows.
The reduced pressure rows have `301` coefficients and are widened into the even residual layout
for the mixed pairing. The pairings are formed in slots of width `Wo`, with moment rows at `2^56`
(the rounded rows spread to these slots), and only those of a field with itself: the velocity,
pressure and mixed values of every field and the squared norms of its rounded velocity and
pressure rows (`evNodeVals`), packed into one number (`evNodePack`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics NavierStokes.Nonuniqueness.Determinant
open NavierStokes.Nonuniqueness.Determinant.ResidualKernel (PassGroup)
open NavierStokes.Nonuniqueness.Determinant.ResidualRows (prodTerms onlyTerms)

variable (R : ResidualRows)

/-! ### Field rows -/

/-- The number of coefficients of the even field series `p`: `300` for the odd series `8` to
`12`, `301` for the others. -/
def evFLen (p : ℕ) : ℕ := cond (Nat.ble 8 p && Nat.ble p 12) 300 301

/-- The spread even field series `p` of the field `a` with its low slot, by literal indices. -/
def evFieldSAt (st : ℕ → ℕ) (a j p : ℕ) : ℕ :=
  cond (Nat.beq p 0) (R.spreadS (evFieldSeriesOf R.K st a j 0)) <|
  cond (Nat.beq p 1) (R.spreadS (evFieldSeriesOf R.K st a j 1)) <|
  cond (Nat.beq p 2) (R.spreadS (evFieldSeriesOf R.K st a j 2)) <|
  cond (Nat.beq p 3) (R.spreadS (evFieldSeriesOf R.K st a j 3)) <|
  cond (Nat.beq p 4) (R.spreadS (evFieldSeriesOf R.K st a j 4)) <|
  cond (Nat.beq p 5) (R.spreadS (evFieldSeriesOf R.K st a j 5)) <|
  cond (Nat.beq p 6) (R.spreadS (evFieldSeriesOf R.K st a j 6)) <|
  cond (Nat.beq p 7) (R.spreadS (evFieldSeriesOf R.K st a j 7)) <|
  cond (Nat.beq p 8) (R.spreadS (evFieldSeriesOf R.K st a j 8)) <|
  cond (Nat.beq p 9) (R.spreadS (evFieldSeriesOf R.K st a j 9)) <|
  cond (Nat.beq p 10) (R.spreadS (evFieldSeriesOf R.K st a j 10)) <|
  cond (Nat.beq p 11) (R.spreadS (evFieldSeriesOf R.K st a j 11)) <|
  cond (Nat.beq p 12) (R.spreadS (evFieldSeriesOf R.K st a j 12)) <|
  cond (Nat.beq p 13) (R.spreadS (evFieldSeriesOf R.K st a j 13)) <|
  cond (Nat.beq p 14) (R.spreadS (evFieldSeriesOf R.K st a j 14)) <|
  R.spreadS (evFieldSeriesOf R.K st a j 15)

/-- The spread even field series `fs` (of index `p`, with its low slot) rounded by `2^kf`, offset
by `cf`. -/
def evFieldXOf (fs p : ℕ) : ℕ :=
  Nat.sub (packedRoundComb R.Wp R.K.W (evFLen p + 1) R.kf R.βf [(1, 0, fs)])
    (R.cst (evFLen p + 1) (R.βf - R.cf))

/-- The even field series `p` of the field `a` with its low slot, spread and rounded. -/
def evFieldX (st : ℕ → ℕ) (a j p : ℕ) : ℕ := evFieldXOf R (evFieldSAt R st a j p) p

/-- `evFieldX` by literal indices. -/
def evFieldXAt (st : ℕ → ℕ) (a j p : ℕ) : ℕ :=
  cond (Nat.beq p 0) (evFieldX R st a j 0) <|
  cond (Nat.beq p 1) (evFieldX R st a j 1) <|
  cond (Nat.beq p 2) (evFieldX R st a j 2) <|
  cond (Nat.beq p 3) (evFieldX R st a j 3) <|
  cond (Nat.beq p 4) (evFieldX R st a j 4) <|
  cond (Nat.beq p 5) (evFieldX R st a j 5) <|
  cond (Nat.beq p 6) (evFieldX R st a j 6) <|
  cond (Nat.beq p 7) (evFieldX R st a j 7) <|
  cond (Nat.beq p 8) (evFieldX R st a j 8) <|
  cond (Nat.beq p 9) (evFieldX R st a j 9) <|
  cond (Nat.beq p 10) (evFieldX R st a j 10) <|
  cond (Nat.beq p 11) (evFieldX R st a j 11) <|
  cond (Nat.beq p 12) (evFieldX R st a j 12) <|
  cond (Nat.beq p 13) (evFieldX R st a j 13) <|
  cond (Nat.beq p 14) (evFieldX R st a j 14) <|
  evFieldX R st a j 15

/-- The rounded even field series `x` of index `p` without its low slot, padded to `301`
coefficients: an odd series by a zero coefficient above (`top = true`, the even residual rows)
or below (`top = false`, the odd one). -/
def evPadX (x p : ℕ) (top : Bool) : ℕ :=
  cond (Nat.beq (evFLen p) 301) (Nat.shiftRight x R.Wp)
    (cond top (Nat.add (Nat.shiftRight x R.Wp) (Nat.mul R.cf (2 ^ (R.Wp * 300))))
      (Nat.add (Nat.mul (Nat.shiftRight x R.Wp) (2 ^ R.Wp)) R.cf))

/-- The rounded and padded even field series `p` of the field `a`. -/
def evFieldXp (st : ℕ → ℕ) (a j p : ℕ) (top : Bool) : ℕ :=
  evPadX R (evFieldXAt R st a j p) p top

/-! ### Products and residual rows -/

/-- `∑ X_p G_g` over the products of the component `k`, the padded field rows read from `xp` (an
odd series padded above for the even components `0`, `1`) and the combinations from `cb`. -/
def evProdSumOf (xp : ℕ → Bool → ℕ) (cb : ℕ → ℕ) (k : ℕ) : ℕ :=
  listRowSum ((prodTerms k).map fun t ↦ Nat.mul (xp t.1 (!Nat.beq k 2)) (cb t.2))

/-- `∑ X_p` over the products of the component `k`. -/
def evProdFieldSumOf (xp : ℕ → Bool → ℕ) (k : ℕ) : ℕ :=
  listRowSum ((prodTerms k).map fun t ↦ xp t.1 (!Nat.beq k 2))

/-- The field-only series of index `p` from its spread row `fs` (with its low slot), without the
low slot, its offset brought down to `cF`. -/
def evOnlyFOf (fs p : ℕ) : ℕ :=
  Nat.sub (Nat.shiftRight fs R.Wp) (R.cst (evFLen p) (slotBias R.K.W - R.cF))

/-- The position of the field-only part of the component `k` in the residual row: `150` for the
even components, `151` for the odd one. -/
def evOnlyOff (k : ℕ) : ℕ := cond (Nat.beq k 2) 151 150

/-- The field-only series of the component `k` at the product scale, in its place, the spread
series read from `fs`. -/
def evOnlyRowOf (fs : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.mul (listRowSum ((onlyTerms k).map fun p ↦ evOnlyFOf R (fs p) p))
    (2 ^ (R.sF + R.Wp * evOnlyOff k))

/-- The residual row of the component `k` at the product scale, `602` slots
`2^(wR - 1) + value` (the top one zero for the even components), from the padded field rows `xp`,
the spread field series `fs` and the combinations `cb`. -/
def evResRowOf (xp : ℕ → Bool → ℕ) (fs cb : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.sub
    (Nat.add (Nat.add (evProdSumOf xp cb k) (evOnlyRowOf R fs k))
      (Nat.add (Nat.mul ((prodTerms k).length * R.cf * R.cg)
        (Nat.mul (R.cst 301 1) (R.cst 302 1))) (R.cst 602 (2 ^ (R.wR - 1)))))
    (Nat.add (Nat.add (Nat.mul R.cg (Nat.mul (evProdFieldSumOf xp k) (R.cst 302 1)))
      (Nat.mul R.cf (R.prodComboOnesOf cb k)))
      (Nat.mul ((onlyTerms k).length * R.cF)
        (Nat.mul (R.cst (evFLen ((onlyTerms k).headD 0)) 1) (2 ^ (R.sF + R.Wp * evOnlyOff k)))))

/-- The residual row of the component `k` of the field `a` at the node `j`. -/
def evResRow (st pst : ℕ → ℕ) (a j k : ℕ) : ℕ :=
  evResRowOf R (evFieldXp R st a j) (evFieldSAt R st a j) (R.comboAt pst j) k

/-- The number of coefficients of the residual row of the component `k`. -/
def evRLen (k : ℕ) : ℕ := cond (Nat.beq k 2) 602 601

/-- A residual row of the component `k` rounded to the pairing scale, offset by `cr`, its
`evRLen k` coefficients. -/
def evResXiOf (r k : ℕ) : ℕ :=
  Nat.mod (Nat.sub (R.resXiRawOf r) (R.cst 602 (R.βr - R.cr))) (2 ^ (R.Wp * evRLen k))

/-- The rounded residual row of the component `k` of the field `a`. -/
def evResXi (st pst : ℕ → ℕ) (a j k : ℕ) : ℕ := evResXiOf R (evResRow R st pst a j k) k

/-- A spread reduced pressure gradient row (with its low slot) rounded, offset by `cp`, without
its low slot: `301` coefficients. -/
def evPressYOf (fs : ℕ) : ℕ :=
  Nat.shiftRight (Nat.sub (packedRoundComb R.Wp R.K.W 302 R.kp R.βp [(1, 0, fs)])
    (R.cst 302 (R.βp - R.cp))) R.Wp

/-- The reduced pressure gradient row `k` of the field `a`. -/
def evPressY (st : ℕ → ℕ) (a j k : ℕ) : ℕ := evPressYOf R (evFieldSAt R st a j (14 + k))

/-! ### Pairings

The rounded rows are spread from slots of width `Wp` to slots of width `Wo` (`evSpreadQ`), where the
moment kernel at `2^56` (`R.c0`, `R.nuR`, `R.nuE`, `R.nuP`) is applied and the pairings are formed;
the squared norms of the rounded rows (their pairings with themselves without the kernel) are
formed too. -/

/-- A rounded row spread from slots of width `Wp` to slots of width `Wo`. -/
def evSpreadQ (x : ℕ) : ℕ := spread R.Wp R.Wo 10 x

/-- The row of `n` slots `c` of width `Wo`. -/
def evCstQ (n c : ℕ) : ℕ := constSlots R.Wo n c

/-- The spread rounded residual row of the component `k` of the field `a`. -/
def evResXiQ (st pst : ℕ → ℕ) (a j k : ℕ) : ℕ := evSpreadQ R (evResXi R st pst a j k)

/-- The spread reduced pressure gradient row `k` of the field `a`. -/
def evPressYQ (st : ℕ → ℕ) (a j k : ℕ) : ℕ := evSpreadQ R (evPressY R st a j k)

/-- A spread reduced pressure row in the even residual layout (`601` coefficients from `150`), the
other slots offset by `cp`. -/
def evPressYwOf (yq : ℕ) : ℕ :=
  Nat.add (Nat.mul yq (2 ^ (R.Wo * 150)))
    (Nat.add (evCstQ R 150 R.cp) (Nat.mul (evCstQ R 150 R.cp) (2 ^ (R.Wo * 451))))

/-- The applied row of a spread rounded residual row of the component `k`. -/
def evResUOf (xq k : ℕ) : ℕ :=
  cond (Nat.beq k 2) (laurentApply R.Wo 602 R.c0 R.nuR R.cstR xq)
    (laurentApply R.Wo 601 R.c0 R.nuE R.cstE xq)

/-- The applied spread reduced pressure row on the pressure window. -/
def evPressVOf (yq : ℕ) : ℕ := laurentApply R.Wo 301 R.c0 R.nuP R.cstP yq

/-- The applied widened reduced pressure row on the even residual window. -/
def evPressVwOf (ywq : ℕ) : ℕ := laurentApply R.Wo 601 R.c0 R.nuE R.cstM ywq

/-- `laurentGramValue Wo q c d X U + 2^(Wo-2)` in natural numbers. -/
def evGramN (q c d X U : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (laurentPairSlot R.Wo q X U) (Nat.mul (Nat.mul q c) d))
      (2 ^ (R.Wo - 2)))
    (Nat.add (Nat.mul d (laurentRowSum R.Wo q X)) (Nat.mul c (laurentRowSum R.Wo q U)))

/-- The velocity pairing (the cosine component minus the sine ones) of the spread rounded
residual rows `xi` and the applied rows `u`, plus `2^(Wo-2)`. -/
def evVelPairOf (xi u : ℕ → ℕ) : ℕ :=
  Nat.sub (Nat.add (evGramN R 601 R.cr R.dR (xi 0) (u 0)) (2 ^ (R.Wo - 1)))
    (Nat.add (evGramN R 601 R.cr R.dR (xi 1) (u 1)) (evGramN R 602 R.cr R.dR (xi 2) (u 2)))

/-- The pressure pairing of the spread rounded rows `y` and the applied rows `v`, without the
factor `cos² β`, plus `2^(Wo-2)`. -/
def evPressPairOf (y v : ℕ → ℕ) : ℕ :=
  Nat.sub (Nat.add (evGramN R 301 R.cp R.dP (y 0) (v 0)) (2 ^ (R.Wo - 2)))
    (evGramN R 301 R.cp R.dP (y 1) (v 1))

/-- The mixed pairing of the spread rounded residual rows `xi` and the applied widened pressure
rows `vw`, plus `2^(Wo-2)`. -/
def evMixPairOf (xi vw : ℕ → ℕ) : ℕ :=
  Nat.sub (Nat.add (evGramN R 601 R.cr R.dM (xi 0) (vw 0)) (2 ^ (R.Wo - 2)))
    (evGramN R 601 R.cr R.dM (xi 1) (vw 1))

/-- The squared norm `∑_k ‖ξ_k‖²` of the spread rounded residual rows, plus `2^(Wo-2)`: the
cosine row paired with itself minus the sine rows paired with themselves. -/
def evVelNormOf (xi : ℕ → ℕ) : ℕ :=
  Nat.sub (Nat.add (evGramN R 601 R.cr R.cr (xi 0) (xi 0)) (2 ^ (R.Wo - 1)))
    (Nat.add (evGramN R 601 R.cr R.cr (xi 1) (xi 1)) (evGramN R 602 R.cr R.cr (xi 2) (xi 2)))

/-- The squared norm `∑_k ‖y_k‖²` of the spread rounded pressure rows, plus `2^(Wo-2)`. -/
def evPressNormOf (y : ℕ → ℕ) : ℕ :=
  Nat.sub (Nat.add (evGramN R 301 R.cp R.cp (y 0) (y 0)) (2 ^ (R.Wo - 2)))
    (evGramN R 301 R.cp R.cp (y 1) (y 1))

/-- The velocity pairing of the field `a` with itself at the node `j`. -/
def evVelPair (st pst : ℕ → ℕ) (j a : ℕ) : ℕ :=
  evVelPairOf R (evResXiQ R st pst a j) fun k ↦ evResUOf R (evResXiQ R st pst a j k) k

/-- The pressure pairing of the field `a` with itself at the node `j`. -/
def evPressPair (st : ℕ → ℕ) (j a : ℕ) : ℕ :=
  evPressPairOf R (evPressYQ R st a j) fun k ↦ evPressVOf R (evPressYQ R st a j k)

/-- The mixed pairing of the field `a` with itself at the node `j`. -/
def evMixPair (st pst : ℕ → ℕ) (j a : ℕ) : ℕ :=
  evMixPairOf R (evResXiQ R st pst a j) fun k ↦
    evPressVwOf R (evPressYwOf R (evPressYQ R st a j k))

/-- The squared norm of the residual rows of the field `a` at the node `j`. -/
def evVelNorm (st pst : ℕ → ℕ) (j a : ℕ) : ℕ := evVelNormOf R (evResXiQ R st pst a j)

/-- The squared norm of the pressure rows of the field `a` at the node `j`. -/
def evPressNorm (st : ℕ → ℕ) (j a : ℕ) : ℕ := evPressNormOf R (evPressYQ R st a j)

/-- The values of `F` fields, each with itself, from the value functions: the velocity, pressure
and mixed pairings and the two squared norms. -/
def evNodeValsOf (F : ℕ) (vel press mix vn pn : ℕ → ℕ) : List ℕ :=
  (List.range F).map vel ++ (List.range F).map press ++ (List.range F).map mix ++
    (List.range F).map vn ++ (List.range F).map pn

/-- The values at the node `j`, each plus `2^(Wo-2)`. -/
def evNodeVals (st pst : ℕ → ℕ) (j : ℕ) : List ℕ :=
  evNodeValsOf R.K.F (evVelPair R st pst j) (evPressPair R st j) (evMixPair R st pst j)
    (evVelNorm R st pst j) (evPressNorm R st j)

/-! ### The compiled code of the node -/

/-- The mode values `evModeNat K tr j m`, `m < n`, the quotient recursions (`tr = 3, 5`) run
once. -/
def evModeArray (tr j n : ℕ) : Array ℕ :=
  cond (Nat.beq tr 3)
    ((List.range n).foldl (fun (acc : Array ℕ × ℕ) m ↦
      let q := cond (Nat.beq m 0) (evModeNat R.K 3 j 0)
        (Nat.sub (Nat.add acc.2 (Nat.mul 2 (R.K.rawTrig 0 (2 * (m - 1) + 3) j))) (2 ^ 64))
      (acc.1.push q, q)) (#[], 0)).1 <|
  cond (Nat.beq tr 5)
    ((List.range n).foldl (fun (acc : Array ℕ × ℕ) m ↦
      let q := cond (Nat.beq m 0) (evModeNat R.K 5 j 0)
        (Nat.sub (Nat.add (Nat.mul 2 R.K.α) (Nat.mul 2 (R.K.rawTrig 0 (2 * (m - 1) + 2) j)))
          (Nat.add acc.2 (2 ^ 64)))
      (acc.1.push q, q)) (#[], 0)).1
    ((List.range n).toArray.map (evModeNat R.K tr j))

/-- The packed pairings at the node `j` with every intermediate row computed once: the compiled
code of `evNodePack`, computing the first-stage vectors of the node itself (so it agrees with
`evNodePack st pst j` for `st = fun v ↦ evStage1 K v j` and `pst = fun v ↦ K.profStage1 v j`,
the arguments of the node checks). It ignores `st` and `pst`, so it is valid only for these
arguments. The kernel never runs it: kernel checks reduce `evNodePack` itself. -/
def evNodePackImpl (_st _pst : ℕ → ℕ) (j : ℕ) : ℕ :=
  let K := R.K
  let mF := ResidualRows.spreadMasks K.w₁ K.Ws K.lg
  let mA := ResidualRows.spreadMasks K.wA K.WsA K.lg
  let mS := ResidualRows.spreadMasks K.W R.Wp R.lgP
  let modeA := (List.range 7).toArray.map fun tr ↦ evModeArray R tr j (K.M + 2)
  let pmodeA := (List.range 2).toArray.map fun tr ↦
    (List.range (K.MA + 1)).toArray.map (K.profModeNat tr j)
  let stage := fun (src tr : ℕ) ↦ packedRevComb K.w₁ (K.F * K.L) (evNrows K src) K.α
    (fun m ↦ (modeA[tr]!)[m]!) (K.data src) (K.dataSum src)
  let stA : Array ℕ := #[stage 0 0, stage 0 1, stage 0 2, stage 0 3, stage 1 0, stage 1 1,
    stage 1 2, stage 1 3, stage 2 0, stage 2 1, stage 2 2, stage 2 3, stage 3 4, stage 3 5,
    stage 4 6, stage 5 6, stage 6 6]
  let pstage := fun (src tr : ℕ) ↦ packedRevComb K.wA K.L (K.pnrows src) K.αA
    (fun m ↦ (pmodeA[tr]!)[m]!) (K.pdata src) (K.pdataSum src)
  let pstA := #[pstage 0 0, pstage 0 1, pstage 1 0, pstage 1 1, pstage 2 0, pstage 2 1].map
    (ResidualRows.spreadFast K.wA K.WsA K.lg mA)
  let psA := (List.range 11).toArray.map fun p ↦
    Nat.shiftRight (ResidualRows.spreadFast K.W R.Wp R.lgP mS
      (ResidualRows.seriesFast K.W K.WsA K.L K.β₀A 194 K.wA (fun v ↦ pstA[v]!) K.pfam K.pfamSum
        K.pfamLen [K.profProgram j p])) R.Wp
  let cbA := (List.range 14).toArray.map fun g ↦ R.comboPOf (fun p ↦ psA[p]!) g
  let rows := (List.range K.F).toArray.map fun a ↦
    let segA := (List.range 17).toArray.map fun v ↦
      ResidualRows.spreadFast K.w₁ K.Ws K.lg mF (slot (K.w₁ * K.L) a stA[v]!)
    let fsA := (List.range 16).toArray.map fun p ↦
      ResidualRows.spreadFast K.W R.Wp R.lgP mS
        (ResidualRows.seriesFast K.W K.Ws K.L K.β₀ 83 K.w₁ (fun v ↦ segA[v]!) K.fam K.famSum
          K.famLen (evFieldProgram K j p))
    let xA := (List.range 16).toArray.map fun p ↦ evFieldXOf R fsA[p]! p
    let xi := (List.range 3).toArray.map fun k ↦
      evResXiOf R (evResRowOf R (fun p top ↦ evPadX R xA[p]! p top) (fun p ↦ fsA[p]!)
        (fun g ↦ cbA[g]!) k) k
    let xq := xi.map (evSpreadQ R)
    let u := (List.range 3).toArray.map fun k ↦ evResUOf R xq[k]! k
    let y := (List.range 2).toArray.map fun k ↦ evSpreadQ R (evPressYOf R fsA[14 + k]!)
    let v := y.map (evPressVOf R)
    let vw := y.map fun yk ↦ evPressVwOf R (evPressYwOf R yk)
    (evVelPairOf R (fun k ↦ xq[k]!) (fun k ↦ u[k]!),
      evPressPairOf R (fun k ↦ y[k]!) (fun k ↦ v[k]!),
      evMixPairOf R (fun k ↦ xq[k]!) (fun k ↦ vw[k]!),
      evVelNormOf R (fun k ↦ xq[k]!), evPressNormOf R (fun k ↦ y[k]!))
  ResidualRows.packNats R.Wo (evNodeValsOf K.F (fun a ↦ (rows[a]!).1) (fun a ↦ (rows[a]!).2.1)
    (fun a ↦ (rows[a]!).2.2.1) (fun a ↦ (rows[a]!).2.2.2.1) (fun a ↦ (rows[a]!).2.2.2.2))

/-- The packed pairings at the node `j`. Compiled code runs `evNodePackImpl`, which agrees with
this definition only for the arguments of the node checks; the kernel reduces this definition. -/
@[implemented_by evNodePackImpl]
def evNodePack (st pst : ℕ → ℕ) (j : ℕ) : ℕ := ResidualRows.packNats R.Wo (evNodeVals R st pst j)

/-- The guard bound of the even field series `p`: `2^126` (the reduced pressure rows `14`, `15`:
`2^122`), as a number of bits of a signed slot. -/
def evSeriesBits (p : ℕ) : ℕ := cond (Nat.ble 14 p) 123 127

/-- Every slot of the scalar row `S` of a group is within `2^80` of the offset `β₀`: `S` is at least
the row of `β₀ - 2^80` and every slot of the difference is below `2^81`. -/
def evScalarGuard (S : ℕ) : Bool :=
  Nat.ble (constSlots R.K.Ws R.K.L (R.K.β₀ - 2 ^ 80)) S &&
    Nat.land (Nat.sub S (constSlots R.K.Ws R.K.L (R.K.β₀ - 2 ^ 80)))
      (guardMask R.K.Ws 81 R.K.L) == 0

/-- The guards of the field `a` at the node `j`: every scalar of every group within `2^80` of its
offset, every even field series below its bound, and every rounded residual row at least its
offset row before the offset is removed, with every slot of the result below `2^bXi`. -/
def evFieldGuards (st pst : ℕ → ℕ) (a j : ℕ) : Bool :=
  ((List.range 16).all fun p ↦ (evFieldProgram R.K j p).all fun g ↦
      evScalarGuard R (evGroupScalars R.K st a g.1)) &&
  ((List.range 16).all fun p ↦
      signedGuardCheck R.K.W (evSeriesBits p) (evFLen p + 1)
        (evFieldSeriesOf R.K st a j p)) &&
    (List.range 3).all fun k ↦
      Nat.ble (R.cst 602 (R.βr - R.cr)) (R.resXiRawOf (evResRow R st pst a j k)) &&
        R.slotsBelow (evRLen k) R.bXi (evResXi R st pst a j k)

/-- **The check at the node `j`**: the bounds of the coefficients, every profile series below
`2^105`, the guards of every field, and the packed pairings equal to `lit`. -/
def evNodeCheck (st pst : ℕ → ℕ) (j lit : ℕ) : Bool :=
  evCoefsOK R.K j && ((List.range 11).all fun p ↦
      signedGuardCheck R.K.W 106 (ResidualRows.pLen p + 1) (R.K.profSeriesOf pst j p)) &&
    ((List.range R.K.F).all fun a ↦ evFieldGuards R st pst a j) && evNodePack R st pst j == lit

end NavierStokes.Nonuniqueness.EvenResidual

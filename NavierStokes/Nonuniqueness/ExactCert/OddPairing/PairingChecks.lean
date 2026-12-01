/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodesAll
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.PairingEnclosure
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.IntervalCases

/-!
# The pairings of the raw residual columns with `v̄`, and the norm of the stored eigenfunction

## Motivation

The bound (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is reduced to two
propositions of enclosures (`OddMatrix.AuxiliaryEnclosures`). Is the second one true: are the 25
pairings `⟨E_j, v̄⟩` of the raw residual columns at the stored eigenvalue at most `99 · 10⁻⁶` in
absolute value? And how near `1` is the norm of the stored eigenfunction?

## The idea

`PairingEnclosure.lean` gives both from the passed tests of all 8032 nodes of the mesh `2008`
(`node_checks`, the family of this folder), bounds of the stored caps, comparisons of block
sums over the nodes with stored integers, and comparisons of rational numbers formed from the
stored integers. Here the kernel runs these checks on the stored values `storedNode`: one sum
over the 8032 nodes for each stored integer, and one comparison of rational numbers for each
end. The stored integers are the sums themselves, printed once by the interpreter; they prove
nothing.

## Main results

One example, the November data.

* `storedCapX_le`, `storedCapY_le`, `weightAbsSum_le`, `pairingLowerBound_le_0` to
  `le_pairingUpperBound_24`, `massLowerBound_le`, `le_massUpperBound`: the kernel sums.
* `pairingQ_mem`, `massQ_mem`: the comparisons of rational numbers.
* `abs_integral_inner_rawResidualOddAt_vbar_le` (no hypothesis): `|∫ ⟨E_j, v̄⟩| ≤ 99 · 10⁻⁶` for
  every `j`, the field `pairings` of `OddMatrix.AuxiliaryEnclosures`.
* `abs_inv_rawNorm_sub_one_le_d9` (no hypothesis): `|‖v_raw‖⁻¹ - 1| ≤ 10⁻⁹`.

## Relations

`node_checks` (`NodesAll.lean`), `abs_integral_inner_rawResidualOddAt_vbar_le_of_nodeChecks`,
`abs_inv_rawNorm_sub_one_le_of_nodeChecks` (`PairingEnclosure.lean`). The second result sharpens
`OddFields.abs_inv_rawNorm_sub_one_le` (`2.001 · 10⁻⁶`, `ExactCert/OddFields/CrossFinal.lean`).

## What stays open

Nothing of the pairings. The other field of `OddMatrix.AuxiliaryEnclosures`, the residual of
the solve, is in `ExactCert/AuxSolve/SolveResidual.lean`, and (4.87) in
`ExactCert/OddMatrix/OddFamilyBounds.lean`.

Written by `Computation/Exact/generate-odd-pairing-totals.py`; do not edit.
-/

@[expose] public noncomputable section

-- the declarations are elaborated one after the other, so that no two kernel sums run at once
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics MeasureTheory NavierStokes.Nonuniqueness.Exact.November
open NavierStokes.Nonuniqueness.Exact.RowPairing
open scoped RealInnerProductSpace

/-! ### The stored bounds -/

/-- The stored lower bounds of the block sums of the 25 pairings. -/
def pairingLowerBound (j : ℕ) : ℤ :=
  match j with
  | 0 => (-1352631144042642603987923691431568761722324823067502331262858367598592)
  | 1 => 1223099129029975156603882226738480840179073717943302316006949062180864
  | 2 => 347462588742107019756896564584666601071119193230439630948090874167296
  | 3 => (-305699293155112804108997572246075688469329806713994410501915589738496)
  | 4 => (-310415781431583748386069242621556008801924514468060404312475103657984)
  | 5 => 197476890410514386325362150998658588271607653575521835681937205755904
  | 6 => (-148263397976620665553402860393509834300259685244281281361363429490688)
  | 7 => 74655923447964800801338428875617886366479995570927293939931613757440
  | 8 => (-150515694063230360248846453745868789794212731325132300554894875557888)
  | 9 => 74369070449938305143394161469673082823578736965463538534819861364736
  | 10 => (-98023132455362303229893074120724476434733171234425790637448680701952)
  | 11 => 38504305411673393203406656295280952126401684671660913222327684038656
  | 12 => 39275434439089282985860700648496843583360905602161544624015484649472
  | 13 => (-39601143856784923971823359693514095166979880028237199001794077786112)
  | 14 => (-57862401392912253021210454985098273965303590522708325646376328232960)
  | 15 => (-559419894518557766675780658343409066714270885046957391573558493184)
  | 16 => 50673026702619947577661252329786699380788871781187481601363098468352
  | 17 => (-7084904565577322049992035767990719508974539284549719782900774207488)
  | 18 => (-23529062552441696205997125782828757641328749868254605876252360310784)
  | 19 => 31586664464350215930230515067753626383151741776339869778075734507520
  | 20 => (-4961911476457857837708855227915930511221163985312177249842957910016)
  | 21 => (-34256010832278214129937139503198932336576227778710994545747894992896)
  | 22 => (-8860606967478326720984852732270687513724472690255753108945100603392)
  | 23 => (-20155602537133527576056377506781855730933050807372760525316481351680)
  | 24 => (-458795472480052538547328199183389340756285043481995142650140819456)
  | _ => 0

/-- The stored upper bounds of the block sums of the 25 pairings. -/
def pairingUpperBound (j : ℕ) : ℤ :=
  match j with
  | 0 => (-1352631143963943630386222040210682298374484313627537569620630188326912)
  | 1 => 1223099129104490253093732631770572005515214067481907857426756864573440
  | 2 => 347462588791106338165360596557146131429673895326146425548976729096192
  | 3 => (-305699293107142338489995289533018363284917866147332613300734463574016)
  | 4 => (-310415781383608309038128300963567021759262890560393891262337770323968)
  | 5 => 197476890455151537167759811484640350331726977580937775476852540833792
  | 6 => (-148263397933356561960404612685250273512607917579340439023422971838464)
  | 7 => 74655923489028237913609293977475671465993209765688214872704830930944
  | 8 => (-150515694019929557311200520466622174370645562008947974561259675713536)
  | 9 => 74369070490987013860506362342687216685494830699633363491467590369280
  | 10 => (-98023132413570950085125216586978838529424691188426131911044293984256)
  | 11 => 38504305451670835333529450636899140994910774846671754425462866051072
  | 12 => 39275434479139381126650986093181041034285134048456085090975103320064
  | 13 => (-39601143816767010540061599382372900270782827368806010434358886793216)
  | 14 => (-57862401352297433092491580711036455029514788798140915392537060966400)
  | 15 => (-559419855292474771831489072096222169338473259921979359249767071744)
  | 16 => 50673026742991021806611164162024998407371026754988122721737833971712
  | 17 => (-7084904526150991799661463718478898945360307446435356440669211066368)
  | 18 => (-23529062512889863295307103382366172240571951559438008702344519221248)
  | 19 => 31586664504262919092728891807391960564757463779412978937791250432000
  | 20 => (-4961911437257636017993023227151833439832283789697210618508384141312)
  | 21 => (-34256010792394677751401022907837258754389244303421942880733606445056)
  | 22 => (-8860606928182109846065048457602814068832645628711828497168011886592)
  | 23 => (-20155602497652478479337440861845025124149869854663154427935527534592)
  | 24 => (-458795433275568286470404059236492968260504830065413594435437985792)
  | _ => 0

/-- The stored bound of the sum of the larger absolute ends of the weights. -/
def weightAbsBound : ℕ :=
  25611573953948945903052773315850361511113442346405986304

/-- The stored lower bound of the block sum of the forms `⟨V, V⟩`. -/
def massLowerBound : ℤ :=
  140367020736591373425782853165169851949941240879976211783221847785472

/-- The stored upper bound of the block sum of the forms `⟨V, V⟩`. -/
def massUpperBound : ℤ :=
  140367020745343547184793213616917312974461486392084160118217626353664

/-! ### The kernel sums -/

/-- The stored caps of all 8032 nodes are at most `2^236` (residual rows) and `2^76`
(velocity rows): one kernel check over the nodes. -/
theorem storedCap_check : natAll 8032 (fun a ↦
    Nat.ble (storedCapX (storedNode a)) (Nat.pow 2 236) &&
      Nat.ble (storedCapY (storedNode a)) (Nat.pow 2 76)) = true := by
  cega

/-- The sum of the larger absolute ends of the weights is at most its stored bound (kernel). -/
theorem weightAbsSum_le : weightAbsSum ≤ weightAbsBound := by
  cega

/-- The lower block sum of the field `0` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_0 :
    pairingLowerBound 0 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 0)
      (fun a ↦ pairingHighGrid (storedNode a) 0) := by
  cega

/-- The lower block sum of the field `1` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_1 :
    pairingLowerBound 1 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 1)
      (fun a ↦ pairingHighGrid (storedNode a) 1) := by
  cega

/-- The lower block sum of the field `2` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_2 :
    pairingLowerBound 2 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 2)
      (fun a ↦ pairingHighGrid (storedNode a) 2) := by
  cega

/-- The lower block sum of the field `3` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_3 :
    pairingLowerBound 3 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 3)
      (fun a ↦ pairingHighGrid (storedNode a) 3) := by
  cega

/-- The lower block sum of the field `4` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_4 :
    pairingLowerBound 4 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 4)
      (fun a ↦ pairingHighGrid (storedNode a) 4) := by
  cega

/-- The lower block sum of the field `5` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_5 :
    pairingLowerBound 5 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 5)
      (fun a ↦ pairingHighGrid (storedNode a) 5) := by
  cega

/-- The lower block sum of the field `6` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_6 :
    pairingLowerBound 6 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 6)
      (fun a ↦ pairingHighGrid (storedNode a) 6) := by
  cega

/-- The lower block sum of the field `7` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_7 :
    pairingLowerBound 7 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 7)
      (fun a ↦ pairingHighGrid (storedNode a) 7) := by
  cega

/-- The lower block sum of the field `8` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_8 :
    pairingLowerBound 8 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 8)
      (fun a ↦ pairingHighGrid (storedNode a) 8) := by
  cega

/-- The lower block sum of the field `9` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_9 :
    pairingLowerBound 9 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 9)
      (fun a ↦ pairingHighGrid (storedNode a) 9) := by
  cega

/-- The lower block sum of the field `10` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_10 :
    pairingLowerBound 10 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 10)
      (fun a ↦ pairingHighGrid (storedNode a) 10) := by
  cega

/-- The lower block sum of the field `11` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_11 :
    pairingLowerBound 11 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 11)
      (fun a ↦ pairingHighGrid (storedNode a) 11) := by
  cega

/-- The lower block sum of the field `12` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_12 :
    pairingLowerBound 12 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 12)
      (fun a ↦ pairingHighGrid (storedNode a) 12) := by
  cega

/-- The lower block sum of the field `13` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_13 :
    pairingLowerBound 13 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 13)
      (fun a ↦ pairingHighGrid (storedNode a) 13) := by
  cega

/-- The lower block sum of the field `14` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_14 :
    pairingLowerBound 14 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 14)
      (fun a ↦ pairingHighGrid (storedNode a) 14) := by
  cega

/-- The lower block sum of the field `15` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_15 :
    pairingLowerBound 15 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 15)
      (fun a ↦ pairingHighGrid (storedNode a) 15) := by
  cega

/-- The lower block sum of the field `16` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_16 :
    pairingLowerBound 16 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 16)
      (fun a ↦ pairingHighGrid (storedNode a) 16) := by
  cega

/-- The lower block sum of the field `17` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_17 :
    pairingLowerBound 17 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 17)
      (fun a ↦ pairingHighGrid (storedNode a) 17) := by
  cega

/-- The lower block sum of the field `18` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_18 :
    pairingLowerBound 18 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 18)
      (fun a ↦ pairingHighGrid (storedNode a) 18) := by
  cega

/-- The lower block sum of the field `19` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_19 :
    pairingLowerBound 19 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 19)
      (fun a ↦ pairingHighGrid (storedNode a) 19) := by
  cega

/-- The lower block sum of the field `20` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_20 :
    pairingLowerBound 20 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 20)
      (fun a ↦ pairingHighGrid (storedNode a) 20) := by
  cega

/-- The lower block sum of the field `21` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_21 :
    pairingLowerBound 21 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 21)
      (fun a ↦ pairingHighGrid (storedNode a) 21) := by
  cega

/-- The lower block sum of the field `22` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_22 :
    pairingLowerBound 22 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 22)
      (fun a ↦ pairingHighGrid (storedNode a) 22) := by
  cega

/-- The lower block sum of the field `23` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_23 :
    pairingLowerBound 23 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 23)
      (fun a ↦ pairingHighGrid (storedNode a) 23) := by
  cega

/-- The lower block sum of the field `24` is at least its stored bound (kernel). -/
theorem pairingLowerBound_le_24 :
    pairingLowerBound 24 ≤ quarterSumLower (fun a ↦ pairingLowGrid (storedNode a) 24)
      (fun a ↦ pairingHighGrid (storedNode a) 24) := by
  cega

/-- The upper block sum of the field `0` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_0 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 0)
      (fun a ↦ pairingHighGrid (storedNode a) 0) ≤
      pairingUpperBound 0 := by
  cega

/-- The upper block sum of the field `1` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_1 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 1)
      (fun a ↦ pairingHighGrid (storedNode a) 1) ≤
      pairingUpperBound 1 := by
  cega

/-- The upper block sum of the field `2` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_2 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 2)
      (fun a ↦ pairingHighGrid (storedNode a) 2) ≤
      pairingUpperBound 2 := by
  cega

/-- The upper block sum of the field `3` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_3 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 3)
      (fun a ↦ pairingHighGrid (storedNode a) 3) ≤
      pairingUpperBound 3 := by
  cega

/-- The upper block sum of the field `4` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_4 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 4)
      (fun a ↦ pairingHighGrid (storedNode a) 4) ≤
      pairingUpperBound 4 := by
  cega

/-- The upper block sum of the field `5` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_5 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 5)
      (fun a ↦ pairingHighGrid (storedNode a) 5) ≤
      pairingUpperBound 5 := by
  cega

/-- The upper block sum of the field `6` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_6 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 6)
      (fun a ↦ pairingHighGrid (storedNode a) 6) ≤
      pairingUpperBound 6 := by
  cega

/-- The upper block sum of the field `7` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_7 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 7)
      (fun a ↦ pairingHighGrid (storedNode a) 7) ≤
      pairingUpperBound 7 := by
  cega

/-- The upper block sum of the field `8` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_8 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 8)
      (fun a ↦ pairingHighGrid (storedNode a) 8) ≤
      pairingUpperBound 8 := by
  cega

/-- The upper block sum of the field `9` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_9 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 9)
      (fun a ↦ pairingHighGrid (storedNode a) 9) ≤
      pairingUpperBound 9 := by
  cega

/-- The upper block sum of the field `10` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_10 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 10)
      (fun a ↦ pairingHighGrid (storedNode a) 10) ≤
      pairingUpperBound 10 := by
  cega

/-- The upper block sum of the field `11` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_11 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 11)
      (fun a ↦ pairingHighGrid (storedNode a) 11) ≤
      pairingUpperBound 11 := by
  cega

/-- The upper block sum of the field `12` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_12 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 12)
      (fun a ↦ pairingHighGrid (storedNode a) 12) ≤
      pairingUpperBound 12 := by
  cega

/-- The upper block sum of the field `13` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_13 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 13)
      (fun a ↦ pairingHighGrid (storedNode a) 13) ≤
      pairingUpperBound 13 := by
  cega

/-- The upper block sum of the field `14` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_14 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 14)
      (fun a ↦ pairingHighGrid (storedNode a) 14) ≤
      pairingUpperBound 14 := by
  cega

/-- The upper block sum of the field `15` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_15 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 15)
      (fun a ↦ pairingHighGrid (storedNode a) 15) ≤
      pairingUpperBound 15 := by
  cega

/-- The upper block sum of the field `16` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_16 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 16)
      (fun a ↦ pairingHighGrid (storedNode a) 16) ≤
      pairingUpperBound 16 := by
  cega

/-- The upper block sum of the field `17` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_17 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 17)
      (fun a ↦ pairingHighGrid (storedNode a) 17) ≤
      pairingUpperBound 17 := by
  cega

/-- The upper block sum of the field `18` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_18 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 18)
      (fun a ↦ pairingHighGrid (storedNode a) 18) ≤
      pairingUpperBound 18 := by
  cega

/-- The upper block sum of the field `19` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_19 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 19)
      (fun a ↦ pairingHighGrid (storedNode a) 19) ≤
      pairingUpperBound 19 := by
  cega

/-- The upper block sum of the field `20` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_20 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 20)
      (fun a ↦ pairingHighGrid (storedNode a) 20) ≤
      pairingUpperBound 20 := by
  cega

/-- The upper block sum of the field `21` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_21 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 21)
      (fun a ↦ pairingHighGrid (storedNode a) 21) ≤
      pairingUpperBound 21 := by
  cega

/-- The upper block sum of the field `22` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_22 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 22)
      (fun a ↦ pairingHighGrid (storedNode a) 22) ≤
      pairingUpperBound 22 := by
  cega

/-- The upper block sum of the field `23` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_23 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 23)
      (fun a ↦ pairingHighGrid (storedNode a) 23) ≤
      pairingUpperBound 23 := by
  cega

/-- The upper block sum of the field `24` is at most its stored bound (kernel). -/
theorem le_pairingUpperBound_24 :
    quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) 24)
      (fun a ↦ pairingHighGrid (storedNode a) 24) ≤
      pairingUpperBound 24 := by
  cega

/-- The lower block sum of the forms `⟨V, V⟩` is at least its stored bound (kernel). -/
theorem massLowerBound_le :
    massLowerBound ≤
      quarterSumLower (fun a ↦ normLowGrid (storedNode a))
        (fun a ↦ normHighGrid (storedNode a)) := by
  cega

/-- The upper block sum of the forms `⟨V, V⟩` is at most its stored bound (kernel). -/
theorem le_massUpperBound :
    quarterSumUpper (fun a ↦ normLowGrid (storedNode a))
      (fun a ↦ normHighGrid (storedNode a)) ≤
      massUpperBound := by
  cega

/-! ### The comparisons of rational numbers -/

/-- **The rational ends of the 25 pairings `∫ ⟨R_j, v_raw⟩` are within `45 · 10⁻⁶` of
`μ_j - sourcePairingQ j` and at most `21` in absolute value**: a comparison of rational numbers
by the kernel, on the stored bounds. -/
theorem pairingQ_mem : ∀ j : Fin 25,
    (binary64DyadicValue (Data.InverseOdd.multiplier j) - sourcePairingQ j - 45 / 10 ^ 6 ≤
        pairingLowQ (pairingLowerBound j) weightAbsBound (2 ^ 236) (2 ^ 76) ∧
      pairingHighQ (pairingUpperBound j) weightAbsBound (2 ^ 236) (2 ^ 76) ≤
        binary64DyadicValue (Data.InverseOdd.multiplier j) - sourcePairingQ j + 45 / 10 ^ 6) ∧
      (-21 ≤ pairingLowQ (pairingLowerBound j) weightAbsBound (2 ^ 236) (2 ^ 76) ∧
        pairingHighQ (pairingUpperBound j) weightAbsBound (2 ^ 236) (2 ^ 76) ≤ 21) := by
  cega

/-- **The rational ends of the mass `∫ |v_raw|²` are within `10⁻⁹` of `1`**: a comparison of
rational numbers by the kernel, on the stored bounds. -/
theorem massQ_mem :
    1 - 1 / 10 ^ 9 ≤ massLowQ massLowerBound weightAbsBound (2 ^ 76) ∧
      massHighQ massUpperBound weightAbsBound (2 ^ 76) ≤ 1 + 1 / 10 ^ 9 := by
  cega

/-! ### The two results -/

/-- The stored caps of the residual rows are at most `2^236`. -/
theorem storedCapX_le {a : ℕ} (ha : a < 2 * 4016) : storedCapX (storedNode a) ≤ 2 ^ 236 := by
  have h := natAll_spec storedCap_check ha
  rw [Bool.and_eq_true] at h
  exact Nat.le_of_ble_eq_true h.1

/-- The stored caps of the velocity rows are at most `2^76`. -/
theorem storedCapY_le {a : ℕ} (ha : a < 2 * 4016) : storedCapY (storedNode a) ≤ 2 ^ 76 := by
  have h := natAll_spec storedCap_check ha
  rw [Bool.and_eq_true] at h
  exact Nat.le_of_ble_eq_true h.2

-- the comparisons of the caps have `2 ^ 639`, above the default threshold of evaluated powers
set_option exponentiation.threshold 700 in
/-- **The pairings of the raw residual columns with `v̄`** (the field `pairings` of
`OddMatrix.AuxiliaryEnclosures`, for (4.87)): `|∫ ⟨E_j, v̄⟩| ≤ 99 · 10⁻⁶` for every raw residual
column `E_j` of the November data at the stored eigenvalue. No hypothesis: the tests of all
8032 nodes, the kernel sums and the comparisons of this module. -/
theorem abs_integral_inner_rawResidualOddAt_vbar_le (j : Fin 25) :
    |∫ x, ⟪rawResidualOddAt rawEigenvalue j x, vbar x⟫| ≤ 99 / 10 ^ 6 := by
  have hL : ∀ j < 25, pairingLowerBound j ≤ quarterSumLower
      (fun a ↦ pairingLowGrid (storedNode a) j) (fun a ↦ pairingHighGrid (storedNode a) j) := by
    intro j hj
    interval_cases j
    exacts [pairingLowerBound_le_0, pairingLowerBound_le_1, pairingLowerBound_le_2,
    pairingLowerBound_le_3, pairingLowerBound_le_4, pairingLowerBound_le_5,
    pairingLowerBound_le_6, pairingLowerBound_le_7, pairingLowerBound_le_8,
    pairingLowerBound_le_9, pairingLowerBound_le_10, pairingLowerBound_le_11,
    pairingLowerBound_le_12, pairingLowerBound_le_13, pairingLowerBound_le_14,
    pairingLowerBound_le_15, pairingLowerBound_le_16, pairingLowerBound_le_17,
    pairingLowerBound_le_18, pairingLowerBound_le_19, pairingLowerBound_le_20,
    pairingLowerBound_le_21, pairingLowerBound_le_22, pairingLowerBound_le_23,
    pairingLowerBound_le_24]
  have hU : ∀ j < 25, quarterSumUpper (fun a ↦ pairingLowGrid (storedNode a) j)
      (fun a ↦ pairingHighGrid (storedNode a) j) ≤ pairingUpperBound j := by
    intro j hj
    interval_cases j
    exacts [le_pairingUpperBound_0, le_pairingUpperBound_1, le_pairingUpperBound_2,
    le_pairingUpperBound_3, le_pairingUpperBound_4, le_pairingUpperBound_5,
    le_pairingUpperBound_6, le_pairingUpperBound_7, le_pairingUpperBound_8,
    le_pairingUpperBound_9, le_pairingUpperBound_10, le_pairingUpperBound_11,
    le_pairingUpperBound_12, le_pairingUpperBound_13, le_pairingUpperBound_14,
    le_pairingUpperBound_15, le_pairingUpperBound_16, le_pairingUpperBound_17,
    le_pairingUpperBound_18, le_pairingUpperBound_19, le_pairingUpperBound_20,
    le_pairingUpperBound_21, le_pairingUpperBound_22, le_pairingUpperBound_23,
    le_pairingUpperBound_24]
  exact abs_integral_inner_rawResidualOddAt_vbar_le_of_nodeChecks
    (fun a ha ↦ node_checks ha) (fun a ha ↦ storedCapX_le ha) (fun a ha ↦ storedCapY_le ha)
    (by norm_num) hL hU weightAbsSum_le pairingQ_mem j

-- the comparison of the caps has `2 ^ 639`, above the default threshold of evaluated powers
set_option exponentiation.threshold 700 in
/-- **The inverse norm of the stored eigenfunction**: `|‖v_raw‖⁻¹ - 1| ≤ 10⁻⁹`. No hypothesis:
the first test of all 8032 nodes, the kernel sums and the comparisons of this module. -/
theorem abs_inv_rawNorm_sub_one_le_d9 : |rawNorm⁻¹ - 1| ≤ 1 / 10 ^ 9 :=
  abs_inv_rawNorm_sub_one_le_of_nodeChecks (fun a ha ↦ (node_checks ha).1)
    (fun a ha ↦ storedCapY_le ha) (by norm_num) massLowerBound_le le_massUpperBound
    weightAbsSum_le massQ_mem

end NavierStokes.Nonuniqueness.Exact.OddPairing

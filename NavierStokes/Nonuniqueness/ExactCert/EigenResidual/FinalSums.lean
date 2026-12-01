/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Assembly
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FinalSumPairs
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.RowBounds

/-!
# The four sums over the 8032 nodes of the period rule for the November eigenpair

## Motivation

The bounds of the energy of the residual and of the mass of the stored eigenpair are sums over the
8032 nodes of products of a weight bound and an end of a row sum. Which natural numbers are these
sums for the stored row sums and the stored weights?

## The idea

Every term of the two sums is a product of a bound of a weight and an end of a widened row sum, and
both are integers over fixed denominators. The weight bounds are the stored pairs of
`EigenResidual.PeriodWeightRows` over `eigenWeightDen`. The row ends come from the stored sums
`eigenStored` and the tolerances `eigenTol`, widened with `κ = 2^-22` at the nodes of the quarter
period and `2^-42` at the reflected nodes, `ρ = 2^-47`, `δ = 2 / 10 ^ 15` for the residual and
`δ = 1 / 10 ^ 13` for the mass; they are pairs over `eigenRowDen` times the unit of the row sums
(`eigenHiPair_le`, `eigenLoPair_le`). The kernel adds the first and the second entries of the 8032
products, in 16 ranges of 502 nodes for each of the four sums. The totals were computed outside Lean
with integers, to write them here; the kernel checks every range.

## Main results

All for one example, the stored numbers of the November eigenpair.

* `eigenKappaExp`, `eigenKappa`, `eigenRowDen`, `eigenRowDen_check`: the widening.
* `eigenHiPair_le`, `eigenLoPair_le`: the ends of a widened row sum as pairs.
* `eigenEnergyPos_sum`, `eigenEnergyNeg_sum`, `eigenMassPos_sum`, `eigenMassNeg_sum`: the four sums
  over the nodes.

## Relations

The row ends are `rowUpper_le_of_nat` and `rowLower_ge_of_nat` (`EigenResidual.FinalSumPairs`). The
stored sums are those of `EigenResidual.RowBounds`, the stored weights those of
`EigenResidual.PeriodWeightRows`. `EigenResidual.FinalBounds` turns the four sums into the two
bounds and compares them. The (4.65) certificate ends with one sum of row bounds
(`Residual.rowBound_sum`).

## What stays open

Nothing is proved here about the eigenpair: the row checks, the checks of the weights and the errors
of the node variables are in other modules, and `EigenResidual.Final` puts them together.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics Finset

/-! ### The parameters of the widening -/

/-- The exponent of `κ` at the place `q` of an orbit: `κ = 2^-22` at the node `β` itself, and
`2^-42`, `2^-42`, `2^-42` at the reflected nodes `2π - β`, `π - β`, `π + β`. -/
def eigenKappaExp (q : ℕ) : ℕ := List.getD [22, 42, 42, 42] q 42

/-- The number `κ` of the widening of a row sum at the place `q` of an orbit: `2^-eigenKappaExp q`.
-/
noncomputable def eigenKappa (q : ℕ) : ℝ := 1 / 2 ^ eigenKappaExp q

/-- Every `κ` is positive. -/
theorem eigenKappa_pos (q : ℕ) : 0 < eigenKappa q := by
  unfold eigenKappa
  positivity

/-- The common denominator of the widened ends of a row sum, before the unit: a multiple of `2^k`
and of `(2^k + 1) 2^47` for the exponents `k` of `κ`. -/
def eigenRowDen : ℕ := 2 ^ 42 * ((2 ^ 22 + 1) * (2 ^ 42 + 1)) * 2 ^ 47

/-- The multiplier of the upper end of a row sum at the place `q`: `eigenRowDen / 2^k`. -/
def eigenHiMul (q : ℕ) : ℕ :=
  List.getD
    [2722259584405233994727667068493312819200, 2596149048238023752906481808179200,
     2596149048238023752906481808179200, 2596149048238023752906481808179200]
    q 1

/-- The multiplier of the lower end of a row sum at the place `q`: `eigenRowDen / ((2^k + 1) 2^47)`.
-/
def eigenLoMul (q : ℕ) : ℕ :=
  List.getD
    [19342813113838464841809920, 18446748471756062720, 18446748471756062720, 18446748471756062720]
    q 1

/-- The multipliers are positive and bring the two denominators `2^k` and `(2^k + 1) 2^47` of the
four places to `eigenRowDen` (kernel). -/
theorem eigenRowDen_check : ∀ q < 4, 0 < eigenHiMul q ∧ 0 < eigenLoMul q ∧
    2 ^ eigenKappaExp q * eigenHiMul q = eigenRowDen ∧
      (2 ^ eigenKappaExp q + 1) * 2 ^ 47 * eigenLoMul q = eigenRowDen := by
  cega

/-- The common denominator is positive, as a real number. -/
theorem eigenRowDen_pos : (0 : ℝ) < (eigenRowDen : ℝ) :=
  Nat.cast_pos.mpr (by cega)

/-! ### The units of the row sums and the two numbers `δ` -/

/-- The unit of the stored four sums of the residual of a row, as a natural number:
`1410 · 2^100 · (968 · 2^55 · 2^674)²`. -/
def eigenEnergyUnit : ℕ := 1410 * 2 ^ 100 * (968 * 2 ^ 55 * 2 ^ 674) ^ 2

/-- The unit of the four sums of the residual is positive (kernel). -/
theorem eigenEnergyUnit_pos : 0 < eigenEnergyUnit := by
  cega

-- The unit of the row sums has powers of two with exponents above 256, the default limit up to
-- which a power of natural numbers is evaluated during elaboration. All of them are below 2000.
set_option exponentiation.threshold 2000 in
/-- The unit of the four sums of the residual in the form of `EigenResidual.Assembly` is the natural
number `eigenEnergyUnit`. -/
theorem eigenEnergyUnit_cast :
    (((1410 : ℕ) * 2 ^ 100 * (968 * 2 ^ 55 * 2 ^ 674) ^ 2) : ℝ) = (eigenEnergyUnit : ℝ) := by
  norm_num [eigenEnergyUnit]

/-- The denominator of the row ends of the four sums of the residual is positive. -/
theorem eigenEnergyDen_pos : (0 : ℝ) < (eigenRowDen : ℝ) * (eigenEnergyUnit : ℝ) :=
  mul_pos eigenRowDen_pos (Nat.cast_pos.mpr eigenEnergyUnit_pos)

/-- The unit of the stored two sums of the mass of a row, as a natural number:
`1410 · 2^100 · (2^306)²`. -/
def eigenMassUnit : ℕ := 1410 * 2 ^ 100 * (2 ^ 306) ^ 2

/-- The unit of the two sums of the mass is positive (kernel). -/
theorem eigenMassUnit_pos : 0 < eigenMassUnit := by
  cega

-- The unit of the row sums has powers of two with exponents above 256, the default limit up to
-- which a power of natural numbers is evaluated during elaboration. All of them are below 2000.
set_option exponentiation.threshold 2000 in
/-- The unit of the two sums of the mass in the form of `EigenResidual.Assembly` is the natural
number `eigenMassUnit`. -/
theorem eigenMassUnit_cast :
    (((1410 : ℕ) * 2 ^ 100 * (2 ^ 306) ^ 2) : ℝ) = (eigenMassUnit : ℝ) := by
  norm_num [eigenMassUnit]

/-- The denominator of the row ends of the two sums of the mass is positive. -/
theorem eigenMassDen_pos : (0 : ℝ) < (eigenRowDen : ℝ) * (eigenMassUnit : ℝ) :=
  mul_pos eigenRowDen_pos (Nat.cast_pos.mpr eigenMassUnit_pos)

/-- The bound `δ = 2 / 10 ^ 15` of the node error of the residual as a quotient of natural numbers.
-/
theorem eigenDelta_eq :
    (2 / 10 ^ 15 : ℝ) = ((2 : ℕ) : ℝ) / ((10 ^ 15 : ℕ) : ℝ) := by
  norm_num

/-- The bound `δ = 1 / 10 ^ 13` of the node error of the mass as a quotient of natural numbers. -/
theorem eigenMassDelta_eq :
    (1 / 10 ^ 13 : ℝ) = ((1 : ℕ) : ℝ) / ((10 ^ 13 : ℕ) : ℝ) := by
  norm_num

/-! ### The two ends of a widened row sum as pairs -/

/-- The upper end of the widened row sum at the place `q`, for the stored sum `st`, the tolerance
`tl`, the unit `u` and `δ = dn / dd`: a pair over `eigenRowDen · u`. -/
def eigenHiPair (u dn dd q st tl : ℕ) : ℕ × ℕ :=
  rowHiPair (eigenKappaExp q)
    (deltaTermNat (1 + 2 ^ eigenKappaExp q) (2 ^ eigenKappaExp q) u dn dd)
    (eigenHiMul q) st tl

/-- The lower end of the widened row sum at the place `q`, with `ρ = 2^-47`: a pair over
`eigenRowDen · u`. -/
def eigenLoPair (u dn dd q st tl : ℕ) : ℕ × ℕ :=
  rowLoPair (eigenKappaExp q) 140737488355327
    (deltaTermNat (1 + 2 ^ eigenKappaExp q) (2 ^ 47) u dn dd) (eigenLoMul q) st tl

/-- **The upper end of a widened row sum.** For a place `q < 4`, a unit `u > 0` and `δ = dn / dd`
with `dd > 0`: `(1 + κ) (st + tl) / u + (1 + 1/κ) 3δ²` is at most the value of `eigenHiPair` over
`eigenRowDen · u`, for all `st`, `tl`. -/
theorem eigenHiPair_le {u dn dd q st tl : ℕ} {δ : ℝ} (hu : 0 < u) (hdd : 0 < dd)
    (hδ : δ = (dn : ℝ) / dd) (hq : q < 4) :
    (1 + eigenKappa q) * (((st : ℝ) + tl) / u) + (1 + 1 / eigenKappa q) * (3 * δ ^ 2) ≤
      ((pairValue (eigenHiPair u dn dd q st tl) : ℤ) : ℝ) / ((eigenRowDen : ℝ) * u) := by
  obtain ⟨hm, -, hd, -⟩ := eigenRowDen_check q hq
  exact rowUpper_le_of_nat hu hm hdd hδ hd (le_deltaTermNat_mul _ _ _ _ hdd)

/-- **The lower end of a widened row sum.** For a place `q < 4`, a unit `u > 0` and `δ = dn / dd`
with `dd > 0`: the value of `eigenLoPair` over `eigenRowDen · u` is at most
`((1 - 2^-47) (st - tl) / u - (1 + 1/κ) 3δ²) / (1 + κ)`, for all `st`, `tl`. -/
theorem eigenLoPair_le {u dn dd q st tl : ℕ} {δ : ℝ} (hu : 0 < u) (hdd : 0 < dd)
    (hδ : δ = (dn : ℝ) / dd) (hq : q < 4) :
    ((pairValue (eigenLoPair u dn dd q st tl) : ℤ) : ℝ) / ((eigenRowDen : ℝ) * u) ≤
      ((1 - 1 / 2 ^ 47) * (((st : ℝ) - tl) / u) - (1 + 1 / eigenKappa q) * (3 * δ ^ 2)) /
        (1 + eigenKappa q) := by
  obtain ⟨-, hm, -, hd⟩ := eigenRowDen_check q hq
  exact rowLower_ge_of_nat hu hm hdd hδ (by norm_num) hd (le_deltaTermNat_mul _ _ _ _ hdd)

/-! ### The terms of the two sums -/

/-- The upper end of the widened row sum of the residual at the node `i`, as a pair over
`eigenRowDen · eigenEnergyUnit`. -/
def eigenEnergyHi (i : ℕ) : ℕ × ℕ :=
  eigenHiPair eigenEnergyUnit 2 (10 ^ 15) (nodePattern 2008 i)
    (eigenStored (nodeRow 2008 i) (nodePattern 2008 i))
    (eigenTol (nodeRow 2008 i) (nodePattern 2008 i))

/-- The lower end of the widened row sum of the residual at the node `i`, as a pair over
`eigenRowDen · eigenEnergyUnit`. -/
def eigenEnergyLo (i : ℕ) : ℕ × ℕ :=
  eigenLoPair eigenEnergyUnit 2 (10 ^ 15) (nodePattern 2008 i)
    (eigenStored (nodeRow 2008 i) (nodePattern 2008 i))
    (eigenTol (nodeRow 2008 i) (nodePattern 2008 i))

/-- The upper end of the widened row sum of the mass at the node `i`, as a pair over
`eigenRowDen · eigenMassUnit`. -/
def eigenMassHi (i : ℕ) : ℕ × ℕ :=
  eigenHiPair eigenMassUnit 1 (10 ^ 13) (nodePattern 2008 i)
    (eigenStored (nodeRow 2008 i) (4 + massIndex (nodePattern 2008 i)))
    (eigenTol (nodeRow 2008 i) (4 + massIndex (nodePattern 2008 i)))

/-- The lower end of the widened row sum of the mass at the node `i`, as a pair over
`eigenRowDen · eigenMassUnit`. -/
def eigenMassLo (i : ℕ) : ℕ × ℕ :=
  eigenLoPair eigenMassUnit 1 (10 ^ 13) (nodePattern 2008 i)
    (eigenStored (nodeRow 2008 i) (4 + massIndex (nodePattern 2008 i)))
    (eigenTol (nodeRow 2008 i) (4 + massIndex (nodePattern 2008 i)))

/-! ### The four sums over the nodes, in ranges -/

/-- The sum of the first entries of the upper products of the residual over the nodes `0 ≤ i < 502`.
-/
def eigenEnergyPosPart0 : ℕ :=
  joinWords
    [0xa3806676b64f98d68c391, 0x80641e56e018c3b48d138526ac79d1349710ae49593a273f57f343e7d64d782a,
     0xd5da593ebd568a84b0bc605a55dab305aee2e2420b7bb055f950b87e80bf6fd3,
     0x2bdc8721f99a40feed607a6b1901bf48f8412a9618c0f920da6fdd81839ba7bc,
     0xaa4b1b93461172928ccf3caeef5f22cc579e6b99fd84aa2cb471aee13b63df58,
     0x35d3fcecc3e3d37041e2362c1aaec29a1cb3e0e50d5359a3dd3cc2c8d4c0920c,
     0x20cf6ff61d7a608a7b46ec1e65e8b0fa82beea9b13ba4a3e52569d5d66e2f51a,
     0x8b61b1fd0accea525001826fa41d7bc7775ad27b800000000000000000000000]

/-- The first entries of the upper products of the residual of the nodes `0 ≤ i < 502` add up to
`eigenEnergyPosPart0` (kernel). -/
theorem eigenEnergyPos_range0 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).1)
      0 502 eigenEnergyPosPart0 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the upper products of the residual over the nodes
`502 ≤ i < 1004`. -/
def eigenEnergyPosPart502 : ℕ :=
  joinWords
    [0x73189a867eef15cd7972, 0x8273ee012945ec68cce5706f2e51d27d4300e288ca55d31bfb478a71bd7bc86a,
     0x894e8f717f4ab63b17ec1a5c44c83c0aa5c2a80fe0863945f77af568ecd97461,
     0x3016a885f7709b1335ecdb370bb3f8ec87fdcb9bb7666b35cac1ea9491956583,
     0x49d73d75182901fb4afeb7c6bdb201967cf10b7a023c9fd1e79c7e989e3c1bc4,
     0xcdaccc26527ada886417eb19cda5248ba95396f85a3738052703b637ccc5f1c7,
     0x7249b60d5900489668baf85fbccb15df08e5e0a92270c666c1c205501f6e1599,
     0xe47cd469af6ced329251bc72baaf44096b82ea65000000000000000000000000]

/-- The first entries of the upper products of the residual of the nodes `502 ≤ i < 1004` add up to
`eigenEnergyPosPart502` (kernel). -/
theorem eigenEnergyPos_range502 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).1)
      502 502 eigenEnergyPosPart502 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the upper products of the residual over the nodes
`1004 ≤ i < 1506`. -/
def eigenEnergyPosPart1004 : ℕ :=
  joinWords
    [0x4244fa9d3aa6d2a5b73c, 0x70f0537354e86bd038f8f6780740c5174ba4e14ac197b36b8db36bad889717cb,
     0xf071b439b5afcd1625c44a33a2e882d20a70a7920c4503f181d7db1d1138cf3a,
     0x9a80a9ab915e1782f3141892b6d57a468fb11e43fae6f38666bbb0beacf1e25b,
     0xe28a2741cffd193f3462940f2884de47c34f949c554dbede1c5e2744fa5018d1,
     0xd4258c2b90a83cc13e540c324c212b6d44e48196c922a82b29ccbe53faf9e1b9,
     0x74ce7f100daed930ce5e57350fc90ab57de6c409ac7f01942a645cf1bbbf5a8,
     0xfa1b57dc295aab2d24dd8e8dc9ff563f39536883000000000000000000000000]

/-- The first entries of the upper products of the residual of the nodes `1004 ≤ i < 1506` add up to
`eigenEnergyPosPart1004` (kernel). -/
theorem eigenEnergyPos_range1004 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).1)
      1004 502 eigenEnergyPosPart1004 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the upper products of the residual over the nodes
`1506 ≤ i < 2008`. -/
def eigenEnergyPosPart1506 : ℕ :=
  joinWords
    [0x23932889db3f7f18b604, 0x90bb3310ce61e2f036f16757c0a753c34e6c284f78f72c1f059f1fa91bfacd26,
     0xb0b1aac9ca6566c0865584832a0f53206bfd8a63fe14bf8617fc75304d55b5fb,
     0x2e5a0fe3d49b83f50c362887f75ed7520382a7382acf189e4e3902f9e328d60d,
     0xf66e09d4d7ac3a298fb5a0fc76d172750c5dfb676581e9881413d5e8106a368a,
     0x4bd0be73e250a60173ce418290065d8ba521d9102cbbd4b779d1b9657eafe43e,
     0xf38a934d3a97a7c31efc686c9520acea52c5fe8b8b870a75e534eba690548ce0,
     0x695530cb4f2079dacf7883cc6615d4cffce0e6e7800000000000000000000000]

/-- The first entries of the upper products of the residual of the nodes `1506 ≤ i < 2008` add up to
`eigenEnergyPosPart1506` (kernel). -/
theorem eigenEnergyPos_range1506 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).1)
      1506 502 eigenEnergyPosPart1506 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the upper products of the residual over the nodes
`2008 ≤ i < 2510`. -/
def eigenEnergyPosPart2008 : ℕ :=
  joinWords
    [0x19e88221f895ea3a63b8825a929,
     0xcf7fcf41a4c6e69bd0f61b29ff028e62100a301a86980a2ee240ce055179e854,
     0x535a3ca3e344bc3891ef85953a2622b0d78085dd1dfbd8de5fa8c7d85140fe35,
     0x752854ced2a763b64ee8a0f45e95448b9336a6dbe7c2d014f37c7ec08f8d74b7,
     0x94133e409050bb0fa57f92129babe8fa772c3e842f416a8f5deaed4b8b7fcb71,
     0x7f3356b60a0e5c0065f81b3e793dca3588b570f367a894f3d445f44006b9b927,
     0x58dc760217fa38cf32c94d37cdd2cca994e2f23980d400f89f9c297dde080560,
     0xc852cf84607f4a8611fb8e8eb06b845d8a2495ef03968d400000000000000000]

/-- The first entries of the upper products of the residual of the nodes `2008 ≤ i < 2510` add up to
`eigenEnergyPosPart2008` (kernel). -/
theorem eigenEnergyPos_range2008 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).1)
      2008 502 eigenEnergyPosPart2008 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the upper products of the residual over the nodes
`2510 ≤ i < 3012`. -/
def eigenEnergyPosPart2510 : ℕ :=
  joinWords
    [0xc76b27b3038a369f54d92e10d5b56d,
     0x6dfc3b305dd3c0e09558aef8fe05c9219d887d16c9368546bb50a685330d4520,
     0x17427d047c9272f390f8368fc0d8cb81261f3227d99d0981165fd8afd764c7f7,
     0x3e62e52cf2c65bb09381d23912182c784458f1cc6100cad4c77e0735d2619812,
     0xb811c8c650dfaec239f07eef92b7fdc36068b3b71fcaf9e7ec47009480592f66,
     0xd142853947c13950efc4aa08933c28a7173e78c64cb3a5b7567116b845e3cba1,
     0x7d619d447bf3ce3fc6e3143cbbc10dade48270771b1241d3dcb99b393d94e85d,
     0x31ed5532823b9212e1bf521b00f941ac0d93dc6f6b5b35600000000000000000]

/-- The first entries of the upper products of the residual of the nodes `2510 ≤ i < 3012` add up to
`eigenEnergyPosPart2510` (kernel). -/
theorem eigenEnergyPos_range2510 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).1)
      2510 502 eigenEnergyPosPart2510 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the upper products of the residual over the nodes
`3012 ≤ i < 3514`. -/
def eigenEnergyPosPart3012 : ℕ :=
  joinWords
    [0x1f4406ab24f862796b175e70a72801d3,
     0x50d6339b4238583668f84b061fb4919d70b2d968813be8ea41b4fc161961370f,
     0xb3472ae926cb97018d3a3bedceab1c1b726632976b255ca14ee4847ba2a9d547,
     0x88fe13f2022f853fd9049349124070642c73f8b8e44c444fdd9edaeaf0bbf62d,
     0x1f9c1b9b0a0a075b583a1612598c630ae2de445cf4dc38d49120695102551d89,
     0x592cc9e61ffbf8699ee818a2a4cac6642c075da70c7c7e02dc816691a20b13e4,
     0xe311fb45b90ab0039bb99ac6ae1db6fc2705a2c622b751c33e05e66af0668e40,
     0xb08e5f5ee3e1a2b44b172a05c2282d5ef485874c8bdde00000000000000000]

/-- The first entries of the upper products of the residual of the nodes `3012 ≤ i < 3514` add up to
`eigenEnergyPosPart3012` (kernel). -/
theorem eigenEnergyPos_range3012 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).1)
      3012 502 eigenEnergyPosPart3012 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the upper products of the residual over the nodes
`3514 ≤ i < 4016`. -/
def eigenEnergyPosPart3514 : ℕ :=
  joinWords
    [0x3172604890db0dab91292bd8512a,
     0xc57a188cf6ec6a82c567ccf828eb36bec2ef0c49cdf941f9418e7896499bc88b,
     0x712daae5606d793f04940f9ebb4792085e8d37bef252e2ec5720931faa5b7a70,
     0xa2d2d14e18b0d104d375074f745a40efcaa24c8945f90791e72ea6a56ed1a5c1,
     0xcd3da9f5ab404d6882c5041785454e795b61e3b94615e74c08504b96dd2ac195,
     0x3c8fdb2d701ca22d5230afeb2b4c554504faa963a37121ae47d49bc2dc3fc319,
     0x18a3ad8a4454fb81488da3c7de9f5f077369ff670d7e049a9646f01f534c5d72,
     0x392ae17498444a170bd9f0f4088e65b4b12df77b4321ee00000000000000000]

/-- The first entries of the upper products of the residual of the nodes `3514 ≤ i < 4016` add up to
`eigenEnergyPosPart3514` (kernel). -/
theorem eigenEnergyPos_range3514 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).1)
      3514 502 eigenEnergyPosPart3514 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the upper products of the residual over the nodes
`4016 ≤ i < 4518`. -/
def eigenEnergyPosPart4016 : ℕ :=
  joinWords
    [0x29c1a02ede186d86641099ab9de7,
     0xc11511004ece4e67acf1ee103b7cd3c8ca76184dd74490b77320999d4ded05cb,
     0x52c50a1216aee94bdce9a6aa0527afeac7a37bce15dc54f0807aff7ccac80182,
     0x7a6ba9f792923e72951981eda029d292f5b51fcaa10d2a5e9ad100012aba1ebc,
     0x8ade89d4a388c902571700639b9e56526db750d324e43e5c905dcbb2207d26bc,
     0xde9554133507f928e188a72305ae360aad1006c2fa18ce301b7ed262ab7d836e,
     0x7e94b2346efe0747ccd46751d316b0e11e9b1ced436bb2fe929ec0287b16361,
     0xc47e67424d1e71305db921b3d3692b81e80a506755bce1c00000000000000000]

/-- The first entries of the upper products of the residual of the nodes `4016 ≤ i < 4518` add up to
`eigenEnergyPosPart4016` (kernel). -/
theorem eigenEnergyPos_range4016 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).1)
      4016 502 eigenEnergyPosPart4016 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the upper products of the residual over the nodes
`4518 ≤ i < 5020`. -/
def eigenEnergyPosPart4518 : ℕ :=
  joinWords
    [0x744b1ecdce67c9c1ad6b17343b71dd5,
     0x9c7a6b382a8888bec784cb5441021a66086178aed52399d9f9c29cdd0c8d1336,
     0x902ac62e920fb2ba5064c889530080d1d5642eb12c97825898924d77299e50af,
     0x8692e1c4fe0e8fa938024b9e86c6183bee077674014c20290e4edf4b8bbd49f,
     0x305aafbfef9c9dcb71a7a561ed486d11ccdd5117ee41eae011872bfdbaaf6c8a,
     0x48401298407514b52f09637607b3c9c864961a6dd1c84d0e47ef73b576fc7261,
     0x702b53dc531588a4b21f37d978fb963feedb8fcd21af14071ad488fad21d17f5,
     0x5c41a9a6461b7dfc162c7979f889ad76ea9716fa934d5d800000000000000000]

/-- The first entries of the upper products of the residual of the nodes `4518 ≤ i < 5020` add up to
`eigenEnergyPosPart4518` (kernel). -/
theorem eigenEnergyPos_range4518 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).1)
      4518 502 eigenEnergyPosPart4518 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the upper products of the residual over the nodes
`5020 ≤ i < 5522`. -/
def eigenEnergyPosPart5020 : ℕ :=
  joinWords
    [0x450f55715df1d29efcb139bbc7f4,
     0xdcf1c064061de83ff96386e05b3c8c5d71b3d9511ca8e099f29557ea1b1966f1,
     0x22626bb74d34b7569757cc218df549662e4c27536a448c117ef8487dc599c458,
     0x4d7175e96e0c4d2c6c4044d00869570d4359178c0e2a642b45391df7b5c656d9,
     0x31de3d7e89a0c06fe15e16a2a24462c111031ad612d5481f87bec0bf7e33bb39,
     0x1fc61688820a4f151cf611bba6059dec7aeee7a2df7220de924e3030cb17aec,
     0x592802183b232397e80c59b0635896cc05d5a755d4709cd306d0c5f82d68fe89,
     0x75610a4712cfcb04ffe3f0087b8855c11be2364bfe646fe00000000000000000]

/-- The first entries of the upper products of the residual of the nodes `5020 ≤ i < 5522` add up to
`eigenEnergyPosPart5020` (kernel). -/
theorem eigenEnergyPos_range5020 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).1)
      5020 502 eigenEnergyPosPart5020 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the upper products of the residual over the nodes
`5522 ≤ i < 6024`. -/
def eigenEnergyPosPart5522 : ℕ :=
  joinWords
    [0x67ab4541931ce068f7409e2, 0xaa200e0e9b9c3980f279d06cbb295d7388f69422e2d4c835f5c7b80c16da6970,
     0x3601240b959a39f2a6e94baef5abf0bccd6c175bfd9e9dc356a5ff256655916,
     0xb5f7714091df910bbf219334198ae780c3837456ea5c28c96f5b3071350e3595,
     0x1477fb2a513a4795042d4e83ba21cf185232900ea4164da3553e3af320f876bf,
     0x55681947871f1d31d54d2f7db2a2f63b8a27a46e712a7d850840313d2c67f999,
     0x771561f2374b12935a717366b44f457d22724202a6aa46b81866ebc617a3ccf,
     0x1d909b3cf589659e029b27b11006846e798c68fe858c52200000000000000000]

/-- The first entries of the upper products of the residual of the nodes `5522 ≤ i < 6024` add up to
`eigenEnergyPosPart5522` (kernel). -/
theorem eigenEnergyPos_range5522 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).1)
      5522 502 eigenEnergyPosPart5522 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the upper products of the residual over the nodes
`6024 ≤ i < 6526`. -/
def eigenEnergyPosPart6024 : ℕ :=
  joinWords
    [0x19488a57f91937061e08ba7ad5b,
     0xf4b35a467a9c0faa17443c6036dad61432c613c92824660fdbbd302dd1b454f7,
     0xa9fbbd2c8ace75d91e86292c2b073d8478ba09af148f4dd6b0c620e34cdd1a18,
     0x7366d2f83cdc2978321174d8e4b0eb208b34787054907a09d3cf4e504326264c,
     0xa218623d85ca721a12f568635f387476452cee0e33ae05bb5f203c0498efff21,
     0x8f1914fd7583137b7325f2f8c7164ac6fcb70e03603a6b38d561b79fb1984fa2,
     0x288247deeed13b6dc7a75f5ac744cf6ee49260af26f249e6d0b225f80e78f46b,
     0xbf8e649bc49f7f74ad9b7a4d61424563a733a067698783e00000000000000000]

/-- The first entries of the upper products of the residual of the nodes `6024 ≤ i < 6526` add up to
`eigenEnergyPosPart6024` (kernel). -/
theorem eigenEnergyPos_range6024 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).1)
      6024 502 eigenEnergyPosPart6024 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the upper products of the residual over the nodes
`6526 ≤ i < 7028`. -/
def eigenEnergyPosPart6526 : ℕ :=
  joinWords
    [0xc3febe44053b2307a5d61abe2cb619,
     0x8c355502a09a050b2b11ea53bce89901c1cdeb8782cadb3eb581b622efe67ee2,
     0xb0afa0f445e38a3d599924b172037b5818dfae844b8de7a523855b205f8d2005,
     0x1c71f99cec537ae8672db6580b01b7c1b91709ca8487b89a3256c3242a99678c,
     0xde48943478db764e551c546072f4e9dcf996ed864e71d66027c200e5def09472,
     0xc495ce8c77e9f6089b980209dc11848e9ea1aef68a6912ec0d3208857d39a344,
     0x6706112cab1cb0b71fe00594825180574f4a656dd29423c0cc3b9eb28e3ab324,
     0xd0b8b7dc1803e9d133d3bbaaddd1661e5a211bc6c2ad0f800000000000000000]

/-- The first entries of the upper products of the residual of the nodes `6526 ≤ i < 7028` add up to
`eigenEnergyPosPart6526` (kernel). -/
theorem eigenEnergyPos_range6526 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).1)
      6526 502 eigenEnergyPosPart6526 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the upper products of the residual over the nodes
`7028 ≤ i < 7530`. -/
def eigenEnergyPosPart7028 : ℕ :=
  joinWords
    [0x1ae59cc87740f6bbeefc8c0b93ec3650,
     0x29def6c8b29ed42c095bf169448e8d4a59f1f0aa7f7c579bc43f81073fb70c2e,
     0x5e2d1d20e72c44c14e85cb3859e9a91efb87aee8f55babe8b4d4a35d0f40d757,
     0x2db6c57ed7957dc236418541e8808379b2edfadd81ba7ec01bf557cf47e903ac,
     0x641fd92a4c31ca1800cc70f350b29fb58e18196ad8ca8a5663f3e05bfbad639b,
     0x8c3534eeac927441869b1ac3107b18a6eefa8cde31acb9340af79ba225101683,
     0x230382dcf1a0f9869c8a7b1e7229eae7101d28f4a5819bfecb7aae9350b66bcb,
     0xff417482fac5ddecedd15a3633f1f9b42e4dd9e004f7fd400000000000000000]

/-- The first entries of the upper products of the residual of the nodes `7028 ≤ i < 7530` add up to
`eigenEnergyPosPart7028` (kernel). -/
theorem eigenEnergyPos_range7028 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).1)
      7028 502 eigenEnergyPosPart7028 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the upper products of the residual over the nodes
`7530 ≤ i < 8032`. -/
def eigenEnergyPosPart7530 : ℕ :=
  joinWords
    [0x1cd060f7c63b79aca1f7eb177d83,
     0x3d480e78567690234b7e6307245d80e0b7636884fd3d6b168a06a9ef0e1a97ca,
     0x190926a1996e4bccdb81c79d9ab62208f230ee120016f0cdc1335670cd63bd35,
     0x4381321f13e087abc40f38be822f15c8d56afd679fb61249d1155fac8bfc58f3,
     0xbe517de8063c1c815a2c5e99b1dad8b9bba443b026b274b5e8beb5d7c3a4de91,
     0xcc98d24cf6caa6b7fb6c7df79339a46858bcc857847eee1fa50f097cf3fe25bf,
     0xd6e8f817306128b634fe7aca8f53c7596c5b176cbdc12de5126c04ad8d2d4fda,
     0xddd0ef1c1766cb9112ce908d2e698047fcef9e9637e40ec00000000000000000]

/-- The first entries of the upper products of the residual of the nodes `7530 ≤ i < 8032` add up to
`eigenEnergyPosPart7530` (kernel). -/
theorem eigenEnergyPos_range7530 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).1)
      7530 502 eigenEnergyPosPart7530 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the upper products of the residual over all 8032 nodes. -/
def eigenEnergyPosTotal : ℕ :=
  joinWords
    [0x42fa7f8d3e5692b213c1af0cd05b00b8,
     0x2500e8aba7c4daff5616c15cd7f031ad28c28440d0b16ba13c279a9ebbb9b3cd,
     0x69f1c746a4603ba3bab401e253af1e8bb123c71a0d8eee69be71218ddb46bd99,
     0x8b788be42e573ca999070c5fcf1edaef6a2f372d3d17944aad6988a476b7d8a6,
     0xaa7b16785b72c460c7a9ebea13a4d961e05ca6e8903e1124029993ef813ebf71,
     0x346060d680c6b522676625bf624e5af6c7908991cd84c931de59bda3898c3f10,
     0xc207288ef7c83d46f3881c6ecf008342d3354e7e7a1fec5f93c09101f4fa8094,
     0xf2dda6bf483b31fd47e0bbc27f829818ef741ef945bb60000000000000000000]

/-- **The first entries of the upper products of the residual of all 8032 nodes add up to
`eigenEnergyPosTotal`**: the 16 ranges, joined, and one addition of their values in the kernel. -/
theorem eigenEnergyPos_sum : ∑ i ∈ range 8032,
    (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).1 =
      eigenEnergyPosTotal := by
  have h0 := rangeSum_append eigenEnergyPos_range0 eigenEnergyPos_range502
  have h1 := rangeSum_append eigenEnergyPos_range1004 eigenEnergyPos_range1506
  have h2 := rangeSum_append h0 h1
  have h3 := rangeSum_append eigenEnergyPos_range2008 eigenEnergyPos_range2510
  have h4 := rangeSum_append eigenEnergyPos_range3012 eigenEnergyPos_range3514
  have h5 := rangeSum_append h3 h4
  have h6 := rangeSum_append h2 h5
  have h7 := rangeSum_append eigenEnergyPos_range4016 eigenEnergyPos_range4518
  have h8 := rangeSum_append eigenEnergyPos_range5020 eigenEnergyPos_range5522
  have h9 := rangeSum_append h7 h8
  have h10 := rangeSum_append eigenEnergyPos_range6024 eigenEnergyPos_range6526
  have h11 := rangeSum_append eigenEnergyPos_range7028 eigenEnergyPos_range7530
  have h12 := rangeSum_append h10 h11
  have h13 := rangeSum_append h9 h12
  have h14 := rangeSum_append h6 h13
  have hv :
      (((eigenEnergyPosPart0 + eigenEnergyPosPart502) + (eigenEnergyPosPart1004 +
      eigenEnergyPosPart1506)) + ((eigenEnergyPosPart2008 + eigenEnergyPosPart2510) +
      (eigenEnergyPosPart3012 + eigenEnergyPosPart3514))) + (((eigenEnergyPosPart4016 +
      eigenEnergyPosPart4518) + (eigenEnergyPosPart5020 + eigenEnergyPosPart5522)) +
      ((eigenEnergyPosPart6024 + eigenEnergyPosPart6526) + (eigenEnergyPosPart7028 +
      eigenEnergyPosPart7530))) =
        eigenEnergyPosTotal := by
    cega
  exact (sum_of_rangeSum h14).trans hv

/-- The sum of the second entries of the upper products of the residual over the nodes
`0 ≤ i < 502`. -/
def eigenEnergyNegPart0 : ℕ :=
  joinWords
    [0x92abd04b1020e79914a6a, 0x7c6e71c86e2d14baeba18a24601068d4baa4110bd71e969e96addae0ebc666ec,
     0x9e236c15d2d01c0ca600b0292817763e4abe6a337a80cf9e3864cb5bb384fd2a,
     0x62aa19439de481f53825e13b18dac258d5842b734b51372a38b8ae31d712a0ec,
     0x743201040bfe3b03e20ccff21b3aeee957470eb24a6a875d56f32bdc26dce39b,
     0x456b441bb8c32a8c9b845564b662fdfc19c17225b749adc8fb86f47b677f6b1a,
     0x2a4db163baba7b9170d62bf11f926c7eae5bc87db2b34613123d6f9454f6e91b,
     0xd6567aebe5b58754913c53b49440bfa77f97a698000000000000000000000000]

/-- The second entries of the upper products of the residual of the nodes `0 ≤ i < 502` add up to
`eigenEnergyNegPart0` (kernel). -/
theorem eigenEnergyNeg_range0 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).2)
      0 502 eigenEnergyNegPart0 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the upper products of the residual over the nodes
`502 ≤ i < 1004`. -/
def eigenEnergyNegPart502 : ℕ :=
  joinWords
    [0x65bda0890d29ac5576b3, 0xa21dc16ec2d5679d50aa8f8b770ccb1ee4f305b1d755bf0c8873ba4434d7c0b1,
     0x359791819d2391d57ff9b56323bbc6eb0b7c3504c48adeebb341e14bdfd2630e,
     0xc31162281344806290eed02cd39da16616b54e2b063e07a28bb0a2ca9ac36544,
     0xfe36d22424a276b7ed41b75a74c09c3ce2089e34330d73860999dcb5781c714f,
     0xce746cb966be7afa7221858bc59b8023a6ce358298cc144028e4fb97bb730835,
     0x58a76102795703f2d3c792d1287c200c0f01fb82c2bd7f51f80ca317fb3e04e0,
     0x1b3803e22f0440405cecdc569ae1c3b8bd82dfe3800000000000000000000000]

/-- The second entries of the upper products of the residual of the nodes `502 ≤ i < 1004` add up to
`eigenEnergyNegPart502` (kernel). -/
theorem eigenEnergyNeg_range502 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).2)
      502 502 eigenEnergyNegPart502 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the upper products of the residual over the nodes
`1004 ≤ i < 1506`. -/
def eigenEnergyNegPart1004 : ℕ :=
  joinWords
    [0x3a897ea89f115e63b665, 0xfdd473af46117740b050bd165fb07d55683feb9c35d62618767558794aae49f5,
     0x1697f1f9acffa7eb6bf444e0daa0cae642bf9830e3cd9a52263d816aceaaf35e,
     0x310dbf0563ed0f6273929ed3953dea465a57646ae3a3a8e71476af89c5e6ff7d,
     0xfa00e27e0ef99806f262888b545c78a6dacabc5154866a11ec918e325d4a5df2,
     0x239e6ab9b23dd54da4ce8101f31f46ed245b291b823c85c24c404a72ead9274e,
     0x22a2c2374794ea077036c9c0a8d21bc126a65cf67b1c0010cf407b824a3bc461,
     0x70fe6ab5fa8ecd41b8ce58eb52724a45271279e0000000000000000000000000]

/-- The second entries of the upper products of the residual of the nodes `1004 ≤ i < 1506` add up
to `eigenEnergyNegPart1004` (kernel). -/
theorem eigenEnergyNeg_range1004 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).2)
      1004 502 eigenEnergyNegPart1004 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the upper products of the residual over the nodes
`1506 ≤ i < 2008`. -/
def eigenEnergyNegPart1506 : ℕ :=
  joinWords
    [0x1f6867a10c2b1f798cc8, 0xaa857b4e0f16a63dd60a2433334536d1a8ce75cec1d9da6dd4a472c47b99c3a4,
     0x2f1ed17c5ef62f9ca5bd944aa53fc0096feb4a66559f6ec5b078d92fb19e731d,
     0x2e0e30446b69db65ecc3e3193f6c2699c7bcc2938de6ddf00abf76a2f48c2e77,
     0xbd017dae81882adc4c9c90c4dec1c1d6cf850df15a4acf312b1b36bd2b6f199,
     0x34efcbd556084a515ce9e5e2478854cdb7ae5796bfca85caafbc1acde19fc2a8,
     0x869c66d373affb04ee7c49fd7a13c254a3c64345cfede97d0efb0e1dc711ae4d,
     0x6c3c0eaee7ea75fea93ab17579b3c51f0ed8fd13800000000000000000000000]

/-- The second entries of the upper products of the residual of the nodes `1506 ≤ i < 2008` add up
to `eigenEnergyNegPart1506` (kernel). -/
theorem eigenEnergyNeg_range1506 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).2)
      1506 502 eigenEnergyNegPart1506 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the upper products of the residual over the nodes
`2008 ≤ i < 2510`. -/
def eigenEnergyNegPart2008 : ℕ :=
  joinWords
    [0x19e882741a97f9c9540a97b6f61,
     0x6a85323d33456c20e58c61637e7fabe6ea06fdfe84487df208feef906707e5a7,
     0x95dc25b8f78baf0b4cd686e06b742e437d7866661d1d13ace08ff0e82a45e43d,
     0xea86f156202204184e7a4a7bebc2cefe7461dfca73027601dabfacea965b5a80,
     0x605c56b05a7073028a65ba0c096e96f61a6261e29c5e38910e74ec028fd83757,
     0x6eb20b0938d5a0c7df7e9a08d0996b71d91a4cb477176df8d86cae7bdf358c77,
     0xd25fd663583fd9a86c86bc9913ea9f8cf5a33daa2d5954ff9553f655c18b0b6f,
     0x5883c4f042733d43cfc7d909943361a38f40a5b20186d4c00000000000000000]

/-- The second entries of the upper products of the residual of the nodes `2008 ≤ i < 2510` add up
to `eigenEnergyNegPart2008` (kernel). -/
theorem eigenEnergyNeg_range2008 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).2)
      2008 502 eigenEnergyNegPart2008 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the upper products of the residual over the nodes
`2510 ≤ i < 3012`. -/
def eigenEnergyNegPart2510 : ℕ :=
  joinWords
    [0xc76b2a3a97c20617019e0663d4d9e2,
     0xf369e2e9276bfc971fd432f644431166eccd47fd8785fc9acc467f6ec1d1c163,
     0xee8c8b46f0de15e06e05ab9124e4fdb971f149a6c9b58d8bc9bef40af47547d8,
     0xc4926b06e6280d46cb6557a59ff13f5447d30b86b96f41dd10050915399d1388,
     0x54469eb830fe89b12294199ae53f0cc4d39878f5de5a5c637b94aa0df8c205bc,
     0xc1f2fabd913761ad177c3758015926de2b52feacac47d16df2cafe934ebdda8f,
     0x8d677ece45f47d8987bf2743acaffdd077d90d6fd2ea73a06a46efd5ae133275,
     0x1c1a3a34f3b5b1690cf883e069f8690739df3fa77d2e52000000000000000000]

/-- The second entries of the upper products of the residual of the nodes `2510 ≤ i < 3012` add up
to `eigenEnergyNegPart2510` (kernel). -/
theorem eigenEnergyNeg_range2510 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).2)
      2510 502 eigenEnergyNegPart2510 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the upper products of the residual over the nodes
`3012 ≤ i < 3514`. -/
def eigenEnergyNegPart3012 : ℕ :=
  joinWords
    [0x1f4406a89d7e6e1f28443681e231717f,
     0x87f831fabf6639a2d6450d18c73044e365538034a01055e131a61cc501f319a3,
     0x4ac2ed02cd98967a5c58dae32207d3a74fafd63ef30c9eea96d3e533c11d2bb7,
     0xfc9bc6d03a9a5562c3e96261bb95e088e0610c65dc7fe81d810e60acd0272e28,
     0xe97cfc424fd0dccfad999bbae58f949ca3ce86cee4f14f59a7d651783576c1f1,
     0x9107a067038c12df540f659d8f01f16d303e1ff8566a4f473c7dd00c52b5b6d4,
     0x9d3c0827f669fbbae6060477cfcd394aa16ad731527c243776678f87ebdce549,
     0xa1f4a13f89c53bd24c30a2006840996182713182b92ce8a00000000000000000]

/-- The second entries of the upper products of the residual of the nodes `3012 ≤ i < 3514` add up
to `eigenEnergyNegPart3012` (kernel). -/
theorem eigenEnergyNeg_range3012 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).2)
      3012 502 eigenEnergyNegPart3012 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the upper products of the residual over the nodes
`3514 ≤ i < 4016`. -/
def eigenEnergyNegPart3514 : ℕ :=
  joinWords
    [0x317260292b312cfeb3ebcc0a2d0c,
     0x7c3c5d625c9eca3c62f79acbcd418c5a756ae4c13bafb035e90e804ed876cf62,
     0xb4d0a7d6739d78616c9dcc84ba736fd79c7ebbeab3f029690a774afef711038b,
     0x8da7f32e6776567ffa5b0e7681f6828a2788e923b81829c8464968c09adf4dbf,
     0x87b992cb93b1dd3025a977d0fb7b8f2c21856bd2e02892bcd3f594339be9bd91,
     0xaff678f752fa0f3c31600e2c8ee4953bd6ffc04136adf15d7c5b35ad973e7ce1,
     0x5c672bc22f65c5cb3ff05b991ed25a1bd24a730dbc74e6559389087d4f4a953e,
     0x17582fac43ad124174fb7b4d0ee620a8914f784622bc29a00000000000000000]

/-- The second entries of the upper products of the residual of the nodes `3514 ≤ i < 4016` add up
to `eigenEnergyNegPart3514` (kernel). -/
theorem eigenEnergyNeg_range3514 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).2)
      3514 502 eigenEnergyNegPart3514 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the upper products of the residual over the nodes
`4016 ≤ i < 4518`. -/
def eigenEnergyNegPart4016 : ℕ :=
  joinWords
    [0x29c1a04645f623d342f7a8ffcfad,
     0xcf7d98d0c65af23e14ef4589127524b1e54a73fe2d2de384ffd9f7083a6941c0,
     0xf0c6216ab431bd276f4bfcae4deab080d9fa477c4d0a41424510a400f0e6471f,
     0x612eee5fcb9c70c5f6bea1c3d134ae3ee1397979dc112d54c2c40da26717a016,
     0x6ca2b6103c585a0710dd37f1e85b20f79084272f422938d5011303b02b8754e6,
     0xcbb1c0609e1744005e4b28c23c6063e94e9cafd0a6221d7f43555aa2434d6404,
     0xec8f2c9238fdf5018e6101f467ce4c70181ce535f7fd52a03f7ec52d67feeb82,
     0xe3e9fbdd2d6e1e8954a3dd73b3d5101348feabe84974f2800000000000000000]

/-- The second entries of the upper products of the residual of the nodes `4016 ≤ i < 4518` add up
to `eigenEnergyNegPart4016` (kernel). -/
theorem eigenEnergyNeg_range4016 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).2)
      4016 502 eigenEnergyNegPart4016 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the upper products of the residual over the nodes
`4518 ≤ i < 5020`. -/
def eigenEnergyNegPart4518 : ℕ :=
  joinWords
    [0x744b1ecdf32a91f27f80906acb03c7b,
     0x4c6663ea1432660254d99b6c526efa4207483c0c3bda10ae3541e072767826bd,
     0xe578e64e7e7110fa55377e7207e944700fa7a87307e721828c289086c09e80b7,
     0x32716bb2dd923c8f8e4cc862a16eedd5cffde7d3560006bbd1c6dfe4beab04e2,
     0x9f15cfe34c3546dc91adace9e1fc6225583d8ec47cb880dc00e18588de3b71b9,
     0x6a4fa5b952e43fc713a6bfc1c7c65e192b034d9470e7a90f2ef048cfb2f2378e,
     0x6bff4f3a03b2b999d9460294a0be58064e54afa7a0b71aad89ea234b820a3f34,
     0x677c36f95e32fdffdb0e23e4b5d0f09d9137a1b4b9ec89800000000000000000]

/-- The second entries of the upper products of the residual of the nodes `4518 ≤ i < 5020` add up
to `eigenEnergyNegPart4518` (kernel). -/
theorem eigenEnergyNeg_range4518 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).2)
      4518 502 eigenEnergyNegPart4518 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the upper products of the residual over the nodes
`5020 ≤ i < 5522`. -/
def eigenEnergyNegPart5020 : ℕ :=
  joinWords
    [0x450f530dc995541e24e6e47a769c,
     0x6a61da35908c205c3690023bcc6f2a33d1249cebc2043009bdf4aba823c8586b,
     0x6aec0fbde910c425f924b473831e197d33b109a38ad92eb85106e510bb0cdc0,
     0xd07fdf13277eefabafeb7e9badfff5d0704296590fe8cb35e9baf270b269ae00,
     0x3a3149bc5627382615853d5f0fa5e89bff63d8db213fb44188fb9addda16490a,
     0xf55cb4958eb9d8eb3c7af461e28378c14cf5e6a3a10654cbe0bcdf15daf4b517,
     0x2dda507cf9d18f47f6245faca9c99982f066bdc71e2ae3d30249b07a4e117aca,
     0x6f4d1f28290c20581f42ed85e2b076f5ee7c7bd4b38391a00000000000000000]

/-- The second entries of the upper products of the residual of the nodes `5020 ≤ i < 5522` add up
to `eigenEnergyNegPart5020` (kernel). -/
theorem eigenEnergyNeg_range5020 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).2)
      5020 502 eigenEnergyNegPart5020 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the upper products of the residual over the nodes
`5522 ≤ i < 6024`. -/
def eigenEnergyNegPart5522 : ℕ :=
  joinWords
    [0x67ab44d90800907a2d7b7ea, 0xdff20ed037db3b6c2e2df0e5b0e6fc9969a7ae3ee8c29a31b25212e88699f723,
     0xccba3e07a2ea6d06c5884965b6a229ff4b196e89014daa4da16538adbbb50cea,
     0xb1fab8ce1957e57bab40f4efc8337dbd392e2d157f70428e0fecb5615d6214ae,
     0xc4f3affdd3a009c90ae82b6af15b7ab9a3b98e195c0de6692374578819f053ad,
     0xe68de4b942f407bb339eaccdcf3b9d6068af808dc277be9b882f7f4667847af2,
     0x6ede26cb4f9ff7f635676b9af4956fafb845e50982538257bd2ef436c08b1cea,
     0x2b9d66146608523b72e5865f39574f6e513f8e84eccbd400000000000000000]

/-- The second entries of the upper products of the residual of the nodes `5522 ≤ i < 6024` add up
to `eigenEnergyNegPart5522` (kernel). -/
theorem eigenEnergyNeg_range5522 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).2)
      5522 502 eigenEnergyNegPart5522 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the upper products of the residual over the nodes
`6024 ≤ i < 6526`. -/
def eigenEnergyNegPart6024 : ℕ :=
  joinWords
    [0x19488a706b850ab16db208c9774,
     0xd88d4bd3395bc44f61df1c1719775ed05a30dd0e49512fd23ca40d7e7a3be725,
     0xde828a89ba1a58a2caaf3bd45090af835afe7649bb0169112d47a5a63cd5a1,
     0x6f9187b217999f5a5ec012dd190450a903ed02a8c45c04e969af9f565922140d,
     0xb5440f91b7edfc9b24fbd2e7a28701502b4feff010bb01bfc10fde61bd65385c,
     0x516fdae3005cb37637ec19682c499570b02560e4afc45db08bccc2b8ad1c34b7,
     0xf7e9d3a7bc1cf8d2d4395359b52fff1297384e480a4e8dfc361fa0da640da850,
     0x5ae5cbb16832e4986db18b264a7bde29608a7ad8e8a656800000000000000000]

/-- The second entries of the upper products of the residual of the nodes `6024 ≤ i < 6526` add up
to `eigenEnergyNegPart6024` (kernel). -/
theorem eigenEnergyNeg_range6024 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).2)
      6024 502 eigenEnergyNegPart6024 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the upper products of the residual over the nodes
`6526 ≤ i < 7028`. -/
def eigenEnergyNegPart6526 : ℕ :=
  joinWords
    [0xc3fec0c427861295bf68b26a4e1b8e,
     0xf38335cb9b17abdecfd4ae7e153563e6cc3d54c2ad77f923d7c2a23d8119d5cf,
     0xb65bc2514926ac5234f2648c83958d38d655774dcbed76306366d05d70431e90,
     0xccac14fc1797f1db351447e8938bd643e300f9d68dc2eba85009dbe2d16afb07,
     0x5400fe9aefa5230d7f8c42360efb9eb0f9c6e0e835fb2d28fb661b853462c5bb,
     0x4a23b6473fa16ce3ac63ba8979a13718353a083ba142baadbce569789fe5eb4f,
     0xcf0b8e0ca7591c6f9173dbebbf891e689dd5207b48697bbe45fa0971801089e4,
     0x6aba27c61061524bb4ded0be164690e49610274849a964600000000000000000]

/-- The second entries of the upper products of the residual of the nodes `6526 ≤ i < 7028` add up
to `eigenEnergyNegPart6526` (kernel). -/
theorem eigenEnergyNeg_range6526 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).2)
      6526 502 eigenEnergyNegPart6526 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the upper products of the residual over the nodes
`7028 ≤ i < 7530`. -/
def eigenEnergyNegPart7028 : ℕ :=
  joinWords
    [0x1ae59cc5f7887944581d517a5e13297c,
     0x57ba389a7dbae7cdead800102ba97d906bdddd47c48e7304c9656da62b891522,
     0xb28218fd27666829e6f5817775e74ecc89fc026770036a8e6eb4e2393ad9b038,
     0x297cd06aee0f62551ab373926581d7bd5fc499d3eeac3a8be2ebcb56922cf796,
     0x8638894bb82f6afa7e27be27f7e1a6b82f4547f6620ddaaaa950a4fb6a4a0855,
     0x22a7707b8375d80a6beb2475a6859bb13c06ab1702fdc0a8a8a972518c7bab40,
     0x1483676218a4b92615ffc746ecd65e8d5112d009400e6369bb5e399d3b8bd1eb,
     0xb8b08dc807fec42f60e5a54fbe0302dfa60f7608b8bed5c00000000000000000]

/-- The second entries of the upper products of the residual of the nodes `7028 ≤ i < 7530` add up
to `eigenEnergyNegPart7028` (kernel). -/
theorem eigenEnergyNeg_range7028 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).2)
      7028 502 eigenEnergyNegPart7028 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the upper products of the residual over the nodes
`7530 ≤ i < 8032`. -/
def eigenEnergyNegPart7530 : ℕ :=
  joinWords
    [0x1cd0608c748175df82f5279656f8,
     0xae441cd8ab0298d97956bf8f1be83254b820d9ce1a07f70d4ae62ebc7dc0bd4a,
     0xc774188964202cdc330d87fe78a56f2e29534b23a17780e0c0914ddf7c217924,
     0x96f8d4c84ae1cb431ad6af00d0997dcc52a6a41fa208f3ca5d7addadacc60010,
     0xa83d96d1b2afcf38ec2196c68a08854949b45f05724c164f9b0d1559a137046c,
     0x5fdad7b11cb4d8d13b47ee7b18b563f5e3d66859184c0686d94bd18c8575fd81,
     0x29f76ced72e06edeca10db6b67092a9277c33dfab5312535a328b8b316ec0424,
     0x6c75d8de801e5c8386b24342bbd6d3f44bb07650dd3a02800000000000000000]

/-- The second entries of the upper products of the residual of the nodes `7530 ≤ i < 8032` add up
to `eigenEnergyNegPart7530` (kernel). -/
theorem eigenEnergyNeg_range7530 :
    RangeSum
      (fun i ↦ (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).2)
      7530 502 eigenEnergyNegPart7530 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the upper products of the residual over all 8032 nodes. -/
def eigenEnergyNegTotal : ℕ :=
  joinWords
    [0x42fa7f8d3e556ef55c35a6134cd65a46,
     0x6150838a9d06ab4c65ad958319c02f03d404073676e1284c284a4e9fea0d0cb8,
     0x78468405b80efc4d96dd459cc3a313fff973f667bc582434a980400a30efe21f,
     0xd102b4e67b02ebacab25a15955e5721dc66de0a62861f0251e0eb02d06568c7b,
     0xe0abffef5b6bbfd2d88177c900c299e35e511c4d7eb4fd3214ddf5c72407cf40,
     0xe12df48eb2d1f59f956f795c18ad727dcc6351c296d07254a5279fa9eff8c69,
     0x8055eda52877f069967db83689b2efa875fdae0b50d9e7f2559344433b83e3c7,
     0xa4e74ac1f68d6131fe6a405e8b2349f8e607dd66289897000000000000000000]

/-- **The second entries of the upper products of the residual of all 8032 nodes add up to
`eigenEnergyNegTotal`**: the 16 ranges, joined, and one addition of their values in the kernel. -/
theorem eigenEnergyNeg_sum : ∑ i ∈ range 8032,
    (upperProdPair (eigenWeightUpperIntPair i) (eigenEnergyLo i) (eigenEnergyHi i)).2 =
      eigenEnergyNegTotal := by
  have h0 := rangeSum_append eigenEnergyNeg_range0 eigenEnergyNeg_range502
  have h1 := rangeSum_append eigenEnergyNeg_range1004 eigenEnergyNeg_range1506
  have h2 := rangeSum_append h0 h1
  have h3 := rangeSum_append eigenEnergyNeg_range2008 eigenEnergyNeg_range2510
  have h4 := rangeSum_append eigenEnergyNeg_range3012 eigenEnergyNeg_range3514
  have h5 := rangeSum_append h3 h4
  have h6 := rangeSum_append h2 h5
  have h7 := rangeSum_append eigenEnergyNeg_range4016 eigenEnergyNeg_range4518
  have h8 := rangeSum_append eigenEnergyNeg_range5020 eigenEnergyNeg_range5522
  have h9 := rangeSum_append h7 h8
  have h10 := rangeSum_append eigenEnergyNeg_range6024 eigenEnergyNeg_range6526
  have h11 := rangeSum_append eigenEnergyNeg_range7028 eigenEnergyNeg_range7530
  have h12 := rangeSum_append h10 h11
  have h13 := rangeSum_append h9 h12
  have h14 := rangeSum_append h6 h13
  have hv :
      (((eigenEnergyNegPart0 + eigenEnergyNegPart502) + (eigenEnergyNegPart1004 +
      eigenEnergyNegPart1506)) + ((eigenEnergyNegPart2008 + eigenEnergyNegPart2510) +
      (eigenEnergyNegPart3012 + eigenEnergyNegPart3514))) + (((eigenEnergyNegPart4016 +
      eigenEnergyNegPart4518) + (eigenEnergyNegPart5020 + eigenEnergyNegPart5522)) +
      ((eigenEnergyNegPart6024 + eigenEnergyNegPart6526) + (eigenEnergyNegPart7028 +
      eigenEnergyNegPart7530))) =
        eigenEnergyNegTotal := by
    cega
  exact (sum_of_rangeSum h14).trans hv

/-- The sum of the first entries of the lower products of the mass over the nodes `0 ≤ i < 502`. -/
def eigenMassPosPart0 : ℕ :=
  joinWords
    [0x5b, 0x3b6db5b71ce7f4ba5c4d729ed3eea715141c4cecb415156f37a1a58704e1483c,
     0x474c39c9d7b536d57ced916872b020c49ba5e353f7ced916872b020c49ba5e35,
     0x3f7ced916872b020c49ba5e353f7ced916872b020c49ba5e353f7cf1584601a9,
     0xf47315ac93154c92b430e3710694ab4d997c4f9ce90000000000000000000000]

/-- The first entries of the lower products of the mass of the nodes `0 ≤ i < 502` add up to
`eigenMassPosPart0` (kernel). -/
theorem eigenMassPos_range0 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).1)
      0 502 eigenMassPosPart0 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the lower products of the mass over the nodes `502 ≤ i < 1004`.
-/
def eigenMassPosPart502 : ℕ :=
  joinWords
    [0x1d388e, 0xf0781c63ed35be67be1d63fdba489744fe0fe53506a950bda135b632d0291670,
     0x44ee731315942978d4fdf3b645a1cac083126e978d4fdf3b645a1cac083126e9,
     0x78d4fdf3b645a1cac083126e978d4fdf3b645a1cac083126e978d501ac70d89f,
     0x66d999608d073487636ce80b7e18f3a81260fe21f78000000000000000000000]

/-- The first entries of the lower products of the mass of the nodes `502 ≤ i < 1004` add up to
`eigenMassPosPart502` (kernel). -/
theorem eigenMassPos_range502 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).1)
      502 502 eigenMassPosPart502 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the lower products of the mass over the nodes `1004 ≤ i < 1506`.
-/
def eigenMassPosPart1004 : ℕ :=
  joinWords
    [0x196f2, 0xe01e62f1d660c69666789e89b4825ab8780e7f62d867b82d1215138818abc50c,
     0xc360bf1b01b508d4fdf3b645a1cac083126e978d4fdf3b645a1cac083126e978,
     0xd4fdf3b645a1cac083126e978d4fdf3b645a1cac083126e978d4fdf7693b55c8,
     0x4971e3758766f531ef42c18ae999868c31bf0c35118000000000000000000000]

/-- The first entries of the lower products of the mass of the nodes `1004 ≤ i < 1506` add up to
`eigenMassPosPart1004` (kernel). -/
theorem eigenMassPos_range1004 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).1)
      1004 502 eigenMassPosPart1004 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the lower products of the mass over the nodes `1506 ≤ i < 2008`.
-/
def eigenMassPosPart1506 : ℕ :=
  joinWords
    [0x6, 0xa27f288a87feed8ad4398b2ad52f3d06308afd26d9f52e28e500b33f405bd1ec,
     0xf4a353d82d6a118606a534395810624dd2f1a9fbe76c8b4395810624dd2f1a9f,
     0xbe76c8b4395810624dd2f1a9fbe76c8b4395810624dd2f1a9fbe76cc62df0bc6,
     0x4d93ca90fe57cbca67bb0a0bcfb3cf969e6c7a57860000000000000000000000]

/-- The first entries of the lower products of the mass of the nodes `1506 ≤ i < 2008` add up to
`eigenMassPosPart1506` (kernel). -/
theorem eigenMassPos_range1506 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).1)
      1506 502 eigenMassPosPart1506 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the lower products of the mass over the nodes `2008 ≤ i < 2510`.
-/
def eigenMassPosPart2008 : ℕ :=
  joinWords
    [0x5, 0xec68ee4249788fd61b7e67f94d6ccbfb66062e4e130330ffda89649a3261fc24,
     0x5622af547c45b1651015fc65237da3c3c59dac48fd7cc9ea306746c65d1c1e16,
     0xc41051600b3debcb58c164e4a2d212acd34ada946614cf171921519f6c6d5dc3,
     0x2cfbf9a75a22c89e5e5bff32fd33d10c8e8ee85046a175800000000000000000]

/-- The first entries of the lower products of the mass of the nodes `2008 ≤ i < 2510` add up to
`eigenMassPosPart2008` (kernel). -/
theorem eigenMassPos_range2008 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).1)
      2008 502 eigenMassPosPart2008 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the lower products of the mass over the nodes `2510 ≤ i < 3012`.
-/
def eigenMassPosPart2510 : ℕ :=
  joinWords
    [0x15f6d, 0xf91e1b1275511f0037e5e4fd2e4d2818fcc66f17912041b411fcc3223decbc1d,
     0x15aab02314171ba3700340730cf678c1b953f1eac83d4cfc9efed4163c578270,
     0xe0bc5991322764a056b51b2a449cd32fe5b97221b5f40a7b733dfda74650a0b0,
     0x4ef5a494519054cb1548f8732571b2e05ee6fdec9a1993c00000000000000000]

/-- The first entries of the lower products of the mass of the nodes `2510 ≤ i < 3012` add up to
`eigenMassPosPart2510` (kernel). -/
theorem eigenMassPos_range2510 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).1)
      2510 502 eigenMassPosPart2510 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the lower products of the mass over the nodes `3012 ≤ i < 3514`.
-/
def eigenMassPosPart3012 : ℕ :=
  joinWords
    [0x1a3242, 0xece04a597db5c8b3f12e4c3e6ac5c6592d65791830533a3f044f47ff36937a80,
     0xe828afb9c56fd5682a4cfad14235f5af4abc649ae901e8a28252cbe5156e099b,
     0xe2c8a34b905ca41d4446839cf4bd97cb8b9cc61984cd21029e4009f08aa5431a,
     0xde59144919214c4af2478db4b0482b8334b1e801a5fbd6400000000000000000]

/-- The first entries of the lower products of the mass of the nodes `3012 ≤ i < 3514` add up to
`eigenMassPosPart3012` (kernel). -/
theorem eigenMassPos_range3012 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).1)
      3012 502 eigenMassPosPart3012 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the lower products of the mass over the nodes `3514 ≤ i < 4016`.
-/
def eigenMassPosPart3514 : ℕ :=
  joinWords
    [0x51, 0x4b8ebb4ef32f1e607784bc7be2f8798e44c74a7aa0f0cb50faa98608abbfa7df,
     0xa6fbd410be6781a24976bb6ce81949a719957b221403f4ec3cb10124925b9b04,
     0x5578c4102c0287713c155cb37be899d7d557244ec44a0e9406b2ba102f5be0da,
     0x4abb2dce27032e5f8820f28b7133a1dcb24acbfa3dec4f400000000000000000]

/-- The first entries of the lower products of the mass of the nodes `3514 ≤ i < 4016` add up to
`eigenMassPosPart3514` (kernel). -/
theorem eigenMassPos_range3514 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).1)
      3514 502 eigenMassPosPart3514 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the lower products of the mass over the nodes `4016 ≤ i < 4518`.
-/
def eigenMassPosPart4016 : ℕ :=
  joinWords
    [0x50, 0x295a720b8aef37dce366d6e46572baada6f23bcc7f4235d7eafe7dbffbdbeab2,
     0x77feb54e33180da096e530005cd5b42613709df2f964367573fcc7cc81f94d31,
     0x63cec828bf7743dbbb0f37d64ccdfa195e8e70156c39ac4633c1101447ec92f0,
     0xf92396ab85c1235bbc8884de0c52d3ed408fedfd34896e000000000000000000]

/-- The first entries of the lower products of the mass of the nodes `4016 ≤ i < 4518` add up to
`eigenMassPosPart4016` (kernel). -/
theorem eigenMassPos_range4016 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).1)
      4016 502 eigenMassPosPart4016 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the lower products of the mass over the nodes `4518 ≤ i < 5020`.
-/
def eigenMassPosPart4518 : ℕ :=
  joinWords
    [0x1a24b0, 0xef4eda1acf2f531c33b36a5e0a5d82e7181090b03cc46a7156b77e055a1fbe48,
     0x8be9516dc83d4347c4281da22796373882082b42d89f9acf90a8cffda8e2c606,
     0x61c27e6e6142045ecd7dcf639cad357db8ab1c1d9d6095bf08bf03cbad88e61a,
     0xfa1b3675f13d8849f6b3d1e54dd6d4288fa6d7c8e0da83000000000000000000]

/-- The first entries of the lower products of the mass of the nodes `4518 ≤ i < 5020` add up to
`eigenMassPosPart4518` (kernel). -/
theorem eigenMassPos_range4518 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).1)
      4518 502 eigenMassPosPart4518 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the lower products of the mass over the nodes `5020 ≤ i < 5522`.
-/
def eigenMassPosPart5020 : ℕ :=
  joinWords
    [0x16d00, 0xffe675e8c5362b5fc7750daef377bb2b698a59a1a266e747c4eaa586614b12ae,
     0x47a90361c7aac8100598c17931d3a7dc591268b37c76a50d014ca707e65369dd,
     0x6bffef12384c41cf7154d9a10d510c87f61bbff4a79e0662dfc9413cc78b6c6e,
     0x4f6e975c942c5eb3d0c7ea9987b7a6d1e02b9bb3478280c00000000000000000]

/-- The first entries of the lower products of the mass of the nodes `5020 ≤ i < 5522` add up to
`eigenMassPosPart5020` (kernel). -/
theorem eigenMassPos_range5020 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).1)
      5020 502 eigenMassPosPart5020 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the lower products of the mass over the nodes `5522 ≤ i < 6024`.
-/
def eigenMassPosPart5522 : ℕ :=
  joinWords
    [0x6, 0x567def46abb8f9c47fd8eae0a6185b207c89e6c68ac49cd7b827456e8c838ad,
     0xc846fd449a84b67bceb07685eaa8a5d00f580a7e3cf9b77b98d9f6e721b7c3fa,
     0x1808203921c516cd650b1f42d8118f9a64b34d4486d96abcfc75496e478a8976,
     0xa26bcbbcb5ce6f1a4e9f2cfd745782b0d497b898fac926400000000000000000]

/-- The first entries of the lower products of the mass of the nodes `5522 ≤ i < 6024` add up to
`eigenMassPosPart5522` (kernel). -/
theorem eigenMassPos_range5522 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).1)
      5522 502 eigenMassPosPart5522 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the lower products of the mass over the nodes `6024 ≤ i < 6526`.
-/
def eigenMassPosPart6024 : ℕ :=
  joinWords
    [0x5, 0xc686927c8940ea9989b8f6946d2fd591a7ac48997d46bd946ee3024c0ba619a2,
     0x9e2f06f38a53c3d387fc3b82fc942aeec7a9f6035bb209671df8af390d3ce2b2,
     0x69f3a557da17025283c3712e5d3047ec50386bfcd8c4efdbb4c734f134c2b000,
     0x1cca77b55a1f7c85f5a5eb0b68e360033abae73f35df65400000000000000000]

/-- The first entries of the lower products of the mass of the nodes `6024 ≤ i < 6526` add up to
`eigenMassPosPart6024` (kernel). -/
theorem eigenMassPos_range6024 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).1)
      6024 502 eigenMassPosPart6024 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the lower products of the mass over the nodes `6526 ≤ i < 7028`.
-/
def eigenMassPosPart6526 : ℕ :=
  joinWords
    [0x15a2c, 0x4dd48d7e9f4cf69958b45fa15202f922411772a6649bf8cf03449e6dc460f0a,
     0x61e8c9eb161a2d773a2c36359c52a1b77be34e13bdffdc58c7f496a598807833,
     0x70188286f4b6c0c94c77aa866d9295bf41e267e44550337135cd59cebce766a7,
     0x23908eff9c09aca81640727ab09b7969bdc5d900456134000000000000000000]

/-- The first entries of the lower products of the mass of the nodes `6526 ≤ i < 7028` add up to
`eigenMassPosPart6526` (kernel). -/
theorem eigenMassPos_range6526 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).1)
      6526 502 eigenMassPosPart6526 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the lower products of the mass over the nodes `7028 ≤ i < 7530`.
-/
def eigenMassPosPart7028 : ℕ :=
  joinWords
    [0x19dfbb, 0x20a2f014d0a462cb88338d624ff33bec3d785f66a56eafcc0031a836f3251b9a,
     0xb568eb69182d2829200f8a2d6b2bb83ea6e55a5d785e119844e2280e0b3098f8,
     0xbbe65daec8599dfd3a2ac92b74cf3f4815f5575adc2e391fa68ffb286e8c855,
     0x27a1dbb55372904b07025422b2fe9677991c3aba299a14800000000000000000]

/-- The first entries of the lower products of the mass of the nodes `7028 ≤ i < 7530` add up to
`eigenMassPosPart7028` (kernel). -/
theorem eigenMassPos_range7028 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).1)
      7028 502 eigenMassPosPart7028 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the lower products of the mass over the nodes `7530 ≤ i < 8032`.
-/
def eigenMassPosPart7530 : ℕ :=
  joinWords
    [0x51, 0xdb619d5c23616bec1041b8aabd51b543c6ee405ca26b41e832a9baada7e2e69b,
     0x3887712449edee7fdc257de3b0cd82ff29f7c8f505adf0d3a93c44ba1361bfe1,
     0x849363cea2cb3baa9425bf014eda43d3bcc3af9259cb14b8e3e1d4b197378f01,
     0xc888366926cfed88421c27309b636800f79838a88ca0be000000000000000000]

/-- The first entries of the lower products of the mass of the nodes `7530 ≤ i < 8032` add up to
`eigenMassPosPart7530` (kernel). -/
theorem eigenMassPos_range7530 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).1)
      7530 502 eigenMassPosPart7530 := by
  unfold RangeSum
  cega

/-- The sum of the first entries of the lower products of the mass over all 8032 nodes. -/
def eigenMassPosTotal : ℕ :=
  joinWords
    [0x712e32, 0xb1d9765d8977cbddef7ab63cde9f7eda903933b5d50704facf81dcffa3b6ef82,
     0x4110d7e090aa76243815621f62b8ab20f9a9b536a25c8968dc64a12b98b5c32d,
     0xdccc01a7705fe2861cc700596c99632c5619cc44a835196f4a3bdbad51e63b2f,
     0xacf68674c317fa9f8451562d4035efe35eaabc38c5ce32800000000000000000]

/-- **The first entries of the lower products of the mass of all 8032 nodes add up to
`eigenMassPosTotal`**: the 16 ranges, joined, and one addition of their values in the kernel. -/
theorem eigenMassPos_sum : ∑ i ∈ range 8032,
    (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).1 =
      eigenMassPosTotal := by
  have h0 := rangeSum_append eigenMassPos_range0 eigenMassPos_range502
  have h1 := rangeSum_append eigenMassPos_range1004 eigenMassPos_range1506
  have h2 := rangeSum_append h0 h1
  have h3 := rangeSum_append eigenMassPos_range2008 eigenMassPos_range2510
  have h4 := rangeSum_append eigenMassPos_range3012 eigenMassPos_range3514
  have h5 := rangeSum_append h3 h4
  have h6 := rangeSum_append h2 h5
  have h7 := rangeSum_append eigenMassPos_range4016 eigenMassPos_range4518
  have h8 := rangeSum_append eigenMassPos_range5020 eigenMassPos_range5522
  have h9 := rangeSum_append h7 h8
  have h10 := rangeSum_append eigenMassPos_range6024 eigenMassPos_range6526
  have h11 := rangeSum_append eigenMassPos_range7028 eigenMassPos_range7530
  have h12 := rangeSum_append h10 h11
  have h13 := rangeSum_append h9 h12
  have h14 := rangeSum_append h6 h13
  have hv :
      (((eigenMassPosPart0 + eigenMassPosPart502) + (eigenMassPosPart1004 +
      eigenMassPosPart1506)) + ((eigenMassPosPart2008 + eigenMassPosPart2510) +
      (eigenMassPosPart3012 + eigenMassPosPart3514))) + (((eigenMassPosPart4016 +
      eigenMassPosPart4518) + (eigenMassPosPart5020 + eigenMassPosPart5522)) +
      ((eigenMassPosPart6024 + eigenMassPosPart6526) + (eigenMassPosPart7028 +
      eigenMassPosPart7530))) =
        eigenMassPosTotal := by
    cega
  exact (sum_of_rangeSum h14).trans hv

/-- The sum of the second entries of the lower products of the mass over the nodes `0 ≤ i < 502`. -/
def eigenMassNegPart0 : ℕ :=
  joinWords
    [0x50, 0xb5ae767698dbf271d4808fa20e3167cabf0fbc6ed11b0bbe864b86ea347cd118,
     0x73f3c28682986b61210c89f903e40a016f8f901383002d759043f28ccf0a3bad,
     0x56c450dbea91d1f2e4318e1471ed685b3ffba204529225517f6760ef3620950,
     0x73d199c495574c55955f9660f70999cf86a6ccac1c0000000000000000000000]

/-- The second entries of the lower products of the mass of the nodes `0 ≤ i < 502` add up to
`eigenMassNegPart0` (kernel). -/
theorem eigenMassNeg_range0 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).2)
      0 502 eigenMassNegPart0 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the lower products of the mass over the nodes `502 ≤ i < 1004`.
-/
def eigenMassNegPart502 : ℕ :=
  joinWords
    [0x19d25a, 0x3c0dd936ddadd64b2af8e93bb9c18ade30011b2bfe840d3c2955aca73059fdca,
     0x6c10880d734d55e294e394367487e10bad0033ea8d3d9e19674e2ffd72e145ea,
     0x76101c17fc19c0f6388089851e2913f657d6c45db5ccf95f556719e5ef988e6e,
     0x3e2ec5ec74836f3c004ae5338973b511315de3b668000000000000000000000]

/-- The second entries of the lower products of the mass of the nodes `502 ≤ i < 1004` add up to
`eigenMassNegPart502` (kernel). -/
theorem eigenMassNeg_range502 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).2)
      502 502 eigenMassNegPart502 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the lower products of the mass over the nodes
`1004 ≤ i < 1506`. -/
def eigenMassNegPart1004 : ℕ :=
  joinWords
    [0x1678d, 0x804bc08b4f3dbb4ff76d86b57f99e736a790939ad695af7b6ef88db0e32bbbe0,
     0x8af557a895711190a95e757e229c5becf4ae48656e854c2de22f77ab875c2732,
     0x242496f943c7d57119c83799990a5ba46c51a5a563e174409d152e60cb1b5e9b,
     0x60e7ac955617a08a8516fc58d00d5cbb90f4f04d8f8000000000000000000000]

/-- The second entries of the lower products of the mass of the nodes `1004 ≤ i < 1506` add up to
`eigenMassNegPart1004` (kernel). -/
theorem eigenMassNeg_range1004 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).2)
      1004 502 eigenMassNegPart1004 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the lower products of the mass over the nodes
`1506 ≤ i < 2008`. -/
def eigenMassNegPart1506 : ℕ :=
  joinWords
    [0x5, 0xdbc5d87ee60040ec06696345f1f1825fe0261dfff5961774a0fc417f6d2b77c6,
     0x5e82c0ccbcf527075a4c5ceaaddff16dfad3259489250aa4aae3b10397be7505,
     0x15ce92e0b05319069ace5c76c824fb62e31a59debbf1d68e7006d85cae3bbb1a,
     0x818139fcda525326045aee2d225033464d1c6acead0000000000000000000000]

/-- The second entries of the lower products of the mass of the nodes `1506 ≤ i < 2008` add up to
`eigenMassNegPart1506` (kernel). -/
theorem eigenMassNeg_range1506 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).2)
      1506 502 eigenMassNegPart1506 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the lower products of the mass over the nodes
`2008 ≤ i < 2510`. -/
def eigenMassNegPart2008 : ℕ :=
  joinWords
    [0x5, 0xec6924223f716819e78ce3df37a61f19c30a844c07f2b0da56d1feb2bd0ee10b,
     0xe409543cad2efec79ccf9fb4776f220da761edaa8e7d360474c8ece6860a3f86,
     0x1d5db915f4f895b413239c0648d0ff732da72cdb82b5b931689737a12bd67993,
     0x2c0bebce22e63fb8132375999ea5112a20b524716878f9400000000000000000]

/-- The second entries of the lower products of the mass of the nodes `2008 ≤ i < 2510` add up to
`eigenMassNegPart2008` (kernel). -/
theorem eigenMassNeg_range2008 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).2)
      2008 502 eigenMassNegPart2008 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the lower products of the mass over the nodes
`2510 ≤ i < 3012`. -/
def eigenMassNegPart2510 : ℕ :=
  joinWords
    [0x15f6d, 0xfd9b33c2fa861525d754c1cbeac6e975e0e88480492c9a01b0cb868e1e4c3550,
     0xa880a91d269940f5ade0b2950c75fb765bbee8e6cbee0b56e02d20417b1a5870,
     0x7e720ddc5db5dc97c0e55bc7998de187084deff1024671e0beab8085afb3e978,
     0xe7ffcaeac4f169eaa0c9fa2f47faafe74041a982d9fe25400000000000000000]

/-- The second entries of the lower products of the mass of the nodes `2510 ≤ i < 3012` add up to
`eigenMassNegPart2510` (kernel). -/
theorem eigenMassNeg_range2510 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).2)
      2510 502 eigenMassNegPart2510 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the lower products of the mass over the nodes
`3012 ≤ i < 3514`. -/
def eigenMassNegPart3012 : ℕ :=
  joinWords
    [0x1a3242, 0xe86364fa987f42b2c386a442052ad80aae3f5a55403380b774e13b35020ee99c,
     0x65f6b59706cb9ef42c74275176f4f5517e8fce470d7742a2a6d50fdf2d4766c6,
     0x828aa1511a205b919c082cacf9cf6abe541497e09ff89eef14af9918ae44eff6,
     0xfc04fa87e756fa783296f19b1c83cd13e95280aff27543000000000000000000]

/-- The second entries of the lower products of the mass of the nodes `3012 ≤ i < 3514` add up to
`eigenMassNegPart3012` (kernel). -/
theorem eigenMassNeg_range3012 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).2)
      3012 502 eigenMassNegPart3012 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the lower products of the mass over the nodes
`3514 ≤ i < 4016`. -/
def eigenMassNegPart3514 : ℕ :=
  joinWords
    [0x51, 0x4b8e7be982aa97a4c71a194f52d01a979e5d5e5923a544e85d1298dceafee214,
     0x43c8af416545d481ac0f1d9f49e69f4d65fc598aa2f848c784042a7eebbe2f7a,
     0xbbe2b1b367f34d3b97ef99383d64ebc478f1c6fb3fb715b7c8e8f127f0a1a5b5,
     0xcf28f9b225b6d4b71172a7d682dd4f3ce8048a1582645c00000000000000000]

/-- The second entries of the lower products of the mass of the nodes `3514 ≤ i < 4016` add up to
`eigenMassNegPart3514` (kernel). -/
theorem eigenMassNeg_range3514 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).2)
      3514 502 eigenMassNegPart3514 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the lower products of the mass over the nodes
`4016 ≤ i < 4518`. -/
def eigenMassNegPart4016 : ℕ :=
  joinWords
    [0x50, 0x295a9d6d56205f649129c39bb5ab3cbe7e838aee61cccca57b12d2c1e7e43278,
     0x1a549b3c86822712fb68342674e8ab97205a8eca1fe5da2ff6b44b43876412ce,
     0xb3b18ac9ef1e4f47e1a9f76d7ce1d955e164771c0452bb9b1ce0c0010720b55c,
     0x6423b66bf93475a6a0e2bc0b2e946623f86deca1582645c00000000000000000]

/-- The second entries of the lower products of the mass of the nodes `4016 ≤ i < 4518` add up to
`eigenMassNegPart4016` (kernel). -/
theorem eigenMassNeg_range4016 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).2)
      4016 502 eigenMassNegPart4016 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the lower products of the mass over the nodes
`4518 ≤ i < 5020`. -/
def eigenMassNegPart4518 : ℕ :=
  joinWords
    [0x1a24b0, 0xf13e32a220ace5fb7bbec1f6ad87f32a9fe71ed17c2b1e5c16e7324bc52d83d5,
     0x682f2c836cd0a3a74f450cb1b87e2c9d4537bde4bfa450f8aaeda353e9b1e5c0,
     0x5dad72367a61e4c8e7ced49c978197ccaa18b07414b5096e0e8abbe993a45a36,
     0xa038276ae401aac088655a11f46fd00f92c1dcaff27543000000000000000000]

/-- The second entries of the lower products of the mass of the nodes `4518 ≤ i < 5020` add up to
`eigenMassNegPart4518` (kernel). -/
theorem eigenMassNeg_range4518 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).2)
      4518 502 eigenMassNegPart4518 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the lower products of the mass over the nodes
`5020 ≤ i < 5522`. -/
def eigenMassNegPart5020 : ℕ :=
  joinWords
    [0x16d00, 0xfdf6f87c4bcae5685df8eb7f0940e7ff5eac09d3b22bc04b251a10301a97a420,
     0xa64cb476982192528e8cbac6335f744b59b29f2c6db8cbd9f29bb7cecaf993d4,
     0xd88eb9e48edcc61095e34f7ddf2fac478b605e888f96511c23059d31b7e4512c,
     0x845fdc5f020838be7605a93c750360ac7ef53582d9fe25400000000000000000]

/-- The second entries of the lower products of the mass of the nodes `5020 ≤ i < 5522` add up to
`eigenMassNegPart5020` (kernel). -/
theorem eigenMassNeg_range5020 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).2)
      5020 502 eigenMassNegPart5020 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the lower products of the mass over the nodes
`5522 ≤ i < 6024`. -/
def eigenMassNegPart5522 : ℕ :=
  joinWords
    [0x6, 0x567dc4a6992721fb8883fc27570cb464fc79c6c263df4dbd4b4a1caa917ed3f,
     0x2a5b6902622f02e4dc3599d2f56bbe05b7e7dea95b4a344ca2bc7c6a70dce7cc,
     0xa767d06bb9ded25a504184bd5c1d3daffe107f4d2b3c34701ad4764898271e8d,
     0xc5f3132520e1b336af50bc11314af4d26e331a4ac378f9400000000000000000]

/-- The second entries of the lower products of the mass of the nodes `5522 ≤ i < 6024` add up to
`eigenMassNegPart5522` (kernel). -/
theorem eigenMassNeg_range5522 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).2)
      5522 502 eigenMassNegPart5522 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the lower products of the mass over the nodes
`6024 ≤ i < 6526`. -/
def eigenMassNegPart6024 : ℕ :=
  joinWords
    [0x5, 0xc686991bebf3d1a7fd70ca37793154dde1e65b86f49564b029de22ad65e04ad0,
     0x97e11db1963ad5a5412d1be855ad473d03ae8698f8fc615af8c094fde599524b,
     0xa142f33c9f3f13e3878d4b654bbaefdd0c668365beb0f0da99ce51693791ac1c,
     0xc6994f1ada469f542bc6bf863f99bbe38bbf36340b3df3400000000000000000]

/-- The second entries of the lower products of the mass of the nodes `6024 ≤ i < 6526` add up to
`eigenMassNegPart6024` (kernel). -/
theorem eigenMassNeg_range6024 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).2)
      6024 502 eigenMassNegPart6024 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the lower products of the mass over the nodes
`6526 ≤ i < 7028`. -/
def eigenMassNegPart6526 : ℕ :=
  joinWords
    [0x15a2c, 0x95920f7a8393f457074e656b9f89f6d3123539d7ed34c8e474499224ac0d847,
     0xa70157fb4e491d76c48cbac6335f744b59b29f2c6db8cbd9f29bb7cecaf993d4,
     0xd88eb9e48edcc61095e34f7ddf2fac478b605e888f96511c23059d30389775b9,
     0xca6e21347e0ed3e698fc22e19f61067415d60ff272f318000000000000000000]

/-- The second entries of the lower products of the mass of the nodes `6526 ≤ i < 7028` add up to
`eigenMassNegPart6526` (kernel). -/
theorem eigenMassNeg_range6526 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).2)
      6526 502 eigenMassNegPart6526 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the lower products of the mass over the nodes
`7028 ≤ i < 7530`. -/
def eigenMassNegPart7028 : ℕ :=
  joinWords
    [0x19dfbb, 0x1c27f02c198658cc12ffaa49c59538324728667829bde9354d1b9438d1f8d80f,
     0x2c40a9a76e067d2639827d558f886a0de90ec82230482802e85e472af3ef5664,
     0x34b7afa71e38ef065872aba6d4f23ba3b4562117ebbf46deb261c626715235ac,
     0xb551aca353d6aaddf73db7a014d97d76601f865ba4a48a400000000000000000]

/-- The second entries of the lower products of the mass of the nodes `7028 ≤ i < 7530` add up to
`eigenMassNegPart7028` (kernel). -/
theorem eigenMassNeg_range7028 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).2)
      7028 502 eigenMassNegPart7028 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the lower products of the mass over the nodes
`7530 ≤ i < 8032`. -/
def eigenMassNegPart7530 : ℕ :=
  joinWords
    [0x51, 0xdb60e879d0602a94c17b2a505a07908c5ab563a0eda9996285ad8057655d4324,
     0x2d918025210d32d0e8e963181ee49303ab9e244b260ab75f115409ba50184c26,
     0xc413d89ce0c84b2f4e353b02fde7fe33107f16da7b1b6fd474f12250870943b4,
     0x1be711cd8097541f3c01b60b47d49a426f837f69362034800000000000000000]

/-- The second entries of the lower products of the mass of the nodes `7530 ≤ i < 8032` add up to
`eigenMassNegPart7530` (kernel). -/
theorem eigenMassNeg_range7530 :
    RangeSum
      (fun i ↦ (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).2)
      7530 502 eigenMassNegPart7530 := by
  unfold RangeSum
  cega

/-- The sum of the second entries of the lower products of the mass over all 8032 nodes. -/
def eigenMassNegTotal : ℕ :=
  joinWords
    [0x6d988d, 0x51245910ab274dc6ac9cfc11e891f7a9e91d13ed91f4c46568dbe37cd64f6a8f,
     0xeba649ede960b013ba63d4601b54adaa5cf90d127858270d207d53421cb748e2,
     0x939f61ac62f8c84b971115fc2d7faa15cfc818f10871897bccc13f8f2a17c4b1,
     0x280fa9acab7706f47d128699924b2dfe7a2802538d1b18800000000000000000]

/-- **The second entries of the lower products of the mass of all 8032 nodes add up to
`eigenMassNegTotal`**: the 16 ranges, joined, and one addition of their values in the kernel. -/
theorem eigenMassNeg_sum : ∑ i ∈ range 8032,
    (lowerProdPair (eigenWeightLowerIntPair i) (eigenMassLo i) (eigenMassHi i)).2 =
      eigenMassNegTotal := by
  have h0 := rangeSum_append eigenMassNeg_range0 eigenMassNeg_range502
  have h1 := rangeSum_append eigenMassNeg_range1004 eigenMassNeg_range1506
  have h2 := rangeSum_append h0 h1
  have h3 := rangeSum_append eigenMassNeg_range2008 eigenMassNeg_range2510
  have h4 := rangeSum_append eigenMassNeg_range3012 eigenMassNeg_range3514
  have h5 := rangeSum_append h3 h4
  have h6 := rangeSum_append h2 h5
  have h7 := rangeSum_append eigenMassNeg_range4016 eigenMassNeg_range4518
  have h8 := rangeSum_append eigenMassNeg_range5020 eigenMassNeg_range5522
  have h9 := rangeSum_append h7 h8
  have h10 := rangeSum_append eigenMassNeg_range6024 eigenMassNeg_range6526
  have h11 := rangeSum_append eigenMassNeg_range7028 eigenMassNeg_range7530
  have h12 := rangeSum_append h10 h11
  have h13 := rangeSum_append h9 h12
  have h14 := rangeSum_append h6 h13
  have hv :
      (((eigenMassNegPart0 + eigenMassNegPart502) + (eigenMassNegPart1004 +
      eigenMassNegPart1506)) + ((eigenMassNegPart2008 + eigenMassNegPart2510) +
      (eigenMassNegPart3012 + eigenMassNegPart3514))) + (((eigenMassNegPart4016 +
      eigenMassNegPart4518) + (eigenMassNegPart5020 + eigenMassNegPart5522)) +
      ((eigenMassNegPart6024 + eigenMassNegPart6526) + (eigenMassNegPart7028 +
      eigenMassNegPart7530))) =
        eigenMassNegTotal := by
    cega
  exact (sum_of_rangeSum h14).trans hv


end NavierStokes.Nonuniqueness.Exact.EigenResidual

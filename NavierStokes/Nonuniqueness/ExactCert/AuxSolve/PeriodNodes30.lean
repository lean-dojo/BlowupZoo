/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodes18
import Mathlib.Tactic.IntervalCases

/-!
# The nodes 960 to 991 of the mesh 2008 for the residual of the solve of the trial

## Motivation

Do the tests of the nodes `a π / 4016`, `960 ≤ a ≤ 991`, of the three norms of the residual of
the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) pass?

## The idea

For each node the kernel runs the row programs of the eigenfunction and of the trial, tests the
leaves, the derivative stages and the caps of the rows, and compares the forms of the rows with
the four stored words of the node. There is one declaration for each node, checked one after
the other, so that the kernel releases the numbers of a node before the next.
This module imports the module of the block `18` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

One example each, the November data.

* `periodBounds30`: the stored words of the 32 nodes.
* `periodNodeOk_node960` to `periodNodeOk_node991`: one node each.
* `periodNodeOk_block30`: the 32 nodes together.

## Relations

The test is `periodNodeOk` of `ExactCert/AuxSolve/PeriodCheck.lean`. The stored words come from
a computation in floating point that is not trusted: a word that is wrong fails the test.

## What stays open

Nothing here.

Written by `Computation/Exact/generate-solve-period.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open CAS.Numerics

/-- The stored words of the nodes `960` to `991`: four words of 64 bits a node, a node a line. -/
def periodBounds30 : List ℕ := [
  0x000009461914cb4f, 0x0000094619215ee7, 0x001d809bafdc808e, 0x000325a98710108e,
  0x00000a27050d7001, 0x00000a27051a039a, 0x001d41eb5673ef37, 0x000316d361234417,
  0x00000b781f2244c8, 0x00000b781f2ed860, 0x001d21fa36fb65b7, 0x000308b5fe130332,
  0x00000d3d2ce13c99, 0x00000d3d2cedd031, 0x001d1dd8e2657deb, 0x0002fb40c00a32a1,
  0x00000f78b876bd36, 0x00000f78b88350ce, 0x001d31dadbaaf201, 0x0002ee5a38bc2987,
  0x0000122bf47ecd41, 0x0000122bf48b60d9, 0x001d59ae2b2d5b72, 0x0002e1e0b3364576,
  0x00001556a362c615, 0x00001556a36f59ad, 0x001d9078df6f4ffd, 0x0002d5ab1e4b4de8,
  0x000018f704465ad2, 0x000018f70452ee6a, 0x001dd0fba6566e33, 0x0002c98a553054b6,
  0x00001d09c794e419, 0x00001d09c7a177b1, 0x001e15b86454a493, 0x0002bd4abe5a829e,
  0x0000218a0cf23af6, 0x0000218a0cfece8e, 0x001e591b72b00029, 0x0002b0b63315bba7,
  0x000026716bab59d3, 0x000026716bb7ed6b, 0x001e95a6003dbeaf, 0x0002a3961d102826,
  0x00002bb805d92c08, 0x00002bb805e5bfa0, 0x001ec617f435c9a8, 0x000295b5b2a4c354,
  0x00003154a565e37d, 0x00003154a5727715, 0x001ee597ac2f5556, 0x000286e4376e7800,
  0x0000373ce141c2a2, 0x0000373ce14e563a, 0x001eefd5fe6a390a, 0x000276f724f3e2c4,
  0x00003d654884838f, 0x00003d6548911727, 0x001ee12d10395f23, 0x000265cc1f4427c9,
  0x000043c1911e4083, 0x000043c1912ad41b, 0x001eb6b8cbfc3e84, 0x0002534a9b3f59c6,
  0x00004a44c817e696, 0x00004a44c8247a2e, 0x001e6e680f488b05, 0x00023f651ff1b374,
  0x000050e18217765c, 0x000050e1822409f4, 0x001e070604027f12, 0x00022a1a11a9fc90,
  0x0000578a0baed599, 0x0000578a0bbb6931, 0x001d803b7875e4ad, 0x00021373fbeedc92,
  0x00005e3099ad09bd, 0x00005e3099b99d55, 0x001cda886ccc4c8b, 0x0001fb8956b67ec2,
  0x000064c77a054166, 0x000064c77a11d4fe, 0x001c173669362315, 0x0001e27bcac03011,
  0x00006b4145c9ba49, 0x00006b4145d64de1, 0x001b384481fb1223, 0x0001c877001bf1d3,
  0x000071911435121e, 0x000071911441a5b6, 0x001a404e3096ab6b, 0x0001adaf0843c136,
  0x000077aaadea3a2f, 0x000077aaadf6cdc7, 0x0019326e5788d776, 0x0001925e7a3ce1ab,
  0x00007d82bea74ee6, 0x00007d82beb3e27e, 0x0018121fdfa557eb, 0x000176c45ab1cfb6,
  0x0000830f02e26a19, 0x0000830f02eefdb1, 0x0016e31d61258f0d, 0x00015b21eba8acb6,
  0x000088466e6678ea, 0x000088466e730c82, 0x0015a94139cedda9, 0x00013fb87f5d96cf,
  0x00008d2149330f02, 0x00008d21493fa29a, 0x001468674ec42bc7, 0x000124c767f951af,
  0x0000919940a56a71, 0x0000919940b1fe09, 0x0013245187ba98bd, 0x00010a8a1a98032b,
  0x000095a96c2acdb9, 0x000095a96c376151, 0x0011e08fd698cfae, 0x0000f13697af44dc,
  0x0000994e462b759a, 0x0000994e46380932, 0x0010a06c5e98f350, 0x0000d8fc25c34abb,
  0x00009c859b2fc65d, 0x00009c859b3c59f5, 0x000f66dc0d497440, 0x0000c20265ea6ccc]

/-- The node `a = 960` passes its test. -/
theorem periodNodeOk_node960 : periodNodeOk periodBounds30 960 = true := by
  cega

/-- The node `a = 961` passes its test. -/
theorem periodNodeOk_node961 : periodNodeOk periodBounds30 961 = true := by
  cega

/-- The node `a = 962` passes its test. -/
theorem periodNodeOk_node962 : periodNodeOk periodBounds30 962 = true := by
  cega

/-- The node `a = 963` passes its test. -/
theorem periodNodeOk_node963 : periodNodeOk periodBounds30 963 = true := by
  cega

/-- The node `a = 964` passes its test. -/
theorem periodNodeOk_node964 : periodNodeOk periodBounds30 964 = true := by
  cega

/-- The node `a = 965` passes its test. -/
theorem periodNodeOk_node965 : periodNodeOk periodBounds30 965 = true := by
  cega

/-- The node `a = 966` passes its test. -/
theorem periodNodeOk_node966 : periodNodeOk periodBounds30 966 = true := by
  cega

/-- The node `a = 967` passes its test. -/
theorem periodNodeOk_node967 : periodNodeOk periodBounds30 967 = true := by
  cega

/-- The node `a = 968` passes its test. -/
theorem periodNodeOk_node968 : periodNodeOk periodBounds30 968 = true := by
  cega

/-- The node `a = 969` passes its test. -/
theorem periodNodeOk_node969 : periodNodeOk periodBounds30 969 = true := by
  cega

/-- The node `a = 970` passes its test. -/
theorem periodNodeOk_node970 : periodNodeOk periodBounds30 970 = true := by
  cega

/-- The node `a = 971` passes its test. -/
theorem periodNodeOk_node971 : periodNodeOk periodBounds30 971 = true := by
  cega

/-- The node `a = 972` passes its test. -/
theorem periodNodeOk_node972 : periodNodeOk periodBounds30 972 = true := by
  cega

/-- The node `a = 973` passes its test. -/
theorem periodNodeOk_node973 : periodNodeOk periodBounds30 973 = true := by
  cega

/-- The node `a = 974` passes its test. -/
theorem periodNodeOk_node974 : periodNodeOk periodBounds30 974 = true := by
  cega

/-- The node `a = 975` passes its test. -/
theorem periodNodeOk_node975 : periodNodeOk periodBounds30 975 = true := by
  cega

/-- The node `a = 976` passes its test. -/
theorem periodNodeOk_node976 : periodNodeOk periodBounds30 976 = true := by
  cega

/-- The node `a = 977` passes its test. -/
theorem periodNodeOk_node977 : periodNodeOk periodBounds30 977 = true := by
  cega

/-- The node `a = 978` passes its test. -/
theorem periodNodeOk_node978 : periodNodeOk periodBounds30 978 = true := by
  cega

/-- The node `a = 979` passes its test. -/
theorem periodNodeOk_node979 : periodNodeOk periodBounds30 979 = true := by
  cega

/-- The node `a = 980` passes its test. -/
theorem periodNodeOk_node980 : periodNodeOk periodBounds30 980 = true := by
  cega

/-- The node `a = 981` passes its test. -/
theorem periodNodeOk_node981 : periodNodeOk periodBounds30 981 = true := by
  cega

/-- The node `a = 982` passes its test. -/
theorem periodNodeOk_node982 : periodNodeOk periodBounds30 982 = true := by
  cega

/-- The node `a = 983` passes its test. -/
theorem periodNodeOk_node983 : periodNodeOk periodBounds30 983 = true := by
  cega

/-- The node `a = 984` passes its test. -/
theorem periodNodeOk_node984 : periodNodeOk periodBounds30 984 = true := by
  cega

/-- The node `a = 985` passes its test. -/
theorem periodNodeOk_node985 : periodNodeOk periodBounds30 985 = true := by
  cega

/-- The node `a = 986` passes its test. -/
theorem periodNodeOk_node986 : periodNodeOk periodBounds30 986 = true := by
  cega

/-- The node `a = 987` passes its test. -/
theorem periodNodeOk_node987 : periodNodeOk periodBounds30 987 = true := by
  cega

/-- The node `a = 988` passes its test. -/
theorem periodNodeOk_node988 : periodNodeOk periodBounds30 988 = true := by
  cega

/-- The node `a = 989` passes its test. -/
theorem periodNodeOk_node989 : periodNodeOk periodBounds30 989 = true := by
  cega

/-- The node `a = 990` passes its test. -/
theorem periodNodeOk_node990 : periodNodeOk periodBounds30 990 = true := by
  cega

/-- The node `a = 991` passes its test. -/
theorem periodNodeOk_node991 : periodNodeOk periodBounds30 991 = true := by
  cega

/-- The nodes `960 ≤ a ≤ 991` pass their tests. -/
theorem periodNodeOk_block30 (a : ℕ) (h₁ : 960 ≤ a) (h₂ : a < 992) :
    periodNodeOk periodBounds30 a = true := by
  interval_cases a
  exacts [
    periodNodeOk_node960, periodNodeOk_node961, periodNodeOk_node962, periodNodeOk_node963,
    periodNodeOk_node964, periodNodeOk_node965, periodNodeOk_node966, periodNodeOk_node967,
    periodNodeOk_node968, periodNodeOk_node969, periodNodeOk_node970, periodNodeOk_node971,
    periodNodeOk_node972, periodNodeOk_node973, periodNodeOk_node974, periodNodeOk_node975,
    periodNodeOk_node976, periodNodeOk_node977, periodNodeOk_node978, periodNodeOk_node979,
    periodNodeOk_node980, periodNodeOk_node981, periodNodeOk_node982, periodNodeOk_node983,
    periodNodeOk_node984, periodNodeOk_node985, periodNodeOk_node986, periodNodeOk_node987,
    periodNodeOk_node988, periodNodeOk_node989, periodNodeOk_node990, periodNodeOk_node991]

end NavierStokes.Nonuniqueness.Exact.AuxSolve

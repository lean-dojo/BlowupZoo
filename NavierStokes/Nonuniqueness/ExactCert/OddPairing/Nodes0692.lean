/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0680
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5536` to `5543` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5536` to `5543`
add?

## The idea

For each of these nodes the kernel computes the rows of the 25 residual tables and of the
weighted velocity of the eigenfunction from the stored coefficients, and tests the stored
value of the node: the form `⟨V, V⟩`, and for every field the forms `⟨R_j, V⟩` and
`⟨T_j, T_j⟩`, each against a stored number with a tolerance, with the caps of the rows. The
stored numbers are floating point values written here as literals; they prove nothing. A
node is two declarations, because the kernel keeps every value that it computes until the
end of a declaration. Each is closed by `cega`, which in the default build has the kernel
evaluate the test.

## Main results

All for one example, the November data.

* `node5536` to `node5543`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5536_first`, `_second` to `node5543_first`, `_second`: the two tests of a
  node.

## Relations

`firstCheck` and `fieldsCheck` are those of `NodeCheck.lean`. The import of an earlier module of
nodes orders the build only: nothing of that module is used here.

## What stays open

That a passed test encloses the integrals in `θ` at the node is not proved in this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored value of the node `5536`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5536 : ℕ :=
  consChunk 288 0x80000000000000003f510ef58000000000000000d64bcf197ffffffffffffffd73963bf7 <|
  consChunk 288 0x8000000000000000253436977fffffffffffffffc3f05a107fffffffffffffffbc4d6e52 <|
  consChunk 288 0x7fffffffffffffffeb45e0ef80000000000000001d619f5d7fffffffffffffffe0e649b3 <|
  consChunk 288 0x80000000000000000b5eb9917ffffffffffffffff568d8478000000000000000176c17a1 <|
  consChunk 288 0x7ffffffffffffffff75bb29e7ffffffffffffffff762beb180000000000000000b375a82 <|
  consChunk 288 0x7ffffffffffffffffd58b67a80000000000000000a4d46e08000000000000000003e9d30 <|
  consChunk 288 0x7ffffffffffffffffe3953b880000000000000000607f88e7ffffffffffffffffb1949c0 <|
  consChunk 288 0x7ffffffffffffffffbb70d6e7ffffffffffffffffec2910a7ffffffffffffffff9771a2b <|
  consChunk 288 0x800000000001abcdf9b4fc6c80000000004c2b05447664147fffffffffffffffffb8966a <|
  consChunk 288 0x80000000000002b19b794c2d80000000000008c00054849980000000000015ec3864b715 <|
  consChunk 288 0x80000000000006917a4d6e24800000000000000bba956a4d80000000000001393e91f5c8 <|
  consChunk 288 0x8000000000000028fecc48a48000000000000028ea46d0f280000000000000c02c395388 <|
  consChunk 288 0x80000000000000007879df8780000000000000029add4a1080000000000000028c184cb2 <|
  consChunk 288 0x80000000000000008ab339e480000000000000011d8a2f2680000000000000042ee06232 <|
  consChunk 288 0x80000000000000001554fd6580000000000000056630dc9680000000000000001bd911f4 <|
  consChunk 288 0x80000000000000013c7e6ab18000000000000000401a74588000000000000004e6e757c8 <|
  consChunk 288 0x80000000000000001c7081048000000000000000c887dcaf8000000000000001f98948fa <|
  0x80000000000077e4abd289378000000000001d7c5512057e800000000000000017111a50

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5536` pass. -/
theorem node5536_first : firstCheck 5536 node5536 = true := by
  cega

/-- The fields `13` to `24` of the node `5536` pass. -/
theorem node5536_second : fieldsCheck 13 12 5536 node5536 = true := by
  cega

/-- The stored value of the node `5537`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5537 : ℕ :=
  consChunk 288 0x80000000000000003e16ea3c8000000000000000d2ad29e07ffffffffffffffd7d707898 <|
  consChunk 288 0x8000000000000000246a30947fffffffffffffffc51521187fffffffffffffffbd980fd1 <|
  consChunk 288 0x7fffffffffffffffebc5fdcc80000000000000001cded38b7fffffffffffffffe191a298 <|
  consChunk 288 0x80000000000000000b1d9d5b7ffffffffffffffff5b398f4800000000000000016e79bc7 <|
  consChunk 288 0x7ffffffffffffffff795bcbe7ffffffffffffffff78358c380000000000000000aef2712 <|
  consChunk 288 0x7ffffffffffffffffd75587280000000000000000a17b97380000000000000000048bc2a <|
  consChunk 288 0x7ffffffffffffffffe366fb7800000000000000005dfd0257ffffffffffffffffb2b9d19 <|
  consChunk 288 0x7ffffffffffffffffbcc23937ffffffffffffffffebda85a7ffffffffffffffff999a2c0 <|
  consChunk 288 0x800000000001a900b00e623780000000004bb141c34cda007fffffffffffffffffc1bdb9 <|
  consChunk 288 0x80000000000002adf205a20480000000000008b049bce56680000000000015cd0d95fcb9 <|
  consChunk 288 0x80000000000006873afda2bf800000000000000bb3873d1d80000000000001370547f056 <|
  consChunk 288 0x8000000000000028c1a841df8000000000000028b7e018d680000000000000beef6ec417 <|
  consChunk 288 0x8000000000000000761dd47f80000000000000029c7bdfc580000000000000028aac4244 <|
  consChunk 288 0x80000000000000008b722cfe80000000000000011dd54d9380000000000000042c37717c <|
  consChunk 288 0x800000000000000017517df780000000000000055a0e816e80000000000000001df21c92 <|
  consChunk 288 0x80000000000000013a03bba180000000000000004074d8dc8000000000000004e2347abf <|
  consChunk 288 0x80000000000000001c00ec578000000000000000c70d4b278000000000000001f5661bbb <|
  0x80000000000077ad786280b98000000000001d5fb97db0ef800000000000000016f9e895

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5537` pass. -/
theorem node5537_first : firstCheck 5537 node5537 = true := by
  cega

/-- The fields `13` to `24` of the node `5537` pass. -/
theorem node5537_second : fieldsCheck 13 12 5537 node5537 = true := by
  cega

/-- The stored value of the node `5538`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5538 : ℕ :=
  consChunk 288 0x80000000000000003d0cf32a8000000000000000cf48cc8b7ffffffffffffffd86fed067 <|
  consChunk 288 0x800000000000000023c5c3077fffffffffffffffc61118c87fffffffffffffffbeb67bf9 <|
  consChunk 288 0x7fffffffffffffffec27504c80000000000000001c68bbba7fffffffffffffffe21bbd6d <|
  consChunk 288 0x80000000000000000aea5b727ffffffffffffffff5e8a1898000000000000000167e84ae <|
  consChunk 288 0x7ffffffffffffffff7bfe45b7ffffffffffffffff7a431ca80000000000000000ab99aa5 <|
  consChunk 288 0x7ffffffffffffffffd862f80800000000000000009eb2e1c8000000000000000004bc7c2 <|
  consChunk 288 0x7ffffffffffffffffe39b62d800000000000000005c284597ffffffffffffffffb3e47d7 <|
  consChunk 288 0x7ffffffffffffffffbde501e7ffffffffffffffffebef6fc7ffffffffffffffff9b61c49 <|
  consChunk 288 0x800000000001a6359ed73d8380000000004b383d252ed6ff7fffffffffffffffffc5b73a <|
  consChunk 288 0x80000000000002aa4f2b1c8980000000000008a04ca0de8880000000000015ae4095c9bc <|
  consChunk 288 0x800000000000067d12b6c1f4800000000000000b97ed3b5e8000000000000134a4c6fd80 <|
  consChunk 288 0x800000000000002879b7ab5680000000000000287fd8cdb980000000000000bd99380d07 <|
  consChunk 288 0x800000000000000073af3f0f80000000000000029a2d7704800000000000000287451c47 <|
  consChunk 288 0x80000000000000008aeb965280000000000000011d72442880000000000000042509c894 <|
  consChunk 288 0x80000000000000001794dd9180000000000000054ddceb3580000000000000001e713364 <|
  consChunk 288 0x80000000000000013757a8cf800000000000000040101af38000000000000004dccbfb94 <|
  consChunk 288 0x80000000000000001b92f6da8000000000000000c579a88f8000000000000001f0cf2a85 <|
  0x800000000000777653397b4a8000000000001d43344534fa800000000000000016e2c985

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5538` pass. -/
theorem node5538_first : firstCheck 5538 node5538 = true := by
  cega

/-- The fields `13` to `24` of the node `5538` pass. -/
theorem node5538_second : fieldsCheck 13 12 5538 node5538 = true := by
  cega

/-- The stored value of the node `5539`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5539 : ℕ :=
  consChunk 288 0x80000000000000003c37a3668000000000000000cc2344e87ffffffffffffffd903d582c <|
  consChunk 288 0x8000000000000000234a7bc37fffffffffffffffc6e082f67fffffffffffffffbfa49ec2 <|
  consChunk 288 0x7fffffffffffffffec66e8f980000000000000001c0076f67fffffffffffffffe28171ff <|
  consChunk 288 0x80000000000000000ac63cf97ffffffffffffffff605d95680000000000000001633708d <|
  consChunk 288 0x7ffffffffffffffff7d8a0be7ffffffffffffffff7c55b5380000000000000000a98855d <|
  consChunk 288 0x7ffffffffffffffffd8a13ed800000000000000009c87c048000000000000000004712d6 <|
  consChunk 288 0x7ffffffffffffffffe43c09f800000000000000005b124707ffffffffffffffffb515773 <|
  consChunk 288 0x7ffffffffffffffffbed4a9c7ffffffffffffffffec71a457ffffffffffffffff9cbf3ef <|
  consChunk 288 0x800000000001a36ba02f20d580000000004ac002a7c48f6d7fffffffffffffffffc400f2 <|
  consChunk 288 0x80000000000002a6cad0bcc8800000000000088fe497e91c800000000000159020be06a5 <|
  consChunk 288 0x80000000000006730bc8497f800000000000000b65aa4bda80000000000001321037f1f9 <|
  consChunk 288 0x8000000000000028230a51c2800000000000002844ee165080000000000000bc1fb8ac2c <|
  consChunk 288 0x8000000000000000714f0499800000000000000293d6c185800000000000000281ff5bb2 <|
  consChunk 288 0x8000000000000000896e5e7080000000000000011bf3109d80000000000000041829f0f2 <|
  consChunk 288 0x800000000000000015e80d12800000000000000541d1fbcd80000000000000001ce619b6 <|
  consChunk 288 0x800000000000000134698a3f80000000000000003f3825598000000000000004d6289f68 <|
  consChunk 288 0x80000000000000001b269a938000000000000000c3beab5f8000000000000001ebef56c7 <|
  0x800000000000773f6e146a708000000000001d26ddad6cb1800000000000000016cba9fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5539` pass. -/
theorem node5539_first : firstCheck 5539 node5539 = true := by
  cega

/-- The fields `13` to `24` of the node `5539` pass. -/
theorem node5539_second : fieldsCheck 13 12 5539 node5539 = true := by
  cega

/-- The stored value of the node `5540`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5540 : ℕ :=
  consChunk 288 0x80000000000000003b90baad8000000000000000c9362ce47ffffffffffffffd99325b2a <|
  consChunk 288 0x800000000000000022f368157fffffffffffffffc7889c3a7fffffffffffffffc068110e <|
  consChunk 288 0x7fffffffffffffffec88ee4e80000000000000001ba479917fffffffffffffffe2c723e0 <|
  consChunk 288 0x80000000000000000aaf62e77ffffffffffffffff60e358e80000000000000001602bd46 <|
  consChunk 288 0x7ffffffffffffffff7e218ff7ffffffffffffffff7e6baa980000000000000000a896574 <|
  consChunk 288 0x7ffffffffffffffffd82a753800000000000000009ae756f8000000000000000003ba0b2 <|
  consChunk 288 0x7ffffffffffffffffe53aa68800000000000000005aa39fc7ffffffffffffffffb64b422 <|
  consChunk 288 0x7ffffffffffffffffbf96f637ffffffffffffffffed52f007ffffffffffffffff9dbf43e <|
  consChunk 288 0x800000000001a0a2747974ec80000000004a48987d8b9a667fffffffffffffffffbd54ea <|
  consChunk 288 0x80000000000002a384513201800000000000087f1cf67f1a8000000000001572f0ef8bcb <|
  consChunk 288 0x80000000000006692d3eda7e800000000000000b29762099800000000000012f5422450a <|
  consChunk 288 0x8000000000000027c16fcb4880000000000000281116e88b80000000000000ba8a2acc52 <|
  consChunk 288 0x80000000000000006f1ef61c80000000000000028d61fc2180000000000000027d0edfb9 <|
  consChunk 288 0x8000000000000000883283c0800000000000000119a13439800000000000000407fed0c8 <|
  consChunk 288 0x800000000000000013948dc18000000000000005362329d780000000000000001a9efed5 <|
  consChunk 288 0x80000000000000013197204380000000000000003ea4ff1f8000000000000004ce6a2911 <|
  consChunk 288 0x80000000000000001abbd19c8000000000000000c2176ece8000000000000001e718bd4d <|
  0x8000000000007708dd9c5c5c8000000000001d0abed93f36800000000000000016b4829c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5540` pass. -/
theorem node5540_first : firstCheck 5540 node5540 = true := by
  cega

/-- The fields `13` to `24` of the node `5540` pass. -/
theorem node5540_second : fieldsCheck 13 12 5540 node5540 = true := by
  cega

/-- The stored value of the node `5541`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5541 : ℕ :=
  consChunk 288 0x80000000000000003b08bf3c8000000000000000c671ac617ffffffffffffffda1ecef26 <|
  consChunk 288 0x800000000000000022b445767fffffffffffffffc8165a547fffffffffffffffc10ec0f3 <|
  consChunk 288 0x7fffffffffffffffec979cd480000000000000001b50ebb67fffffffffffffffe2f7b401 <|
  consChunk 288 0x80000000000000000aa139267ffffffffffffffff60902ad800000000000000015e36860 <|
  consChunk 288 0x7ffffffffffffffff7e19f1a7ffffffffffffffff8080fa480000000000000000a860207 <|
  consChunk 288 0x7ffffffffffffffffd73efc58000000000000000099a30448000000000000000002be68a <|
  consChunk 288 0x7ffffffffffffffffe6747ed800000000000000005aa232b7ffffffffffffffffb7826c4 <|
  consChunk 288 0x7ffffffffffffffffc03a9587ffffffffffffffffee708587ffffffffffffffff9e81465 <|
  consChunk 288 0x8000000000019ddaad408c75800000000049d1fe37cf1d8e7fffffffffffffffffb37c47 <|
  consChunk 288 0x80000000000002a08ce75aff800000000000086e1ab67eb68000000000001556c083357d <|
  consChunk 288 0x800000000000065f785f0c49800000000000000af30a31d1800000000000012c870eef93 <|
  consChunk 288 0x80000000000000275c3e62a38000000000000027ee0291a780000000000000b8e7c8bb28 <|
  consChunk 288 0x80000000000000006d287a5580000000000000028b8d6b5080000000000000027b0137f7 <|
  consChunk 288 0x80000000000000008852aff880000000000000011734f8b88000000000000003f835a90b <|
  consChunk 288 0x80000000000000001244a2ba80000000000000052ae1296d80000000000000001992681a <|
  consChunk 288 0x80000000000000012f6d95c980000000000000003edf64878000000000000004c624de99 <|
  consChunk 288 0x80000000000000001a52962a8000000000000000c0dec5618000000000000001e279feff <|
  0x80000000000076d24e9b2c788000000000001ceeb0b7aa028000000000000000169d71c7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5541` pass. -/
theorem node5541_first : firstCheck 5541 node5541 = true := by
  cega

/-- The fields `13` to `24` of the node `5541` pass. -/
theorem node5541_second : fieldsCheck 13 12 5541 node5541 = true := by
  cega

/-- The stored value of the node `5542`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5542 : ℕ :=
  consChunk 288 0x80000000000000003a8a77e38000000000000000c3c0010b7ffffffffffffffdaa81a644 <|
  consChunk 288 0x8000000000000000227c430e7fffffffffffffffc89b83327fffffffffffffffc1abd127 <|
  consChunk 288 0x7fffffffffffffffeca0f9b880000000000000001b0085e77fffffffffffffffe3220e8f <|
  consChunk 288 0x80000000000000000a957e097ffffffffffffffff6004001800000000000000015c915b5 <|
  consChunk 288 0x7ffffffffffffffff7de7d7c7ffffffffffffffff829038080000000000000000a85d184 <|
  consChunk 288 0x7ffffffffffffffffd636fe480000000000000000987adb28000000000000000001b3dcf <|
  consChunk 288 0x7ffffffffffffffffe7ba3cb800000000000000005abe40f7ffffffffffffffffb8b6583 <|
  consChunk 288 0x7ffffffffffffffffc0d3d2c7ffffffffffffffffef9ad527ffffffffffffffff9f3071e <|
  consChunk 288 0x8000000000019b15710d8ac88000000000495c2ca4e0c8da7fffffffffffffffffa8e84b <|
  consChunk 288 0x800000000000029dd61576d5800000000000085d03185003800000000000153b53beb79e <|
  consChunk 288 0x8000000000000655e7470c8f800000000000000ac814bfe88000000000000129b804ac07 <|
  consChunk 288 0x8000000000000026f88a8c7a8000000000000027dc9f3dea80000000000000b7440617d8 <|
  consChunk 288 0x80000000000000006b55d89280000000000000028fe255f880000000000000027c9347a5 <|
  consChunk 288 0x800000000000000089d8a5e58000000000000001153f30f18000000000000003eabe86fc <|
  consChunk 288 0x8000000000000000129d4a2d80000000000000051fee8c1480000000000000001abb9c88 <|
  consChunk 288 0x80000000000000012e34f7ae80000000000000003fca3a728000000000000004bdebb343 <|
  consChunk 288 0x800000000000000019eae2878000000000000000c04171cb8000000000000001ddf90975 <|
  0x800000000000769bb0786c508000000000001cd2ab67cfe5800000000000000016867d78

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5542` pass. -/
theorem node5542_first : firstCheck 5542 node5542 = true := by
  cega

/-- The fields `13` to `24` of the node `5542` pass. -/
theorem node5542_second : fieldsCheck 13 12 5542 node5542 = true := by
  cega

/-- The stored value of the node `5543`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5543 : ℕ :=
  consChunk 288 0x800000000000000039ff978b8000000000000000c10a40df7ffffffffffffffdb3061d04 <|
  consChunk 288 0x80000000000000002239b54f7fffffffffffffffc92ac42d7fffffffffffffffc25363b0 <|
  consChunk 288 0x7fffffffffffffffecb3bc5c80000000000000001aadb9e17fffffffffffffffe355e1e9 <|
  consChunk 288 0x80000000000000000a85a2e47ffffffffffffffff5fe6bd1800000000000000015a6c82c <|
  consChunk 288 0x7ffffffffffffffff7e05bd97ffffffffffffffff8493c5280000000000000000a7fdb1f <|
  consChunk 288 0x7ffffffffffffffffd56eff680000000000000000972bb468000000000000000000d2733 <|
  consChunk 288 0x7ffffffffffffffffe8da5d6800000000000000005aa3fad7ffffffffffffffffb9e2447 <|
  consChunk 288 0x7ffffffffffffffffc1781eb7fffffffffffffffff0a009a7ffffffffffffffff9ffa2a3 <|
  consChunk 288 0x80000000000198543864f252800000000048e7173489a3747fffffffffffffffffa02883 <|
  consChunk 288 0x800000000000029b335d302f800000000000084bf250ac49800000000000152031f95f90 <|
  consChunk 288 0x800000000000064c6df7d5e1800000000000000aa0ab44c38000000000000126e8e629db <|
  consChunk 288 0x8000000000000026967b33818000000000000027d2c26e9d80000000000000b5a18856f8 <|
  consChunk 288 0x800000000000000069836bf38000000000000002972e513380000000000000027fe68f33 <|
  consChunk 288 0x80000000000000008ba71d81800000000000000113c0af138000000000000003de8b36a0 <|
  consChunk 288 0x800000000000000013b9d3f880000000000000051518160680000000000000001d444c64 <|
  consChunk 288 0x80000000000000012da682f6800000000000000040b38ca98000000000000004b5f4bf5f <|
  consChunk 288 0x80000000000000001984b11c8000000000000000c00d32fa8000000000000001d9516bdd <|
  0x8000000000007664fe83e1108000000000001cb6accb3ad38000000000000000166fa728

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5543` pass. -/
theorem node5543_first : firstCheck 5543 node5543 = true := by
  cega

/-- The fields `13` to `24` of the node `5543` pass. -/
theorem node5543_second : fieldsCheck 13 12 5543 node5543 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0734
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5968` to `5975` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5968` to `5975`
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

* `node5968` to `node5975`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5968_first`, `_second` to `node5975_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5968`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5968 : ℕ :=
  consChunk 288 0x8000000000000000000024097fffffffffffffffffffe4037ffffffffffffffffffe1cb7 <|
  consChunk 288 0x800000000000000000000e567fffffffffffffffffffe7207ffffffffffffffffffff3ff <|
  consChunk 288 0x7ffffffffffffffffffff5f2800000000000000000000db97ffffffffffffffffffff047 <|
  consChunk 288 0x80000000000000000000066f7ffffffffffffffffffff757800000000000000000000d6d <|
  consChunk 288 0x7ffffffffffffffffffff9317fffffffffffffffffffffcc8000000000000000000008cb <|
  consChunk 288 0x7ffffffffffffffffffffb0680000000000000000000043c7ffffffffffffffffffffd5d <|
  consChunk 288 0x8000000000000000000001f580000000000000000000052180000000000000000000004e <|
  consChunk 288 0x7ffffffffffffffffffffed78000000000000000000002ef7ffffffffffffffffffffd52 <|
  consChunk 288 0x8000000000000353bb2d1a3a8000000000009e3562ac11bb7ffffffffffffffffffffde7 <|
  consChunk 288 0x800000000000000687b80b69800000000000000fce88537d8000000000000032577f4962 <|
  consChunk 288 0x800000000000000e091642ff80000000000000000d2236c48000000000000001ffc83f91 <|
  consChunk 288 0x80000000000000004452000780000000000000006b027d0080000000000000014e440cd9 <|
  consChunk 288 0x800000000000000000295f8b8000000000000000092ac2b98000000000000000076fccfa <|
  consChunk 288 0x8000000000000000026e42d3800000000000000002d2fb07800000000000000005c5fa49 <|
  consChunk 288 0x800000000000000000841ee9800000000000000008ac5b9b800000000000000000b12c60 <|
  consChunk 288 0x800000000000000002626a1180000000000000000131466980000000000000000b1658de <|
  consChunk 288 0x80000000000000000000022980000000000000000193ebe1800000000000000003017b18 <|
  0x80000000000021d2c31cc04d800000000000023c3ab083bc800000000000000000604236

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5968` pass. -/
theorem node5968_first : firstCheck 5968 node5968 = true := by
  cega

/-- The fields `13` to `24` of the node `5968` pass. -/
theorem node5968_second : fieldsCheck 13 12 5968 node5968 = true := by
  cega

/-- The stored value of the node `5969`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5969 : ℕ :=
  consChunk 288 0x800000000000000000003c067ffffffffffffffffffffd047ffffffffffffffffffe13c7 <|
  consChunk 288 0x8000000000000000000021ab7fffffffffffffffffffd30d7fffffffffffffffffffddfd <|
  consChunk 288 0x7fffffffffffffffffffe5b08000000000000000000013827fffffffffffffffffffdf3b <|
  consChunk 288 0x800000000000000000000d9f7fffffffffffffffffffebd5800000000000000000001b9d <|
  consChunk 288 0x7ffffffffffffffffffff0ce80000000000000000000003d80000000000000000000129d <|
  consChunk 288 0x7ffffffffffffffffffff4a48000000000000000000008cd7ffffffffffffffffffff97a <|
  consChunk 288 0x800000000000000000000567800000000000000000000adb8000000000000000000000a5 <|
  consChunk 288 0x7ffffffffffffffffffffd5d80000000000000000000065e7ffffffffffffffffffffa39 <|
  consChunk 288 0x80000000000003365c25511c8000000000009898674954727ffffffffffffffffffffb12 <|
  consChunk 288 0x800000000000000660f189e7800000000000000f771ec37680000000000000309f49d404 <|
  consChunk 288 0x800000000000000d8748ff2980000000000000002030e36880000000000000020cd1d817 <|
  consChunk 288 0x80000000000000004a33d9c6800000000000000070dbfd628000000000000001558ddbd6 <|
  consChunk 288 0x80000000000000000048798d80000000000000000d943b7e800000000000000009a916ba <|
  consChunk 288 0x800000000000000003d2a82d800000000000000003539ee38000000000000000099a43fa <|
  consChunk 288 0x8000000000000000024c2fa180000000000000000888ef1b8000000000000000026a4523 <|
  consChunk 288 0x800000000000000002a2964c80000000000000000203453180000000000000000b38bf0c <|
  consChunk 288 0x8000000000000000000001ee800000000000000001c01d6f8000000000000000035ca4d8 <|
  0x80000000000021850b94eec98000000000000231fc9487978000000000000000005d41b5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5969` pass. -/
theorem node5969_first : firstCheck 5969 node5969 = true := by
  cega

/-- The fields `13` to `24` of the node `5969` pass. -/
theorem node5969_second : fieldsCheck 13 12 5969 node5969 = true := by
  cega

/-- The stored value of the node `5970`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5970 : ℕ :=
  consChunk 288 0x8000000000000000000048bb800000000000000000000a927ffffffffffffffffffe14d0 <|
  consChunk 288 0x800000000000000000002c117fffffffffffffffffffc8657fffffffffffffffffffd225 <|
  consChunk 288 0x7fffffffffffffffffffdce18000000000000000000016837fffffffffffffffffffd619 <|
  consChunk 288 0x80000000000000000000117b7fffffffffffffffffffe59e80000000000000000000233d <|
  consChunk 288 0x7fffffffffffffffffffec488000000000000000000000818000000000000000000017e7 <|
  consChunk 288 0x7ffffffffffffffffffff12e800000000000000000000b407ffffffffffffffffffff75e <|
  consChunk 288 0x800000000000000000000749800000000000000000000def8000000000000000000000d8 <|
  consChunk 288 0x7ffffffffffffffffffffc9380000000000000000000083a7ffffffffffffffffffff88f <|
  consChunk 288 0x80000000000003198435c0ae800000000000931cbb5c7ce37ffffffffffffffffffff988 <|
  consChunk 288 0x80000000000000064570fd91800000000000000f248030e3800000000000002f0613fdaf <|
  consChunk 288 0x800000000000000d0a9ed9a3800000000000000037b4e52480000000000000021e4dd0ad <|
  consChunk 288 0x800000000000000051edf30580000000000000007ac1aacb800000000000000160284394 <|
  consChunk 288 0x800000000000000000665d70800000000000000013b7fca480000000000000000cd809ad <|
  consChunk 288 0x8000000000000000059240d280000000000000000410c5e180000000000000000e84b96d <|
  consChunk 288 0x8000000000000000049f6159800000000000000008657c52800000000000000004d806f8 <|
  consChunk 288 0x8000000000000000031d4a0e800000000000000002fbe55c80000000000000000b8624fb <|
  consChunk 288 0x8000000000000000000001b8800000000000000002139a66800000000000000003b9f253 <|
  0x80000000000021359e7c30c480000000000002279d5ca87d8000000000000000005a56a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5970` pass. -/
theorem node5970_first : firstCheck 5970 node5970 = true := by
  cega

/-- The fields `13` to `24` of the node `5970` pass. -/
theorem node5970_second : fieldsCheck 13 12 5970 node5970 = true := by
  cega

/-- The stored value of the node `5971`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5971 : ℕ :=
  consChunk 288 0x80000000000000000000487c800000000000000000000aff7ffffffffffffffffffe219c <|
  consChunk 288 0x800000000000000000002c347fffffffffffffffffffc88e7fffffffffffffffffffd1f8 <|
  consChunk 288 0x7fffffffffffffffffffdca08000000000000000000016507fffffffffffffffffffd610 <|
  consChunk 288 0x8000000000000000000011857fffffffffffffffffffe57d800000000000000000002353 <|
  consChunk 288 0x7fffffffffffffffffffec338000000000000000000000928000000000000000000017fb <|
  consChunk 288 0x7ffffffffffffffffffff116800000000000000000000b437ffffffffffffffffffff74c <|
  consChunk 288 0x80000000000000000000075e800000000000000000000df98000000000000000000000e1 <|
  consChunk 288 0x7ffffffffffffffffffffc938000000000000000000008467ffffffffffffffffffff889 <|
  consChunk 288 0x80000000000002fcda8c2a4c8000000000008dbf4d8f8d2b7ffffffffffffffffffff978 <|
  consChunk 288 0x80000000000000061800af06800000000000000eaee24cc2800000000000002d5e37c5d8 <|
  consChunk 288 0x800000000000000c9107a5e1800000000000000040667274800000000000000219c9ca64 <|
  consChunk 288 0x800000000000000053bbce4f80000000000000007cd64fc780000000000000015d79ddef <|
  consChunk 288 0x8000000000000000006949b88000000000000000162be21f80000000000000000e1422c3 <|
  consChunk 288 0x800000000000000006266d2b8000000000000000046430de800000000000000010719343 <|
  consChunk 288 0x80000000000000000592bc2b8000000000000000081f39e8800000000000000005f4f3a8 <|
  consChunk 288 0x8000000000000000035528b780000000000000000344322280000000000000000b7ea9d2 <|
  consChunk 288 0x8000000000000000000001878000000000000000023a124d800000000000000003bc4e6c <|
  0x80000000000020e4877fa17b800000000000021d2053ec82800000000000000000578037

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5971` pass. -/
theorem node5971_first : firstCheck 5971 node5971 = true := by
  cega

/-- The fields `13` to `24` of the node `5971` pass. -/
theorem node5971_second : fieldsCheck 13 12 5971 node5971 = true := by
  cega

/-- The stored value of the node `5972`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5972 : ℕ :=
  consChunk 288 0x800000000000000000003ca27fffffffffffffffffffffad7ffffffffffffffffffe391d <|
  consChunk 288 0x8000000000000000000023237fffffffffffffffffffd26b7fffffffffffffffffffdc3f <|
  consChunk 288 0x7fffffffffffffffffffe40c80000000000000000000133b7fffffffffffffffffffde2f <|
  consChunk 288 0x800000000000000000000e227fffffffffffffffffffead3800000000000000000001ca3 <|
  consChunk 288 0x7ffffffffffffffffffff01a800000000000000000000072800000000000000000001361 <|
  consChunk 288 0x7ffffffffffffffffffff4038000000000000000000009177ffffffffffffffffffff90f <|
  consChunk 288 0x8000000000000000000005d5800000000000000000000b478000000000000000000000c2 <|
  consChunk 288 0x7ffffffffffffffffffffd488000000000000000000006b17ffffffffffffffffffff9fd <|
  consChunk 288 0x80000000000002e036321538800000000000887c53af12bf7ffffffffffffffffffffabf <|
  consChunk 288 0x8000000000000005cde6310d800000000000000e08bba0f1800000000000002b971d71fb <|
  consChunk 288 0x800000000000000c19596fc3800000000000000032ec0ee38000000000000001f59ea9c5 <|
  consChunk 288 0x80000000000000004c6a9f0f80000000000000007233d302800000000000000147022704 <|
  consChunk 288 0x8000000000000000004dc1b9800000000000000012a2270f80000000000000000c1ff65b <|
  consChunk 288 0x80000000000000000503dd58800000000000000003f8bd8580000000000000000daf4505 <|
  consChunk 288 0x8000000000000000045b2e1d800000000000000007b1be1f800000000000000004d2458d <|
  consChunk 288 0x80000000000000000308385c80000000000000000298867880000000000000000adf9452 <|
  consChunk 288 0x80000000000000000000015b800000000000000002072f5c8000000000000000034eeedf <|
  0x80000000000020920c7c1d9280000000000002128fb384e580000000000000000054bd8e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5972` pass. -/
theorem node5972_first : firstCheck 5972 node5972 = true := by
  cega

/-- The fields `13` to `24` of the node `5972` pass. -/
theorem node5972_second : fieldsCheck 13 12 5972 node5972 = true := by
  cega

/-- The stored value of the node `5973`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5973 : ℕ :=
  consChunk 288 0x8000000000000000000028de7fffffffffffffffffffec697ffffffffffffffffffe5800 <|
  consChunk 288 0x8000000000000000000013cc7fffffffffffffffffffe2e67fffffffffffffffffffeda5 <|
  consChunk 288 0x7ffffffffffffffffffff0b4800000000000000000000e2f7fffffffffffffffffffebe1 <|
  consChunk 288 0x8000000000000000000008687ffffffffffffffffffff3e6800000000000000000001153 <|
  consChunk 288 0x7ffffffffffffffffffff6bc80000000000000000000002f800000000000000000000b94 <|
  consChunk 288 0x7ffffffffffffffffffff90280000000000000000000056e7ffffffffffffffffffffc14 <|
  consChunk 288 0x80000000000000000000032f8000000000000000000006b8800000000000000000000086 <|
  consChunk 288 0x7ffffffffffffffffffffe768000000000000000000003fe7ffffffffffffffffffffc72 <|
  consChunk 288 0x80000000000002c3b0b47d988000000000008350292e34437ffffffffffffffffffffcf0 <|
  consChunk 288 0x800000000000000577b4524d800000000000000d494d203f8000000000000029ca8e47df <|
  consChunk 288 0x800000000000000ba4214ee9800000000000000019dab0718000000000000001c0b6ad39 <|
  consChunk 288 0x80000000000000003ff0f5ac800000000000000060efc5a68000000000000001259379dd <|
  consChunk 288 0x80000000000000000029736980000000000000000bcc71f18000000000000000086ccc0d <|
  consChunk 288 0x8000000000000000030c754a8000000000000000030f753c8000000000000000084fa284 <|
  consChunk 288 0x800000000000000001f3b36d8000000000000000073a98608000000000000000025af581 <|
  consChunk 288 0x8000000000000000026629598000000000000000017fde53800000000000000009d8cf76 <|
  consChunk 288 0x8000000000000000000001338000000000000000019af0a5800000000000000002b60c89 <|
  0x800000000000203eb38821818000000000000207fe087552800000000000000000520b25

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5973` pass. -/
theorem node5973_first : firstCheck 5973 node5973 = true := by
  cega

/-- The fields `13` to `24` of the node `5973` pass. -/
theorem node5973_second : fieldsCheck 13 12 5973 node5973 = true := by
  cega

/-- The stored value of the node `5974`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5974 : ℕ :=
  consChunk 288 0x8000000000000000000012207fffffffffffffffffffd63a7ffffffffffffffffffe79b6 <|
  consChunk 288 0x8000000000000000000002177ffffffffffffffffffff5de8000000000000000000001b9 <|
  consChunk 288 0x7fffffffffffffffffffff588000000000000000000008647ffffffffffffffffffffbae <|
  consChunk 288 0x8000000000000000000001cc7ffffffffffffffffffffe62800000000000000000000441 <|
  consChunk 288 0x7ffffffffffffffffffffe677fffffffffffffffffffffde800000000000000000000290 <|
  consChunk 288 0x7ffffffffffffffffffffeca8000000000000000000001367fffffffffffffffffffff93 <|
  consChunk 288 0x80000000000000000000001c80000000000000000000017380000000000000000000003e <|
  consChunk 288 0x7fffffffffffffffffffffd18000000000000000000000dd7fffffffffffffffffffff47 <|
  consChunk 288 0x80000000000002a78c3e276d8000000000007e380ba2bc5d7fffffffffffffffffffff7b <|
  consChunk 288 0x800000000000000533175652800000000000000c9a1ae18c80000000000000282521c3c1 <|
  consChunk 288 0x800000000000000b32c18ce28000000000000000090f3af280000000000000019688756a <|
  consChunk 288 0x8000000000000000363ac78380000000000000005502d43c80000000000000010a37984f <|
  consChunk 288 0x8000000000000000001964fe800000000000000007217b63800000000000000005e7afda <|
  consChunk 288 0x800000000000000001d47ddd8000000000000000024b09ff800000000000000004779ac3 <|
  consChunk 288 0x8000000000000000004f6df0800000000000000006e0dbf2800000000000000000921ade <|
  consChunk 288 0x800000000000000001e88c9c800000000000000000dc588c800000000000000008e6ec16 <|
  consChunk 288 0x80000000000000000000010f80000000000000000146dd62800000000000000002572a4a <|
  0x8000000000001fec09befe0b80000000000001fd9df946d48000000000000000004f6195

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5974` pass. -/
theorem node5974_first : firstCheck 5974 node5974 = true := by
  cega

/-- The fields `13` to `24` of the node `5974` pass. -/
theorem node5974_second : fieldsCheck 13 12 5974 node5974 = true := by
  cega

/-- The stored value of the node `5975`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5975 : ℕ :=
  consChunk 288 0x7ffffffffffffffffffffd5b7fffffffffffffffffffc22c7ffffffffffffffffffe9997 <|
  consChunk 288 0x7ffffffffffffffffffff1f380000000000000000000072e800000000000000000001402 <|
  consChunk 288 0x800000000000000000000cae800000000000000000000316800000000000000000000a19 <|
  consChunk 288 0x7ffffffffffffffffffffbc68000000000000000000007f27ffffffffffffffffffff854 <|
  consChunk 288 0x8000000000000000000005657fffffffffffffffffffff937ffffffffffffffffffffa55 <|
  consChunk 288 0x8000000000000000000004117ffffffffffffffffffffd5d8000000000000000000002c3 <|
  consChunk 288 0x7ffffffffffffffffffffd4f7ffffffffffffffffffffca47ffffffffffffffffffffffc <|
  consChunk 288 0x80000000000000000000010d7ffffffffffffffffffffe038000000000000000000001dd <|
  consChunk 288 0x800000000000028c033e97fb800000000000793299fda6eb8000000000000000000001cd <|
  consChunk 288 0x800000000000000511765442800000000000000c166ecc7a8000000000000026bdc9f5d9 <|
  consChunk 288 0x800000000000000ac5b2187a80000000000000000d80549a8000000000000001891f4432 <|
  consChunk 288 0x800000000000000034caa5638000000000000000564d899380000000000000010091549c <|
  consChunk 288 0x8000000000000000002a13c28000000000000000085cdd978000000000000000068e1d1f <|
  consChunk 288 0x8000000000000000025567b88000000000000000022ced40800000000000000005015687 <|
  consChunk 288 0x800000000000000000c176a1800000000000000006b4c445800000000000000000eca8a8 <|
  consChunk 288 0x800000000000000001ee0ba080000000000000000130e66a80000000000000000870b372 <|
  consChunk 288 0x8000000000000000000000ee8000000000000000014a5ce980000000000000000266aebd <|
  0x8000000000001f9a76412bd480000000000001f37aba561d8000000000000000004cbef4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5975` pass. -/
theorem node5975_first : firstCheck 5975 node5975 = true := by
  cega

/-- The fields `13` to `24` of the node `5975` pass. -/
theorem node5975_second : fieldsCheck 13 12 5975 node5975 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

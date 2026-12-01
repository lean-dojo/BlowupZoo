/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0215
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1816` to `1823` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1816` to `1823`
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

* `node1816` to `node1823`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1816_first`, `_second` to `node1823_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1816`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1816 : ℕ :=
  consChunk 288 0x8000000000000000001250fa8000000000000000008fcf6a7fffffffffffffffff804d95 <|
  consChunk 288 0x8000000000000000000f7ebb7fffffffffffffffffe8a5c07fffffffffffffffffddc0ae <|
  consChunk 288 0x7ffffffffffffffffff9351180000000000000000009ced07ffffffffffffffffff4546f <|
  consChunk 288 0x8000000000000000000386047ffffffffffffffffffd89ff800000000000000000072b64 <|
  consChunk 288 0x7ffffffffffffffffffdfb207ffffffffffffffffffb05ae800000000000000000029584 <|
  consChunk 288 0x80000000000000000000dde780000000000000000003f805800000000000000000016e9a <|
  consChunk 288 0x7ffffffffffffffffffdfe568000000000000000000160d97ffffffffffffffffffcee24 <|
  consChunk 288 0x7ffffffffffffffffffe05437ffffffffffffffffffe05167ffffffffffffffffffd9727 <|
  consChunk 288 0x80000000000000006c37b40d8000000000000000610134a580000000000000000000feee <|
  consChunk 288 0x80000000000000004005334980000000000000004d885c0180000000000000006468b2c9 <|
  consChunk 288 0x800000000000000005172afd800000000000000029e6ed28800000000000000036fca4b7 <|
  consChunk 288 0x800000000000000010feb04880000000000000001a813d4b800000000000000022e9a2bc <|
  consChunk 288 0x8000000000000000002d77d480000000000000000c38152880000000000000000685a404 <|
  consChunk 288 0x8000000000000000033acd41800000000000000001862140800000000000000009044149 <|
  consChunk 288 0x8000000000000000044e74268000000000000000003c5f97800000000000000004a3695e <|
  consChunk 288 0x80000000000000000138089b800000000000000001b69a1280000000000000000127b533 <|
  consChunk 288 0x8000000000000000000fe80b800000000000000000cbe9f1800000000000000000acfd8e <|
  0x8000000000000203bccf094380000000000000141e66e1388000000000000001961afb54

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1816` pass. -/
theorem node1816_first : firstCheck 1816 node1816 = true := by
  cega

/-- The fields `13` to `24` of the node `1816` pass. -/
theorem node1816_second : fieldsCheck 13 12 1816 node1816 = true := by
  cega

/-- The stored value of the node `1817`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1817 : ℕ :=
  consChunk 288 0x80000000000000000014c2bc8000000000000000008e54267fffffffffffffffff817604 <|
  consChunk 288 0x8000000000000000001166e07fffffffffffffffffe6db207fffffffffffffffffdc1dd9 <|
  consChunk 288 0x7ffffffffffffffffff76de28000000000000000000a3ea27ffffffffffffffffff2920a <|
  consChunk 288 0x800000000000000000044e2c7ffffffffffffffffffc31b580000000000000000008b3c2 <|
  consChunk 288 0x7ffffffffffffffffffd01c67ffffffffffffffffffb39f780000000000000000003b80a <|
  consChunk 288 0x800000000000000000000e0880000000000000000004697580000000000000000000e8d9 <|
  consChunk 288 0x7ffffffffffffffffffe7a3e800000000000000000020bc87ffffffffffffffffffd10df <|
  consChunk 288 0x7ffffffffffffffffffde6477ffffffffffffffffffe81b27ffffffffffffffffffd48a1 <|
  consChunk 288 0x8000000000000000288eaefe8000000000000000243e298f800000000000000000009e89 <|
  consChunk 288 0x800000000000000019b678ed80000000000000001e346a15800000000000000026321056 <|
  consChunk 288 0x800000000000000002175d4a800000000000000011de9418800000000000000016954ce5 <|
  consChunk 288 0x8000000000000000077c7b3780000000000000000b5f97ac80000000000000000e96640a <|
  consChunk 288 0x8000000000000000000b504a8000000000000000056c4e6f800000000000000002d90404 <|
  consChunk 288 0x80000000000000000149cb91800000000000000000bc648c800000000000000003f75b26 <|
  consChunk 288 0x800000000000000001eb07f88000000000000000000e2df98000000000000000021f1977 <|
  consChunk 288 0x8000000000000000009be6f1800000000000000000a2ece9800000000000000000907826 <|
  consChunk 288 0x8000000000000000000f672580000000000000000061eacd80000000000000000036a7f4 <|
  0x80000000000001d5c41df37b8000000000000013cfc5beb9800000000000000195de4d52

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1817` pass. -/
theorem node1817_first : firstCheck 1817 node1817 = true := by
  cega

/-- The fields `13` to `24` of the node `1817` pass. -/
theorem node1817_second : fieldsCheck 13 12 1817 node1817 = true := by
  cega

/-- The stored value of the node `1818`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1818 : ℕ :=
  consChunk 288 0x8000000000000000001883668000000000000000008e4aff7fffffffffffffffff8147cf <|
  consChunk 288 0x8000000000000000001458747fffffffffffffffffe3f6a07fffffffffffffffffd948c5 <|
  consChunk 288 0x7ffffffffffffffffff4cb3c8000000000000000000b03027fffffffffffffffffefe4a2 <|
  consChunk 288 0x80000000000000000005783d7ffffffffffffffffffa3dac8000000000000000000afe64 <|
  consChunk 288 0x7ffffffffffffffffffb96a67ffffffffffffffffffb7240800000000000000000056038 <|
  consChunk 288 0x7ffffffffffffffffffee8a88000000000000000000519f1800000000000000000002fb1 <|
  consChunk 288 0x7fffffffffffffffffff23648000000000000000000304b17ffffffffffffffffffd3715 <|
  consChunk 288 0x7ffffffffffffffffffdb2af7fffffffffffffffffff2be97ffffffffffffffffffccf8a <|
  consChunk 288 0x800000000000000005ca145c800000000000000005ff6e5a800000000000000000001891 <|
  consChunk 288 0x800000000000000004513ea3800000000000000004864d3680000000000000000592c463 <|
  consChunk 288 0x800000000000000000471d7880000000000000000399b00d800000000000000003e2aaa0 <|
  consChunk 288 0x80000000000000000165bef6800000000000000001d7c3fc80000000000000000211a12f <|
  consChunk 288 0x800000000000000000019faa800000000000000000ffca6a800000000000000000747225 <|
  consChunk 288 0x80000000000000000033fe0b8000000000000000001e7a9a800000000000000000b92d44 <|
  consChunk 288 0x80000000000000000065c64680000000000000000001d5608000000000000000005a416d <|
  consChunk 288 0x80000000000000000020def980000000000000000017a6f680000000000000000016e7d7 <|
  consChunk 288 0x8000000000000000000ee9b48000000000000000000e11658000000000000000000911a2 <|
  0x80000000000001dac2d9d62d80000000000000139efe0774800000000000000193493120

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1818` pass. -/
theorem node1818_first : firstCheck 1818 node1818 = true := by
  cega

/-- The fields `13` to `24` of the node `1818` pass. -/
theorem node1818_second : fieldsCheck 13 12 1818 node1818 = true := by
  cega

/-- The stored value of the node `1819`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1819 : ℕ :=
  consChunk 288 0x8000000000000000001c896c8000000000000000008ea4d97fffffffffffffffff80c099 <|
  consChunk 288 0x8000000000000000001781537fffffffffffffffffe0d6317fffffffffffffffffd630a4 <|
  consChunk 288 0x7ffffffffffffffffff1fc168000000000000000000bda087fffffffffffffffffed0687 <|
  consChunk 288 0x80000000000000000006b6067ffffffffffffffffff82a678000000000000000000d70eb <|
  consChunk 288 0x7ffffffffffffffffffa14a27ffffffffffffffffffbaa82800000000000000000072376 <|
  consChunk 288 0x7ffffffffffffffffffdb28180000000000000000005d7957fffffffffffffffffff6cd2 <|
  consChunk 288 0x7fffffffffffffffffffd505800000000000000000040d597ffffffffffffffffffd5d73 <|
  consChunk 288 0x7ffffffffffffffffffd7a9f7fffffffffffffffffffdebc7ffffffffffffffffffc4d8d <|
  consChunk 288 0x800000000000000020efebf880000000000000001f89ed967fffffffffffffffffff8b4d <|
  consChunk 288 0x800000000000000011c8db86800000000000000015f5973980000000000000001dcaa587 <|
  consChunk 288 0x800000000000000001274f1d80000000000000000b1fd82f80000000000000000e962bc6 <|
  consChunk 288 0x800000000000000003d7ed9f800000000000000005e317a1800000000000000007c8aa0f <|
  consChunk 288 0x800000000000000000186a36800000000000000002a95c8480000000000000000157eade <|
  consChunk 288 0x800000000000000000e1f42a800000000000000000300281800000000000000002029f32 <|
  consChunk 288 0x80000000000000000106bd458000000000000000002198b0800000000000000000cf7088 <|
  consChunk 288 0x8000000000000000002e2f52800000000000000000891da580000000000000000020348e <|
  consChunk 288 0x8000000000000000000e6fa680000000000000000015ea468000000000000000004a9a87 <|
  0x80000000000001dc9e62eeb8800000000000001365087b61800000000000000191774be3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1819` pass. -/
theorem node1819_first : firstCheck 1819 node1819 = true := by
  cega

/-- The fields `13` to `24` of the node `1819` pass. -/
theorem node1819_second : fieldsCheck 13 12 1819 node1819 = true := by
  cega

/-- The stored value of the node `1820`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1820 : ℕ :=
  consChunk 288 0x8000000000000000001fc60c8000000000000000008e4cf17fffffffffffffffff80e2d7 <|
  consChunk 288 0x8000000000000000001a0b2d7fffffffffffffffffde5c347fffffffffffffffffd3c984 <|
  consChunk 288 0x7fffffffffffffffffefb2d08000000000000000000c80727fffffffffffffffffeab5c9 <|
  consChunk 288 0x80000000000000000007b7dd7ffffffffffffffffff676e08000000000000000000f6dda <|
  consChunk 288 0x7ffffffffffffffffff8d8697ffffffffffffffffffbde9d800000000000000000089507 <|
  consChunk 288 0x7ffffffffffffffffffcb1a9800000000000000000066f807ffffffffffffffffffecaad <|
  consChunk 288 0x8000000000000000000069ae80000000000000000004e6447ffffffffffffffffffd8094 <|
  consChunk 288 0x7ffffffffffffffffffd4e918000000000000000000074747ffffffffffffffffffbe505 <|
  consChunk 288 0x800000000000000063fb440880000000000000005c2466437fffffffffffffffffff15a1 <|
  consChunk 288 0x8000000000000000374ac0bc80000000000000004469fee280000000000000005b3b3a95 <|
  consChunk 288 0x80000000000000000401102d80000000000000002277310480000000000000002e1be3c0 <|
  consChunk 288 0x80000000000000000ce2c33480000000000000001444d32c80000000000000001b1cabe3 <|
  consChunk 288 0x8000000000000000003d0185800000000000000009180e98800000000000000004cd88c2 <|
  consChunk 288 0x800000000000000002c77a26800000000000000000e37438800000000000000006ce4bf7 <|
  consChunk 288 0x8000000000000000034f14d88000000000000000005377f680000000000000000321facc <|
  consChunk 288 0x800000000000000000ba24a68000000000000000019b4ca2800000000000000000a545d9 <|
  consChunk 288 0x8000000000000000000df8e6800000000000000000733031800000000000000000c61ba0 <|
  0x80000000000001e422a7b965800000000000001319581d248000000000000001912025aa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1820` pass. -/
theorem node1820_first : firstCheck 1820 node1820 = true := by
  cega

/-- The fields `13` to `24` of the node `1820` pass. -/
theorem node1820_second : fieldsCheck 13 12 1820 node1820 = true := by
  cega

/-- The stored value of the node `1821`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1821 : ℕ :=
  consChunk 288 0x800000000000000000215ff38000000000000000008c64af7fffffffffffffffff827df6 <|
  consChunk 288 0x8000000000000000001b49ef7fffffffffffffffffdd3e6d7fffffffffffffffffd2d77b <|
  consChunk 288 0x7fffffffffffffffffee7e928000000000000000000cc0317fffffffffffffffffe98b07 <|
  consChunk 288 0x800000000000000000083de07ffffffffffffffffff589038000000000000000001076ba <|
  consChunk 288 0x7ffffffffffffffffff82c637ffffffffffffffffffc0b41800000000000000000095d94 <|
  consChunk 288 0x7ffffffffffffffffffc1e6180000000000000000006b8db7ffffffffffffffffffe6b48 <|
  consChunk 288 0x80000000000000000000c357800000000000000000055c747ffffffffffffffffffd9dc0 <|
  consChunk 288 0x7ffffffffffffffffffd3bc280000000000000000000ced07ffffffffffffffffffbb189 <|
  consChunk 288 0x800000000000000097e8e8e780000000000000008a15a0637ffffffffffffffffffed059 <|
  consChunk 288 0x8000000000000000561833f4800000000000000069c6d6ac80000000000000008b7b9511 <|
  consChunk 288 0x8000000000000000067bee6580000000000000003683a0d18000000000000000489d3981 <|
  consChunk 288 0x8000000000000000151cbbe78000000000000000212f69b380000000000000002c2be65d <|
  consChunk 288 0x800000000000000000515df480000000000000000f05b532800000000000000007fe279d <|
  consChunk 288 0x800000000000000004565857800000000000000001a51cc580000000000000000b2d9e94 <|
  consChunk 288 0x80000000000000000560437c8000000000000000006e8b438000000000000000056982f9 <|
  consChunk 288 0x80000000000000000151d7258000000000000000026d427d800000000000000001387b80 <|
  consChunk 288 0x8000000000000000000d8562800000000000000000d8f133800000000000000001167567 <|
  0x8000000000000200e2503c108000000000000012bbc622db80000000000000019257db57

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1821` pass. -/
theorem node1821_first : firstCheck 1821 node1821 = true := by
  cega

/-- The fields `13` to `24` of the node `1821` pass. -/
theorem node1821_second : fieldsCheck 13 12 1821 node1821 = true := by
  cega

/-- The stored value of the node `1822`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1822 : ℕ :=
  consChunk 288 0x80000000000000000020e06c8000000000000000008871d87fffffffffffffffff860354 <|
  consChunk 288 0x8000000000000000001adf8c7fffffffffffffffffdde03b7fffffffffffffffffd3c5dd <|
  consChunk 288 0x7fffffffffffffffffeead868000000000000000000c7baa7fffffffffffffffffe9d9b5 <|
  consChunk 288 0x80000000000000000008253f7ffffffffffffffffff5987b800000000000000000104663 <|
  consChunk 288 0x7ffffffffffffffffff839377ffffffffffffffffffc2ea0800000000000000000094d5b <|
  consChunk 288 0x7ffffffffffffffffffc1763800000000000000000069d587ffffffffffffffffffe6124 <|
  consChunk 288 0x80000000000000000000d1a880000000000000000005540b7ffffffffffffffffffdb37d <|
  consChunk 288 0x7ffffffffffffffffffd497280000000000000000000dd527ffffffffffffffffffbc22f <|
  consChunk 288 0x800000000000000091fd05558000000000000000838fdb217ffffffffffffffffffec902 <|
  consChunk 288 0x800000000000000054d3c35380000000000000006749862a800000000000000086d4fc4a <|
  consChunk 288 0x8000000000000000068cb7aa800000000000000036c09496800000000000000048453ac2 <|
  consChunk 288 0x800000000000000015bd9a73800000000000000021fd3a3080000000000000002ce7341d <|
  consChunk 288 0x80000000000000000044cc2c80000000000000000f8ee822800000000000000008487947 <|
  consChunk 288 0x8000000000000000044619de800000000000000001d5027180000000000000000b85c2b3 <|
  consChunk 288 0x80000000000000000585ff618000000000000000005c9e4d800000000000000005c4897e <|
  consChunk 288 0x80000000000000000177ee6f8000000000000000025239de800000000000000001602f81 <|
  consChunk 288 0x8000000000000000000d1508800000000000000000f319dc800000000000000000f9aa66 <|
  0x80000000000002156780a133800000000000001250ad544f800000000000000194d954f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1822` pass. -/
theorem node1822_first : firstCheck 1822 node1822 = true := by
  cega

/-- The fields `13` to `24` of the node `1822` pass. -/
theorem node1822_second : fieldsCheck 13 12 1822 node1822 = true := by
  cega

/-- The stored value of the node `1823`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1823 : ℕ :=
  consChunk 288 0x8000000000000000001e49d180000000000000000082758b7fffffffffffffffff8b70f0 <|
  consChunk 288 0x80000000000000000018cdc17fffffffffffffffffe03fd37fffffffffffffffffd692fe <|
  consChunk 288 0x7ffffffffffffffffff03e118000000000000000000bb3497fffffffffffffffffeba053 <|
  consChunk 288 0x800000000000000000076ecc7ffffffffffffffffff6a42f8000000000000000000ede13 <|
  consChunk 288 0x7ffffffffffffffffff8fe1e7ffffffffffffffffffc48c5800000000000000000086535 <|
  consChunk 288 0x7ffffffffffffffffffc9c10800000000000000000061d637ffffffffffffffffffeabc5 <|
  consChunk 288 0x80000000000000000000950780000000000000000004cd887ffffffffffffffffffdc1d9 <|
  consChunk 288 0x7ffffffffffffffffffd778580000000000000000000a05b7ffffffffffffffffffc16b3 <|
  consChunk 288 0x800000000000000056f7f6dd80000000000000004dd54cb97ffffffffffffffffffeff57 <|
  consChunk 288 0x800000000000000034697f6880000000000000003ee31c92800000000000000050fbde68 <|
  consChunk 288 0x80000000000000000424eeb1800000000000000022df994680000000000000002d402133 <|
  consChunk 288 0x80000000000000000e369f5a800000000000000015f8b66880000000000000001caa4719 <|
  consChunk 288 0x80000000000000000021a4eb80000000000000000a3b65548000000000000000056c79d6 <|
  consChunk 288 0x800000000000000002a2c7b38000000000000000014b046480000000000000000788e4aa <|
  consChunk 288 0x8000000000000000039e212a8000000000000000002c6c92800000000000000003e5d478 <|
  consChunk 288 0x8000000000000000010c29398000000000000000015fed87800000000000000000fb32da <|
  consChunk 288 0x8000000000000000000ca7c7800000000000000000abe78d8000000000000000008727d7 <|
  0x80000000000001f1b8a51ef78000000000000011e28449df800000000000000197d253fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1823` pass. -/
theorem node1823_first : firstCheck 1823 node1823 = true := by
  cega

/-- The fields `13` to `24` of the node `1823` pass. -/
theorem node1823_second : fieldsCheck 13 12 1823 node1823 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

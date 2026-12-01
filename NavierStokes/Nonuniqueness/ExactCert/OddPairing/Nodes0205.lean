/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0193
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1640` to `1647` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1640` to `1647`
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

* `node1640` to `node1647`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1640_first`, `_second` to `node1647_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1640`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1640 : ℕ :=
  consChunk 288 0x800000000000000006a0a7b580000000000000002554b6287fffffffffffffffdec27134 <|
  consChunk 288 0x8000000000000000056967b67ffffffffffffffff8911f7b7ffffffffffffffff5b67a1f <|
  consChunk 288 0x7ffffffffffffffffceb358e800000000000000002f380a47ffffffffffffffffbc28c80 <|
  consChunk 288 0x8000000000000000017993957ffffffffffffffffe7434dd800000000000000002f6995c <|
  consChunk 288 0x7ffffffffffffffffed033a27ffffffffffffffffecf39478000000000000000017175f7 <|
  consChunk 288 0x7fffffffffffffffffad51628000000000000000015d4fd080000000000000000006a4bc <|
  consChunk 288 0x7fffffffffffffffffcbd035800000000000000000cc5f327fffffffffffffffff45ff2d <|
  consChunk 288 0x7fffffffffffffffff6395937fffffffffffffffffc9b8887fffffffffffffffff2309a1 <|
  consChunk 288 0x80000000000000006d517275800000000000000064abe6307fffffffffffffffffffa7d0 <|
  consChunk 288 0x80000000000000003a41175b8000000000000000494f1695800000000000000062f2de74 <|
  consChunk 288 0x80000000000000000432579f800000000000000023329d4a80000000000000002ff7fd75 <|
  consChunk 288 0x80000000000000000ccaccd78000000000000000146cca8780000000000000001be2f805 <|
  consChunk 288 0x8000000000000000004aad9b800000000000000008f577dc800000000000000004c57aa7 <|
  consChunk 288 0x800000000000000002f08606800000000000000000c8c838800000000000000006c15756 <|
  consChunk 288 0x80000000000000000347205c800000000000000000662559800000000000000002fa5b36 <|
  consChunk 288 0x800000000000000000a24266800000000000000001c320918000000000000000008ef409 <|
  consChunk 288 0x800000000000000003e23da5800000000000000000661274800000000000000000e425fa <|
  0x8000000000000001f335550f80000000000000986e529828800000000000000000fb050b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1640` pass. -/
theorem node1640_first : firstCheck 1640 node1640 = true := by
  cega

/-- The fields `13` to `24` of the node `1640` pass. -/
theorem node1640_second : fieldsCheck 13 12 1640 node1640 = true := by
  cega

/-- The stored value of the node `1641`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1641 : ℕ :=
  consChunk 288 0x8000000000000000066845988000000000000000248daf607fffffffffffffffdf74a802 <|
  consChunk 288 0x8000000000000000053c03837ffffffffffffffff8c902e37ffffffffffffffff5fd4c04 <|
  consChunk 288 0x7ffffffffffffffffd0a6b5b800000000000000002df6ec97ffffffffffffffffbe83584 <|
  consChunk 288 0x8000000000000000016b36237ffffffffffffffffe876b46800000000000000002d9e9c0 <|
  consChunk 288 0x7ffffffffffffffffede7f777ffffffffffffffffed455028000000000000000016071e2 <|
  consChunk 288 0x7fffffffffffffffffb578cc800000000000000001522a968000000000000000000a8a68 <|
  consChunk 288 0x7fffffffffffffffffc934de800000000000000000c2a5917fffffffffffffffff490729 <|
  consChunk 288 0x7fffffffffffffffff67f9437fffffffffffffffffc720557fffffffffffffffff2a4d49 <|
  consChunk 288 0x80000000000000009890de2080000000000000008aa8afb6800000000000000000029b1f <|
  consChunk 288 0x80000000000000005583889b800000000000000069acd4df80000000000000008bc901a1 <|
  consChunk 288 0x80000000000000000680c74c800000000000000035af3c30800000000000000047edddd9 <|
  consChunk 288 0x800000000000000014bcc907800000000000000020c25d7b80000000000000002bef5253 <|
  consChunk 288 0x80000000000000000054912880000000000000000ebd2876800000000000000007e12dd8 <|
  consChunk 288 0x800000000000000004516d818000000000000000019a462c80000000000000000afbbd5a <|
  consChunk 288 0x800000000000000005449ebb8000000000000000007292448000000000000000054d033a <|
  consChunk 288 0x80000000000000000146e91380000000000000000270469480000000000000000130675b <|
  consChunk 288 0x800000000000000003d0477f800000000000000000d4f3ce80000000000000000119ec5c <|
  0x80000000000000021bdf7f4080000000000000970981a41f800000000000000000f8bfb2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1641` pass. -/
theorem node1641_first : firstCheck 1641 node1641 = true := by
  cega

/-- The fields `13` to `24` of the node `1641` pass. -/
theorem node1641_second : fieldsCheck 13 12 1641 node1641 = true := by
  cega

/-- The stored value of the node `1642`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1642 : ℕ :=
  consChunk 288 0x800000000000000006418960800000000000000023dae8997fffffffffffffffe0140c77 <|
  consChunk 288 0x8000000000000000051c9c597ffffffffffffffff8f1ffd17ffffffffffffffff633e71a <|
  consChunk 288 0x7ffffffffffffffffd1e1368800000000000000002cfd7957ffffffffffffffffc01808f <|
  consChunk 288 0x80000000000000000162042b7ffffffffffffffffe92731e800000000000000002c76f84 <|
  consChunk 288 0x7ffffffffffffffffee6d1ec7ffffffffffffffffed99f99800000000000000001566f7b <|
  consChunk 288 0x7fffffffffffffffffb925f48000000000000000014a593b8000000000000000000bbbd0 <|
  consChunk 288 0x7fffffffffffffffffc8f92d800000000000000000bd023d7fffffffffffffffff4c3b63 <|
  consChunk 288 0x7fffffffffffffffff6b48957fffffffffffffffffc6eb027fffffffffffffffff2f5328 <|
  consChunk 288 0x80000000000000008c3a8cec80000000000000007e0a9311800000000000000000039691 <|
  consChunk 288 0x80000000000000005282fdd7800000000000000064202fa6800000000000000081fa2726 <|
  consChunk 288 0x800000000000000006892bc4800000000000000035c9344a800000000000000046b6ed99 <|
  consChunk 288 0x800000000000000015b6cafe800000000000000021e4e76c80000000000000002cbb999b <|
  consChunk 288 0x8000000000000000003ce45980000000000000000f972d9e8000000000000000085258f0 <|
  consChunk 288 0x80000000000000000429b9a1800000000000000001ebb39880000000000000000b844fa0 <|
  consChunk 288 0x80000000000000000580c3d780000000000000000051157e800000000000000005e36a4d <|
  consChunk 288 0x80000000000000000189313f800000000000000002393bc6800000000000000001740699 <|
  consChunk 288 0x800000000000000003be9b82800000000000000001012442800000000000000000e3f3d0 <|
  0x80000000000000024e5516a580000000000000959f45ab4f800000000000000000f67e73

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1642` pass. -/
theorem node1642_first : firstCheck 1642 node1642 = true := by
  cega

/-- The fields `13` to `24` of the node `1642` pass. -/
theorem node1642_second : fieldsCheck 13 12 1642 node1642 = true := by
  cega

/-- The stored value of the node `1643`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1643 : ℕ :=
  consChunk 288 0x8000000000000000062dca888000000000000000233dc0af7fffffffffffffffe09f60df <|
  consChunk 288 0x8000000000000000050c42d57ffffffffffffffff90af6a87ffffffffffffffff65912e1 <|
  consChunk 288 0x7ffffffffffffffffd254c36800000000000000002c511597ffffffffffffffffc0d7b51 <|
  consChunk 288 0x8000000000000000015e60de7ffffffffffffffffe94ab5c800000000000000002bff3a2 <|
  consChunk 288 0x7ffffffffffffffffee8b5337ffffffffffffffffedf1e6980000000000000000153f9da <|
  consChunk 288 0x7fffffffffffffffffb80000800000000000000001461c408000000000000000000a049b <|
  consChunk 288 0x7fffffffffffffffffcb4b92800000000000000000bbc66d7fffffffffffffffff4fa006 <|
  consChunk 288 0x7fffffffffffffffff6d6e137fffffffffffffffffc947ed7fffffffffffffffff31ef51 <|
  consChunk 288 0x800000000000000052838b29800000000000000049403cdb8000000000000000000272fb <|
  consChunk 288 0x800000000000000033cc040480000000000000003d48fb8380000000000000004da78c5a <|
  consChunk 288 0x8000000000000000044476a18000000000000000237f204b80000000000000002d658087 <|
  consChunk 288 0x80000000000000000ef1c377800000000000000016ec61ae80000000000000001da3d379 <|
  consChunk 288 0x8000000000000000001708de80000000000000000ad4c02c800000000000000005bd6724 <|
  consChunk 288 0x8000000000000000029ae20f8000000000000000017a5429800000000000000007ee04a7 <|
  consChunk 288 0x800000000000000003cc2d4a8000000000000000001d2b2a80000000000000000443063b <|
  consChunk 288 0x80000000000000000132fc408000000000000000014b8a5380000000000000000122527b <|
  consChunk 288 0x800000000000000003ad3894800000000000000000c652bd8000000000000000006ed1d9 <|
  0x800000000000000212080ce480000000000000943ea9d84b800000000000000000f44149

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1643` pass. -/
theorem node1643_first : firstCheck 1643 node1643 = true := by
  cega

/-- The fields `13` to `24` of the node `1643` pass. -/
theorem node1643_second : fieldsCheck 13 12 1643 node1643 = true := by
  cega

/-- The stored value of the node `1644`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1644 : ℕ :=
  consChunk 288 0x8000000000000000062a5952800000000000000022b37a497fffffffffffffffe1193d6f <|
  consChunk 288 0x80000000000000000508d6bc7ffffffffffffffff91626777ffffffffffffffff66f3881 <|
  consChunk 288 0x7ffffffffffffffffd21dca6800000000000000002be72097ffffffffffffffffc0e0837 <|
  consChunk 288 0x8000000000000000015f7fca7ffffffffffffffffe8f57b6800000000000000002c1e67b <|
  consChunk 288 0x7ffffffffffffffffee515407ffffffffffffffffee4c69480000000000000000157fd2b <|
  consChunk 288 0x7fffffffffffffffffb2b9a780000000000000000144f23980000000000000000005d29d <|
  consChunk 288 0x7fffffffffffffffffcfcb4a800000000000000000be511e7fffffffffffffffff532bbf <|
  consChunk 288 0x7fffffffffffffffff6e92a67fffffffffffffffffcdd64a7fffffffffffffffff3278c6 <|
  consChunk 288 0x80000000000000001b239883800000000000000017eedf7a7fffffffffffffffffff7f6a <|
  consChunk 288 0x800000000000000012dee9b180000000000000001550c54680000000000000001a19cd0b <|
  consChunk 288 0x80000000000000000191d15880000000000000000e11f4b680000000000000001103d08a <|
  consChunk 288 0x80000000000000000612af9e800000000000000008f68c9780000000000000000b26f5d3 <|
  consChunk 288 0x800000000000000000020aa18000000000000000046dd7e9800000000000000002478b8b <|
  consChunk 288 0x800000000000000000ef9c82800000000000000000a4a0d1800000000000000003362cc7 <|
  consChunk 288 0x80000000000000000193b3b380000000000000000001796a800000000000000001c6a156 <|
  consChunk 288 0x8000000000000000008ca85b8000000000000000006bbc4e8000000000000000007f53eb <|
  consChunk 288 0x8000000000000000039c1d9f8000000000000000005549528000000000000000001b5fa3 <|
  0x8000000000000001f37d3b838000000000000092ff89e8f1800000000000000000f2082d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1644` pass. -/
theorem node1644_first : firstCheck 1644 node1644 = true := by
  cega

/-- The fields `13` to `24` of the node `1644` pass. -/
theorem node1644_second : fieldsCheck 13 12 1644 node1644 = true := by
  cega

/-- The stored value of the node `1645`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1645 : ℕ :=
  consChunk 288 0x8000000000000000063125e880000000000000002235e4847fffffffffffffffe18770ae <|
  consChunk 288 0x8000000000000000050d8b3c7ffffffffffffffff918a14c7ffffffffffffffff67bccfb <|
  consChunk 288 0x7ffffffffffffffffd17c556800000000000000002ba78887ffffffffffffffffc076915 <|
  consChunk 288 0x8000000000000000016396827ffffffffffffffffe8551d9800000000000000002c9c10a <|
  consChunk 288 0x7ffffffffffffffffede065e7ffffffffffffffffeea7fb88000000000000000016009db <|
  consChunk 288 0x7fffffffffffffffffaae5ab80000000000000000145b745800000000000000000001b1e <|
  consChunk 288 0x7fffffffffffffffffd59fed800000000000000000c336447fffffffffffffffff56ca0c <|
  consChunk 288 0x7fffffffffffffffff6f13a17fffffffffffffffffd3bcba7fffffffffffffffff31b459 <|
  consChunk 288 0x80000000000000001408faaa800000000000000013011a7c7ffffffffffffffffffb6ddc <|
  consChunk 288 0x80000000000000000b27469680000000000000000d69b3df800000000000000012195526 <|
  consChunk 288 0x800000000000000000abe40c8000000000000000076b406f80000000000000000937a687 <|
  consChunk 288 0x80000000000000000280729f800000000000000003a0501e80000000000000000498fb44 <|
  consChunk 288 0x8000000000000000000f25ce800000000000000001b9758a800000000000000000d1427c <|
  consChunk 288 0x8000000000000000008b31208000000000000000001c10538000000000000000014c0d85 <|
  consChunk 288 0x800000000000000000b2bc3e80000000000000000014cda78000000000000000007fa224 <|
  consChunk 288 0x80000000000000000021062c80000000000000000053813b80000000000000000012451e <|
  consChunk 288 0x8000000000000000038b49928000000000000000000b93158000000000000000002f0924 <|
  0x8000000000000001f94e37468000000000000091bfbc4fe9800000000000000000efd318

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1645` pass. -/
theorem node1645_first : firstCheck 1645 node1645 = true := by
  cega

/-- The fields `13` to `24` of the node `1645` pass. -/
theorem node1645_second : fieldsCheck 13 12 1645 node1645 = true := by
  cega

/-- The stored value of the node `1646`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1646 : ℕ :=
  consChunk 288 0x8000000000000000063a1fc0800000000000000021bcc00d7fffffffffffffffe1f1b08f <|
  consChunk 288 0x80000000000000000513fd2d7ffffffffffffffff91926667ffffffffffffffff686150d <|
  consChunk 288 0x7ffffffffffffffffd0c5899800000000000000002b723c67ffffffffffffffffbff485c <|
  consChunk 288 0x80000000000000000168446a7ffffffffffffffffe7a641d800000000000000002d2d16d <|
  consChunk 288 0x7ffffffffffffffffed64c987ffffffffffffffffef0298780000000000000000168e1d5 <|
  consChunk 288 0x7fffffffffffffffffa29b9880000000000000000146e71c7ffffffffffffffffffa2347 <|
  consChunk 288 0x7fffffffffffffffffdbaa7b800000000000000000c891477fffffffffffffffff5a5fe8 <|
  consChunk 288 0x7fffffffffffffffff6f6da27fffffffffffffffffd9da8c7fffffffffffffffff30a814 <|
  consChunk 288 0x80000000000000004374c0c480000000000000003ee63e8a7ffffffffffffffffff72ae7 <|
  consChunk 288 0x80000000000000002354f3b680000000000000002c67ff4480000000000000003ca15308 <|
  consChunk 288 0x8000000000000000025239678000000000000000154c0b1380000000000000001cb7cde8 <|
  consChunk 288 0x80000000000000000744b56080000000000000000b6d331580000000000000000f7baad7 <|
  consChunk 288 0x80000000000000000033a2bc80000000000000000503199f80000000000000000295c32a <|
  consChunk 288 0x800000000000000001c4178080000000000000000052628a800000000000000003cff05e <|
  consChunk 288 0x800000000000000001e9d3468000000000000000004764a980000000000000000180640a <|
  consChunk 288 0x8000000000000000004a6ef480000000000000000118809d80000000000000000035cb87 <|
  consChunk 288 0x8000000000000000037abb618000000000000000002638dc8000000000000000009a8f80 <|
  0x8000000000000001f96787d98000000000000090742c940a800000000000000000eda206

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1646` pass. -/
theorem node1646_first : firstCheck 1646 node1646 = true := by
  cega

/-- The fields `13` to `24` of the node `1646` pass. -/
theorem node1646_second : fieldsCheck 13 12 1646 node1646 = true := by
  cega

/-- The stored value of the node `1647`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1647 : ℕ :=
  consChunk 288 0x8000000000000000063cfdaf8000000000000000213f8fd87fffffffffffffffe25fe7f7 <|
  consChunk 288 0x800000000000000005159c487ffffffffffffffff91ea4bc7ffffffffffffffff6958a56 <|
  consChunk 288 0x7ffffffffffffffffd050d6b800000000000000002b2640c7ffffffffffffffffbfb78a7 <|
  consChunk 288 0x8000000000000000016b192d7ffffffffffffffffe727312800000000000000002d84477 <|
  consChunk 288 0x7ffffffffffffffffed0bf3d7ffffffffffffffffef5a2fd8000000000000000016f2ffc <|
  consChunk 288 0x7fffffffffffffffff9c015c80000000000000000146f2da7ffffffffffffffffff53843 <|
  consChunk 288 0x7fffffffffffffffffe0c4cd800000000000000000cc70197fffffffffffffffff5dd1d2 <|
  consChunk 288 0x7fffffffffffffffff70210b7fffffffffffffffffdf07997fffffffffffffffff30615a <|
  consChunk 288 0x800000000000000082b43cd5800000000000000077cdf8b27ffffffffffffffffff3a96f <|
  consChunk 288 0x800000000000000047c248558000000000000000590997378000000000000000770158cf <|
  consChunk 288 0x8000000000000000052a985e80000000000000002c7cbdc780000000000000003baf8f27 <|
  consChunk 288 0x80000000000000001084a61c80000000000000001a06e12c800000000000000022ec8f4f <|
  consChunk 288 0x80000000000000000051a0c480000000000000000ba22449800000000000000006255767 <|
  consChunk 288 0x8000000000000000039ba80d8000000000000000011b8c31800000000000000008b8cade <|
  consChunk 288 0x8000000000000000043e26f98000000000000000006fd72b800000000000000003f8c936 <|
  consChunk 288 0x800000000000000000e7e41b80000000000000000219ffb1800000000000000000cd0b2d <|
  consChunk 288 0x8000000000000000036a72088000000000000000008f5af3800000000000000001065274 <|
  0x80000000000000020cd0402f800000000000008f1a6ada31800000000000000000eb74ee

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1647` pass. -/
theorem node1647_first : firstCheck 1647 node1647 = true := by
  cega

/-- The fields `13` to `24` of the node `1647` pass. -/
theorem node1647_second : fieldsCheck 13 12 1647 node1647 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

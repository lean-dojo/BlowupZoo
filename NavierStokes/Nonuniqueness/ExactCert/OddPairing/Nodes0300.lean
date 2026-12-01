/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0288
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2400` to `2407` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2400` to `2407`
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

* `node2400` to `node2407`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2400_first`, `_second` to `node2407_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2400`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2400 : ℕ :=
  consChunk 288 0x7ffffffffffffffec53133b37ffffffffffffffdc50881608000000000000000a4dbdf06 <|
  consChunk 288 0x7fffffffffffffff583a1dfb8000000000000000b5730996800000000000000104c444c3 <|
  consChunk 288 0x8000000000000000651d56247fffffffffffffffca0a728680000000000000006adf9f46 <|
  consChunk 288 0x7fffffffffffffffe6cb176a80000000000000003ce225827fffffffffffffffbc2faa4d <|
  consChunk 288 0x800000000000000028ddefc280000000000000001d139f027fffffffffffffffda3cc255 <|
  consChunk 288 0x80000000000000000c0b84877fffffffffffffffe1ca37517ffffffffffffffffaff66ae <|
  consChunk 288 0x800000000000000005c07de07fffffffffffffffe82b426e8000000000000000156e0722 <|
  consChunk 288 0x800000000000000011bd542680000000000000000301b49180000000000000001595e4d8 <|
  consChunk 288 0x800000000004de593cf8f8528000000000297a40ffb804f97fffffffffffffffff744897 <|
  consChunk 288 0x80000000000066d92d757f54800000000000cf6d2d4f68168000000000012e3d1ca64ced <|
  consChunk 288 0x8000000000000d0faf617dfc80000000000022c9ced043b2800000000000534f2218bbbf <|
  consChunk 288 0x8000000000000ac67a9386138000000000000e588dc515058000000000001e44bd6c0684 <|
  consChunk 288 0x800000000000028fc39bd9c480000000000004614ac8f1df80000000000002089295535c <|
  consChunk 288 0x80000000000002d2a9d1506c800000000000001270f91ac580000000000004e0da58fbe8 <|
  consChunk 288 0x80000000000001adfd635714800000000000015f059a0fcd80000000000000706a66b7c8 <|
  consChunk 288 0x8000000000000007fddc093a800000000000016cfd7059df800000000000001be6760d1e <|
  consChunk 288 0x800000000000000005f44a0180000000000000009ce2c06380000000000000eed715374d <|
  0x80000000000068861dc9262980000000000014b637f1c0ec80000000000000000effad18

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2400` pass. -/
theorem node2400_first : firstCheck 2400 node2400 = true := by
  cega

/-- The fields `13` to `24` of the node `2400` pass. -/
theorem node2400_second : fieldsCheck 13 12 2400 node2400 = true := by
  cega

/-- The stored value of the node `2401`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2401 : ℕ :=
  consChunk 288 0x7ffffffffffffffebfbe765b7ffffffffffffffdbb2d8b848000000000000000a7e7dfdd <|
  consChunk 288 0x7fffffffffffffff555143008000000000000000b8975dcb80000000000000010947fa0c <|
  consChunk 288 0x800000000000000066de9d277fffffffffffffffc918a8c680000000000000006cb92b7d <|
  consChunk 288 0x7fffffffffffffffe65a28de80000000000000003df11dc37fffffffffffffffbb0238e8 <|
  consChunk 288 0x8000000000000000299454cf80000000000000001d94018a7fffffffffffffffd9952022 <|
  consChunk 288 0x80000000000000000c41394c7fffffffffffffffe14430de7ffffffffffffffffae9fb01 <|
  consChunk 288 0x800000000000000005d9aaf77fffffffffffffffe7c09b63800000000000000015cc734a <|
  consChunk 288 0x8000000000000000120c16dc8000000000000000030e692a800000000000000015f57a87 <|
  consChunk 288 0x800000000004f17e7cfbeb93800000000029c3e3d8b08f8e7fffffffffffffffff726d3b <|
  consChunk 288 0x800000000000689f488d2e67800000000000d2fa94c490f3800000000001335c1a328692 <|
  consChunk 288 0x8000000000000d4085896ca580000000000023652558055680000000000054c0b917e782 <|
  consChunk 288 0x8000000000000af68d3022298000000000000e98ae7dd2578000000000001ecaf39b0e21 <|
  consChunk 288 0x800000000000029b0fc7e4c48000000000000474ff77b8e48000000000000211bfedfad3 <|
  consChunk 288 0x80000000000002df4434bd7d8000000000000012bba5400880000000000004f6c0a29ea3 <|
  consChunk 288 0x80000000000001b590f4039b800000000000016509d49bbc80000000000000726fbb1cd1 <|
  consChunk 288 0x80000000000000081d14116b800000000000017359dd1af6800000000000001c5600f35e <|
  consChunk 288 0x8000000000000000060f0cf780000000000000009e64588280000000000000f2fb5c5415 <|
  0x80000000000068bf5d323e0d80000000000014cc4f8d531180000000000000000f1117df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2401` pass. -/
theorem node2401_first : firstCheck 2401 node2401 = true := by
  cega

/-- The fields `13` to `24` of the node `2401` pass. -/
theorem node2401_second : fieldsCheck 13 12 2401 node2401 = true := by
  cega

/-- The stored value of the node `2402`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2402 : ℕ :=
  consChunk 288 0x7ffffffffffffffeba4de6be7ffffffffffffffdb143fe5e8000000000000000aaea2df4 <|
  consChunk 288 0x7fffffffffffffff526f9d8d8000000000000000bbb454a280000000000000010dc8301b <|
  consChunk 288 0x8000000000000000689740ff7fffffffffffffffc828f12380000000000000006e896a71 <|
  consChunk 288 0x7fffffffffffffffe5ee682a80000000000000003ef92f287fffffffffffffffb9dddc35 <|
  consChunk 288 0x80000000000000002a45776b80000000000000001e16b9b77fffffffffffffffd8f466e3 <|
  consChunk 288 0x80000000000000000c71a3277fffffffffffffffe0c088d77ffffffffffffffffad089b7 <|
  consChunk 288 0x800000000000000005f6807a7fffffffffffffffe759d4b68000000000000000162c9e95 <|
  consChunk 288 0x8000000000000000125aa34a8000000000000000031e99438000000000000000165389ee <|
  consChunk 288 0x800000000005049b198fd33c80000000002a0dcc2d911b587fffffffffffffffff6dd8f4 <|
  consChunk 288 0x8000000000006a5757659209800000000000d676200de941800000000001386468d7acbf <|
  consChunk 288 0x8000000000000d701f16089280000000000023f89291849c80000000000056262743d34b <|
  consChunk 288 0x8000000000000b238efd1d188000000000000ed450e4681d8000000000001f4a4c240b41 <|
  consChunk 288 0x80000000000002a6974126aa8000000000000486e8bce605800000000000021a06ece307 <|
  consChunk 288 0x80000000000002eb470828208000000000000013214f6fc2800000000000050b1dbd734f <|
  consChunk 288 0x80000000000001bc816d5387800000000000016b2e73fbee80000000000000740ec763c9 <|
  consChunk 288 0x80000000000000084b258f1880000000000001796e97b4b1800000000000001ce261f41b <|
  consChunk 288 0x8000000000000000062a3c248000000000000000a18c5ad780000000000000f70a903fed <|
  0x80000000000068f8c59e12a080000000000014e28340df8a80000000000000000f2284d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2402` pass. -/
theorem node2402_first : firstCheck 2402 node2402 = true := by
  cega

/-- The fields `13` to `24` of the node `2402` pass. -/
theorem node2402_second : fieldsCheck 13 12 2402 node2402 = true := by
  cega

/-- The stored value of the node `2403`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2403 : ℕ :=
  consChunk 288 0x7ffffffffffffffeb4dba2cf7ffffffffffffffda747af2f8000000000000000ade669d8 <|
  consChunk 288 0x7fffffffffffffff4f922ee58000000000000000becd16dd800000000000000112485ea0 <|
  consChunk 288 0x80000000000000006a49b6e47fffffffffffffffc73a5bcb80000000000000007052f756 <|
  consChunk 288 0x7fffffffffffffffe586c01d80000000000000003ffc15ff7fffffffffffffffb8c0706d <|
  consChunk 288 0x80000000000000002af29b4180000000000000001e9bc12c7fffffffffffffffd8591ef5 <|
  consChunk 288 0x80000000000000000c9db1a67fffffffffffffffe03e8bfc7ffffffffffffffffab3a1b4 <|
  consChunk 288 0x80000000000000000616815c7fffffffffffffffe6f611a58000000000000000168e8329 <|
  consChunk 288 0x800000000000000012a9364480000000000000000331c5b1800000000000000016b08bec <|
  consChunk 288 0x80000000000517bc11726c8780000000002a57f8c4843bd77fffffffffffffffff66f38f <|
  consChunk 288 0x8000000000006c0472f45084800000000000d9e4ae55250c8000000000013d5c50f5ce10 <|
  consChunk 288 0x8000000000000d9ec18ba2e980000000000024859fa4ea59800000000000578221cdc6df <|
  consChunk 288 0x8000000000000b4e138f9ec88000000000000f0c446de0198000000000001fc42242ff3c <|
  consChunk 288 0x80000000000002b25855597f8000000000000497564df6d980000000000002218fe09aee <|
  consChunk 288 0x80000000000002f6d022cc1f80000000000000139ea7d553800000000000051e3a350307 <|
  consChunk 288 0x80000000000001c2ebf36bf1800000000000017172534f4c8000000000000075583c9621 <|
  consChunk 288 0x8000000000000008862af548800000000000017f49c977f8800000000000001d8805359a <|
  consChunk 288 0x80000000000000000645d91f8000000000000000a646dd8d80000000000000fb0a47bde9 <|
  0x80000000000069322d2c98a880000000000014f8c192e2d580000000000000000f3400a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2403` pass. -/
theorem node2403_first : firstCheck 2403 node2403 = true := by
  cega

/-- The fields `13` to `24` of the node `2403` pass. -/
theorem node2403_second : fieldsCheck 13 12 2403 node2403 = true := by
  cega

/-- The stored value of the node `2404`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2404 : ℕ :=
  consChunk 288 0x7ffffffffffffffeaf5f5ad47ffffffffffffffd9d2febe68000000000000000b0e46a24 <|
  consChunk 288 0x7fffffffffffffff4cb274f08000000000000000c1e881fd800000000000000116cffcd9 <|
  consChunk 288 0x80000000000000006bfb615b7fffffffffffffffc64adf5e8000000000000000721b8aee <|
  consChunk 288 0x7fffffffffffffffe520cd84800000000000000040fda4a67fffffffffffffffb7a53cd4 <|
  consChunk 288 0x80000000000000002b9e89a680000000000000001f22ff647fffffffffffffffd7c007e1 <|
  consChunk 288 0x80000000000000000cc77b257fffffffffffffffdfbcb1de7ffffffffffffffffa94847a <|
  consChunk 288 0x8000000000000000063892ae7fffffffffffffffe6936ab7800000000000000016f20c1a <|
  consChunk 288 0x800000000000000012f8511a80000000000000000346d0548000000000000000170d8951 <|
  consChunk 288 0x8000000000052afd7ab7c05380000000002aa27258778f227fffffffffffffffff5ea75b <|
  consChunk 288 0x8000000000006dadbf76644b800000000000dd5130634fb480000000000142524e3e8fc1 <|
  consChunk 288 0x8000000000000dcd12373fba800000000000250fd18651d880000000000058dac8be76da <|
  consChunk 288 0x8000000000000b7769898e658000000000000f426768b8fa800000000000203b87937825 <|
  consChunk 288 0x80000000000002be4e864ccd80000000000004a6ffb7332e8000000000000228b6a2d7d9 <|
  consChunk 288 0x8000000000000302243cc95080000000000000142b8afbd38000000000000530bad8b64c <|
  consChunk 288 0x80000000000001c912f0fdaa8000000000000177d2bbf1768000000000000076724d4f00 <|
  consChunk 288 0x8000000000000008c99a2d1f80000000000001850c6ff021800000000000001e3e3b42ef <|
  consChunk 288 0x80000000000000000661e5858000000000000000ac3e750180000000000000ff076e760d <|
  0x800000000000696b952f0a00800000000000150f050decc680000000000000000f458f67

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2404` pass. -/
theorem node2404_first : firstCheck 2404 node2404 = true := by
  cega

/-- The fields `13` to `24` of the node `2404` pass. -/
theorem node2404_second : fieldsCheck 13 12 2404 node2404 = true := by
  cega

/-- The stored value of the node `2405`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2405 : ℕ :=
  consChunk 288 0x7ffffffffffffffea9ce02327ffffffffffffffd92f133938000000000000000b3ee9e46 <|
  consChunk 288 0x7fffffffffffffff49c7c0f58000000000000000c50fbed780000000000000011b68fbdb <|
  consChunk 288 0x80000000000000006db372b77fffffffffffffffc557c3fe800000000000000073eacc14 <|
  consChunk 288 0x7fffffffffffffffe4b95eb580000000000000004202f86d7fffffffffffffffb685ef1e <|
  consChunk 288 0x80000000000000002c4cfd5080000000000000001fac50487fffffffffffffffd724c5f7 <|
  consChunk 288 0x80000000000000000cf1ccc27fffffffffffffffdf38ee157ffffffffffffffffa74e22f <|
  consChunk 288 0x8000000000000000065b378e7fffffffffffffffe62f533c800000000000000017571add <|
  consChunk 288 0x800000000000000013489f318000000000000000035c38908000000000000000176be417 <|
  consChunk 288 0x8000000000053e84b0eef72380000000002aed49dfa11f917fffffffffffffffff562fc4 <|
  consChunk 288 0x8000000000006f5ce0715a0e800000000000e0ca517c4ed58000000000014759f8dc40cf <|
  consChunk 288 0x8000000000000dfbf293869a800000000000259be24e31ad8000000000005a3852ddc74b <|
  consChunk 288 0x8000000000000ba1503513e78000000000000f793c060ca180000000000020b496f367a0 <|
  consChunk 288 0x80000000000002ca7392f22d80000000000004b6dab56e9f800000000000022ff59cf16a <|
  consChunk 288 0x800000000000030d9fc8fccf8000000000000014bc4aca5980000000000005437be62cba <|
  consChunk 288 0x80000000000001cf4f114138800000000000017e4bfc8eb380000000000000778f65c41b <|
  consChunk 288 0x80000000000000090ee33ea2800000000000018ae310a747800000000000001ef8ba4580 <|
  consChunk 288 0x8000000000000000067e62f38000000000000000b2b4322780000000000001031370ea6c <|
  0x80000000000069a5007b197280000000000015254d052a9180000000000000000f5731c7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2405` pass. -/
theorem node2405_first : firstCheck 2405 node2405 = true := by
  cega

/-- The fields `13` to `24` of the node `2405` pass. -/
theorem node2405_second : fieldsCheck 13 12 2405 node2405 = true := by
  cega

/-- The stored value of the node `2406`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2406 : ℕ :=
  consChunk 288 0x7ffffffffffffffea41c21f87ffffffffffffffd887f94848000000000000000b70fd7b3 <|
  consChunk 288 0x7fffffffffffffff46c90ec68000000000000000c84c509d8000000000000001201daea5 <|
  consChunk 288 0x80000000000000006f79648f7fffffffffffffffc45e3696800000000000000075c8ae38 <|
  consChunk 288 0x7fffffffffffffffe44d22cc80000000000000004311620c7fffffffffffffffb55bf560 <|
  consChunk 288 0x80000000000000002d01d666800000000000000020378d7c7fffffffffffffffd682d14b <|
  consChunk 288 0x80000000000000000d1f901c7fffffffffffffffdeb11fee7ffffffffffffffffa567c02 <|
  consChunk 288 0x8000000000000000067ce3b77fffffffffffffffe5c724f4800000000000000017bd8ef8 <|
  consChunk 288 0x8000000000000000139ad1f1800000000000000003706e7a800000000000000017cd0c0f <|
  consChunk 288 0x80000000000552785d4539eb80000000002b3894f8693c407fffffffffffffffff4ed53a <|
  consChunk 288 0x800000000000711bda2e3016800000000000e45f4418f70e8000000000014c87c03e210f <|
  consChunk 288 0x8000000000000e2c4f0a78ce800000000000262eb4b1774b8000000000005ba33f821b98 <|
  consChunk 288 0x8000000000000bcd942394298000000000000fb35905ce8480000000000021338bbeb67b <|
  consChunk 288 0x80000000000002d6c0df9ba680000000000004c7e40507758000000000000237ca2bf445 <|
  consChunk 288 0x8000000000000319a25feb56800000000000001543fb022c80000000000005575ff48b2b <|
  consChunk 288 0x80000000000001d5fb57012c8000000000000184da2d1a828000000000000078e27f2d9f <|
  consChunk 288 0x80000000000000094eaf38ba8000000000000190fbba2fdd800000000000001faa1ce062 <|
  consChunk 288 0x8000000000000000069b530b8000000000000000b88b5a7c8000000000000107404b85bd <|
  0x80000000000069de7030283b800000000000153b9f6d1b1d80000000000000000f68e4b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2406` pass. -/
theorem node2406_first : firstCheck 2406 node2406 = true := by
  cega

/-- The fields `13` to `24` of the node `2406` pass. -/
theorem node2406_second : fieldsCheck 13 12 2406 node2406 = true := by
  cega

/-- The stored value of the node `2407`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2407 : ℕ :=
  consChunk 288 0x7ffffffffffffffe9e404ce47ffffffffffffffd7dd12d488000000000000000ba50f3ea <|
  consChunk 288 0x7fffffffffffffff43aef6c78000000000000000cba6078a800000000000000124f69381 <|
  consChunk 288 0x8000000000000000715358cc7fffffffffffffffc35be4aa800000000000000077bbb7d9 <|
  consChunk 288 0x7fffffffffffffffe3d962c68000000000000000442d3e047fffffffffffffffb421ebf5 <|
  consChunk 288 0x80000000000000002dc042be800000000000000020c498577fffffffffffffffd5d67290 <|
  consChunk 288 0x80000000000000000d5328247fffffffffffffffde2388797ffffffffffffffffa3ac147 <|
  consChunk 288 0x8000000000000000069c52dc7fffffffffffffffe558b3c4800000000000000018254e3f <|
  consChunk 288 0x800000000000000013ef7abc800000000000000003822ae1800000000000000018322f35 <|
  consChunk 288 0x80000000000566f828217a6380000000002b8469567038157fffffffffffffffff49a502 <|
  consChunk 288 0x80000000000072f2e24e0720800000000000e81c731a524e80000000000151ec78a5f734 <|
  consChunk 288 0x8000000000000e5eeb9e95a080000000000026cc43170e268000000000005d227c64faf4 <|
  consChunk 288 0x8000000000000bfdab0da2658000000000000ff2d975e55d80000000000021bbd5c9c625 <|
  consChunk 288 0x80000000000002e330ff3f3680000000000004dae88679548000000000000240996a1f76 <|
  consChunk 288 0x800000000000032679d034528000000000000015b771c9c1800000000000056d1eb362af <|
  consChunk 288 0x80000000000001dd6151d7c0800000000000018b7a0aa329800000000000007a943fd917 <|
  consChunk 288 0x8000000000000009829eee5480000000000001977bdbcdea800000000000002046f7129c <|
  consChunk 288 0x800000000000000006b8b7748000000000000000bc9eab72800000000000010b9c86833c <|
  0x8000000000006a181c552abe8000000000001552154b012880000000000000000f7a94d9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2407` pass. -/
theorem node2407_first : firstCheck 2407 node2407 = true := by
  cega

/-- The fields `13` to `24` of the node `2407` pass. -/
theorem node2407_second : fieldsCheck 13 12 2407 node2407 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

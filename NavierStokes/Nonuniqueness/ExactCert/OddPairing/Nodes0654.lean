/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0642
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5232` to `5239` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5232` to `5239`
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

* `node5232` to `node5239`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5232_first`, `_second` to `node5239_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5232`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5232 : ℕ :=
  consChunk 288 0x8000000000000018f20171f58000000000000076ed9bb15f7fffffffffffff442165e8a6 <|
  consChunk 288 0x80000000000000122c9159b77fffffffffffffe547f934527fffffffffffffddee651656 <|
  consChunk 288 0x7ffffffffffffff5a0cf1837800000000000000b8bf4aa5c7ffffffffffffff13511afc1 <|
  consChunk 288 0x800000000000000551fd61837ffffffffffffffacafe77c6800000000000000ab95796d2 <|
  consChunk 288 0x7ffffffffffffffbea5a7c437ffffffffffffffbf73dfe3d80000000000000053e0148e1 <|
  consChunk 288 0x7ffffffffffffffeb7e4f01c8000000000000004d5c2fb3d7ffffffffffffffffdd8a6cd <|
  consChunk 288 0x7fffffffffffffff5affa3ad8000000000000002ca6614837ffffffffffffffd9cfd7faa <|
  consChunk 288 0x7ffffffffffffffdf5bbbc157fffffffffffffff607fadd37ffffffffffffffcee9390ed <|
  consChunk 288 0x80000000001148ee93d2854280000000020d97762884925b7fffffffffffffffe7ba1f1d <|
  consChunk 288 0x8000000000000d954c4e06de800000000000c7c03577f74380000000000048dc64c81bd4 <|
  consChunk 288 0x8000000000002127c7e0b45b8000000000000c68d25a3a0e800000000000344b435b818d <|
  consChunk 288 0x80000000000006bd496ad314800000000000021354f4fab4800000000000173882289fb8 <|
  consChunk 288 0x80000000000000d81c67c57280000000000000f02e88ca43800000000000005539d1c789 <|
  consChunk 288 0x80000000000000aa440129848000000000000003a005d80b80000000000001fd5de5cc3d <|
  consChunk 288 0x800000000000007617e29f6d80000000000000e0aa5590bc80000000000000215d3eb777 <|
  consChunk 288 0x800000000000000efb28eaf9800000000000005ec4c382ca800000000000001311de74c1 <|
  consChunk 288 0x800000000000000d9c9a39aa80000000000000082ab7072e8000000000000074028a8a58 <|
  0x800000000000d026a398821280000000000065729e018b1280000000000000004f4f4d9e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5232` pass. -/
theorem node5232_first : firstCheck 5232 node5232 = true := by
  cega

/-- The fields `13` to `24` of the node `5232` pass. -/
theorem node5232_second : fieldsCheck 13 12 5232 node5232 = true := by
  cega

/-- The stored value of the node `5233`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5233 : ℕ :=
  consChunk 288 0x800000000000001881227ad68000000000000074ab6259fb7fffffffffffff4716b6aecc <|
  consChunk 288 0x8000000000000011d91603ed7fffffffffffffe5c493e7067fffffffffffffde8e9bc692 <|
  consChunk 288 0x7ffffffffffffff5d00ed7f3800000000000000b5aea463c7ffffffffffffff17be7c253 <|
  consChunk 288 0x8000000000000005399a3c997ffffffffffffffae1179271800000000000000a86c1aa47 <|
  consChunk 288 0x7ffffffffffffffbfa8c0ac97ffffffffffffffc0a9efd20800000000000000524190450 <|
  consChunk 288 0x7ffffffffffffffebecfb9c08000000000000004be1eca3c7ffffffffffffffffdbc6bf1 <|
  consChunk 288 0x7fffffffffffffff5d20bfe48000000000000002bfe5c8d17ffffffffffffffda8e62ee8 <|
  consChunk 288 0x7ffffffffffffffdfe09142f7fffffffffffffff63fe9b407ffffffffffffffcfe4533bb <|
  consChunk 288 0x8000000000111db1328c7dc4800000000209ff8c6df5db5a7fffffffffffffffe6dab2fe <|
  consChunk 288 0x8000000000000d4c77bbde2f800000000000c4e697a138dc800000000000484f4a01c73a <|
  consChunk 288 0x80000000000021029941c3f28000000000000c1d88afd855800000000000336d5a9b5b3e <|
  consChunk 288 0x80000000000006a2dffc61e5800000000000020248eca1c380000000000016dd7532882a <|
  consChunk 288 0x80000000000000d3650eea3a80000000000000e7281330c88000000000000052792d8aef <|
  consChunk 288 0x80000000000000a4e7b82e0c800000000000000397aa15d180000000000001f4054db472 <|
  consChunk 288 0x80000000000000731ffab7fb80000000000000dcc36b8a6a800000000000001f72751077 <|
  consChunk 288 0x800000000000000ede18345f800000000000005b286cb34e8000000000000012b6405e1b <|
  consChunk 288 0x800000000000000d5bf894c88000000000000007c24e8a21800000000000007219aee8c3 <|
  0x800000000000cfc055181ace80000000000064f0c4968fea80000000000000004ee8f8f8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5233` pass. -/
theorem node5233_first : firstCheck 5233 node5233 = true := by
  cega

/-- The fields `13` to `24` of the node `5233` pass. -/
theorem node5233_second : fieldsCheck 13 12 5233 node5233 = true := by
  cega

/-- The stored value of the node `5234`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5234 : ℕ :=
  consChunk 288 0x800000000000001813bf596e8000000000000072757f16137fffffffffffff49fce7c51f <|
  consChunk 288 0x8000000000000011878e316f7fffffffffffffe63d9e02447fffffffffffffdf2b3164c3 <|
  consChunk 288 0x7ffffffffffffff5fe15fe3b800000000000000b2a818df47ffffffffffffff1c03f1926 <|
  consChunk 288 0x800000000000000521e9dfa47ffffffffffffffaf6c7db61800000000000000a5600203a <|
  consChunk 288 0x7ffffffffffffffc0ab27a607ffffffffffffffc1d90861780000000000000050b828972 <|
  consChunk 288 0x7ffffffffffffffec50cceb48000000000000004a76145c47ffffffffffffffffd7eddda <|
  consChunk 288 0x7fffffffffffffff5f8e2b998000000000000002b54bcffb7ffffffffffffffdb47883c9 <|
  consChunk 288 0x7ffffffffffffffe066cbbc17fffffffffffffff677ec6cb7ffffffffffffffd0d32dd1f <|
  consChunk 288 0x800000000010f2c2c708c8048000000002066f2171b815347fffffffffffffffe6258235 <|
  consChunk 288 0x8000000000000d03c5fc6aca800000000000c20d504bc86580000000000047c36d649202 <|
  consChunk 288 0x80000000000020df19c66aba8000000000000bd2995c046b800000000000328dd06d83ed <|
  consChunk 288 0x8000000000000687cc270ee680000000000001f13f33a1d480000000000016810e56cab8 <|
  consChunk 288 0x80000000000000ced173677e80000000000000de874326c3800000000000004f9c39ee5e <|
  consChunk 288 0x800000000000009fba55b6cb80000000000000039282833680000000000001ea9b1acc39 <|
  consChunk 288 0x80000000000000705578135f80000000000000d900ce4dc0800000000000001dbdceb374 <|
  consChunk 288 0x800000000000000ec889d3a48000000000000057d80e5ed280000000000000127300ced2 <|
  consChunk 288 0x800000000000000d1cad11c080000000000000077b31b160800000000000007046e56c3c <|
  0x800000000000cf5a5e4e530a8000000000006470a765b20980000000000000004e82d958

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5234` pass. -/
theorem node5234_first : firstCheck 5234 node5234 = true := by
  cega

/-- The fields `13` to `24` of the node `5234` pass. -/
theorem node5234_second : fieldsCheck 13 12 5234 node5234 = true := by
  cega

/-- The stored value of the node `5235`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5235 : ℕ :=
  consChunk 288 0x8000000000000017a907d54680000000000000704b1aaf4e7fffffffffffff4cd510b153 <|
  consChunk 288 0x8000000000000011377821187fffffffffffffe6b3c8ee167fffffffffffffdfc4c1dca3 <|
  consChunk 288 0x7ffffffffffffff62b516952800000000000000afaa086a27ffffffffffffff202af8449 <|
  consChunk 288 0x80000000000000050ab6cd327ffffffffffffffb0c5255b8800000000000000a26995666 <|
  consChunk 288 0x7ffffffffffffffc1af38d897ffffffffffffffc301407ba8000000000000004f3e0db20 <|
  consChunk 288 0x7ffffffffffffffecad890078000000000000004915af2ab7ffffffffffffffffd3c5a6b <|
  consChunk 288 0x7fffffffffffffff6225a27a8000000000000002aa83df907ffffffffffffffdbfb77ba8 <|
  consChunk 288 0x7ffffffffffffffe0ee42db87fffffffffffffff6ae964b07ffffffffffffffd1b83cb23 <|
  consChunk 288 0x800000000010c83ee7246b6e800000000202e5b5ffb167537fffffffffffffffe5a4c32f <|
  consChunk 288 0x8000000000000cbc3a3fc59f800000000000bf3a55298cb7800000000000473999312bfb <|
  consChunk 288 0x80000000000020bcab913c638000000000000b891a9069a880000000000031af73fe3c83 <|
  consChunk 288 0x800000000000066c99a7f46e80000000000001e093d60e558000000000001624cf899ac9 <|
  consChunk 288 0x80000000000000ca5e1846e980000000000000d660116e46800000000000004cbc9ad3f2 <|
  consChunk 288 0x800000000000009ac4a0d4298000000000000003903d93f980000000000001e13feebab4 <|
  consChunk 288 0x800000000000006db0d84b7080000000000000d55d835d0a800000000000001c3c2e8ac0 <|
  consChunk 288 0x800000000000000eb76c7da68000000000000054cb7e74b6800000000000001242bfdb8c <|
  consChunk 288 0x800000000000000cdeafc4da80000000000000074b094a4a800000000000006e84af5aed <|
  0x800000000000cef4bdb08a8480000000000063f230c4a4cd80000000000000004e1cfa53

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5235` pass. -/
theorem node5235_first : firstCheck 5235 node5235 = true := by
  cega

/-- The fields `13` to `24` of the node `5235` pass. -/
theorem node5235_second : fieldsCheck 13 12 5235 node5235 = true := by
  cega

/-- The stored value of the node `5236`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5236 : ℕ :=
  consChunk 288 0x8000000000000017402da5eb800000000000006e2b5e93b17fffffffffffff4fa044ec4c <|
  consChunk 288 0x8000000000000010e853288a7fffffffffffffe727c4cf5f7fffffffffffffe05be89aed <|
  consChunk 288 0x7ffffffffffffff6582c9f15800000000000000acb2da5347ffffffffffffff243d045ff <|
  consChunk 288 0x8000000000000004f3ccb2287ffffffffffffffb21f918c48000000000000009f813fa3b <|
  consChunk 288 0x7ffffffffffffffc2b742bf27ffffffffffffffc422aef3e8000000000000004dcd6cb20 <|
  consChunk 288 0x7ffffffffffffffed06f593180000000000000047bdc87cb7ffffffffffffffffd108f91 <|
  consChunk 288 0x7fffffffffffffff64c524f380000000000000029f7a3a747ffffffffffffffdcaa634ef <|
  consChunk 288 0x7ffffffffffffffe176cb4697fffffffffffffff6e27eb8f7ffffffffffffffd295f5201 <|
  consChunk 288 0x8000000000109e4358b22a958000000001ff62bfd5a6b70e7fffffffffffffffe5621829 <|
  consChunk 288 0x8000000000000c770e8d0806800000000000bc7445ec84d080000000000046b301593a19 <|
  consChunk 288 0x800000000000209ab10725a08000000000000b424c22b1b580000000000030d56bd3a2b4 <|
  consChunk 288 0x8000000000000651e88d462480000000000001d0af77c20980000000000015ca65e628a2 <|
  consChunk 288 0x80000000000000c6074097e680000000000000cecff0e25d8000000000000049f551f280 <|
  consChunk 288 0x8000000000000096138a273680000000000000038f6c414780000000000001d823c60e2f <|
  consChunk 288 0x800000000000006b33fd907080000000000000d1d477a407800000000000001aed17ac89 <|
  consChunk 288 0x800000000000000ea68487688000000000000051fed61e29800000000000001220c0ecc7 <|
  consChunk 288 0x800000000000000ca1f8f6bf80000000000000072886a7dd800000000000006cd0e87cc3 <|
  0x800000000000ce8f79dd5061800000000000637559eab5f980000000000000004db75ce3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5236` pass. -/
theorem node5236_first : firstCheck 5236 node5236 = true := by
  cega

/-- The fields `13` to `24` of the node `5236` pass. -/
theorem node5236_second : fieldsCheck 13 12 5236 node5236 = true := by
  cega

/-- The stored value of the node `5237`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5237 : ℕ :=
  consChunk 288 0x8000000000000016d88a1108800000000000006c159926327fffffffffffff525f6f52aa <|
  consChunk 288 0x800000000000001099bc0c0a7fffffffffffffe79a20f9207fffffffffffffe0f1203648 <|
  consChunk 288 0x7ffffffffffffff684fa060b800000000000000a9c180a787ffffffffffffff2841d4cd0 <|
  consChunk 288 0x8000000000000004dd02f12b7ffffffffffffffb37ec99e28000000000000009ca0d06ca <|
  consChunk 288 0x7ffffffffffffffc3c4cc5c27ffffffffffffffc53d738038000000000000004c616b24c <|
  consChunk 288 0x7ffffffffffffffed6034544800000000000000466be62ea7ffffffffffffffffd10c3d3 <|
  consChunk 288 0x7fffffffffffffff675082b6800000000000000294234f837ffffffffffffffdd5484d90 <|
  consChunk 288 0x7ffffffffffffffe2001f5387fffffffffffffff712932707ffffffffffffffd36e76449 <|
  consChunk 288 0x80000000001074e9c852e5678000000001fbe5c73a31585d7fffffffffffffffe562d7aa <|
  consChunk 288 0x8000000000000c356e7a05fe800000000000b9c10a958cc18000000000004630ff07cbe4 <|
  consChunk 288 0x8000000000002078a45f4cc58000000000000aff4aa0854980000000000030028fa8111e <|
  consChunk 288 0x80000000000006384ba8931180000000000001c1ef133277800000000000157351fb5f44 <|
  consChunk 288 0x80000000000000c1c972cf6f80000000000000c7f212d32d80000000000000475d93bdc6 <|
  consChunk 288 0x8000000000000091b34eaed780000000000000038dff32a580000000000001cf78024cc8 <|
  consChunk 288 0x8000000000000068e5a051ed80000000000000ce610d326f8000000000000019d04238be <|
  consChunk 288 0x800000000000000e917090eb800000000000004f700f50fb800000000000001208e4efe0 <|
  consChunk 288 0x800000000000000c6681230380000000000000070c149c55800000000000006b2bc4d2b3 <|
  0x800000000000ce2aa20f1a5b80000000000062fa43d20ffc80000000000000004d51e30f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5237` pass. -/
theorem node5237_first : firstCheck 5237 node5237 = true := by
  cega

/-- The fields `13` to `24` of the node `5237` pass. -/
theorem node5237_second : fieldsCheck 13 12 5237 node5237 = true := by
  cega

/-- The stored value of the node `5238`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5238 : ℕ :=
  consChunk 288 0x800000000000001671bad206800000000000006a0959c35c7fffffffffffff5513360012 <|
  consChunk 288 0x80000000000000104b8293d47fffffffffffffe80b3397287fffffffffffffe184a99b05 <|
  consChunk 288 0x7ffffffffffffff6b1e0e2a0800000000000000a6d5db4e37ffffffffffffff2c3e26ff3 <|
  consChunk 288 0x8000000000000004c64497b27ffffffffffffffb4e3f18e280000000000000099c48d986 <|
  consChunk 288 0x7ffffffffffffffc4d80ad5a7ffffffffffffffc651bd2678000000000000004af6ec2f6 <|
  consChunk 288 0x7ffffffffffffffedbb43579800000000000000451e658867ffffffffffffffffd478bf8 <|
  consChunk 288 0x7fffffffffffffff69b5a1c580000000000000028881633b7ffffffffffffffddfa21de1 <|
  consChunk 288 0x7ffffffffffffffe289ceab37fffffffffffffff73e552377ffffffffffffffd44343e20 <|
  consChunk 288 0x8000000000104c4276d7ffce8000000001f86e80401a424a7fffffffffffffffe5a5533f <|
  consChunk 288 0x8000000000000bf837f7f038800000000000b7249e46d38f80000000000045b4c52bf95d <|
  consChunk 288 0x80000000000020562b6b65ac8000000000000ac0ce58545f8000000000002f38d7bf2bb4 <|
  consChunk 288 0x80000000000006202c51b9a080000000000001b49189c8c680000000000015209d889a6d <|
  consChunk 288 0x80000000000000bda1d8ba1780000000000000c1d660041780000000000000450549fbef <|
  consChunk 288 0x800000000000008dab1841c080000000000000038a3bb75180000000000001c762ff9365 <|
  consChunk 288 0x8000000000000066ccd13d6680000000000000caff7a24d98000000000000018e43a9fa4 <|
  consChunk 288 0x800000000000000e74fc479a800000000000004d1c7f78e08000000000000011f7ec2bd2 <|
  consChunk 288 0x800000000000000c2c40f6b18000000000000006f07b47b980000000000000699661dc3e <|
  0x800000000000cdc65a8438038000000000006280940d86b380000000000000004ceccf55

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5238` pass. -/
theorem node5238_first : firstCheck 5238 node5238 = true := by
  cega

/-- The fields `13` to `24` of the node `5238` pass. -/
theorem node5238_second : fieldsCheck 13 12 5238 node5238 = true := by
  cega

/-- The stored value of the node `5239`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5239 : ℕ :=
  consChunk 288 0x80000000000000160bb048d18000000000000068067e6ba87fffffffffffff57bbec5dee <|
  consChunk 288 0x800000000000000ffdb3c02a7fffffffffffffe87b0da2ac7fffffffffffffe216800a9f <|
  consChunk 288 0x7ffffffffffffff6ded4ef45800000000000000a3f0e3e527ffffffffffffff30330f875 <|
  consChunk 288 0x8000000000000004af940ccf7ffffffffffffffb64dee72d80000000000000096ebbd28f <|
  consChunk 288 0x7ffffffffffffffc5efa55047ffffffffffffffc75fcca7d800000000000000498cf7393 <|
  consChunk 288 0x7ffffffffffffffee18bb5b180000000000000043d4ab1c17ffffffffffffffffdb2d4cb <|
  consChunk 288 0x7fffffffffffffff6beea73080000000000000027ca6f95e7ffffffffffffffde9b8be6a <|
  consChunk 288 0x7ffffffffffffffe3133945f7fffffffffffffff765f78dc7ffffffffffffffd51520bdb <|
  consChunk 288 0x8000000000102450f5f247858000000001f4fcda47cb7c847fffffffffffffffe61fbc81 <|
  consChunk 288 0x8000000000000bbfc8faf77c800000000000b4a04187d962800000000000453f16d272a1 <|
  consChunk 288 0x800000000000203322f51b738000000000000a86fe95b6738000000000002e78fa035d21 <|
  consChunk 288 0x8000000000000609b6aabb2680000000000001a8aa8ad83480000000000014d2a93d346a <|
  consChunk 288 0x80000000000000b98e73619180000000000000bc7aef79f78000000000000042f2cdbb41 <|
  consChunk 288 0x8000000000000089f9bada0a80000000000000038387250f80000000000001bff676ba3c <|
  consChunk 288 0x8000000000000064ecee728980000000000000c7acf7c5338000000000000018255b034d <|
  consChunk 288 0x800000000000000e5022869c800000000000004afeb27eec8000000000000011eb9f3a8f <|
  consChunk 288 0x800000000000000bf3314ed88000000000000006d324f32c8000000000000068115554dd <|
  0x800000000000cd62b5f8f5c180000000000062084040b30d80000000000000004c8825ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5239` pass. -/
theorem node5239_first : firstCheck 5239 node5239 = true := by
  cega

/-- The fields `13` to `24` of the node `5239` pass. -/
theorem node5239_second : fieldsCheck 13 12 5239 node5239 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0820
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6656` to `6663` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6656` to `6663`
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

* `node6656` to `node6663`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6656_first`, `_second` to `node6663_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6656`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6656 : ℕ :=
  consChunk 288 0x7fffffffffffffd8060be60d7fffffffffffffb3c3a3970c800000000000000fceb35dbb <|
  consChunk 288 0x7fffffffffffffe9d937d10e8000000000000017099b47518000000000000022619e52a4 <|
  consChunk 288 0x800000000000000d455ee8417ffffffffffffff88653b15a800000000000000d63814d06 <|
  consChunk 288 0x7ffffffffffffffc8a2e8f9e8000000000000008022755397ffffffffffffff76aa72759 <|
  consChunk 288 0x80000000000000058407002f8000000000000003c7590ef37ffffffffffffffb6a706567 <|
  consChunk 288 0x80000000000000015bf88e787ffffffffffffffc25b1038c7fffffffffffffff6a4618bd <|
  consChunk 288 0x8000000000000000d2a308a47ffffffffffffffcbaf19df08000000000000002bb24fcb2 <|
  consChunk 288 0x80000000000000026263ba5b8000000000000000653225328000000000000002b04e2a58 <|
  consChunk 288 0x8000000000886459f07450b880000000000a65c2c98ba5d47ffffffffffffffff93aaf8c <|
  consChunk 288 0x80000000000c679bd0248efe800000000019f9785f16c70d80000000002321f92154a1c1 <|
  consChunk 288 0x8000000000012b6e7f763d9d8000000000044fa89e257f1980000000000a8223ce09fc71 <|
  consChunk 288 0x8000000000015af14085000b800000000001bf919787c1ed800000000003cb948f8dceeb <|
  consChunk 288 0x800000000000523e83f33a7280000000000089738c9a062680000000000042a8e9c28487 <|
  consChunk 288 0x800000000000598018bf7947800000000000024f0d23058a8000000000009f481f96a5be <|
  consChunk 288 0x8000000000003757665ea5818000000000002bcb0156f6bb8000000000000e04c5092968 <|
  consChunk 288 0x80000000000000fb2997d5568000000000002d0af16d8dab800000000000035142736103 <|
  consChunk 288 0x8000000000000000f841d340800000000000001eee1af20e8000000000001e6ffe3f8efd <|
  0x8000000000009fcf378bd64c8000000000002d94f39703a580000000000000002c75136f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6656` pass. -/
theorem node6656_first : firstCheck 6656 node6656 = true := by
  cega

/-- The fields `13` to `24` of the node `6656` pass. -/
theorem node6656_second : fieldsCheck 13 12 6656 node6656 = true := by
  cega

/-- The stored value of the node `6657`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6657 : ℕ :=
  consChunk 288 0x7fffffffffffffd78048781b7fffffffffffffb2bef7d61f800000000000001007fb077d <|
  consChunk 288 0x7fffffffffffffe98d53572a8000000000000017569dac748000000000000022d71a5835 <|
  consChunk 288 0x800000000000000d72a8ea717ffffffffffffff86b8086d3800000000000000d8fb828ca <|
  consChunk 288 0x7ffffffffffffffc7de1271c80000000000000081d893cd87ffffffffffffff74dfad68b <|
  consChunk 288 0x8000000000000005974614018000000000000003d4250bc47ffffffffffffffb5ba58110 <|
  consChunk 288 0x80000000000000016018af277ffffffffffffffc18c8208a7fffffffffffffff68847c61 <|
  consChunk 288 0x8000000000000000d59315227ffffffffffffffcaf61ebae8000000000000002c43de50b <|
  consChunk 288 0x80000000000000026aac06838000000000000000668803308000000000000002b9235270 <|
  consChunk 288 0x80000000008a286e0a16747880000000000a8c550e9f0dcb7ffffffffffffffff950a05c <|
  consChunk 288 0x80000000000c90875c86764a80000000001a4f6a819d7a0b80000000002395a4a22a4d99 <|
  consChunk 288 0x8000000000012f770523ba8c8000000000045ddbf396ef3680000000000aa4f716f7369a <|
  consChunk 288 0x8000000000015f70588c25c7800000000001c559256fbe18800000000003d826110a8c1d <|
  consChunk 288 0x800000000000534d1ed078c38000000000008b3b5f0483ef800000000000438ca47351b0 <|
  consChunk 288 0x8000000000005aa797668c958000000000000256f9a37744800000000000a15e0f62dc44 <|
  consChunk 288 0x8000000000003812df7153a98000000000002c5a5c3df5308000000000000e34f3f496f8 <|
  consChunk 288 0x80000000000000fe5b0156c58000000000002d9f8a36e0f9800000000000035c9168a4bc <|
  consChunk 288 0x8000000000000000fc0ba624800000000000001fb67191308000000000001ed56c9808d3 <|
  0x800000000000a056ec4089d28000000000002de2b75aeef980000000000000002c813fca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6657` pass. -/
theorem node6657_first : firstCheck 6657 node6657 = true := by
  cega

/-- The fields `13` to `24` of the node `6657` pass. -/
theorem node6657_second : fieldsCheck 13 12 6657 node6657 = true := by
  cega

/-- The stored value of the node `6658`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6658 : ℕ :=
  consChunk 288 0x7fffffffffffffd6f96196ea7fffffffffffffb1b77374a2800000000000001041856fd5 <|
  consChunk 288 0x7fffffffffffffe940de6dac8000000000000017a4235c4080000000000000234da1549f <|
  consChunk 288 0x800000000000000da02e13607ffffffffffffff8506eff02800000000000000dbc188ee2 <|
  consChunk 288 0x7ffffffffffffffc7190427b8000000000000008390502cc7ffffffffffffff73143088c <|
  consChunk 288 0x8000000000000005aa97ee3a8000000000000003e11d67be7ffffffffffffffb4ce5fa4e <|
  consChunk 288 0x8000000000000001641f970d7ffffffffffffffc0bcf93097fffffffffffffff66a8dab6 <|
  consChunk 288 0x8000000000000000d8a0c0c37ffffffffffffffca3c9fd4a8000000000000002cd75c61e <|
  consChunk 288 0x8000000000000002730882c9800000000000000067f5c4a18000000000000002c2024f22 <|
  consChunk 288 0x80000000008bf0351919c27380000000000ab2f88c4500287ffffffffffffffff957f832 <|
  consChunk 288 0x80000000000cb978e0c9b34780000000001aa5ae08bbca9480000000002409c3314b5571 <|
  consChunk 288 0x800000000001338279ff3ca88000000000046bfed5c6ba1c80000000000ac7ce6355033f <|
  consChunk 288 0x80000000000163e6faff3efe800000000001cb12d766d546800000000003e4a9ff5474b1 <|
  consChunk 288 0x800000000000545f681dc72b8000000000008cfc80e21f23800000000000446d4c6ec5d4 <|
  consChunk 288 0x8000000000005bce189d0da1800000000000025f9f01ab56800000000000a36f9c8c9597 <|
  consChunk 288 0x80000000000038cc4f622dd98000000000002cebad83ebea8000000000000e633eb07685 <|
  consChunk 288 0x8000000000000101f1fd0c708000000000002e33bd9da4108000000000000368a4593c55 <|
  consChunk 288 0x8000000000000000ffe4d04b8000000000000020925ee8b68000000000001f3b437e5756 <|
  0x800000000000a0df1cd9cee58000000000002e3106a2122880000000000000002c8d79cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6658` pass. -/
theorem node6658_first : firstCheck 6658 node6658 = true := by
  cega

/-- The fields `13` to `24` of the node `6658` pass. -/
theorem node6658_second : fieldsCheck 13 12 6658 node6658 = true := by
  cega

/-- The stored value of the node `6659`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6659 : ℕ :=
  consChunk 288 0x7fffffffffffffd6713e441f7fffffffffffffb0acf70c5880000000000000107b68694a <|
  consChunk 288 0x7fffffffffffffe8f3c6277e8000000000000017f23faaab8000000000000023c54a2638 <|
  consChunk 288 0x800000000000000dcdfd44ba7ffffffffffffff83518e337800000000000000de8b1c0aa <|
  consChunk 288 0x7ffffffffffffffc653577b5800000000000000854a4fa157ffffffffffffff714735bcc <|
  consChunk 288 0x8000000000000005be042a8f8000000000000003ee4271857ffffffffffffffb3e299bd6 <|
  consChunk 288 0x8000000000000001681254427ffffffffffffffbfec332567fffffffffffffff64b632b8 <|
  consChunk 288 0x8000000000000000dbc991787ffffffffffffffc9824a3d98000000000000002d6ccd014 <|
  consChunk 288 0x80000000000000027b7adde280000000000000006978c9a98000000000000002caede2d7 <|
  consChunk 288 0x80000000008dbbff207f641b80000000000ad9c52da9c4a47ffffffffffffffff952ef8f <|
  consChunk 288 0x80000000000ce281b21d365e80000000001afc5ec02257f08000000000247e791ecf319c <|
  consChunk 288 0x80000000000137927a26879e8000000000047a199870dec980000000000aeab8ce8e94af <|
  consChunk 288 0x800000000001685843528bf9800000000001d0c307f4d8be800000000003f127baff37bd <|
  consChunk 288 0x80000000000055755dc7985a8000000000008eb898477bdc800000000000454bb9847060 <|
  consChunk 288 0x8000000000005cf43f0155408000000000000268ea39dbb8800000000000a57e4ffd35d8 <|
  consChunk 288 0x8000000000003984541bc0308000000000002d7ef2c232628000000000000e8ff9c32ca7 <|
  consChunk 288 0x8000000000000105e32aef8b8000000000002ec7d90603a3800000000000037566e7657a <|
  consChunk 288 0x800000000000000103cd9475800000000000002180b841fc8000000000001fa1a4338b11 <|
  0x800000000000a167b84795198000000000002e7fd853158580000000000000002c99cb74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6659` pass. -/
theorem node6659_first : firstCheck 6659 node6659 = true := by
  cega

/-- The fields `13` to `24` of the node `6659` pass. -/
theorem node6659_second : fieldsCheck 13 12 6659 node6659 = true := by
  cega

/-- The stored value of the node `6660`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6660 : ℕ :=
  consChunk 288 0x7fffffffffffffd5e7abaecc7fffffffffffffaf9f48804a8000000000000010b5d22bce <|
  consChunk 288 0x7fffffffffffffe8a5e2fafc8000000000000018411b95a680000000000000243e432624 <|
  consChunk 288 0x800000000000000dfc3692b37ffffffffffffff81971952e800000000000000e15a53dfa <|
  consChunk 288 0x7ffffffffffffffc58c2c5d18000000000000008707fc5627ffffffffffffff6f77056df <|
  consChunk 288 0x8000000000000005d19b5be88000000000000003fb94050c7ffffffffffffffb2f5dbd24 <|
  consChunk 288 0x80000000000000016bfcb58a7ffffffffffffffbf199f81c7fffffffffffffff62b3989f <|
  consChunk 288 0x8000000000000000df076e187ffffffffffffffc8c6691ef8000000000000002e042d1d7 <|
  consChunk 288 0x800000000000000284064ee980000000000000006b0acc068000000000000002d3ec1b66 <|
  consChunk 288 0x80000000008f8c7a6647624480000000000b00e8c70f2d027ffffffffffffffff946c560 <|
  consChunk 288 0x80000000000d0bca9fedbab980000000001b53bcdb8a85de800000000024f41a048abafe <|
  consChunk 288 0x8000000000013baaa6f7a313800000000004884040eb172080000000000b0dd9c1026170 <|
  consChunk 288 0x8000000000016ccba427c1c4800000000001d67434a31eaf800000000003fdb0d4c4643b <|
  consChunk 288 0x800000000000568eec1f530e8000000000009073a9fc9e3c8000000000004629ea15a632 <|
  consChunk 288 0x8000000000005e1b8fe6fb048000000000000272aaa09a02800000000000a78dd121514b <|
  consChunk 288 0x8000000000003a3c64152aa48000000000002e141f2876d88000000000000ebbf69a2bd5 <|
  consChunk 288 0x800000000000010a11f0698a8000000000002f5c97615d008000000000000382a6d47060 <|
  consChunk 288 0x800000000000000107c6369a80000000000000227dbe1b6b8000000000002008d9f874ed <|
  0x800000000000a1f0ad589b6b8000000000002ecf22b3763e80000000000000002ca63f25

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6660` pass. -/
theorem node6660_first : firstCheck 6660 node6660 = true := by
  cega

/-- The fields `13` to `24` of the node `6660` pass. -/
theorem node6660_second : fieldsCheck 13 12 6660 node6660 = true := by
  cega

/-- The stored value of the node `6661`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6661 : ℕ :=
  consChunk 288 0x7fffffffffffffd55c66d2857fffffffffffffae8e1cd15e8000000000000010f1001903 <|
  consChunk 288 0x7fffffffffffffe857006507800000000000001890edbf9d8000000000000024b8c97708 <|
  consChunk 288 0x800000000000000e2b04e8977ffffffffffffff7fd686c56800000000000000e432009a3 <|
  consChunk 288 0x7ffffffffffffffc4c25676980000000000000088cb3d0787ffffffffffffff6da14f9aa <|
  consChunk 288 0x8000000000000005e573be8180000000000000040911b0757ffffffffffffffb20691a75 <|
  consChunk 288 0x80000000000000016feecf647ffffffffffffffbe447cc9a7fffffffffffffff60aab5f2 <|
  consChunk 288 0x8000000000000000e251f0277ffffffffffffffc80809eed8000000000000002e9d75676 <|
  consChunk 288 0x80000000000000028caefca680000000000000006ca335df8000000000000002dd051b98 <|
  consChunk 288 0x80000000009162927494f32c80000000000b289dbec0ddf07ffffffffffffffff93aa622 <|
  consChunk 288 0x80000000000d358ba4ddb24180000000001bac20179577608000000000256b1807953ff0 <|
  consChunk 288 0x8000000000013fcfebd60667800000000004968e63ead0e580000000000b3161b8f24468 <|
  consChunk 288 0x800000000001714b5b2acf04800000000001dc34ce6c267d8000000000040a5d6cea3aed <|
  consChunk 288 0x80000000000057abf4370111800000000000923341dd44e3800000000000470a9818943d <|
  consChunk 288 0x8000000000005f4623313ccf800000000000027c9bc7c68b800000000000a9a323465f28 <|
  consChunk 288 0x8000000000003af6801cdebe8000000000002eab1f5f95908000000000000ee856bd0798 <|
  consChunk 288 0x800000000000010e5629b58f8000000000002ff2fad912c580000000000003901e58799f <|
  consChunk 288 0x80000000000000010bcefbea800000000000002383aeb98f80000000000020714b0ccf85 <|
  0x800000000000a279fae77f168000000000002f1ee609db6280000000000000002cb2d58c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6661` pass. -/
theorem node6661_first : firstCheck 6661 node6661 = true := by
  cega

/-- The fields `13` to `24` of the node `6661` pass. -/
theorem node6661_second : fieldsCheck 13 12 6661 node6661 = true := by
  cega

/-- The stored value of the node `6662`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6662 : ℕ :=
  consChunk 288 0x7fffffffffffffd4cf29beb07fffffffffffffad7925bd4280000000000000112d3211ff <|
  consChunk 288 0x7fffffffffffffe806e77a098000000000000018e1ef54da8000000000000025351cfdf9 <|
  consChunk 288 0x800000000000000e5a953a1c7ffffffffffffff7e0ebfc03800000000000000e71515386 <|
  consChunk 288 0x7ffffffffffffffc3f49b9158000000000000008a961070d7ffffffffffffff6bc3a7610 <|
  consChunk 288 0x8000000000000005f9a4a286800000000000000416baeae27ffffffffffffffb11312b85 <|
  consChunk 288 0x800000000000000173f9896b7ffffffffffffffbd6c004697fffffffffffffff5ea5b3ee <|
  consChunk 288 0x8000000000000000e5a03b217ffffffffffffffc7462e9728000000000000002f389d206 <|
  consChunk 288 0x800000000000000295792e9e80000000000000006e38fe978000000000000002e6416c33 <|
  consChunk 288 0x8000000000933f4142f57f8080000000000b511ec926159a7ffffffffffffffff9362362 <|
  consChunk 288 0x80000000000d60002664de4c80000000001c05e584163a2c800000000025e3ec2a05e89d <|
  consChunk 288 0x8000000000014407784387bb800000000004a5214cb4004580000000000b55841c0c5280 <|
  consChunk 288 0x80000000000175e243768b6b800000000001e21425813e7f80000000000417471692e3c5 <|
  consChunk 288 0x80000000000058cc54bd6feb80000000000093fd4308f6b880000000000047f0a3cbbb13 <|
  consChunk 288 0x800000000000607631d98073800000000000028674088c20800000000000abc3946a37f4 <|
  consChunk 288 0x8000000000003bb4c5e195988000000000002f43ded0673e8000000000000f164d28d0cb <|
  consChunk 288 0x8000000000000112849c0c89800000000000308c162dbb41800000000000039d830bc9d2 <|
  consChunk 288 0x80000000000000010fe82ad580000000000000248be63c3680000000000020db63679fb2 <|
  0x800000000000a303a2e69d838000000000002f6f23c097f380000000000000002cbf8e4a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6662` pass. -/
theorem node6662_first : firstCheck 6662 node6662 = true := by
  cega

/-- The fields `13` to `24` of the node `6662` pass. -/
theorem node6662_second : fieldsCheck 13 12 6662 node6662 = true := by
  cega

/-- The stored value of the node `6663`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6663 : ℕ :=
  consChunk 288 0x7fffffffffffffd43fb9aac07fffffffffffffac602039a280000000000000116a9d1854 <|
  consChunk 288 0x7fffffffffffffe7b56a1f1b800000000000001934503f4b8000000000000025b3739bf7 <|
  consChunk 288 0x800000000000000e8b0d26757ffffffffffffff7c3ed8e39800000000000000ea0608a3b <|
  consChunk 288 0x7ffffffffffffffc321f5cd98000000000000008c6a2231f7ffffffffffffff69dc066f9 <|
  consChunk 288 0x80000000000000060e418b6f8000000000000004248f51767ffffffffffffffb019fd31c <|
  consChunk 288 0x8000000000000001782af1da7ffffffffffffffbc8f8068a7fffffffffffffff5cad030a <|
  consChunk 288 0x8000000000000000e8eaf3e77ffffffffffffffc68002c618000000000000002fd59d460 <|
  consChunk 288 0x80000000000000029e68749c80000000000000006fc4a7228000000000000002efa83131 <|
  consChunk 288 0x800000000095235cab3c7d4e80000000000b7a9a6e5b00277ffffffffffffffff93f8ffd <|
  consChunk 288 0x80000000000d8b5a548d317280000000001c615bef0451518000000000265efcd55c044c <|
  consChunk 288 0x8000000000014855a8789daf800000000004b411b64a6a2680000000000b7a6c4b07d4df <|
  consChunk 288 0x8000000000017a99811fd2a9800000000001e81f1e2d682f80000000000424835e125b20 <|
  consChunk 288 0x80000000000059eff37c9d0680000000000095d6a3276c3480000000000048de75451f72 <|
  consChunk 288 0x80000000000061ad9c12a50f800000000000028ff4cf77ff800000000000adf399ae3138 <|
  consChunk 288 0x8000000000003c78fb7420e28000000000002fde4d3873e88000000000000f46dc0734dc <|
  consChunk 288 0x800000000000011678870e488000000000003128d1d56c9b80000000000003aa965b00ce <|
  consChunk 288 0x800000000000000114120b128000000000000025906ea9d280000000000021477ddca66c <|
  0x800000000000a38db225968c8000000000002fbfe518a1ef80000000000000002ccc61a9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6663` pass. -/
theorem node6663_first : firstCheck 6663 node6663 = true := by
  cega

/-- The fields `13` to `24` of the node `6663` pass. -/
theorem node6663_second : fieldsCheck 13 12 6663 node6663 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

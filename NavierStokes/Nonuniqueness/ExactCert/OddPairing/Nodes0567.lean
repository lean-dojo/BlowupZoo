/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0555
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4536` to `4543` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4536` to `4543`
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

* `node4536` to `node4543`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4536_first`, `_second` to `node4543_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4536`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4536 : ℕ :=
  consChunk 288 0x7ffffffffffffea80b5fa42e7ffffffffffffebc9ea9ef148000000000000069e2870770 <|
  consChunk 288 0x7fffffffffffffcf485744e380000000000000061e6c72e38000000000000085b4b8ff1e <|
  consChunk 288 0x800000000000004d3009c4d37fffffffffffffda020bdd6f80000000000000769e235b72 <|
  consChunk 288 0x7ffffffffffffff2f2e968337ffffffffffffffb67e49e107ffffffffffffffe60ba0a7f <|
  consChunk 288 0x800000000000002d5b18adec80000000000000179b0957097fffffffffffffd55e4c0f62 <|
  consChunk 288 0x8000000000000000d0c9b5ed7ffffffffffffffea5565c3580000000000000120812d3ef <|
  consChunk 288 0x800000000000001a2066770b800000000000000bef706784800000000000000bc5dc5413 <|
  consChunk 288 0x800000000000000ef33c09327ffffffffffffffd20fa8abe800000000000001b97dd1380 <|
  consChunk 288 0x8000000335b669e27a35773e80000003d0f449cd7b9f95bc8000000000000016ec82c437 <|
  consChunk 288 0x8000000086487ba8629afa9d80000000fde96871159915b88000000205d99922b975dd26 <|
  consChunk 288 0x800000000674ec0cf56cfa4c800000003b69872590b4ddfb800000005a16a250e167ca58 <|
  consChunk 288 0x800000000a42c08cda6de2c78000000014279bd4dbd6e91c8000000026ef4d5f0572a5b8 <|
  consChunk 288 0x8000000003c428d58f6f88398000000006d9550619bb7eb6800000000315c2a1e28070a1 <|
  consChunk 288 0x8000000003d80aeea5eceb6680000000002833237068562e8000000005e24195f49d6b53 <|
  consChunk 288 0x8000000001b754eac8247d0e8000000001dffc5403095c708000000000c31fdf8406915c <|
  consChunk 288 0x8000000000122d235538df5b80000000024f82409af25e488000000000590534fc68ad6f <|
  consChunk 288 0x8000000000000002416d627d8000000000176908fbe3c68e80000000012f66f1731d0dd7 <|
  0x800000000009b70ec06c2bec800000000009b3922ad69dc980000000000000000a782fa3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4536` pass. -/
theorem node4536_first : firstCheck 4536 node4536 = true := by
  cega

/-- The fields `13` to `24` of the node `4536` pass. -/
theorem node4536_second : fieldsCheck 13 12 4536 node4536 = true := by
  cega

/-- The stored value of the node `4537`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4537 : ℕ :=
  consChunk 288 0x7ffffffffffffe9391751bde7ffffffffffffe9fe8ee71f48000000000000087c6447209 <|
  consChunk 288 0x7fffffffffffffc60d91452a800000000000000ed2c96f5480000000000000913d046979 <|
  consChunk 288 0x80000000000000517e044e307fffffffffffffd7b4f4257c800000000000007e2617e2fe <|
  consChunk 288 0x7ffffffffffffff0e23ad6047ffffffffffffffea261ebae7ffffffffffffffba71a0fc4 <|
  consChunk 288 0x800000000000002f11a0e5e580000000000000194193143f7fffffffffffffd22799bbec <|
  consChunk 288 0x80000000000000009b6b074a7ffffffffffffffdbc6471468000000000000011d68699cd <|
  consChunk 288 0x800000000000001a3ca6079e800000000000000abe7fe750800000000000000d50d0a2b2 <|
  consChunk 288 0x800000000000000f6c0b0b907ffffffffffffffc703bc85f800000000000001da2fe90dc <|
  consChunk 288 0x80000003329d3f7831de0a7380000003cc04a9a890b3c1a1800000000000001715794bb5 <|
  consChunk 288 0x8000000085f14653539852a680000000fd833f69bd889a028000000204eb4e2d4ab4b16f <|
  consChunk 288 0x8000000006724486bbd327b1800000003b5ebb60a29b81ff8000000059e9f6a5dd287dbe <|
  consChunk 288 0x800000000a3bdfde1edbd2a78000000014160a0abcb7c86f8000000026d63f8d4bd7d41b <|
  consChunk 288 0x8000000003c1c328efa820538000000006db25d696548e37800000000316c602629b5cca <|
  consChunk 288 0x8000000003d4cfd25afb6796800000000027ff24b9ec0f978000000005e08afb3863b0aa <|
  consChunk 288 0x8000000001b58628905232438000000001dfcc7a473779918000000000c1818f09de5d32 <|
  consChunk 288 0x800000000011f8230fd35e4d80000000024f525c74086c608000000000581b08357a3d62 <|
  consChunk 288 0x80000000000000024c2841a680000000001774c8f741fde480000000012f41ef2050f3b7 <|
  0x800000000009b158571c3234800000000009adc9ec0636fd80000000000000000a9602ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4537` pass. -/
theorem node4537_first : firstCheck 4537 node4537 = true := by
  cega

/-- The fields `13` to `24` of the node `4537` pass. -/
theorem node4537_second : fieldsCheck 13 12 4537 node4537 = true := by
  cega

/-- The stored value of the node `4538`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4538 : ℕ :=
  consChunk 288 0x7ffffffffffffe7f110a6db87ffffffffffffe830977843b80000000000000a5e7deaa36 <|
  consChunk 288 0x7fffffffffffffbcc6bd4a8480000000000000178b707a26800000000000009cbf21938b <|
  consChunk 288 0x8000000000000055c4c282017fffffffffffffd568e0bee68000000000000085af40567e <|
  consChunk 288 0x7fffffffffffffeecdb498448000000000000001e71587747ffffffffffffff8eabe0c66 <|
  consChunk 288 0x8000000000000030bf140894800000000000001ae957796c7fffffffffffffcef0db3d35 <|
  consChunk 288 0x800000000000000065c427817ffffffffffffffcd550d6b08000000000000011a1b541eb <|
  consChunk 288 0x800000000000001a52fb29778000000000000009828d86f8800000000000000ede8974b1 <|
  consChunk 288 0x800000000000000fdb5bdeb47ffffffffffffffbbf93b8ef800000000000001faf2708e7 <|
  consChunk 288 0x800000032f8fbc569645ea4c80000003c71b3104d6b116e1800000000000001736befc93 <|
  consChunk 288 0x80000000859bd600838ac8c480000000fd208d821a76e8e8800000020406521757a50747 <|
  consChunk 288 0x80000000066fb1279114604b800000003b54dc10723eec758000000059bee05d9c373437 <|
  consChunk 288 0x800000000a35402e48e8da71800000001404c0382c9bedf88000000026bd889cd3cbbade <|
  consChunk 288 0x8000000003bf702d546ac0bf8000000006dd161f0a688bff800000000317eb8f08b761ba <|
  consChunk 288 0x8000000003d197fababfd4dd800000000027cd439822a0db8000000005debf53fb5e703c <|
  consChunk 288 0x8000000001b3be9007c317278000000001df9fe8ab86afdb8000000000bfed98bcd358fe <|
  consChunk 288 0x800000000011ccec52bc687f80000000024f45d26d84b12d8000000000572c0fb0a96768 <|
  consChunk 288 0x8000000000000002571668858000000000177748887af5ab80000000012f107e784b3654 <|
  0x800000000009ab84480319eb800000000009a7e3d1a7138780000000000000000ab41aaf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4538` pass. -/
theorem node4538_first : firstCheck 4538 node4538 = true := by
  cega

/-- The fields `13` to `24` of the node `4538` pass. -/
theorem node4538_second : fieldsCheck 13 12 4538 node4538 = true := by
  cega

/-- The stored value of the node `4539`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4539 : ℕ :=
  consChunk 288 0x7ffffffffffffe6a8b436c507ffffffffffffe6601386c2180000000000000c446adce33 <|
  consChunk 288 0x7fffffffffffffb3744ba7c1800000000000002047f270f080000000000000a83a46054f <|
  consChunk 288 0x800000000000005a03e412c67fffffffffffffd31e045bc6800000000000008d39065230 <|
  consChunk 288 0x7fffffffffffffecb5924cee800000000000000535de85347ffffffffffffff62ba9c07e <|
  consChunk 288 0x800000000000003263292451800000000000001c924d76bd7fffffffffffffcbba8672e6 <|
  consChunk 288 0x800000000000000030154c187ffffffffffffffbf0053a36800000000000001169a0e8a3 <|
  consChunk 288 0x800000000000001a637ccee980000000000000083b7dc49880000000000000106efc6d68 <|
  consChunk 288 0x8000000000000010410b71097ffffffffffffffb0f641db68000000000000021bbdf595f <|
  consChunk 288 0x800000032c8de4c0b561e18b80000003c237efde61bb9ded8000000000000017502f1aff <|
  consChunk 288 0x8000000085482269684aaf5b80000000fcc13ef6c60ffc4080000002032a8e5ab10d5dbc <|
  consChunk 288 0x80000000066d31468f59ab34800000003b4be43854fcd8588000000059955c45154e762a <|
  consChunk 288 0x800000000a2ee1eb468e0f628000000013f3bd096437605b8000000026a5250533d983dd <|
  consChunk 288 0x8000000003bd2fcbe40add018000000006df23b25124580c8000000003193306a70aeefc <|
  consChunk 288 0x8000000003ce63611eb2db1b8000000000279dc6a0f80df78000000005dcdda58f556f52 <|
  consChunk 288 0x8000000001b1feaeee0d62278000000001df768d23b438e48000000000be63cdb68a4e99 <|
  consChunk 288 0x800000000011ab07b19ea8c580000000024f5c23457c63d880000000005638c8f642e823 <|
  consChunk 288 0x80000000000000026238ce9a8000000000177093bed5eaa680000000012ed1cddd14aa69 <|
  0x800000000009a592922f6ca8800000000009a1dfda329aa180000000000000000ad27796

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4539` pass. -/
theorem node4539_first : firstCheck 4539 node4539 = true := by
  cega

/-- The fields `13` to `24` of the node `4539` pass. -/
theorem node4539_second : fieldsCheck 13 12 4539 node4539 = true := by
  cega

/-- The stored value of the node `4540`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4540 : ℕ :=
  consChunk 288 0x7ffffffffffffe56015d201b7ffffffffffffe48d141165980000000000000e2e1eff0cd <|
  consChunk 288 0x7fffffffffffffaa16baab7a800000000000002907d0801a80000000000000b3ad9392ef <|
  consChunk 288 0x800000000000005e3b020ba27fffffffffffffd0d494e16e8000000000000094c2c8d84f <|
  consChunk 288 0x7fffffffffffffea9a131fad80000000000000088e9603fd7ffffffffffffff369e614bb <|
  consChunk 288 0x8000000000000033fd96a9e0800000000000001e3c68cb047fffffffffffffc885150cef <|
  consChunk 288 0x7ffffffffffffffffa9f99bb7ffffffffffffffb0c6d0c1680000000000000112e4ecaaa <|
  consChunk 288 0x800000000000001a6e42ec2b8000000000000006e93addd58000000000000012021ba002 <|
  consChunk 288 0x80000000000000109cf828ae7ffffffffffffffa600db1a48000000000000023c8aa3949 <|
  consChunk 288 0x800000032997e69853ce5c7880000003bd5b20891eebeb3c800000000000001761aa2df6 <|
  consChunk 288 0x8000000084f62d82ff57c17a80000000fc654fed3b32b6ae8000000202580a0a72e2fae7 <|
  consChunk 288 0x80000000066ac4f88927d12c800000003b43d55bb10289af80000000596d6fd2a8108cd7 <|
  consChunk 288 0x800000000a28c6f946760ca18000000013e301a854e53b2980000000268d15cebcc40088 <|
  consChunk 288 0x8000000003bb01f6d6c971c38000000006e14d9456b9b85b80000000031a9ca3b2b170e0 <|
  consChunk 288 0x8000000003cb32642701b65280000000002770fd8b87ba1c8000000005dae5f5d9fa290d <|
  consChunk 288 0x8000000001b047694816e07c8000000001df505cc46c3bda8000000000bce424ec75d01a <|
  consChunk 288 0x80000000001191f49406052980000000024f94f40586e36480000000005541990e546690 <|
  consChunk 288 0x80000000000000026d90708f80000000001760d169d1027780000000012e85394c37fb1b <|
  0x8000000000099f83371b434f8000000000099bbe068c147880000000000000000af17d76

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4540` pass. -/
theorem node4540_first : firstCheck 4540 node4540 = true := by
  cega

/-- The fields `13` to `24` of the node `4540` pass. -/
theorem node4540_second : fieldsCheck 13 12 4540 node4540 = true := by
  cega

/-- The stored value of the node `4541`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4541 : ℕ :=
  consChunk 288 0x7ffffffffffffe4174a5827c7ffffffffffffe2b7ab5fcff8000000000000101b8d07821 <|
  consChunk 288 0x7fffffffffffffa0ae8f45db8000000000000031ca83a46780000000000000bf18201065 <|
  consChunk 288 0x800000000000006269b56fa57fffffffffffffce8cc8fa7a800000000000009c4be31b63 <|
  consChunk 288 0x7fffffffffffffe87b76a64a800000000000000bf11419cb7ffffffffffffff0a57b3828 <|
  consChunk 288 0x80000000000000358e161b6d800000000000001fe79958197fffffffffffffc5510038c3 <|
  consChunk 288 0x7fffffffffffffffc5a806977ffffffffffffffa2a73d6ee8000000000000010efc958ca <|
  consChunk 288 0x800000000000001a736487aa80000000000000058bb2845f800000000000001397d4df3f <|
  consChunk 288 0x8000000000000010ef0239e77ffffffffffffff9b1ee172c8000000000000025d5056577 <|
  consChunk 288 0x8000000326ae141c7d87d56b80000003b88520e774e167dc80000000000000176b179f6e <|
  consChunk 288 0x8000000084a602eda14709e680000000fc0ccbbadcde699980000002018ee77dd362f0c7 <|
  consChunk 288 0x8000000006686cfccb2f53e2800000003b3cb6d9017fd52d8000000059472862870e8b99 <|
  consChunk 288 0x800000000a22f28b41785a698000000013d2917daa20200a80000000267560194c6cb99f <|
  consChunk 288 0x8000000003b8e6aea14228328000000006e393d80abbf3f480000000031c2912e8bf02d9 <|
  consChunk 288 0x8000000003c805c20f855695800000000027473be284ca078000000005d8d931df4b6cf8 <|
  consChunk 288 0x8000000001ae99f08609db268000000001df2d57699903ef8000000000bb6eb14afdf202 <|
  consChunk 288 0x800000000011812ca385f35b80000000024ff00a6b4ff6f480000000005446d31e7f7194 <|
  consChunk 288 0x8000000000000002791e50588000000000174840355db9e780000000012e2a4c3f70d86f <|
  0x800000000009995643637d2c800000000009957e62b7f5f880000000000000000b1279e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4541` pass. -/
theorem node4541_first : firstCheck 4541 node4541 = true := by
  cega

/-- The fields `13` to `24` of the node `4541` pass. -/
theorem node4541_second : fieldsCheck 13 12 4541 node4541 = true := by
  cega

/-- The stored value of the node `4542`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4542 : ℕ :=
  consChunk 288 0x7ffffffffffffe2ce67015a07ffffffffffffe0dfec428288000000000000120ca730232 <|
  consChunk 288 0x7fffffffffffff973c4c944c800000000000003a8f85c91a80000000000000ca78ff634b <|
  consChunk 288 0x80000000000000668f9e07287fffffffffffffcc46d5878980000000000000a3d3b3dc05 <|
  consChunk 288 0x7fffffffffffffe659fa0330800000000000000f5d34868e7fffffffffffffedde6ad756 <|
  consChunk 288 0x800000000000003714678cb4800000000000002193cb3a907fffffffffffffc21ebc9ba8 <|
  consChunk 288 0x7fffffffffffffff9179a9157ffffffffffffff94a033bc48000000000000010ae21874f <|
  consChunk 288 0x800000000000001a72f6978c800000000000000422d3a83c80000000000000153011eb33 <|
  consChunk 288 0x8000000000000011370ca2287ffffffffffffff9055e7a3a8000000000000027e06b4da2 <|
  consChunk 288 0x8000000323d0d6d2de8b2ba180000003b3b663ff1376c93580000000000000176c66cbc1 <|
  consChunk 288 0x800000008457b552e16397f980000000fbb7c8e9a7dd793b8000000200cf5c158de572ee <|
  consChunk 288 0x8000000006662a851134ab42800000003b3693ff5d459a0780000000592298be05554d6d <|
  consChunk 288 0x800000000a1d68b37c71b1a58000000013c27179db1aad2e80000000265e0bc4733ff6e0 <|
  consChunk 288 0x8000000003b6de03f9f35d308000000006e5f7404fefc1f880000000031dd94f4af422a1 <|
  consChunk 288 0x8000000003c4de7ea0d8c87e80000000002720d29283b9fc8000000005d6b8e6384dbf4a <|
  consChunk 288 0x8000000001acf7ae188fd6bb8000000001df0d891a38269d8000000000ba0390b9ea1966 <|
  consChunk 288 0x80000000001178266c748fce8000000002506d3c67989a2a80000000005348c2c7d58526 <|
  consChunk 288 0x800000000000000284e3755280000000001727318945020880000000012dc0bdcea08e33 <|
  0x800000000009930bb9ef08f18000000000098f20f103325d80000000000000000b33c500

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4542` pass. -/
theorem node4542_first : firstCheck 4542 node4542 = true := by
  cega

/-- The fields `13` to `24` of the node `4542` pass. -/
theorem node4542_second : fieldsCheck 13 12 4542 node4542 = true := by
  cega

/-- The stored value of the node `4543`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4543 : ℕ :=
  consChunk 288 0x7ffffffffffffe18580a1a507ffffffffffffdf05e942980800000000000014015ff2ca5 <|
  consChunk 288 0x7fffffffffffff8dc06c5f6e8000000000000043565a4d3780000000000000d5cf4d8430 <|
  consChunk 288 0x800000000000006aac67b55c7fffffffffffffca02eb8d6e80000000000000ab59a391ef <|
  consChunk 288 0x7fffffffffffffe435d600708000000000000012d2da085a7fffffffffffffeb14abd79f <|
  consChunk 288 0x800000000000003890541ec3800000000000002340e79ef67fffffffffffffbeeeb78fc7 <|
  consChunk 288 0x7fffffffffffffff5e66db797ffffffffffffff86b01118c8000000000000010696f06f8 <|
  consChunk 288 0x800000000000001a6d0bf27f8000000000000002ae8ce9b78000000000000016cab97317 <|
  consChunk 288 0x800000000000001174fe93c17ffffffffffffff85ab330048000000000000029ea54e3f6 <|
  consChunk 288 0x8000000321009d8798c4001480000003aeef5f2175c0efd18000000000000017658f4357 <|
  consChunk 288 0x80000000840b5a4a6b67574080000000fb6662e2d6ee7280800000020019a3f6638f8cc4 <|
  consChunk 288 0x800000000663fee55716f3cf800000003b31794c901bc73d8000000058ffd57b4a8626bc <|
  consChunk 288 0x800000000a182dc488c8601e8000000013b2a70ffc3d0bd7800000002647218741c5d9c4 <|
  consChunk 288 0x8000000003b4e8164d3b83c98000000006e878b92b9d326280000000031fae6b505ad2fa <|
  consChunk 288 0x8000000003c1bdbac234445b800000000026fe09c9e061178000000005d486d9ce1c657c <|
  consChunk 288 0x8000000001ab62260dfb0b7b8000000001def108e0539cd78000000000b8a2d839ec8ed0 <|
  consChunk 288 0x8000000000117656b7edd1958000000002510c5657a3f12a80000000005247b7b75d721c <|
  consChunk 288 0x800000000000000290e0ec62800000000016fe0343cb729180000000012d486810ef8104 <|
  0x8000000000098ca3996fac7980000000000988a5af83427d80000000000000000b555f7d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4543` pass. -/
theorem node4543_first : firstCheck 4543 node4543 = true := by
  cega

/-- The fields `13` to `24` of the node `4543` pass. -/
theorem node4543_second : fieldsCheck 13 12 4543 node4543 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

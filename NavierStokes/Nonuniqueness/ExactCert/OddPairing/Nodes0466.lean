/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0454
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3728` to `3735` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3728` to `3735`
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

* `node3728` to `node3735`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3728_first`, `_second` to `node3735_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3728`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3728 : ℕ :=
  consChunk 288 0x7fffffffffffff62273a9d087fffffffffffff09e4d9f67b8000000000000119a8bc4418 <|
  consChunk 288 0x7fffffffffffffef0bda01e78000000000000021f77645de800000000000004c36f4425a <|
  consChunk 288 0x800000000000000a9d5d8a647ffffffffffffffc0339496780000000000000097db240bf <|
  consChunk 288 0x7ffffffffffffffd6e0c1e74800000000000000bc6f49e267ffffffffffffff5cfd29f92 <|
  consChunk 288 0x8000000000000009c89089f78000000000000017043676a87ffffffffffffff40e8962ec <|
  consChunk 288 0x80000000000000086039efce7ffffffffffffffe86b4c7cd800000000000000493a897e0 <|
  consChunk 288 0x7ffffffffffffff92a0f328c7ffffffffffffffc5dd435a67ffffffffffffff516ed48c0 <|
  consChunk 288 0x8000000000000002f3b34a787ffffffffffffffe1b11059a7fffffffffffffffc06fba26 <|
  consChunk 288 0x800000058eee79cf669bc1a080000005792f5c7c5bad98a67ffffffffffffffdedb095bb <|
  consChunk 288 0x80000001ae93780e89bbf05c80000002ae55bc1b99b2a429800000046364cb12d63987f4 <|
  consChunk 288 0x800000000f2d084fa17ac07c800000008e8b22c698af40da800000010ddce977fb68d114 <|
  consChunk 288 0x8000000017ddc0a18f0b88d8800000002d0bb88962735c8a8000000052fa6297c2ca9122 <|
  consChunk 288 0x800000000827822fb3e5a48d800000000f2f20122db595b98000000007a93ce8240716a5 <|
  consChunk 288 0x800000000da7a778d3d2eecf80000000008094f2060eb9c3800000000edd67eb18f3abc4 <|
  consChunk 288 0x8000000005fec4efee1883ec80000000062fad11480926e280000000024b0d2bd1ff38d1 <|
  consChunk 288 0x800000000014aa5e20a32821800000000590788ba894a452800000000048bd4e5cac6813 <|
  consChunk 288 0x80000000000000002272829c80000000000fed8f843aae3380000000025664a33192fb97 <|
  0x80000000000a31888db47aac80000000000a3119d9b862ef80000000000000000276272a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3728` pass. -/
theorem node3728_first : firstCheck 3728 node3728 = true := by
  cega

/-- The fields `13` to `24` of the node `3728` pass. -/
theorem node3728_second : fieldsCheck 13 12 3728 node3728 = true := by
  cega

/-- The stored value of the node `3729`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3729 : ℕ :=
  consChunk 288 0x7fffffffffffff58273b0ee27ffffffffffffefeb9a6cee08000000000000124aab46d25 <|
  consChunk 288 0x7fffffffffffffea4c790b8d800000000000002812a4a06980000000000000540535275f <|
  consChunk 288 0x800000000000000d2ea99f3b7ffffffffffffffae945848d800000000000000ce2c2dfd4 <|
  consChunk 288 0x7ffffffffffffffcad1acdb9800000000000000d2283effc7ffffffffffffff3ee716794 <|
  consChunk 288 0x800000000000000adfd18bc7800000000000001804e1745f7ffffffffffffff2fee1db09 <|
  consChunk 288 0x8000000000000008c1d48f977ffffffffffffffd6646565280000000000000043c66c78b <|
  consChunk 288 0x7ffffffffffffff9217851587ffffffffffffffba737b53b7ffffffffffffff5c0e92a4e <|
  consChunk 288 0x80000000000000035053260d7ffffffffffffffdf36c0fa98000000000000000599bcbf8 <|
  consChunk 288 0x800000058c0fee2db2b1edb88000000576211cd322cd90b57ffffffffffffffe0f864f31 <|
  consChunk 288 0x80000001aec6b55380a1b78f80000002add48390f99de21e80000004619d404c7ff8ea17 <|
  consChunk 288 0x800000000f39ab39c9847830800000008ef58ff2b1058970800000010e5b0c847536a80b <|
  consChunk 288 0x8000000017d097f0c14351e6800000002d17364e6f63e2188000000053369b9c92e7d1d9 <|
  consChunk 288 0x8000000008244240c64b29ff800000000f193027e42021178000000007a15ba7bb536139 <|
  consChunk 288 0x800000000da07a8e4f4cd46b80000000008121cc8d39574b800000000ec9078c21b844cc <|
  consChunk 288 0x80000000060555529f23eaad800000000633287e8b9262b1800000000248eda0bb6ca33a <|
  consChunk 288 0x8000000000147dbdd9b9b28080000000059f93eae9518da880000000004931a52aa42b4d <|
  consChunk 288 0x80000000000000002261a70d80000000000f3fbcf59bb7e680000000025e2e5092706af7 <|
  0x80000000000a2bd6131a0a7b80000000000a2b658066dc5e80000000000000000272f725

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3729` pass. -/
theorem node3729_first : firstCheck 3729 node3729 = true := by
  cega

/-- The fields `13` to `24` of the node `3729` pass. -/
theorem node3729_second : fieldsCheck 13 12 3729 node3729 = true := by
  cega

/-- The stored value of the node `3730`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3730 : ℕ :=
  consChunk 288 0x7fffffffffffff4e344442107ffffffffffffef3a008e76d800000000000012f99b7ac55 <|
  consChunk 288 0x7fffffffffffffe58f1c565d800000000000002e29ab4320800000000000005bcbc07187 <|
  consChunk 288 0x800000000000000fbf1269037ffffffffffffff9cf9b4e59800000000000001046f5c71a <|
  consChunk 288 0x7ffffffffffffffbed5d6e35800000000000000e7c36975b7ffffffffffffff20e66974e <|
  consChunk 288 0x800000000000000bf4aceb6d800000000000001904492ab97ffffffffffffff1f1a008dc <|
  consChunk 288 0x80000000000000092192aa2a7ffffffffffffffc46e937018000000000000003e420299d <|
  consChunk 288 0x7ffffffffffffff919d248f37ffffffffffffffaf17e2dc57ffffffffffffff66bf71fff <|
  consChunk 288 0x8000000000000003ad70d2787ffffffffffffffdcb943cf78000000000000000f354de15 <|
  consChunk 288 0x80000005892d00c9be68e13c80000005730f75ee646afd7b7ffffffffffffffe329577bb <|
  consChunk 288 0x80000001aef5e6c5dce0dbf080000002ad4e3711fb0d197f800000045fd04cab6e257afe <|
  consChunk 288 0x800000000f464fcda4094d2f800000008f5f904acad7ea96800000010ed6dbf35802a86b <|
  consChunk 288 0x8000000017c405620910b9cb800000002d23a19ecc18f0ff8000000053738a58e3a97455 <|
  consChunk 288 0x80000000082101c8d14ed6b4800000000f0361624fc0588e800000000799a78ffc895404 <|
  consChunk 288 0x800000000d98c8d951763e07800000000081bc2fc4943ca7800000000eb454e273db9989 <|
  consChunk 288 0x80000000060b60de312b08238000000006367ebcf353b1d28000000002468a1998d0595b <|
  consChunk 288 0x8000000000145b2d0faafeed8000000005ae924fb38d5957800000000049ab2e680d7a39 <|
  consChunk 288 0x80000000000000002250fb3a80000000000e968f7b2d80d780000000026632cdf9465a87 <|
  0x80000000000a261a8a353bae80000000000a25a81f864c778000000000000000026fc3e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3730` pass. -/
theorem node3730_first : firstCheck 3730 node3730 = true := by
  cega

/-- The fields `13` to `24` of the node `3730` pass. -/
theorem node3730_second : fieldsCheck 13 12 3730 node3730 = true := by
  cega

/-- The stored value of the node `3731`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3731 : ℕ :=
  consChunk 288 0x7fffffffffffff444dfe60a77ffffffffffffee897a00436800000000000013a76250491 <|
  consChunk 288 0x7fffffffffffffe0d3859e7280000000000000343ccb744180000000000000638adf7109 <|
  consChunk 288 0x80000000000000124ed4f7807ffffffffffffff8b62516b58000000000000013aa856ffc <|
  consChunk 288 0x7ffffffffffffffb2eb4d88a800000000000000fd43ec4247ffffffffffffff02f76c82e <|
  consChunk 288 0x800000000000000d073f1a3c800000000000001a026d01507ffffffffffffff0e69b16ae <|
  consChunk 288 0x80000000000000097f7dea4a7ffffffffffffffb28925b1d80000000000000038adfe359 <|
  consChunk 288 0x7ffffffffffffff9132780aa7ffffffffffffffa3ca63dc27ffffffffffffff7181be8a7 <|
  consChunk 288 0x80000000000000040b17d9027ffffffffffffffda397642580000000000000018d9f14bc <|
  consChunk 288 0x8000000586461dd3d7c18ded800000056ffacd31c5b8e1407ffffffffffffffe56d58a6a <|
  consChunk 288 0x80000001af21301b7c678a2e80000002acc313681920699a800000045dfe4f01ae88d0bd <|
  consChunk 288 0x800000000f52f6c6e41a508a800000008fc92b21aeaf3171800000010f506994a4e4ca28 <|
  consChunk 288 0x8000000017b80f72b15d928a800000002d3100ece386fe988000000053b13492143468b8 <|
  consChunk 288 0x80000000081dc07527ec382d800000000eedbc0ce190c71480000000079223c6275ce207 <|
  consChunk 288 0x800000000d909660e2051a5d80000000008263c6210d65d6800000000e9f58ef3c9e3e02 <|
  consChunk 288 0x800000000610e5bf35efe57e800000000639af8ae50a41ef800000000243e49bc3d3d5cf <|
  consChunk 288 0x80000000001442c5bb55bfd28000000005bd6e6c2e84752780000000004a29e5e2f8cbcc <|
  consChunk 288 0x800000000000000022407b4480000000000df2a5a99ea08280000000026e70318b59b1dd <|
  0x80000000000a2056504af6d580000000000a1fe2145184e88000000000000000026c8d7d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3731` pass. -/
theorem node3731_first : firstCheck 3731 node3731 = true := by
  cega

/-- The fields `13` to `24` of the node `3731` pass. -/
theorem node3731_second : fieldsCheck 13 12 3731 node3731 = true := by
  cega

/-- The stored value of the node `3732`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3732 : ℕ :=
  consChunk 288 0x7fffffffffffff3a741a25fd7ffffffffffffedda0153f24800000000000014540526f1f <|
  consChunk 288 0x7fffffffffffffdc197baedd800000000000003a4c4098f5800000000000006b42d47300 <|
  consChunk 288 0x8000000000000014de2ad8bb7ffffffffffffff79cceae4380000000000000170da83cfe <|
  consChunk 288 0x7ffffffffffffffa7102d89980000000000000112acccc217fffffffffffffee51694cb3 <|
  consChunk 288 0x800000000000000e17a3d023800000000000001aff4b77d87fffffffffffffefddab390c <|
  consChunk 288 0x8000000000000009dba032567ffffffffffffffa0b37a102800000000000000330b1b602 <|
  consChunk 288 0x7ffffffffffffff90d81d9877ffffffffffffff988af0dca7ffffffffffffff7c55b0cb0 <|
  consChunk 288 0x80000000000000046951d4427ffffffffffffffd7b837dcf8000000000000002287d008c <|
  consChunk 288 0x80000005835bd590a4989014800000056ce3a9f1af6125267ffffffffffffffe7c3d586c <|
  consChunk 288 0x80000001af48c52fd92bc9a680000002ac336b7eef4f140d800000045c27c5c335a8e741 <|
  consChunk 288 0x800000000f5fa1b95c53fef48000000090326f2b5236785a800000010fc7d3174d169218 <|
  consChunk 288 0x8000000017acbe6a94d3e6e3800000002d3f5dd5f9b4beb88000000053efa51a0e1a5d61 <|
  consChunk 288 0x80000000081a7de80fe41713800000000ed849ad891559ce80000000078ad40f02fb04c9 <|
  consChunk 288 0x800000000d87e7f59d2885f08000000000831817bd9fb4d5800000000e8a1de5df8ce024 <|
  consChunk 288 0x800000000615e2eb43af157480000000063cbaa626b06a3a800000000240ffa9299e8604 <|
  consChunk 288 0x800000000014349492de06a18000000005cc23324b52c2e580000000004aadbdc3f29c1f <|
  consChunk 288 0x80000000000000002230235e80000000000d5494b6cb119c800000000276e47f6a359093 <|
  0x80000000000a1a89ece5b1ed80000000000a1a13e648fe70800000000000000002695401

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3732` pass. -/
theorem node3732_first : firstCheck 3732 node3732 = true := by
  cega

/-- The fields `13` to `24` of the node `3732` pass. -/
theorem node3732_second : fieldsCheck 13 12 3732 node3732 = true := by
  cega

/-- The stored value of the node `3733`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3733 : ℕ :=
  consChunk 288 0x7fffffffffffff30a66be6cc7ffffffffffffed2b9378741800000000000014ff87172c3 <|
  consChunk 288 0x7fffffffffffffd760dcb9b78000000000000040582bcd3d8000000000000072f3c3a26f <|
  consChunk 288 0x80000000000000176d3c58447ffffffffffffff6838aa32d800000000000001a70810b96 <|
  consChunk 288 0x7ffffffffffffff9b42fb10580000000000000128006254e7fffffffffffffec7413c945 <|
  consChunk 288 0x800000000000000f25ef7d44800000000000001bfae0d6117fffffffffffffeed6b12bf5 <|
  consChunk 288 0x800000000000000a35ff93a47ffffffffffffff8eed46ce08000000000000002d5a05f9c <|
  consChunk 288 0x7ffffffffffffff908ebc73c7ffffffffffffff8d59cd2fc7ffffffffffffff873b54953 <|
  consChunk 288 0x8000000000000004c823d5107ffffffffffffffd5367f3d48000000000000002c3ec070f <|
  consChunk 288 0x80000005806ebf0c86ee76688000000569ca9979eda40cc27ffffffffffffffea2c1f4fc <|
  consChunk 288 0x80000001af6cde6a24c54b1880000002ab9f97a339787837800000045a4d35ea26226b30 <|
  consChunk 288 0x800000000f6c528481d2fbf980000000909b6d93eccc4f3880000001103d39e97334573e <|
  consChunk 288 0x8000000017a21b074034cbcd800000002d4ec2f4f6e1f7a180000000542ee8709746160d <|
  consChunk 288 0x80000000081739c0cddfc87f800000000ec31408bb9464b6800000000783bc52428b32ea <|
  consChunk 288 0x800000000d7ec2bde8a5b9e0800000000083d89d19564728800000000e74ae47395b678b <|
  consChunk 288 0x80000000061a57c57ca810b180000000063f9fcfbee9e60380000000023dddf4bea09568 <|
  consChunk 288 0x80000000001430998d7807258000000005daabae48b172db80000000004b369e1174b078 <|
  consChunk 288 0x8000000000000000221fefd680000000000cbceaee055c2f80000000027f8d9d54836295 <|
  0x80000000000a14b5f0aee50480000000000a143e260c4116800000000000000002661784

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3733` pass. -/
theorem node3733_first : firstCheck 3733 node3733 = true := by
  cega

/-- The fields `13` to `24` of the node `3733` pass. -/
theorem node3733_second : fieldsCheck 13 12 3733 node3733 = true := by
  cega

/-- The stored value of the node `3734`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3734 : ℕ :=
  consChunk 288 0x7fffffffffffff26e4fed0ca7ffffffffffffec7e30fd82e800000000000015a9e7bb644 <|
  consChunk 288 0x7fffffffffffffd2a9ab9a6180000000000000466085376a800000000000007a9da27e6c <|
  consChunk 288 0x8000000000000019fc1671897ffffffffffffff56a562a8a800000000000001dd313fcf5 <|
  consChunk 288 0x7ffffffffffffff8f82e31e28000000000000013d3febcbc7fffffffffffffea9762bb71 <|
  consChunk 288 0x8000000000000010322a722c800000000000001cf52656727fffffffffffffedd19bc0f2 <|
  consChunk 288 0x800000000000000a8e9b40cf7ffffffffffffff7d36cf731800000000000000279b448f2 <|
  consChunk 288 0x7ffffffffffffff905713ea27ffffffffffffff8237c1f257ffffffffffffff923278e2f <|
  consChunk 288 0x8000000000000005278c99a47ffffffffffffffd2b56b24880000000000000035fe1dac7 <|
  consChunk 288 0x800000057d7f5932d70386da8000000566b011a9ee9b3d497ffffffffffffffeca55d55c <|
  consChunk 288 0x80000001af8dac150a902ddf80000002ab07e37efce4f7fc80000004586f104ebaa69640 <|
  consChunk 288 0x800000000f790ab45177e216800000009104347d7211d4788000000110b0ba37a16accad <|
  consChunk 288 0x8000000017982d07b4290b6d800000002d5f3974abc515f380000000546f08f82f1272ca <|
  consChunk 288 0x800000000813f3a42c5c35cd800000000eae2413df82d83b80000000077ce0140c1321bd <|
  consChunk 288 0x800000000d752bb6b9c4f970800000000084a4d50481636f800000000e5f13edf02fcf96 <|
  consChunk 288 0x80000000061e43b7714406708000000006425ed084fd9e1080000000023a82136cdbb02f <|
  consChunk 288 0x80000000001436c84b2b17188000000005e902d9c27531bd80000000004bc4660e4f09b9 <|
  consChunk 288 0x8000000000000000220fdd0e80000000000c2c3199afd8f08000000002886943e21c3a61 <|
  0x80000000000a0edad6cc34bb80000000000a0e614eb7090d80000000000000000262d818

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3734` pass. -/
theorem node3734_first : firstCheck 3734 node3734 = true := by
  cega

/-- The fields `13` to `24` of the node `3734` pass. -/
theorem node3734_second : fieldsCheck 13 12 3734 node3734 = true := by
  cega

/-- The stored value of the node `3735`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3735 : ℕ :=
  consChunk 288 0x7fffffffffffff1d301c3c2f7ffffffffffffebd1de8ce908000000000000165322bbe44 <|
  consChunk 288 0x7fffffffffffffcdf415271e800000000000004c6516402b80000000000000824031754d <|
  consChunk 288 0x800000000000001c8aa69f0d7ffffffffffffff4513abed880000000000000213541dfcf <|
  consChunk 288 0x7ffffffffffffff83cfd8211800000000000001526b6180e7fffffffffffffe8bb5d1a43 <|
  consChunk 288 0x80000000000000113c4ec88d800000000000001dee11f9e17fffffffffffffecce6a4d61 <|
  consChunk 288 0x800000000000000ae56a23767ffffffffffffff6b90f9a9680000000000000021cf2c902 <|
  consChunk 288 0x7ffffffffffffff9032045377ffffffffffffff77263464c7ffffffffffffff9d3aac538 <|
  consChunk 288 0x80000000000000058783fad97ffffffffffffffd0364bd598000000000000003fc4b90a2 <|
  consChunk 288 0x800000057a8df116d834c979800000056394589e7e9d6b427ffffffffffffffef2e8567e <|
  consChunk 288 0x80000001afab4b723be6aec380000002aa6c7ecb265aa31580000004568d9b51db0a363b <|
  consChunk 288 0x800000000f85caf28929439680000000916cca19914a54918000000111226306a43d7a26 <|
  consChunk 288 0x80000000178ef9e9f3acc886800000002d70c6e939c2dd848000000054b00b932a30fbe3 <|
  consChunk 288 0x800000000810ab439f1462e5800000000e998110dbe0e2438000000007764201f12a4a07 <|
  consChunk 288 0x800000000d6b2744c650ad628000000000857c58d42dec62800000000e495740eb13348b <|
  consChunk 288 0x800000000621a5d5b8b571fa800000000644f77d60e06e7c800000000236ee3ad25ef40e <|
  consChunk 288 0x80000000001447086fadc91a8000000005f72371f84af31380000000004c56ef52c8c2c7 <|
  consChunk 288 0x800000000000000021ffe78680000000000ba2edcd6f60a480000000029174f07ca8ad5e <|
  0x80000000000a08f8ea25411580000000000a087dab2712ec8000000000000000025f95d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3735` pass. -/
theorem node3735_first : firstCheck 3735 node3735 = true := by
  cega

/-- The fields `13` to `24` of the node `3735` pass. -/
theorem node3735_second : fieldsCheck 13 12 3735 node3735 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0022
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `272` to `279` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `272` to `279`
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

* `node0272` to `node0279`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0272_first`, `_second` to `node0279_first`, `_second`: the two tests of a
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

/-- The stored value of the node `272`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0272 : ℕ :=
  consChunk 288 0x8000000000000014f54a08b38000000000000033eac711b37fffffffffffffbf9317085a <|
  consChunk 288 0x7fffffffffffffee152e87ca80000000000000100e5c7fe7800000000000000341f58820 <|
  consChunk 288 0x800000000000000129503fd97ffffffffffffffcc1c27a1d800000000000000b3c5c96e5 <|
  consChunk 288 0x8000000000000006209a6edc7ffffffffffffff6dbdaef2d8000000000000006d1cc0070 <|
  consChunk 288 0x7ffffffffffffffb8da6da6a7ffffffffffffffba3eba7398000000000000007605d0a18 <|
  consChunk 288 0x8000000000000001e76c21ef7fffffffffffffff74c39216800000000000000164050e10 <|
  consChunk 288 0x7fffffffffffffffa5923e0a7ffffffffffffff94ba492ff80000000000000029a4f7652 <|
  consChunk 288 0x80000000000000037eff37127ffffffffffffffe3a49547b8000000000000007d642bbfa <|
  consChunk 288 0x800000000269c78913ec48818000000003da5a5454e702218000000000000001185446e7 <|
  consChunk 288 0x8000000000761b4f48e8a4c180000000002097854d1d85ba80000000005d46dbb489d680 <|
  consChunk 288 0x8000000000039fd9fb7ac0f280000000002415d0a36b5c87800000000072ce1fa96c7caf <|
  consChunk 288 0x800000000024ea86a93912a78000000000234405315482a7800000000007569265bb70e9 <|
  consChunk 288 0x80000000001ac995f85b86ee80000000000f9f8c30173a3d800000000016a7d975e6bb8f <|
  consChunk 288 0x800000000003aa7e5228c008800000000015bae5131b0fe18000000000068159ec47fcb8 <|
  consChunk 288 0x80000000001ab11537da730c8000000000118d6a08423fd680000000000ba78d6ec9eb96 <|
  consChunk 288 0x800000000007a0475c079547800000000018d963f3ebe93a8000000000050c55d14d2fc4 <|
  consChunk 288 0x800000000000000021734f568000000000061db3cc2ee9f1800000000006e7acd4f7e596 <|
  0x8000000000005f55f34cc36d8000000000005fcd2d9a253a80000000000000000241cd4f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `272` pass. -/
theorem node0272_first : firstCheck 272 node0272 = true := by
  cega

/-- The fields `13` to `24` of the node `272` pass. -/
theorem node0272_second : fieldsCheck 13 12 272 node0272 = true := by
  cega

/-- The stored value of the node `273`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0273 : ℕ :=
  consChunk 288 0x800000000000001497aba96c8000000000000033940a33b27fffffffffffffbfd6a4d87e <|
  consChunk 288 0x7fffffffffffffee2f3342f48000000000000010277f3fd580000000000000038655b631 <|
  consChunk 288 0x8000000000000000e0a2de857ffffffffffffffcdccdbe14800000000000000afeb96477 <|
  consChunk 288 0x80000000000000060ee734477ffffffffffffff6d8f96ee08000000000000006fed1d16b <|
  consChunk 288 0x7ffffffffffffffbd1cb47ad7ffffffffffffffba645449b800000000000000735117f58 <|
  consChunk 288 0x800000000000000211b9d0497fffffffffffffff3d6b999780000000000000016e472c65 <|
  consChunk 288 0x7fffffffffffffffa38c24f47ffffffffffffff9348c76078000000000000002ac5db923 <|
  consChunk 288 0x80000000000000033c5464987ffffffffffffffe49e806aa8000000000000007b7ec8cb7 <|
  consChunk 288 0x800000000267d8a2accac05f8000000003dca178163c24d2800000000000000100804195 <|
  consChunk 288 0x800000000077dac70d26fc70800000000021c7c8352c216180000000005ad44abeff3a05 <|
  consChunk 288 0x8000000000036d0bfd84b755800000000022ad4bd19f32c78000000000722b5282dee6ce <|
  consChunk 288 0x80000000002507879703b021800000000024893bee65256e800000000007abdb8652a4db <|
  consChunk 288 0x80000000001aa2dabff295bf80000000000eda8e15a0618a800000000016492d83e1b3a4 <|
  consChunk 288 0x800000000003a83046f21e5f8000000000165e39538845e1800000000005c478cb628862 <|
  consChunk 288 0x80000000001b51b822f6de8a80000000001168538d321b3b80000000000c31f3f3ad28dc <|
  consChunk 288 0x80000000000776df9538948a800000000018596b97cb80e8800000000004ea3e999ba241 <|
  consChunk 288 0x80000000000000002182ceaa800000000006351a0ef2ce9b8000000000063fffff0afd8d <|
  0x8000000000005f9ac029335c8000000000006010a388ce8d8000000000000000024525e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `273` pass. -/
theorem node0273_first : firstCheck 273 node0273 = true := by
  cega

/-- The fields `13` to `24` of the node `273` pass. -/
theorem node0273_second : fieldsCheck 13 12 273 node0273 = true := by
  cega

/-- The stored value of the node `274`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0274 : ℕ :=
  consChunk 288 0x80000000000000143a25a92580000000000000333c1b82357fffffffffffffc01bf620f4 <|
  consChunk 288 0x7fffffffffffffee4ad583c380000000000000103edbcdff8000000000000003c9821954 <|
  consChunk 288 0x800000000000000098bc06ab7ffffffffffffffcf7eecbb9800000000000000ac06cb0ad <|
  consChunk 288 0x8000000000000005fbffa6aa7ffffffffffffff6d81a6754800000000000000729f1a869 <|
  consChunk 288 0x7ffffffffffffffc1600daf57ffffffffffffffba90b5935800000000000000708826a40 <|
  consChunk 288 0x80000000000000023a7c3bf47fffffffffffffff070b87e180000000000000017830ee56 <|
  consChunk 288 0x7fffffffffffffffa27251af7ffffffffffffff9204778c38000000000000002bdba4e28 <|
  consChunk 288 0x8000000000000002f91030967ffffffffffffffe5a748f4480000000000000079715e351 <|
  consChunk 288 0x800000000265e855407036a98000000003deeb003d9b717e8000000000000000e8796703 <|
  consChunk 288 0x800000000079912ee74ce2b18000000000230109d5be818a8000000000586ae36fe616c5 <|
  consChunk 288 0x8000000000033b6a0446e9e4800000000021477beee27ab180000000007178428c8cac34 <|
  consChunk 288 0x800000000025189d4cb8afa6800000000025cd433c4b9a70800000000008114e340749ac <|
  consChunk 288 0x80000000001a7ccaaf383d4280000000000e16ba2c262598800000000015e4c887a50244 <|
  consChunk 288 0x800000000003ad8102efe4ee800000000017025ef85dd49f80000000000513ff0a90722d <|
  consChunk 288 0x80000000001be2ba5b7430ad80000000001142fc2eff4f5980000000000cbd3a26e2c838 <|
  consChunk 288 0x8000000000075145f0d59df3800000000017cbb2e804ed8d800000000004c926573cd0fe <|
  consChunk 288 0x800000000000000021924eed800000000006514329f4fd03800000000005a12ff9dbe62b <|
  0x8000000000005fe02aae86128000000000006054b1e35c55800000000000000002487c51

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `274` pass. -/
theorem node0274_first : firstCheck 274 node0274 = true := by
  cega

/-- The fields `13` to `24` of the node `274` pass. -/
theorem node0274_second : fieldsCheck 13 12 274 node0274 = true := by
  cega

/-- The stored value of the node `275`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0275 : ℕ :=
  consChunk 288 0x8000000000000013dd3d07678000000000000032e382f6ca7fffffffffffffc0628b5be3 <|
  consChunk 288 0x7fffffffffffffee686369da80000000000000105412283780000000000000040b08d8f2 <|
  consChunk 288 0x8000000000000000516b36e17ffffffffffffffd1338fc8d800000000000000a813c62e1 <|
  consChunk 288 0x8000000000000005e804b56c7ffffffffffffff6d9103fcf800000000000000753597790 <|
  consChunk 288 0x7ffffffffffffffc5a12cadf7ffffffffffffffbac379c2a8000000000000006dae4300a <|
  consChunk 288 0x8000000000000002619438457ffffffffffffffed1c7b6a2800000000000000181b317b0 <|
  consChunk 288 0x7fffffffffffffffa2433b9a7ffffffffffffff90eeb01e78000000000000002ce5b2bc9 <|
  consChunk 288 0x8000000000000002b549a2137ffffffffffffffe6be3716f800000000000000773c35961 <|
  consChunk 288 0x800000000263f90cf7c414098000000003e13a179c2d6df88000000000000000d04f6e91 <|
  consChunk 288 0x80000000007b3c7b548da40580000000002441c769edd4338000000000560ae498fbf0a8 <|
  consChunk 288 0x8000000000030af99a9d325e80000000001fe490fb134f71800000000070b3d663086ea9 <|
  consChunk 288 0x8000000000251e31dfa67a0b800000000027100e2a8fd05e8000000000088729e09a9486 <|
  consChunk 288 0x80000000001a576e22e385b180000000000d55013d65dc728000000000157b306be48dac <|
  consChunk 288 0x800000000003ba3206cc6df4800000000017a6e87e23a35d800000000004706aa3f1067b <|
  consChunk 288 0x80000000001c632062e68a948000000000111d69992c8f5080000000000d4866de7b0f44 <|
  consChunk 288 0x8000000000072fe30848b71580000000001730f28fc0d043800000000004a94c5f571423 <|
  consChunk 288 0x800000000000000021a1d30f800000000006721c7dcf83ca8000000000050c237844d957 <|
  0x800000000000602689896a538000000000006099af5014428000000000000000024bd076

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `275` pass. -/
theorem node0275_first : firstCheck 275 node0275 = true := by
  cega

/-- The fields `13` to `24` of the node `275` pass. -/
theorem node0275_second : fieldsCheck 13 12 275 node0275 = true := by
  cega

/-- The stored value of the node `276`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0276 : ℕ :=
  consChunk 288 0x80000000000000138158474180000000000000328aa8b3877fffffffffffffc0aa03a4ec <|
  consChunk 288 0x7fffffffffffffee881574c1800000000000001066da040080000000000000044a92841d <|
  consChunk 288 0x80000000000000000a902c347ffffffffffffffd2eb94422800000000000000a4100b86f <|
  consChunk 288 0x8000000000000005d310e0df7ffffffffffffff6dbb7cb1a80000000000000077b29adf0 <|
  consChunk 288 0x7ffffffffffffffc9dd47c917ffffffffffffffbafc4d1fb8000000000000006ac625084 <|
  consChunk 288 0x800000000000000286e8bf667ffffffffffffffe9dbeb26780000000000000018ac11cab <|
  consChunk 288 0x7fffffffffffffffa2facd787ffffffffffffff90085815b8000000000000002de37b8bc <|
  consChunk 288 0x8000000000000002711a73397ffffffffffffffe7e269a6c80000000000000074dfe9f1a <|
  consChunk 288 0x8000000002620b5589c4071f8000000003e38f8f69561bad8000000000000000b813a2e2 <|
  consChunk 288 0x80000000007cdba3557dadd7800000000025891d3fea3873800000000053b4207f9c262c <|
  consChunk 288 0x800000000002dbca2e6ee80080000000001e85119ce0640880000000006fddd60ca2293b <|
  consChunk 288 0x800000000025186542546c9a8000000000285126b66e4e8c8000000000090d80f31c7b64 <|
  consChunk 288 0x80000000001a32cc1a9bcba280000000000c962aac6a80f78000000000150cc342a57e86 <|
  consChunk 288 0x800000000003cdfa395007198000000000184b77e2aee529800000000003da1352b200d1 <|
  consChunk 288 0x80000000001cd228567499e4800000000010f7a2f7ee04d280000000000dd29668b95620 <|
  consChunk 288 0x80000000000713234972ff9c8000000000168a046ad1ab798000000000048afaeb55cccb <|
  consChunk 288 0x800000000000000021b15e0a8000000000069789a6119ef780000000000481b2cf8ff1f1 <|
  0x800000000000606df83ea50a80000000000060dfb74d82b68000000000000000024f2247

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `276` pass. -/
theorem node0276_first : firstCheck 276 node0276 = true := by
  cega

/-- The fields `13` to `24` of the node `276` pass. -/
theorem node0276_second : fieldsCheck 13 12 276 node0276 = true := by
  cega

/-- The stored value of the node `277`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0277 : ℕ :=
  consChunk 288 0x800000000000001326aa8746800000000000003231becf0b7fffffffffffffc0f2322349 <|
  consChunk 288 0x7fffffffffffffeeaa00c896800000000000001077124490800000000000000487f3c57f <|
  consChunk 288 0x7fffffffffffffffc424e9da7ffffffffffffffd4a723e8a8000000000000009ffafad01 <|
  consChunk 288 0x8000000000000005bd3453567ffffffffffffff6dffeba3d8000000000000007a16cdded <|
  consChunk 288 0x7ffffffffffffffce126392f7ffffffffffffffbb3b00ef980000000000000067d1a15c8 <|
  consChunk 288 0x8000000000000002aa69ac197ffffffffffffffe6b05b988800000000000000193520661 <|
  consChunk 288 0x7fffffffffffffffa491e9897ffffffffffffff8f51b30df8000000000000002ed4a48b1 <|
  consChunk 288 0x80000000000000022ca1241f7ffffffffffffffe912cbb3e800000000000000725d942f0 <|
  consChunk 288 0x8000000002601dc5b835b95e8000000003e5e9b440f49af980000000000000009fd9666b <|
  consChunk 288 0x80000000007e6ecac1b8e24d800000000026d6f5aa91a5828000000000516617fc6dc383 <|
  consChunk 288 0x800000000002adf44b51aba180000000001d29d50bb1dd1b80000000006ef6ff871950a0 <|
  consChunk 288 0x8000000000250705f3a7e69f8000000000298f997a9d5225800000000009a4230ab734a2 <|
  consChunk 288 0x80000000001a0ee9d389710e80000000000bdad94566b8c580000000001499b3a2ac674b <|
  consChunk 288 0x800000000003e889df16d0c3800000000018efc2f5efd4ce8000000000035130dd07b862 <|
  consChunk 288 0x80000000001d2f505bb4ed58800000000010d1b174ec878080000000000e5b01f961ab1f <|
  consChunk 288 0x800000000006fb757ba53b4a800000000015d7e2056689388000000000046e86d3b2f43b <|
  consChunk 288 0x800000000000000021c0f2e7800000000006c16335af135a80000000000402a517f7b0bc <|
  0x80000000000060b6352c2e4d8000000000006126883392198000000000000000025271b0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `277` pass. -/
theorem node0277_first : firstCheck 277 node0277 = true := by
  cega

/-- The fields `13` to `24` of the node `277` pass. -/
theorem node0277_second : fieldsCheck 13 12 277 node0277 = true := by
  cega

/-- The stored value of the node `278`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0278 : ℕ :=
  consChunk 288 0x8000000000000012cd29b45e8000000000000031d8b6cedb7fffffffffffffc13b283533 <|
  consChunk 288 0x7fffffffffffffeece11077b800000000000001084c805ec8000000000000004c335950d <|
  consChunk 288 0x7fffffffffffffff7e4209517ffffffffffffffd665a79d38000000000000009bd61fd34 <|
  consChunk 288 0x8000000000000005a67348d57ffffffffffffff6e5e64b2e8000000000000007c614392c <|
  consChunk 288 0x7ffffffffffffffd23f725fa7ffffffffffffffbb7f9789580000000000000064d186573 <|
  consChunk 288 0x8000000000000002cc10baaa7ffffffffffffffe39a720c280000000000000019b609f33 <|
  consChunk 288 0x7fffffffffffffffa6fe731d7ffffffffffffff8eca4bc168000000000000002fb90fd57 <|
  consChunk 288 0x8000000000000001e801fef77ffffffffffffffea4e13df78000000000000006fb6dfc3c <|
  consChunk 288 0x80000000025e2d5815578d118000000003e844b02f2a44ee800000000000000087b63900 <|
  consChunk 288 0x80000000007ff7297ce4e4d38000000000282c092795b99b80000000004f20263c513006 <|
  consChunk 288 0x8000000000028196a57181b080000000001bd3ea512597bb80000000006e00e4f31dee4e <|
  consChunk 288 0x800000000024e99e24a7286080000000002ac9fddb9c3fdd80000000000a4a944c3c9771 <|
  consChunk 288 0x800000000019ebca9ab7081180000000000b2397e0cb4bfd800000000014220f9ea94efe <|
  consChunk 288 0x800000000004098e687099468000000000199392abd91374800000000002d5e53371f01f <|
  consChunk 288 0x80000000001d7a5353ef53ba800000000010aba04c9426da80000000000ee1005983b498 <|
  consChunk 288 0x800000000006e9474a1c6ca68000000000151b9f443084bb800000000004544d56654537 <|
  consChunk 288 0x800000000000000021d094bb800000000006ef758fc4cd5b8000000000038face1747cdf <|
  0x80000000000060fed2b3bc4b800000000000616db45d9dd480000000000000000255be9f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `278` pass. -/
theorem node0278_first : firstCheck 278 node0278 = true := by
  cega

/-- The fields `13` to `24` of the node `278` pass. -/
theorem node0278_second : fieldsCheck 13 12 278 node0278 = true := by
  cega

/-- The stored value of the node `279`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0279 : ℕ :=
  consChunk 288 0x8000000000000012749200b380000000000000317f4522457fffffffffffffc185321e7d <|
  consChunk 288 0x7fffffffffffffeef40b1b0580000000000000109033afb48000000000000004fc921902 <|
  consChunk 288 0x7fffffffffffffff391c5ee57ffffffffffffffd825d5b6280000000000000097a50a87d <|
  consChunk 288 0x80000000000000058ec71e907ffffffffffffff6ed819c788000000000000007e8f9a8c3 <|
  consChunk 288 0x7ffffffffffffffd664412067ffffffffffffffbbca45ac880000000000000061c5b2cd7 <|
  consChunk 288 0x8000000000000002ebe099d77ffffffffffffffe09a2f7268000000000000001a2eade76 <|
  consChunk 288 0x7fffffffffffffffaa33dcab7ffffffffffffff8e7101c3a8000000000000003090dda09 <|
  consChunk 288 0x8000000000000001a366cf8f7ffffffffffffffeb92cdbc68000000000000006cee02cd3 <|
  consChunk 288 0x80000000025c361ba17733398000000003ea9b630bc2fa9780000000000000006fc139f1 <|
  consChunk 288 0x80000000008176b456adc2a080000000002989adf1aa46b480000000004ce1b1116cf2b7 <|
  consChunk 288 0x80000000000256d1c242129b80000000001a84736098627780000000006cfd9c49cf3456 <|
  consChunk 288 0x800000000024bf91f3b3c7f380000000002bfe993346dfda80000000000b0014af7e480f <|
  consChunk 288 0x800000000019c96fdda9a7f080000000000a70e9f250bb30800000000013a5d05f62d714 <|
  consChunk 288 0x80000000000430b50b953c4880000000001a36bd77410e7d800000000002684740903112 <|
  consChunk 288 0x80000000001db31cb6aff3e4800000000010857c776cd89180000000000f63ffa0530b8f <|
  consChunk 288 0x800000000006dd00a911ab308000000000145662365188bd8000000000043cb074f3f67c <|
  consChunk 288 0x800000000000000021e046a580000000000721805749388f8000000000032965179d1b60 <|
  0x80000000000061474d5c05c480000000000061b4b84c0617800000000000000002590901

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `279` pass. -/
theorem node0279_first : firstCheck 279 node0279 = true := by
  cega

/-- The fields `13` to `24` of the node `279` pass. -/
theorem node0279_second : fieldsCheck 13 12 279 node0279 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

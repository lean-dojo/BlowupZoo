/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0823
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6680` to `6687` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6680` to `6687`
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

* `node6680` to `node6687`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6680_first`, `_second` to `node6687_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6680`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6680 : ℕ :=
  consChunk 288 0x7fffffffffffffc98898a2e57fffffffffffff975051047c800000000000001610c07af5 <|
  consChunk 288 0x7fffffffffffffe1937431fe800000000000001f5e782ccc800000000000002f3061fbc3 <|
  consChunk 288 0x8000000000000012324111717ffffffffffffff590688a13800000000000001226205d47 <|
  consChunk 288 0x7ffffffffffffffb304117bd800000000000000afc1f91ad7ffffffffffffff452b90961 <|
  consChunk 288 0x80000000000000079eb985bf80000000000000052c8ec1707ffffffffffffff9d726e677 <|
  consChunk 288 0x8000000000000001c8ee2e007ffffffffffffffac035dd6d7fffffffffffffff3a197719 <|
  consChunk 288 0x800000000000000126bf3a947ffffffffffffffb764e9c638000000000000003b7ed4237 <|
  consChunk 288 0x80000000000000034acc2a7880000000000000008bc1c2168000000000000003a35b0df8 <|
  consChunk 288 0x8000000000b94d7bec922cb780000000000ea4b5f3faab4a7ffffffffffffffffc4f2c22 <|
  consChunk 288 0x800000000010ce41ac64c76c8000000000233db30df752c380000000002f96ddde579dd5 <|
  consChunk 288 0x8000000000019bc85ebc1916800000000005d56f0525745180000000000e41d81f99a2ab <|
  consChunk 288 0x800000000001d6522ab0c82c8000000000025ddbb444d18d80000000000524f1d5fe12fa <|
  consChunk 288 0x8000000000006f8becb6af96800000000000ba28b5eaa6208000000000005b3068e88e8c <|
  consChunk 288 0x8000000000007936bf76caed8000000000000339e7cbd66e800000000000d8a102e146e5 <|
  consChunk 288 0x8000000000004b814b865b258000000000003b4ce645f5298000000000001327dec59538 <|
  consChunk 288 0x8000000000000159cdc51ce08000000000003d00a60cab708000000000000496bc8ed5f9 <|
  consChunk 288 0x800000000000000165fecd5b800000000000003aa80d2df980000000000029658c2b6958 <|
  0x800000000000acfa94e76613800000000000356f9c960a5780000000000000002db6d67d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6680` pass. -/
theorem node6680_first : firstCheck 6680 node6680 = true := by
  cega

/-- The fields `13` to `24` of the node `6680` pass. -/
theorem node6680_second : fieldsCheck 13 12 6680 node6680 = true := by
  cega

/-- The stored value of the node `6681`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6681 : ℕ :=
  consChunk 288 0x7fffffffffffffc8d36a369e7fffffffffffff95eb658572800000000000001660841702 <|
  consChunk 288 0x7fffffffffffffe12aec1fe1800000000000001fc6fa5941800000000000002fd1a8be90 <|
  consChunk 288 0x800000000000001270aefa277ffffffffffffff56a95e520800000000000001261f06821 <|
  consChunk 288 0x7ffffffffffffffb1ebfe08f800000000000000b21f6d6077ffffffffffffff42b8afe2b <|
  consChunk 288 0x8000000000000007b9a8615b80000000000000053dec3dea7ffffffffffffff9c3488d52 <|
  consChunk 288 0x8000000000000001ce628d627ffffffffffffffaae9c8c047fffffffffffffff38153d66 <|
  consChunk 288 0x80000000000000012ab2a6927ffffffffffffffb65f925428000000000000003c4269ddf <|
  consChunk 288 0x80000000000000035648aeb480000000000000008d7314e28000000000000003af3d75d8 <|
  consChunk 288 0x8000000000bbb11b2414f9f180000000000edb90d15918847ffffffffffffffffcb55199 <|
  consChunk 288 0x80000000001105ff1b0e3a83800000000023b2727e9af8d78000000000303381cda18fd2 <|
  consChunk 288 0x800000000001a1621fb94423800000000005e8e830858feb80000000000e716254ce62c7 <|
  consChunk 288 0x800000000001dc86b51154d880000000000265d81e637daf800000000005363404a61c24 <|
  consChunk 288 0x80000000000070f5794e8800800000000000bca5e0b440458000000000005c72d5c21f3f <|
  consChunk 288 0x8000000000007acb895ee9938000000000000343f7a368b6800000000000db869cdebedf <|
  consChunk 288 0x8000000000004c882cdcc57a8000000000003c0bf7d3df4d800000000000136f38c3ffa4 <|
  consChunk 288 0x800000000000015d7adf189e8000000000003dcc3e7bbbca80000000000004a4fddfc8a0 <|
  consChunk 288 0x80000000000000016b8ba471800000000000003c22b24e4a80000000000029efd04e1c01 <|
  0x800000000000ad8c691dd15580000000000035ca4bb6f97c80000000000000002dc5b4eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6681` pass. -/
theorem node6681_first : firstCheck 6681 node6681 = true := by
  cega

/-- The fields `13` to `24` of the node `6681` pass. -/
theorem node6681_second : fieldsCheck 13 12 6681 node6681 = true := by
  cega

/-- The stored value of the node `6682`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6682 : ℕ :=
  consChunk 288 0x7fffffffffffffc81c3cbe9a7fffffffffffff948211fbba8000000000000016b1169870 <|
  consChunk 288 0x7fffffffffffffe0c138d56880000000000000203091e45e800000000000003074cfd0fc <|
  consChunk 288 0x8000000000000012afc1b3ad7ffffffffffffff544494aca80000000000000129e4bbdc1 <|
  consChunk 288 0x7ffffffffffffffb0d124002800000000000000b482dc2457ffffffffffffff404064200 <|
  consChunk 288 0x8000000000000007d4dea5fe80000000000000054f83b0f77ffffffffffffff9af4aa314 <|
  consChunk 288 0x8000000000000001d3d306d67ffffffffffffffa9cd71f317fffffffffffffff3602e5ad <|
  consChunk 288 0x80000000000000012ebd0fc17ffffffffffffffb5578a9ab8000000000000003d0875c69 <|
  consChunk 288 0x800000000000000361e8d84b80000000000000008f335a5f8000000000000003bb3bc36f <|
  consChunk 288 0x8000000000be1b7e05f7dee880000000000f12e9cd463b0d7ffffffffffffffffd1785b6 <|
  consChunk 288 0x8000000000113e35abf0edd3800000000024284e8075e7d2800000000030d1a20c51f68a <|
  consChunk 288 0x800000000001a70a0010915c800000000005fc83ddc383aa80000000000ea153c6dc1a13 <|
  consChunk 288 0x800000000001e2c4e1815f408000000000026ddf9a3d7969800000000005479525293dca <|
  consChunk 288 0x80000000000072639927b8e8800000000000bf25a68bcb738000000000005db6c997463a <|
  consChunk 288 0x8000000000007c6346561d6d800000000000034e7496f782800000000000de709d7ce3c5 <|
  consChunk 288 0x8000000000004d90726723e88000000000003ccd736ee60b80000000000013b67739f80e <|
  consChunk 288 0x80000000000001615dcf71cf8000000000003e996474d6a680000000000004b3b742ac4e <|
  consChunk 288 0x8000000000000001712fa2d1800000000000003daf7712268000000000002a7b6a5f8ca0 <|
  0x800000000000ae1eaaa238fa80000000000036258b4e12fa80000000000000002dd4b863

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6682` pass. -/
theorem node6682_first : firstCheck 6682 node6682 = true := by
  cega

/-- The fields `13` to `24` of the node `6682` pass. -/
theorem node6682_second : fieldsCheck 13 12 6682 node6682 = true := by
  cega

/-- The stored value of the node `6683`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6683 : ℕ :=
  consChunk 288 0x7fffffffffffffc76346d7917fffffffffffff9314863d0780000000000000170241402f <|
  consChunk 288 0x7fffffffffffffe05686e11c80000000000000209b0f08a3800000000000003119a649b8 <|
  consChunk 288 0x8000000000000012ef52d7897ffffffffffffff51d8fea138000000000000012db08d4da <|
  consChunk 288 0x7ffffffffffffffafb4959d0800000000000000b6ea880c87ffffffffffffff3dc4d6e42 <|
  consChunk 288 0x8000000000000007f048314a80000000000000056156f4e07ffffffffffffff99b459f49 <|
  consChunk 288 0x8000000000000001d92f76db7ffffffffffffffa8af088b87fffffffffffffff33d8ae5e <|
  consChunk 288 0x800000000000000132e759ee7ffffffffffffffb44daf0138000000000000003dd10e7a5 <|
  consChunk 288 0x80000000000000036da996888000000000000000910b6a748000000000000003c74e77da <|
  consChunk 288 0x8000000000c08bdb3b2ff8b880000000000f4a8ff1cb74187ffffffffffffffffd6e9ecf <|
  consChunk 288 0x80000000001176af598cd46b8000000000249ef4799983df80000000003170d37447b270 <|
  consChunk 288 0x800000000001acbb6f6aa9ce8000000000061026cfa9ef3f80000000000ed17dbb9c78f9 <|
  consChunk 288 0x800000000001e902884ffcdd80000000000275e3c825cc8580000000000558fd7fe7dc49 <|
  consChunk 288 0x80000000000073d684fc0e65800000000000c1a2751d213e8000000000005ef994bee1d1 <|
  consChunk 288 0x8000000000007dfbe80e00198000000000000359a6d98458800000000000e15a10a8f815 <|
  consChunk 288 0x8000000000004e9821f7dcbe8000000000003d9179d428d280000000000013fc72d0cd85 <|
  consChunk 288 0x8000000000000165a03b13628000000000003f671a6a5c8a80000000000004c330f32657 <|
  consChunk 288 0x800000000000000176eb3147800000000000003f551a4ac38000000000002b07fc48912d <|
  0x800000000000aeb163cf8185800000000000368164febeec80000000000000002de3d9e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6683` pass. -/
theorem node6683_first : firstCheck 6683 node6683 = true := by
  cega

/-- The fields `13` to `24` of the node `6683` pass. -/
theorem node6683_second : fieldsCheck 13 12 6683 node6683 = true := by
  cega

/-- The stored value of the node `6684`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6684 : ℕ :=
  consChunk 288 0x7fffffffffffffc6a8a535bb7fffffffffffff91a2d77143800000000000001753e617bf <|
  consChunk 288 0x7fffffffffffffdfeaee37498000000000000021065797268000000000000031c012ba66 <|
  consChunk 288 0x80000000000000132f4d220f7ffffffffffffff4f6709084800000000000001318104015 <|
  consChunk 288 0x7ffffffffffffffae96ebace800000000000000b955770c47ffffffffffffff3b474240d <|
  consChunk 288 0x80000000000000080bd9cafa8000000000000005736781ac7ffffffffffffff98747a529 <|
  consChunk 288 0x8000000000000001de6e636f7ffffffffffffffa78eee4fb7fffffffffffffff3190dd88 <|
  consChunk 288 0x80000000000000013736de107ffffffffffffffb3427a4518000000000000003e9c45a80 <|
  consChunk 288 0x8000000000000003798975768000000000000000930083868000000000000003d3715670 <|
  consChunk 288 0x8000000000c301c2c2b85f7d80000000000f826b308815c67ffffffffffffffffdb668d1 <|
  consChunk 288 0x800000000011af4c7281598f80000000002516347ca201b180000000003210d7ffd4fb44 <|
  consChunk 288 0x800000000001b273d2d1b8e580000000000623c0dc507c5980000000000f01c4d929a87d <|
  consChunk 288 0x800000000001ef39a3f238ad8000000000027ddc1d1373108000000000056a5f12823553 <|
  consChunk 288 0x800000000000754e646a8078800000000000c418f8183cb78000000000006039a267561a <|
  consChunk 288 0x8000000000007f9436d967ef8000000000000365ba288ee9800000000000e4400922c072 <|
  consChunk 288 0x8000000000004f9e112f78b68000000000003e5821513b5380000000000014407973c5fd <|
  consChunk 288 0x800000000000016a5b14e5878000000000004034c9a6b45380000000000004d396100abc <|
  consChunk 288 0x80000000000000017cbebaae800000000000004117e3607b8000000000002b95505db4eb <|
  0x800000000000af449ebb067680000000000036dde182bbde80000000000000002df3135b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6684` pass. -/
theorem node6684_first : firstCheck 6684 node6684 = true := by
  cega

/-- The fields `13` to `24` of the node `6684` pass. -/
theorem node6684_second : fieldsCheck 13 12 6684 node6684 = true := by
  cega

/-- The stored value of the node `6685`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6685 : ℕ :=
  consChunk 288 0x7fffffffffffffc5ec5282267fffffffffffff902cf79af48000000000000017a6078b7c <|
  consChunk 288 0x7fffffffffffffdf7e6ba9bd8000000000000021726dd6728000000000000032681a9fd1 <|
  consChunk 288 0x80000000000000136fb1ea367ffffffffffffff4cee9a364800000000000001355627d27 <|
  consChunk 288 0x7ffffffffffffffad781f3ba800000000000000bbc3b16117ffffffffffffff38c7a3e2f <|
  consChunk 288 0x8000000000000008279400b0800000000000000585b643917ffffffffffffff973512cf3 <|
  consChunk 288 0x8000000000000001e38f256e7ffffffffffffffa66d1ef0c7fffffffffffffff2f2b0ed6 <|
  consChunk 288 0x80000000000000013bac3f9d7ffffffffffffffb235e65df8000000000000003f6a25cbe <|
  consChunk 288 0x800000000000000385891498800000000000000095131ef08000000000000003dfa47224 <|
  consChunk 288 0x8000000000c57d3d01c5f83580000000000fba82a80c5f417ffffffffffffffffdee9fa0 <|
  consChunk 288 0x800000000011e80b55bfd21b8000000000258e0d423b5cfa800000000032b1ae4f229f69 <|
  consChunk 288 0x800000000001b8332c5654a08000000000063750cd03b18d80000000000f3227d2e5bc53 <|
  consChunk 288 0x800000000001f569c0e8554b80000000000285c7eaeeed198000000000057bb8eca8385a <|
  consChunk 288 0x80000000000076cb481e2e73800000000000c688e37a3bb88000000000006176d94ffa2f <|
  consChunk 288 0x800000000000812c1c9885d28000000000000372b4720a5d800000000000e722538195ff <|
  consChunk 288 0x80000000000050a22cc37bc88000000000003f2172580dd3800000000000148278be0735 <|
  consChunk 288 0x800000000000016f91500861800000000000410266a49c9180000000000004e4eb46fe1e <|
  consChunk 288 0x800000000000000182aaabf18000000000000042f8f819478000000000002c2366edfbd3 <|
  0x800000000000afd85ccd427f800000000000373b040fdff580000000000000002e02637a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6685` pass. -/
theorem node6685_first : firstCheck 6685 node6685 = true := by
  cega

/-- The fields `13` to `24` of the node `6685` pass. -/
theorem node6685_second : fieldsCheck 13 12 6685 node6685 = true := by
  cega

/-- The stored value of the node `6686`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6686 : ℕ :=
  consChunk 288 0x7fffffffffffffc52e2689877fffffffffffff8eb2b4a5978000000000000017f8c90bc2 <|
  consChunk 288 0x7fffffffffffffdf10e034708000000000000021df71426c800000000000003311e32e7d <|
  consChunk 288 0x8000000000000013b099bcee7ffffffffffffff4a6f0e6c6800000000000001393189e27 <|
  consChunk 288 0x7ffffffffffffffac5785a01800000000000000be364904a7ffffffffffffff3644b44a5 <|
  consChunk 288 0x8000000000000008438379b6800000000000000598438fdd7ffffffffffffff95f549eb4 <|
  consChunk 288 0x8000000000000001e89a2b507ffffffffffffffa5492d4137fffffffffffffff2cac5b89 <|
  consChunk 288 0x80000000000000014043458b7ffffffffffffffb1276912a800000000000000403ab17a4 <|
  consChunk 288 0x800000000000000391ab2b548000000000000000973ecc878000000000000003ebec4d75 <|
  consChunk 288 0x8000000000c7fecffdb27dce80000000000ff2fc31aeab2b7ffffffffffffffffe1b109d <|
  consChunk 288 0x8000000000122109b5481ddb80000000002606ae19d8aafd800000000033539423ce2497 <|
  consChunk 288 0x800000000001bdfc32694bfc8000000000064ae503dbc09980000000000f62c078ff8e64 <|
  consChunk 288 0x800000000001fb9838cd59f58000000000028daeb4e95a508000000000058d17b9ccb8ae <|
  consChunk 288 0x800000000000784d28ff9f28800000000000c8f51540c37980000000000062b2a9fcc45a <|
  consChunk 288 0x80000000000082c4b14073dc8000000000000380744104fd800000000000ea0391fb49d1 <|
  consChunk 288 0x80000000000051a58336e4478000000000003fed672acf8a80000000000014c3053e08b6 <|
  consChunk 288 0x80000000000001752f03488b80000000000041d077859b9880000000000004f70d7bb1b6 <|
  consChunk 288 0x800000000000000188af74168000000000000044f62bce4b8000000000002cb278547848 <|
  0x800000000000b06c9073a1228000000000003798c3eae76180000000000000002e11d2e0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6686` pass. -/
theorem node6686_first : firstCheck 6686 node6686 = true := by
  cega

/-- The fields `13` to `24` of the node `6686` pass. -/
theorem node6686_second : fieldsCheck 13 12 6686 node6686 = true := by
  cega

/-- The stored value of the node `6687`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6687 : ℕ :=
  consChunk 288 0x7fffffffffffffc46ddd02877fffffffffffff8d33bf47f980000000000000184c687aa0 <|
  consChunk 288 0x7fffffffffffffdea21659c480000000000000224d98eee08000000000000033bdab3896 <|
  consChunk 288 0x8000000000000013f22fe9d17ffffffffffffff47e7524b98000000000000013d15f96f4 <|
  consChunk 288 0x7ffffffffffffffab33f0346800000000000000c0af2735a7ffffffffffffff33bc24e7c <|
  consChunk 288 0x80000000000000085fbea7e18000000000000005ab0f3b407ffffffffffffff94b38fe7d <|
  consChunk 288 0x8000000000000001ed9f40557ffffffffffffffa422574627fffffffffffffff2a1e4fda <|
  consChunk 288 0x800000000000000144f3c2fe7ffffffffffffffb0160d5c6800000000000000410de4661 <|
  consChunk 288 0x80000000000000039df418b98000000000000000997b209f8000000000000003f85102ca <|
  consChunk 288 0x8000000000ca876932ccb9228000000000102c1529901f207ffffffffffffffffe42d923 <|
  consChunk 288 0x8000000000125a7efab97f37800000000026806e383b963b800000000033f6fb0c75c292 <|
  consChunk 288 0x800000000001c3d3cf67ea888000000000065e98b369bfbf80000000000f93bed5a562d7 <|
  consChunk 288 0x80000000000201cf262a6962800000000002959eb5516fdc8000000000059e934ca658ea <|
  consChunk 288 0x80000000000079d3ec9fb76f800000000000cb6303fe433080000000000063efc5b52ccf <|
  consChunk 288 0x80000000000084600502f8ff800000000000038eb75df1ea800000000000ece8b81f9238 <|
  consChunk 288 0x80000000000052aa0f85b10280000000000040bbeea7632780000000000015033c42eee9 <|
  consChunk 288 0x800000000000017b0d39e508800000000000429ffa8f1a618000000000000509b8ceaf29 <|
  consChunk 288 0x80000000000000018ecd844380000000000000470a52414a8000000000002d42eac71f16 <|
  0x800000000000b1012e833d5280000000000037f7190770f180000000000000002e21696f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6687` pass. -/
theorem node6687_first : firstCheck 6687 node6687 = true := by
  cega

/-- The fields `13` to `24` of the node `6687` pass. -/
theorem node6687_second : fieldsCheck 13 12 6687 node6687 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0012
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `192` to `199` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `192` to `199`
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

* `node0192` to `node0199`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0192_first`, `_second` to `node0199_first`, `_second`: the two tests of a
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

/-- The stored value of the node `192`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0192 : ℕ :=
  consChunk 288 0x800000000000002a0135d3a4800000000000003c5ad475427fffffffffffffc025d7f2a3 <|
  consChunk 288 0x7ffffffffffffffa9d5dfbe57ffffffffffffff98c8a57f67fffffffffffffe9b27d1544 <|
  consChunk 288 0x800000000000000f9197d6817ffffffffffffffa4516efaf800000000000000c3868fee3 <|
  consChunk 288 0x7ffffffffffffffcc8eb1c73800000000000000929f569057ffffffffffffff230ac559f <|
  consChunk 288 0x7ffffffffffffffcd8f4107e7fffffffffffffff9fae6dd67ffffffffffffffc2abaf0f4 <|
  consChunk 288 0x7ffffffffffffffb893a3cc58000000000000006b819444c8000000000000003d76e7596 <|
  consChunk 288 0x80000000000000036ce76054800000000000000832bcc0d87ffffffffffffff990a16a31 <|
  consChunk 288 0x7ffffffffffffffbfc5125bb800000000000000450ea10ca7ffffffffffffff84c3c8b48 <|
  consChunk 288 0x8000000002852cc669c024038000000002d93087bf6070487ffffffffffffffbe904610c <|
  consChunk 288 0x8000000000152acefe929b89800000000057fb4543ad0709800000000139a41d704c7641 <|
  consChunk 288 0x80000000000bc498d4145c1780000000003b35debc0ea7c48000000000234eedf18f6fd2 <|
  consChunk 288 0x800000000014b918db9fea1a800000000030f972acdf1bea8000000000481b381fc7a689 <|
  consChunk 288 0x80000000001fd996b95e07b5800000000005d6769d7701c180000000000348641354fc02 <|
  consChunk 288 0x8000000000126388c58b2704800000000005b120dd81e51580000000000a14a2710e9fed <|
  consChunk 288 0x8000000000190da667068d4b80000000001473e097cb46b580000000000fef84b82322fa <|
  consChunk 288 0x800000000007f24a2635c25e80000000001b52a5ed81995c800000000009cb01b236d1bf <|
  consChunk 288 0x80000000000000001a455e42800000000006a4e515f6d81880000000000c81ee0156bd3b <|
  0x8000000000004746a5cc5c5180000000000047ee8140387e800000000000000001aa3786

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `192` pass. -/
theorem node0192_first : firstCheck 192 node0192 = true := by
  cega

/-- The fields `13` to `24` of the node `192` pass. -/
theorem node0192_second : fieldsCheck 13 12 192 node0192 = true := by
  cega

/-- The stored value of the node `193`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0193 : ℕ :=
  consChunk 288 0x8000000000000029e6b8ec27800000000000003c77fd44427fffffffffffffbfec7d8031 <|
  consChunk 288 0x7ffffffffffffffa41228a217ffffffffffffff9e839f0607fffffffffffffe9f74cac47 <|
  consChunk 288 0x800000000000000fab3294417ffffffffffffffa3195d7ab800000000000000c7b58af41 <|
  consChunk 288 0x7ffffffffffffffcf38bd4898000000000000008f49fb9d27ffffffffffffff2454aa1b9 <|
  consChunk 288 0x7ffffffffffffffc880b794d7fffffffffffffff855d5e547ffffffffffffffc7ae48f21 <|
  consChunk 288 0x7ffffffffffffffb5420af428000000000000006e6c311f08000000000000003b856090a <|
  consChunk 288 0x80000000000000038404f98880000000000000084e55b1a57ffffffffffffff9a2e328c4 <|
  consChunk 288 0x7ffffffffffffffc40204546800000000000000454fa19e77ffffffffffffff86d94d520 <|
  consChunk 288 0x8000000002867c67bd1120a08000000002dd25b716ae86977ffffffffffffffbfa47a2f5 <|
  consChunk 288 0x800000000014d1746259cca6800000000055d4293621d70880000000013772c679587edf <|
  consChunk 288 0x80000000000bf00f49e6dea080000000003c8642cda2b13380000000002494c47756443c <|
  consChunk 288 0x800000000013b7dee0ba11448000000000300261756804398000000000484af821d82d37 <|
  consChunk 288 0x8000000000200270692b40c28000000000057030499fb68d8000000000032d7bc4c6ba0b <|
  consChunk 288 0x800000000012fff2137474778000000000059da7970c774e80000000000ad5733dc731c6 <|
  consChunk 288 0x8000000000194372888ed20d8000000000148b9b98b6caa980000000001080da69adf38e <|
  consChunk 288 0x800000000007fc40ad46a04b80000000001a87b7d35e4761800000000009eb4cbc5ac1e5 <|
  consChunk 288 0x80000000000000001a673cf4800000000006945103f592d580000000000babdec9f1a9e9 <|
  0x80000000000047960c25fcb8800000000000483dec26885d800000000000000001abf574

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `193` pass. -/
theorem node0193_first : firstCheck 193 node0193 = true := by
  cega

/-- The fields `13` to `24` of the node `193` pass. -/
theorem node0193_second : fieldsCheck 13 12 193 node0193 = true := by
  cega

/-- The stored value of the node `194`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0194 : ℕ :=
  consChunk 288 0x8000000000000029caea4228800000000000003c93d2557c7fffffffffffffbfb441cc74 <|
  consChunk 288 0x7ffffffffffffff9e58258c47ffffffffffffffa4434f3467fffffffffffffea3d0dfa56 <|
  consChunk 288 0x800000000000000fc27d0e927ffffffffffffffa1ec28b6c800000000000000cbcc96464 <|
  consChunk 288 0x7ffffffffffffffd1f1b2e828000000000000008bd6f1ec77ffffffffffffff25c620d34 <|
  consChunk 288 0x7ffffffffffffffc37b26c497fffffffffffffff6b6058647ffffffffffffffccbd1a3d7 <|
  consChunk 288 0x7ffffffffffffffb20a9271a800000000000000713dee7a3800000000000000399327a35 <|
  consChunk 288 0x800000000000000399981dfa800000000000000866c87ecf7ffffffffffffff9b5f71efd <|
  consChunk 288 0x7ffffffffffffffc85d33701800000000000000456c8c3477ffffffffffffff891f9ca38 <|
  consChunk 288 0x800000000287c55d1b4acc058000000002e11b789a20fa587ffffffffffffffc0d88b599 <|
  consChunk 288 0x8000000000148554d4a03dcd800000000053b2925c963e168000000001353b4338886e4c <|
  consChunk 288 0x80000000000c19cc2879e7f880000000003dd0f83baad599800000000025e2f3814b2eaa <|
  consChunk 288 0x800000000012b94d397ca1c680000000002f00731a03055280000000004869cc630e1cdc <|
  consChunk 288 0x80000000002029f89f6ce1ef800000000005179956b78208800000000003177d3284acbe <|
  consChunk 288 0x8000000000139b8bd29529958000000000058b5a626c227080000000000ba16135f5e6d0 <|
  consChunk 288 0x8000000000196a19004ae696800000000014a23c6e00fcff8000000000110e76e9bc99f3 <|
  consChunk 288 0x800000000008039c8faf124d800000000019b1fb00785e9580000000000a08d1ace824a1 <|
  consChunk 288 0x80000000000000001a88d08a8000000000068336d2ab67e180000000000add4de42a4657 <|
  0x80000000000047e614eb1994800000000000488df5f37530800000000000000001adb084

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `194` pass. -/
theorem node0194_first : firstCheck 194 node0194 = true := by
  cega

/-- The fields `13` to `24` of the node `194` pass. -/
theorem node0194_second : fieldsCheck 13 12 194 node0194 = true := by
  cega

/-- The stored value of the node `195`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0195 : ℕ :=
  consChunk 288 0x8000000000000029ae353163800000000000003caec1b7ba7fffffffffffffbf7cbbfe25 <|
  consChunk 288 0x7ffffffffffffff98ace64137ffffffffffffffaa023c74b7fffffffffffffea8361baa1 <|
  consChunk 288 0x800000000000000fd73f63877ffffffffffffffa0cb44658800000000000000cfc77362f <|
  consChunk 288 0x7ffffffffffffffd4ba1fa738000000000000008844eceaf7ffffffffffffff276194e19 <|
  consChunk 288 0x7ffffffffffffffbe7e8e6ed7fffffffffffffff51b28ddc7ffffffffffffffd1d87d9c6 <|
  consChunk 288 0x7ffffffffffffffaeed823d680000000000000073f700f5b80000000000000037a0a6e95 <|
  consChunk 288 0x8000000000000003ad9ed82680000000000000087c1c05117ffffffffffffff9c9d2783a <|
  consChunk 288 0x7ffffffffffffffccd40d7d08000000000000004565fb8357ffffffffffffff8b9512ac7 <|
  consChunk 288 0x8000000002890ae89f5323118000000002e5154729174da07ffffffffffffffc22b39730 <|
  consChunk 288 0x8000000000144540a177ab2080000000005196a8178aad2a800000000132ff5c291a75a1 <|
  consChunk 288 0x80000000000c417da74befa480000000003f13c3c780f57a800000000027373d3c15d521 <|
  consChunk 288 0x800000000011bddf6bbe97d080000000002df381b453f184800000000048762fa3f93b6b <|
  consChunk 288 0x800000000020502712b89cce800000000004cd020817adee80000000000306b86d7f5911 <|
  consChunk 288 0x80000000001435e74c1a79de8000000000057a4c25ebfa0980000000000c782342637830 <|
  consChunk 288 0x80000000001981a433f68659800000000014b7c6ba341a8f800000000011980e779db6f3 <|
  consChunk 288 0x80000000000808928d83022e800000000018d2b0321580bc80000000000a238f9348d26c <|
  consChunk 288 0x80000000000000001aaa18ad80000000000671e272b4168480000000000a17772c40d1ef <|
  0x8000000000004837600e498280000000000048df3e94acbb800000000000000001af68ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `195` pass. -/
theorem node0195_first : firstCheck 195 node0195 = true := by
  cega

/-- The fields `13` to `24` of the node `195` pass. -/
theorem node0195_second : fieldsCheck 13 12 195 node0195 = true := by
  cega

/-- The stored value of the node `196`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0196 : ℕ :=
  consChunk 288 0x800000000000002990e84c01800000000000003cc91b8cbc7fffffffffffffbf459ff921 <|
  consChunk 288 0x7ffffffffffffff93142d9fb7ffffffffffffffafbc5677b7fffffffffffffeaca01aedc <|
  consChunk 288 0x800000000000000fe95258f17ffffffffffffff9fb7be4eb800000000000000d3a3049c5 <|
  consChunk 288 0x7ffffffffffffffd7921f2fd8000000000000008493573e17ffffffffffffff2928899bc <|
  consChunk 288 0x7ffffffffffffffb98b6b3f87fffffffffffffff384fd87a7ffffffffffffffd7003673b <|
  consChunk 288 0x7ffffffffffffffabeb6dc7e80000000000000076975406780000000000000035ae72bb6 <|
  consChunk 288 0x8000000000000003c015d13d80000000000000088e52fae27ffffffffffffff9de6b2e1d <|
  consChunk 288 0x7ffffffffffffffd164169e6800000000000000453c777b37ffffffffffffff8e38311c8 <|
  consChunk 288 0x80000000028a4e5b9928f4198000000002e9149e38b147027ffffffffffffffc39b52990 <|
  consChunk 288 0x800000000014104cb92875af80000000004f8041fa2d346a800000000130bface9bf550a <|
  consChunk 288 0x80000000000c66eeb0a8b83a8000000000404d2195113791800000000028900859a4811a <|
  consChunk 288 0x800000000010c64127e25c0c80000000002cdbe103d8af298000000000486f5387f05ba2 <|
  consChunk 288 0x80000000002074f2856d00b480000000000490b1fecd8654800000000002fb793a459339 <|
  consChunk 288 0x800000000014ce8156cf29118000000000056a8c8d68307c80000000000d5941ff76f0de <|
  consChunk 288 0x8000000000198a07ed5336f7800000000014cc3f25d4002b8000000000121d331f152b21 <|
  consChunk 288 0x8000000000080b5851ff37cf800000000017eb0b9c58496380000000000a3b829aa91070 <|
  consChunk 288 0x80000000000000001acb1506800000000006609d772041cd8000000000095b7eb45f7212 <|
  0x800000000000488a2f9483bc8000000000004932080a2919800000000000000001b11de4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `196` pass. -/
theorem node0196_first : firstCheck 196 node0196 = true := by
  cega

/-- The fields `13` to `24` of the node `196` pass. -/
theorem node0196_second : fieldsCheck 13 12 196 node0196 = true := by
  cega

/-- The stored value of the node `197`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0197 : ℕ :=
  consChunk 288 0x800000000000002973247e94800000000000003ce3001b077fffffffffffffbf0ecfb980 <|
  consChunk 288 0x7ffffffffffffff8d8fc23af7ffffffffffffffb56fbc6a57fffffffffffffeb10ced8e8 <|
  consChunk 288 0x800000000000000ff8a74e817ffffffffffffff9eb20c241800000000000000d75dde4c9 <|
  consChunk 288 0x7ffffffffffffffda792b4db80000000000000080c2a37427ffffffffffffff2b1b3112c <|
  consChunk 288 0x7ffffffffffffffb4a2f0e107fffffffffffffff1f35ceb67ffffffffffffffdc332f293 <|
  consChunk 288 0x7ffffffffffffffa90554a7a800000000000000791e5d9f880000000000000033bd52ea2 <|
  consChunk 288 0x8000000000000003d0f8025e80000000000000089d6965877ffffffffffffff9f3b94eec <|
  consChunk 288 0x7ffffffffffffffd60b06c1080000000000000044f06d4fd7ffffffffffffff9107c4627 <|
  consChunk 288 0x80000000028b8ed219c80c2b8000000002ed18a75efe16b27ffffffffffffffc527ba37a <|
  consChunk 288 0x800000000013e612e1f14a3c80000000004d6f0af67dc62d80000000012e7b96b24d1ce7 <|
  consChunk 288 0x80000000000c8a0f5166b8b98000000000417c80ed8cca28800000000029ecab95ab1df8 <|
  consChunk 288 0x80000000000fd34a6e2760b680000000002bba6b6aec9426800000000048554961b47e4b <|
  consChunk 288 0x800000000020984fa778252280000000000462da5e70dc66800000000002f5fdf3143006 <|
  consChunk 288 0x80000000001564bc7583b91b8000000000055c2496214f8d80000000000e440527a7dacc <|
  consChunk 288 0x8000000000198317fa8a197c800000000014dfaba3e6fdee8000000000129d474ca4623b <|
  consChunk 288 0x8000000000080c25a7c04d87800000000016fc300668c32580000000000a50a2a00c073e <|
  consChunk 288 0x80000000000000001aebc5458000000000064fb11b6db8cd800000000008aa6ef1721f85 <|
  0x80000000000048de58972232800000000000498627411c2e800000000000000001b2d01f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `197` pass. -/
theorem node0197_first : firstCheck 197 node0197 = true := by
  cega

/-- The fields `13` to `24` of the node `197` pass. -/
theorem node0197_second : fieldsCheck 13 12 197 node0197 = true := by
  cega

/-- The stored value of the node `198`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0198 : ℕ :=
  consChunk 288 0x800000000000002954d6185f800000000000003cfc583bfd7fffffffffffffbed862b557 <|
  consChunk 288 0x7ffffffffffffff881f2ca897ffffffffffffffbb1d0a00f7fffffffffffffeb57d73225 <|
  consChunk 288 0x8000000000000010054af4d77ffffffffffffff9db9f9e25800000000000000daf87af1e <|
  consChunk 288 0x7ffffffffffffffdd6e0dae58000000000000007cd4650b77ffffffffffffff2d384a061 <|
  consChunk 288 0x7ffffffffffffffafc71ba387fffffffffffffff0664756f7ffffffffffffffe16f65e6d <|
  consChunk 288 0x7ffffffffffffffa63ca92218000000000000007b8b0d1ed80000000000000031ce407c8 <|
  consChunk 288 0x8000000000000003e03ef36e8000000000000008a953cef37ffffffffffffffa09b7ca2d <|
  consChunk 288 0x7ffffffffffffffdac6d88d88000000000000004482317497ffffffffffffff9402f3b80 <|
  consChunk 288 0x80000000028cc9695723441f8000000002f11e68f1a0e98d7ffffffffffffffc6cf68000 <|
  consChunk 288 0x800000000013c6d308027e5580000000004b62ad3664984f80000000012c3176d0a45936 <|
  consChunk 288 0x80000000000caaf4e5acfca7800000000042a2495abbac7780000000002b4d82785c7e6a <|
  consChunk 288 0x80000000000ee5f02df08a7c80000000002a9070d944d11d80000000004828f99fb0ddc9 <|
  consChunk 288 0x800000000020ba3098b4cc8780000000000443899c92f609800000000002f670184c7eca <|
  consChunk 288 0x800000000015f7e13b4e8c8b8000000000054f14761744b880000000000f376d05701399 <|
  consChunk 288 0x8000000000196c8b80605eca800000000014f2136c2f87d2800000000013177c9dceb676 <|
  consChunk 288 0x8000000000080b36765a5f118000000000160730ec2d516280000000000a62e3f474e9c2 <|
  consChunk 288 0x80000000000000001b0c29178000000000063f6816063ecf800000000008053952308bcd <|
  0x80000000000049336c51dc1680000000000049db2dbb80d5800000000000000001b47f53

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `198` pass. -/
theorem node0198_first : firstCheck 198 node0198 = true := by
  cega

/-- The fields `13` to `24` of the node `198` pass. -/
theorem node0198_second : fieldsCheck 13 12 198 node0198 = true := by
  cega

/-- The stored value of the node `199`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0199 : ℕ :=
  consChunk 288 0x800000000000002935b94ab1800000000000003d14d9dbc27fffffffffffffbea2a19ac2 <|
  consChunk 288 0x7ffffffffffffff82bff26107ffffffffffffffc0c719edd7fffffffffffffeb9f5195e5 <|
  consChunk 288 0x80000000000000100f622ba27ffffffffffffff9ccebcb92800000000000000de750663f <|
  consChunk 288 0x7ffffffffffffffe06ef736b80000000000000078cb2c0c47ffffffffffffff2f7d4cca6 <|
  consChunk 288 0x7ffffffffffffffaafa957bb7ffffffffffffffeedde66da7ffffffffffffffe6b20c59f <|
  consChunk 288 0x7ffffffffffffffa3933aeea8000000000000007ddbd96f68000000000000002fe2581d6 <|
  consChunk 288 0x8000000000000003ede37a108000000000000008b2006b527ffffffffffffffa20649603 <|
  consChunk 288 0x7ffffffffffffffdf95c6b9a80000000000000043f20b0c37ffffffffffffff972938a0d <|
  consChunk 288 0x80000000028df9e1fe4aa8598000000002f521694336d8a47ffffffffffffffc8915f222 <|
  consChunk 288 0x800000000013b36b6beb6d6c8000000000495af99cd656e9800000000129df118e988983 <|
  consChunk 288 0x80000000000cc9d1e5c3c433800000000043bfa714acbfda80000000002cb3c4a52c18f9 <|
  consChunk 288 0x80000000000dff2da86a065a8000000000295f8c42a371db800000000047ebebe743a854 <|
  consChunk 288 0x800000000020da8524e3425580000000000432a490f36f1a800000000002fce0a2ec269f <|
  consChunk 288 0x80000000001687252cce5b7b80000000000543535a40b80d800000000010323a28204d4c <|
  consChunk 288 0x800000000019460c00d31537800000000015037ea51465078000000000138adf5a5b6b8a <|
  consChunk 288 0x80000000000808ccac23777c8000000000150d1a71db592e80000000000a7239f307fad1 <|
  consChunk 288 0x80000000000000001b2c402e800000000006300f681f43d08000000000076cb879fb97ce <|
  0x8000000000004988c13320c68000000000004a3071bdf49d800000000000000001b62b77

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `199` pass. -/
theorem node0199_first : firstCheck 199 node0199 = true := by
  cega

/-- The fields `13` to `24` of the node `199` pass. -/
theorem node0199_second : fieldsCheck 13 12 199 node0199 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

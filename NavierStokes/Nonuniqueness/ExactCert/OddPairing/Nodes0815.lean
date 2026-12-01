/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0803
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6520` to `6527` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6520` to `6527`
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

* `node6520` to `node6527`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6520_first`, `_second` to `node6527_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6520`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6520 : ℕ :=
  consChunk 288 0x7ffffffffffffff9c1ea34317ffffffffffffff4556106b5800000000000000213a2edae <|
  consChunk 288 0x7ffffffffffffffc9eb26ee480000000000000039a8863e7800000000000000543316a85 <|
  consChunk 288 0x800000000000000208e393507ffffffffffffffeec267de380000000000000021fa2f22d <|
  consChunk 288 0x7fffffffffffffff7dcd0bef8000000000000001398a27427ffffffffffffffea786c6f3 <|
  consChunk 288 0x8000000000000000d34e031b800000000000000095587b3b7fffffffffffffff41ad2d46 <|
  consChunk 288 0x80000000000000003bac60797fffffffffffffff65ead9f47fffffffffffffffe6a666ae <|
  consChunk 288 0x80000000000000001e35c5f07fffffffffffffff848619bb80000000000000006dd544db <|
  consChunk 288 0x80000000000000005bcd0e3580000000000000000fc0c8bd80000000000000006d972498 <|
  consChunk 288 0x800000000015a9add42e7fac8000000000014db4b24603c07ffffffffffffffffd35167e <|
  consChunk 288 0x800000000001f9cbf0d999778000000000041fcb2727a3a3800000000005984345bf5055 <|
  consChunk 288 0x8000000000002d1434c14049800000000000b0a547ab9337800000000001aa5f34f06c1e <|
  consChunk 288 0x800000000000370686a663a38000000000004756ff5ffbc08000000000009a5b99b54460 <|
  consChunk 288 0x8000000000000d18591e183280000000000015f3fbd488328000000000000a4402a01a5e <|
  consChunk 288 0x8000000000000e44a9cc9c9d800000000000005ab951ebea80000000000018f62b3c2470 <|
  consChunk 288 0x8000000000000893d77f10318000000000000704d8934508800000000000023176a1f540 <|
  consChunk 288 0x80000000000000281cd349f880000000000007331b99e5ca800000000000007f8698cfac <|
  consChunk 288 0x8000000000000000202a703c8000000000000001c2a82b1e80000000000004ca24301bd7 <|
  0x80000000000063bc8eb76bb880000000000011beda3999d1800000000000000028c3d9bc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6520` pass. -/
theorem node6520_first : firstCheck 6520 node6520 = true := by
  cega

/-- The fields `13` to `24` of the node `6520` pass. -/
theorem node6520_second : fieldsCheck 13 12 6520 node6520 = true := by
  cega

/-- The stored value of the node `6521`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6521 : ℕ :=
  consChunk 288 0x7ffffffffffffff9aa0c26ba7ffffffffffffff428fbe60080000000000000021cabde80 <|
  consChunk 288 0x7ffffffffffffffc919831b28000000000000003a869a6d38000000000000005576ce5a8 <|
  consChunk 288 0x800000000000000210d84f147ffffffffffffffee7e6318b800000000000000227df5415 <|
  consChunk 288 0x7fffffffffffffff7bbc0ab280000000000000013e5d81dc7ffffffffffffffea23b2130 <|
  consChunk 288 0x8000000000000000d6964a8780000000000000009788837d7fffffffffffffff3ebd91c1 <|
  consChunk 288 0x80000000000000003ca3c8c57fffffffffffffff639411c27fffffffffffffffe65a6930 <|
  consChunk 288 0x80000000000000001e9ac3327fffffffffffffff829563a580000000000000006f6ee4ae <|
  consChunk 288 0x80000000000000005d2f8a9f80000000000000000fec09e780000000000000006f3e4473 <|
  consChunk 288 0x800000000015fbee7dc134338000000000015399296d19f67ffffffffffffffffd38f1ab <|
  consChunk 288 0x800000000002018eeca35a0a8000000000042fc9bf2bbaf6800000000005adf2910c8a0f <|
  consChunk 288 0x8000000000002dc876833dac800000000000b3681cb73c72800000000001b0ede30102ec <|
  consChunk 288 0x80000000000037e64b8ccc6a800000000000487ae26d68028000000000009cc6a17f2132 <|
  consChunk 288 0x8000000000000d48f2c7beb6800000000000164fa125bcf88000000000000a6f8c58f8e1 <|
  consChunk 288 0x8000000000000e7d99a8a571800000000000005b90e8fa2e800000000000195cb09b0b40 <|
  consChunk 288 0x80000000000008b7ad787b40800000000000071ed0666bdf800000000000023babbbd194 <|
  consChunk 288 0x8000000000000028687d7f50800000000000074fb7af698f8000000000000080ed51bf53 <|
  consChunk 288 0x800000000000000020a9b7c88000000000000001bfdf983980000000000004dcc59f7172 <|
  0x800000000000641accf9a70c80000000000011e06f643df2800000000000000028c72b49

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6521` pass. -/
theorem node6521_first : firstCheck 6521 node6521 = true := by
  cega

/-- The fields `13` to `24` of the node `6521` pass. -/
theorem node6521_second : fieldsCheck 13 12 6521 node6521 = true := by
  cega

/-- The stored value of the node `6522`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6522 : ℕ :=
  consChunk 288 0x7ffffffffffffff991f50fe37ffffffffffffff3fc16121f800000000000000225beba95 <|
  consChunk 288 0x7ffffffffffffffc846433e58000000000000003b665be5480000000000000056bd816d7 <|
  consChunk 288 0x800000000000000218d8279f7ffffffffffffffee39cda428000000000000002302652ec <|
  consChunk 288 0x7fffffffffffffff79ab17f280000000000000014335e85b7ffffffffffffffe9cebc88a <|
  consChunk 288 0x8000000000000000d9e188c5800000000000000099c078467fffffffffffffff3bce0774 <|
  consChunk 288 0x80000000000000003d97f0c87fffffffffffffff6139ee297fffffffffffffffe60989b9 <|
  consChunk 288 0x80000000000000001f049cea7fffffffffffffff80a3af0f8000000000000000710e4b28 <|
  consChunk 288 0x80000000000000005e9554a48000000000000000101b5898800000000000000070e7ddd1 <|
  consChunk 288 0x8000000000164ef363432c4a800000000001597d5561211d7ffffffffffffffffd3a0eef <|
  consChunk 288 0x800000000002095766e05b4d8000000000043fde541f707e800000000005c3c167a7f23e <|
  consChunk 288 0x8000000000002e7d54449b2c800000000000b629f9479115800000000001b780c1050dcb <|
  consChunk 288 0x80000000000038c52e45a0d3800000000000499d335cd7828000000000009f30ccff290f <|
  consChunk 288 0x8000000000000d7a41bc59bf80000000000016aa68ef0e8b8000000000000a9aa0b5616b <|
  consChunk 288 0x8000000000000eb681d067f0800000000000005c8685a0b080000000000019c2af4ea733 <|
  consChunk 288 0x80000000000008db3bf0d0a280000000000007392a194e3a80000000000002459871cf49 <|
  consChunk 288 0x8000000000000028c550b426800000000000076c54db034a800000000000008275481036 <|
  consChunk 288 0x8000000000000000212adef58000000000000001bf9682fa80000000000004ef80efc578 <|
  0x80000000000064793b3cc1b1800000000000120234e73a6a800000000000000028ca91d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6522` pass. -/
theorem node6522_first : firstCheck 6522 node6522 = true := by
  cega

/-- The fields `13` to `24` of the node `6522` pass. -/
theorem node6522_second : fieldsCheck 13 12 6522 node6522 = true := by
  cega

/-- The stored value of the node `6523`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6523 : ℕ :=
  consChunk 288 0x7ffffffffffffff979b77c527ffffffffffffff3cec1a38980000000000000022ec96a3e <|
  consChunk 288 0x7ffffffffffffffc772572ca8000000000000003c46cd901800000000000000580622bf0 <|
  consChunk 288 0x800000000000000220d679bf7ffffffffffffffedf4f20df8000000000000002386a7642 <|
  consChunk 288 0x7fffffffffffffff779fe16b8000000000000001480a4b1d7ffffffffffffffe97a3f5cf <|
  consChunk 288 0x8000000000000000dd29210780000000000000009c00c6ad7fffffffffffffff38e65b51 <|
  consChunk 288 0x80000000000000003e83c42e7fffffffffffffff5ee005e87fffffffffffffffe5b0abc5 <|
  consChunk 288 0x80000000000000001f7616f97fffffffffffffff7eb584a8800000000000000072b3d0b7 <|
  consChunk 288 0x80000000000000005ffd50af8000000000000000105179ba80000000000000007291844e <|
  consChunk 288 0x800000000016a2790bc037c88000000000015f5277187bb97ffffffffffffffffd36281a <|
  consChunk 288 0x8000000000021114125b32408000000000044fee35811ccb800000000005d98d436f05b5 <|
  consChunk 288 0x8000000000002f314f866913800000000000b8e231411b75800000000001be08d09002e9 <|
  consChunk 288 0x800000000000399ff44622318000000000004ab95f15ddf3800000000000a1928ae70bb0 <|
  consChunk 288 0x8000000000000dac55377ac180000000000017028e9a8e668000000000000ac461a71fac <|
  consChunk 288 0x8000000000000eeeba1fcc95800000000000005dafe632868000000000001a2692c28a2b <|
  consChunk 288 0x80000000000008fde0d3417a8000000000000753ee9a5939800000000000024edef2e6fc <|
  consChunk 288 0x80000000000000293fe9c1358000000000000788a22efe44800000000000008434c4611f <|
  consChunk 288 0x800000000000000021adeccd8000000000000001c3729daa80000000000005023758e21b <|
  0x80000000000064d7f567505a800000000000122435d23c66800000000000000028cdf522

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6523` pass. -/
theorem node6523_first : firstCheck 6523 node6523 = true := by
  cega

/-- The fields `13` to `24` of the node `6523` pass. -/
theorem node6523_second : fieldsCheck 13 12 6523 node6523 = true := by
  cega

/-- The stored value of the node `6524`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6524 : ℕ :=
  consChunk 288 0x7ffffffffffffff9615cc82a7ffffffffffffff3a10751ce800000000000000237c29fa7 <|
  consChunk 288 0x7ffffffffffffffc69e3a3cd8000000000000003d276d16d800000000000000595029bc0 <|
  consChunk 288 0x800000000000000228ccb2897ffffffffffffffedaff693a800000000000000240a4b692 <|
  consChunk 288 0x7fffffffffffffff759d611b80000000000000014cd5eba97ffffffffffffffe92698cac <|
  consChunk 288 0x8000000000000000e0699ce780000000000000009e49b7d87fffffffffffffff360aab71 <|
  consChunk 288 0x80000000000000003f648f117fffffffffffffff5c8836b37fffffffffffffffe54e237f <|
  consChunk 288 0x80000000000000001ff0b0367fffffffffffffff7ccd452e8000000000000000745fb033 <|
  consChunk 288 0x80000000000000006166f2778000000000000000108fea0b80000000000000007439f519 <|
  consChunk 288 0x800000000016f65bb26f014780000000000165119a8ccbd37ffffffffffffffffd2c03af <|
  consChunk 288 0x80000000000218bb837100ca8000000000045feaf2fb4608800000000005ef438132c106 <|
  consChunk 288 0x8000000000002fe39b525fe9800000000000bb8c01f7b832800000000001c47debe28c80 <|
  consChunk 288 0x8000000000003a74d906007f8000000000004bcce25be083800000000000a3e7b8e08de1 <|
  consChunk 288 0x8000000000000ddf3668d5ae80000000000017571827dbeb8000000000000aec55f14b01 <|
  consChunk 288 0x8000000000000f25e6640697800000000000005f18e3aae38000000000001a877de112b2 <|
  consChunk 288 0x800000000000091f43891ef9800000000000076f2319a9bb80000000000002574ad459c9 <|
  consChunk 288 0x8000000000000029df175a4980000000000007a472feea81800000000000008637cc51c2 <|
  consChunk 288 0x80000000000000002232e8788000000000000001cc52836c8000000000000514d82329a6 <|
  0x80000000000065371a26eb0480000000000012467eb0a32d800000000000000028d13a2b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6524` pass. -/
theorem node6524_first : firstCheck 6524 node6524 = true := by
  cega

/-- The fields `13` to `24` of the node `6524` pass. -/
theorem node6524_second : fieldsCheck 13 12 6524 node6524 = true := by
  cega

/-- The stored value of the node `6525`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6525 : ℕ :=
  consChunk 288 0x7ffffffffffffff948e2b45f7ffffffffffffff372e3f67d800000000000000240ac1cb1 <|
  consChunk 288 0x7ffffffffffffffc5c9d47068000000000000003e08536638000000000000005a9bb5794 <|
  consChunk 288 0x800000000000000230bbeb597ffffffffffffffed6ad37d8800000000000000248d633fa <|
  consChunk 288 0x7fffffffffffffff73a3267f8000000000000001519983837ffffffffffffffe8d3bb008 <|
  consChunk 288 0x8000000000000000e3a383318000000000000000a09b65e17fffffffffffffff333a6b2e <|
  consChunk 288 0x8000000000000000403aa0c57fffffffffffffff5a3230317fffffffffffffffe4e21861 <|
  consChunk 288 0x800000000000000020744acc7fffffffffffffff7aea96ac80000000000000007611fd72 <|
  consChunk 288 0x800000000000000062d26172800000000000000010d68632800000000000000075e1661d <|
  consChunk 288 0x8000000000174aa077eeaf608000000000016abd6a4f44847ffffffffffffffffd1bbdc2 <|
  consChunk 288 0x800000000002204e817995938000000000046fd5ef9b468380000000000604e6013871a0 <|
  consChunk 288 0x80000000000030944edd492b800000000000be27bcf0cdc8800000000001cae0c6a345de <|
  consChunk 288 0x8000000000003b43fcddd1548000000000004cd7e7b80394800000000000a630a6ecc16f <|
  consChunk 288 0x8000000000000e12e6db906a80000000000017a813b0d5f08000000000000b12872f471c <|
  consChunk 288 0x8000000000000f5c0d0c3d138000000000000060c1079f438000000000001ae5815e6a17 <|
  consChunk 288 0x800000000000093f6ad6eef6800000000000078ac82888e7800000000000025ede516a03 <|
  consChunk 288 0x800000000000002aa286cd6980000000000007bfc9edb13680000000000000887d9a2c20 <|
  consChunk 288 0x800000000000000022b9d9388000000000000001da4564d2800000000000052764e734c6 <|
  0x800000000000659689ea03ac800000000000126903daf42a800000000000000028d47c7a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6525` pass. -/
theorem node6525_first : firstCheck 6525 node6525 = true := by
  cega

/-- The fields `13` to `24` of the node `6525` pass. -/
theorem node6525_second : fieldsCheck 13 12 6525 node6525 = true := by
  cega

/-- The stored value of the node `6526`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6526 : ℕ :=
  consChunk 288 0x7ffffffffffffff9303b7efb7ffffffffffffff34448a0958000000000000002499293a0 <|
  consChunk 288 0x7ffffffffffffffc4f47b7e78000000000000003eea339808000000000000005be98b870 <|
  consChunk 288 0x800000000000000238acdca07ffffffffffffffed25536c1800000000000000251082908 <|
  consChunk 288 0x7fffffffffffffff71ad5d2f8000000000000001565b3bfc7ffffffffffffffe8812cc9d <|
  consChunk 288 0x8000000000000000e6db51af8000000000000000a2f5baef7fffffffffffffff307069e8 <|
  consChunk 288 0x8000000000000000410947a67fffffffffffffff57db77d37fffffffffffffffe46e829a <|
  consChunk 288 0x800000000000000020ff2df97fffffffffffffff790a68f2800000000000000077caa443 <|
  consChunk 288 0x800000000000000064407662800000000000000011238cf580000000000000007789838c <|
  consChunk 288 0x8000000000179f75b3bd62de8000000000017061e51cc25d7ffffffffffffffffd06c6d9 <|
  consChunk 288 0x80000000000227d81c0ab3d88000000000047fc080bb18d08000000000061a8b4ebf4d81 <|
  consChunk 288 0x800000000000314466111ede800000000000c0bad3a74998800000000001d13afd8f3876 <|
  consChunk 288 0x8000000000003c0f68316a7f8000000000004ddd4ccf752b800000000000a8721f3b808d <|
  consChunk 288 0x8000000000000e47608b0c3480000000000017f699b6bc3e8000000000000b37826c7075 <|
  consChunk 288 0x8000000000000f9198244e9080000000000000629b6e52df8000000000001b419d11388a <|
  consChunk 288 0x800000000000095ebd64635d80000000000007a6d9e102fa8000000000000265d2cc1de0 <|
  consChunk 288 0x800000000000002b82b1813e80000000000007dad99d05de800000000000008af88fb806 <|
  consChunk 288 0x80000000000000002342c66c8000000000000001ec7d5c498000000000000539f1d8f041 <|
  0x80000000000065f623c663e2800000000000128bb82477ba800000000000000028d7d9fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6526` pass. -/
theorem node6526_first : firstCheck 6526 node6526 = true := by
  cega

/-- The fields `13` to `24` of the node `6526` pass. -/
theorem node6526_second : fieldsCheck 13 12 6526 node6526 = true := by
  cega

/-- The stored value of the node `6527`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6527 : ℕ :=
  consChunk 288 0x7ffffffffffffff91750825a7ffffffffffffff3151d3def8000000000000002528b2067 <|
  consChunk 288 0x7ffffffffffffffc41d13ff68000000000000003fce3800a8000000000000005d3af237d <|
  consChunk 288 0x800000000000000240ae24327ffffffffffffffecdf1daa88000000000000002594a15ea <|
  consChunk 288 0x7fffffffffffffff6fb5922180000000000000015b2574567ffffffffffffffe82e21cfb <|
  consChunk 288 0x8000000000000000ea1897fb8000000000000000a5587ae57fffffffffffffff2da3debd <|
  consChunk 288 0x800000000000000041d624647fffffffffffffff557fe6567fffffffffffffffe3f6c25b <|
  consChunk 288 0x8000000000000000218e62107fffffffffffffff77279294800000000000000079897044 <|
  consChunk 288 0x800000000000000065b291e580000000000000001173fc53800000000000000079351b49 <|
  consChunk 288 0x800000000017f52a2326d6f58000000000017611ee9a88797ffffffffffffffffcef980a <|
  consChunk 288 0x8000000000022f6b701438018000000000048fc87b75c900800000000006305a277cb893 <|
  consChunk 288 0x80000000000031f58ebbc27b800000000000c34eba1444b7800000000001d79d2526652f <|
  consChunk 288 0x8000000000003cda9fb55f5c8000000000004ee20a1beddd800000000000aab46a8eda86 <|
  consChunk 288 0x8000000000000e7c97974b92800000000000184492441d6d8000000000000b5c3a6c3a17 <|
  consChunk 288 0x8000000000000fc73fb755148000000000000064910e1fad8000000000001b9d8acc9ac5 <|
  consChunk 288 0x800000000000097dec45329280000000000007c350facf6f800000000000026c8c2dd76b <|
  consChunk 288 0x800000000000002c721cf22f80000000000007f5fa6faf91800000000000008d90bb0790 <|
  consChunk 288 0x800000000000000023cdb7898000000000000002014567df800000000000054ca1d4cb3b <|
  0x8000000000006655ddd7f16b80000000000012ae9802c3f8800000000000000028db5af9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6527` pass. -/
theorem node6527_first : firstCheck 6527 node6527 = true := by
  cega

/-- The fields `13` to `24` of the node `6527` pass. -/
theorem node6527_second : fieldsCheck 13 12 6527 node6527 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

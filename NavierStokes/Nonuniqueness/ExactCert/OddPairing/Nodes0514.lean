/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0502
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4112` to `4119` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4112` to `4119`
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

* `node4112` to `node4119`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4112_first`, `_second` to `node4119_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4112`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4112 : ℕ :=
  consChunk 288 0x7ffffffffffffda34c2663eb7ffffffffffffd6e52e14baa8000000000000281ff2831f7 <|
  consChunk 288 0x7ffffffffffffe9bc6e06c7c80000000000001a1f9a1cd2980000000000001f054e25dd9 <|
  consChunk 288 0x80000000000000e8f970e4257fffffffffffffa0bdd9a9ff80000000000001198297b37a <|
  consChunk 288 0x7fffffffffffffb565569f118000000000000082c01eacdc7fffffffffffff4afa1965a7 <|
  consChunk 288 0x8000000000000054cddd61f4800000000000002a6adc4f347fffffffffffff9e722160a4 <|
  consChunk 288 0x800000000000002187f0f7037fffffffffffffb89b2e39ca7ffffffffffffffce7aaf476 <|
  consChunk 288 0x800000000000000af4cabef17fffffffffffffceaf8b700c800000000000002ee28a92ec <|
  consChunk 288 0x8000000000000027c64b047e8000000000000007b1f705f78000000000000033ee9d88bc <|
  consChunk 288 0x8000000318c3c6cd4e56ea0780000002f196499af5aeab637ffffffffffffff970ae62ba <|
  consChunk 288 0x8000000146507c0ee7bcf9bf80000001c8587b74e6c7d1d380000002a0c8c4033c88401e <|
  consChunk 288 0x800000001176fee8d6d3699a800000009791c7511fb1c90f80000000ef7795df0e528bbe <|
  consChunk 288 0x8000000022c33e622d61a18c80000000413357c712e06fbb8000000069a5ed4e8c3797ad <|
  consChunk 288 0x80000000033ad8f8b100499880000000140fc4dc957b3cc7800000000b9c501993eae8f7 <|
  consChunk 288 0x800000000a34ec8cb74fd3aa80000000003b6164b9cd8b64800000000f3d36695c9c87a7 <|
  consChunk 288 0x8000000005a4d077a047c1c8800000000410b02425da6941800000000316fd80e3b7995f <|
  consChunk 288 0x8000000000562de20499e93b8000000005b334f082b8af59800000000062a4b000a870f1 <|
  consChunk 288 0x80000000000000000a31d0fe800000000044ae04a1001f95800000000363524de99e9374 <|
  0x8000000000040181890faf4c8000000000040116151a5191800000000000000000f670c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4112` pass. -/
theorem node4112_first : firstCheck 4112 node4112 = true := by
  cega

/-- The fields `13` to `24` of the node `4112` pass. -/
theorem node4112_second : fieldsCheck 13 12 4112 node4112 = true := by
  cega

/-- The stored value of the node `4113`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4113 : ℕ :=
  consChunk 288 0x7ffffffffffffd9b469d8b497ffffffffffffd656168806e800000000000028ad6a4f874 <|
  consChunk 288 0x7ffffffffffffe97a6e9994380000000000001a716f45d2880000000000001f6aed08898 <|
  consChunk 288 0x80000000000000eb44acc18d7fffffffffffff9fbede2054800000000000011c8bc6d958 <|
  consChunk 288 0x7fffffffffffffb4e0b8338a8000000000000083ca431f927fffffffffffff4961e414d3 <|
  consChunk 288 0x8000000000000055684beb62800000000000002b2b0cccc07fffffffffffff9dc82adb93 <|
  consChunk 288 0x80000000000000218941dfbf7fffffffffffffb7e2f0b37d7ffffffffffffffc86d79e55 <|
  consChunk 288 0x800000000000000b512cb6cd7fffffffffffffce611da433800000000000002f947ce594 <|
  consChunk 288 0x800000000000002831b191078000000000000007f8833d1f8000000000000034717257da <|
  consChunk 288 0x8000000324dcff6cb92931ef80000002fd4a5b063614b0387ffffffffffffff93f776633 <|
  consChunk 288 0x800000014a9c98eecc4c33dc80000001cebf2365dddbfbf180000002aab514cc63985299 <|
  consChunk 288 0x8000000011a5e25ca1a0357d80000000993b9febd456f19b80000000f261ac49115d99bf <|
  consChunk 288 0x8000000022ffead9067964138000000041ba009ab091b99d800000006aa90e2405e7a5fe <|
  consChunk 288 0x80000000034dcdbc094e872f80000000142a53be6a349ca9800000000bac9353bce96bcc <|
  consChunk 288 0x800000000a4e66e73321962980000000003cfad65f15fd11800000000f529c2ba9184ce0 <|
  consChunk 288 0x8000000005aa8fe7a8b358c0800000000423ea29f1a6e9b98000000003158860dce1bba6 <|
  consChunk 288 0x800000000058941ad01a10e38000000005c09d880ac0dd9280000000006629b9f2bed82c <|
  consChunk 288 0x80000000000000000a5e6a7280000000004653b3b0e4c2aa80000000036c211b2c2532b8 <|
  0x8000000000040af66755a98b8000000000040a8a50e5dd6f800000000000000000f92c05

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4113` pass. -/
theorem node4113_first : firstCheck 4113 node4113 = true := by
  cega

/-- The fields `13` to `24` of the node `4113` pass. -/
theorem node4113_second : fieldsCheck 13 12 4113 node4113 = true := by
  cega

/-- The stored value of the node `4114`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4114 : ℕ :=
  consChunk 288 0x7ffffffffffffd9351a566737ffffffffffffd5c7fc4427980000000000002939fd246be <|
  consChunk 288 0x7ffffffffffffe93963732b080000000000001ac24c1d99d80000000000001fcf8e47f2f <|
  consChunk 288 0x80000000000000ed82dd89487fffffffffffff9ec4d12f9a800000000000011f8715c064 <|
  consChunk 288 0x7fffffffffffffb4616b03948000000000000084cbc8750b7fffffffffffff47d4f82c10 <|
  consChunk 288 0x8000000000000055fd7b2801800000000000002beb6734a87fffffffffffff9d24e4f7f3 <|
  consChunk 288 0x800000000000002187c4178a7fffffffffffffb72db9921f7ffffffffffffffc24549047 <|
  consChunk 288 0x800000000000000bad7cc7707fffffffffffffce15242812800000000000003045373a22 <|
  consChunk 288 0x80000000000000289ba579af80000000000000083e8e0bfa8000000000000034f2584f32 <|
  consChunk 288 0x8000000330f22197815e61168000000308fcb0cfa62fac197ffffffffffffff90f0ffc25 <|
  consChunk 288 0x800000014ee04ae2a0b7d6bd80000001d51db9ec6e2fd75480000002b49a5bae36f4ae49 <|
  consChunk 288 0x8000000011d3ef614f6a76c2800000009adec39da871368580000000f543798099e024f0 <|
  consChunk 288 0x80000000233a30851bf7a72080000000423c88717178af2c800000006ba676ce6337679c <|
  consChunk 288 0x800000000360f44704b38bdf80000000144363f835a09c10800000000bbbf66a3cd3f869 <|
  consChunk 288 0x800000000a6773139c66608180000000003ea80c60e37395800000000f66f52f5dbe1086 <|
  consChunk 288 0x8000000005afef946f6030698000000004372f35e619731b800000000313cda04a8ee8e9 <|
  consChunk 288 0x80000000005b039dd61bcda88000000005cdc52bc85288d9800000000069bf5900a7ec65 <|
  consChunk 288 0x80000000000000000a8b2801800000000047fd507a621aec800000000374c69b392f4ae2 <|
  0x800000000004145e47f00fc180000000000413f191d8702e800000000000000000fbe79e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4114` pass. -/
theorem node4114_first : firstCheck 4114 node4114 = true := by
  cega

/-- The fields `13` to `24` of the node `4114` pass. -/
theorem node4114_second : fieldsCheck 13 12 4114 node4114 = true := by
  cega

/-- The stored value of the node `4115`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4115 : ℕ :=
  consChunk 288 0x7ffffffffffffd8b6df4bc427ffffffffffffd53aeb8066b800000000000029c59f35a46 <|
  consChunk 288 0x7ffffffffffffe8f9533f66d80000000000001b1228a2523800000000000020332863a8f <|
  consChunk 288 0x80000000000000efb3ca06237fffffffffffff9dcfccbda780000000000001227434fc58 <|
  consChunk 288 0x7fffffffffffffb3e77289538000000000000085c49fe06e7fffffffffffff465377aed7 <|
  consChunk 288 0x80000000000000568d70fe22800000000000002cabd744867fffffffffffff9c884e102c <|
  consChunk 288 0x800000000000002183903e357fffffffffffffb67b8e8d8c7ffffffffffffffbc039638f <|
  consChunk 288 0x800000000000000c099ca8ad7fffffffffffffcdcb8e7bd78000000000000030f4a07b52 <|
  consChunk 288 0x80000000000000290420353b800000000000000883f9e2178000000000000035714dcff2 <|
  consChunk 288 0x800000033d03161f175352cb8000000314ad364b4b4baf0e7ffffffffffffff8df8fab54 <|
  consChunk 288 0x80000001531b8de0978fb78180000001db74330abca4283c80000002be788431463a9b69 <|
  consChunk 288 0x8000000012012799399378ee800000009c7b3cacb22ff63e80000000f81d0180ec86746e <|
  consChunk 288 0x8000000023721d15c78b1c118000000042bb00c579460a14800000006c9e375122f1d779 <|
  consChunk 288 0x8000000003744bb9968d309380000000145b016a26ba5173800000000bca7f678b385f95 <|
  consChunk 288 0x800000000a80145aadbea1f480000000004069b288dda1c9800000000f7a4af8243599b6 <|
  consChunk 288 0x8000000005b4f4c0fd22c14f80000000044a7d9b7c83e3a9800000000311d1fcc09f5406 <|
  consChunk 288 0x80000000005d7bf96a1cb93a8000000005daadf7b15b850280000000006d64f3e5964a1b <|
  consChunk 288 0x80000000000000000ab8080a800000000049aa6aaa1ba88b80000000037d4359efe98c7b <|
  0x8000000000041dba561c2d7d8000000000041d4d03301c20800000000000000000fea385

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4115` pass. -/
theorem node4115_first : firstCheck 4115 node4115 = true := by
  cega

/-- The fields `13` to `24` of the node `4115` pass. -/
theorem node4115_second : fieldsCheck 13 12 4115 node4115 = true := by
  cega

/-- The stored value of the node `4116`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4116 : ℕ :=
  consChunk 288 0x7ffffffffffffd839c6017d77ffffffffffffd4aef2691af80000000000002a5042d4061 <|
  consChunk 288 0x7ffffffffffffe8ba45eb28180000000000001b60fb6b4e880000000000002095b0441e8 <|
  consChunk 288 0x80000000000000f1d72a36cb7fffffffffffff9cdff07fc3800000000000012552c45dcf <|
  consChunk 288 0x7fffffffffffffb372d8190e8000000000000086b4b103357fffffffffffff44dd90fde6 <|
  consChunk 288 0x8000000000000057182c4695800000000000002d6c4770b97fffffffffffff9bf26c7624 <|
  consChunk 288 0x80000000000000217cba43737fffffffffffffb5cc7a47cf7ffffffffffffffb5a9bc23b <|
  consChunk 288 0x800000000000000c656ff6737fffffffffffffcd84516c0a8000000000000031a29e30f1 <|
  consChunk 288 0x80000000000000296b183d358000000000000008c8ab8dc18000000000000035ee4d188b <|
  consChunk 288 0x80000003490ffc53c1171beb80000003205c08aeb67b5ee07ffffffffffffff8b10bcb9b <|
  consChunk 288 0x80000001574e7a93b1296c4680000001e1c2a72cde3995de80000002c84fab202b7d9314 <|
  consChunk 288 0x80000000122d8eaf06583d4f800000009e112625d4ce145280000000faee5fc103f047f6 <|
  consChunk 288 0x8000000023a7c3aaa981aca78000000043358462931a2ad1800000006d906d015177eee1 <|
  consChunk 288 0x800000000387d3503220d8ab8000000014713b65e773863b800000000bd8364e4838ada1 <|
  consChunk 288 0x800000000a984f4dcaf4178580000000004240731a254b67800000000f8ca987ac752824 <|
  consChunk 288 0x8000000005b9a58597c2734380000000045dd3d6d4213b2080000000030f9ac8e3b5ffbe <|
  consChunk 288 0x80000000005ffc71d2d4820b8000000005e75ab4909ed95a80000000007119b80e3755cb <|
  consChunk 288 0x80000000000000000ae508f080000000004b5a4e0885de6a800000000385983fdabf76e5 <|
  0x800000000004270c1a3d58be800000000004269e2d511a84800000000000000001015fb5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4116` pass. -/
theorem node4116_first : firstCheck 4116 node4116 = true := by
  cega

/-- The fields `13` to `24` of the node `4116` pass. -/
theorem node4116_second : fieldsCheck 13 12 4116 node4116 = true := by
  cega

/-- The stored value of the node `4117`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4117 : ℕ :=
  consChunk 288 0x7ffffffffffffd7bddd0d9087ffffffffffffd424208859980000000000002ad9d9001ed <|
  consChunk 288 0x7ffffffffffffe87c4445eb880000000000001baeba13282800000000000020f719b3daf <|
  consChunk 288 0x80000000000000f3ecab9eef7fffffffffffff9bf560471580000000000001282257daf4 <|
  consChunk 288 0x7fffffffffffffb303a938a880000000000000879bdcacfa7fffffffffffff43737b4109 <|
  consChunk 288 0x80000000000000579da6c258800000000000002e2ca171fe7fffffffffffff9b634c3650 <|
  consChunk 288 0x800000000000002173527fe67fffffffffffffb5208ad6fe7ffffffffffffffaf38fc097 <|
  consChunk 288 0x800000000000000cc0dc07aa7fffffffffffffcd3f65bf9280000000000000324f1524c8 <|
  consChunk 288 0x8000000000000029d081ed6080000000000000090c8a008b8000000000000036694d6bcd <|
  consChunk 288 0x80000003551907ad9027be38800000032c0957a0728adbd37ffffffffffffff88397b411 <|
  consChunk 288 0x800000015b79343e6e98e3d480000001e8093c2a02ccdd7980000002d21fff71e3000395 <|
  consChunk 288 0x800000001259290da77b5adf800000009fa0a14a3406c3e080000000fdb7b866da769808 <|
  consChunk 288 0x8000000023db3946255de70c8000000043ac316dbf9a3928800000006e7d3a175b040808 <|
  consChunk 288 0x80000000039b8a5827d4652180000000148622569701e6ea800000000be523c83f997bb1 <|
  consChunk 288 0x800000000ab028f66a4dc4bf8000000000442ce5dce1c7d8800000000f9e1da2eff09954 <|
  consChunk 288 0x8000000005be082103538020800000000471307cb456e02980000000030d2d5d863ab253 <|
  consChunk 288 0x800000000062841669e45f558000000005f3ce660d2b4dac800000000074dca953da0d85 <|
  consChunk 288 0x80000000000000000b12291a80000000004d0c18daf2746380000000038dc65b9045baea <|
  0x8000000000043055259e9cc88000000000042fe6a1875d8f800000000000000001041c2a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4117` pass. -/
theorem node4117_first : firstCheck 4117 node4117 = true := by
  cega

/-- The fields `13` to `24` of the node `4117` pass. -/
theorem node4117_second : fieldsCheck 13 12 4117 node4117 = true := by
  cega

/-- The stored value of the node `4118`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4118 : ℕ :=
  consChunk 288 0x7ffffffffffffd743336f2537ffffffffffffd39a85d602180000000000002b625251d21 <|
  consChunk 288 0x7ffffffffffffe83f576698880000000000001bfb59e44b2800000000000021575822a09 <|
  consChunk 288 0x80000000000000f5f3f88e577fffffffffffff9b10412913800000000000012ae27fba25 <|
  consChunk 288 0x7fffffffffffffb299f4b87580000000000000887a019c357fffffffffffff42157045f4 <|
  consChunk 288 0x80000000000000581dd88660800000000000002eeccef4867fffffffffffff9adafb2b04 <|
  consChunk 288 0x80000000000000216767cd347fffffffffffffb477cf60f97ffffffffffffffa8b28b5de <|
  consChunk 288 0x800000000000000d1bc75d537fffffffffffffccfcc5e1cd8000000000000032f9ea3597 <|
  consChunk 288 0x800000000000002a3450d92480000000000000094f7da4118000000000000036e244ec62 <|
  consChunk 288 0x80000003611e5900ffec2f868000000337b541ae69b50f1e7ffffffffffffff857454513 <|
  consChunk 288 0x800000015f9bd46b236ed42b80000001ee480b68501838d280000002dbe99f3d3603292d <|
  consChunk 288 0x800000001283fa740581a45a80000000a129c9cbc5a9e13080000001007927bdb385dd04 <|
  consChunk 288 0x80000000240c90f0c610f12c80000000441f22d8216afc15800000006f64bc5c00e3957a <|
  consChunk 288 0x8000000003af701df50794c1800000001499c53fc85c6725800000000bf14fbb781be2d0 <|
  consChunk 288 0x800000000ac7a5f144bb63f58000000000462f83bfe06a19800000000faeb2fcf2f1dcd4 <|
  consChunk 288 0x8000000005c2224a3729716b80000000048492239e8e423480000000030a8e912a79a882 <|
  consChunk 288 0x80000000006511e37f9bccf58000000006000bcf920999b9800000000078acbb8b1442a0 <|
  consChunk 288 0x80000000000000000b3f66f080000000004ebedcb5d2ac4e800000000395cea4c6d73944 <|
  0x8000000000043996aa3409f7800000000004392791c7c60980000000000000000106d8dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4118` pass. -/
theorem node4118_first : firstCheck 4118 node4118 = true := by
  cega

/-- The fields `13` to `24` of the node `4118` pass. -/
theorem node4118_second : fieldsCheck 13 12 4118 node4118 = true := by
  cega

/-- The stored value of the node `4119`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4119 : ℕ :=
  consChunk 288 0x7ffffffffffffd6c9d7867e87ffffffffffffd31231a2ebb80000000000002be9a002da4 <|
  consChunk 288 0x7ffffffffffffe80387f500480000000000001c46d0a2ba4800000000000021b65f8870b <|
  consChunk 288 0x80000000000000f7ecc0cb6a7fffffffffffff9a30b62110800000000000012d92d23b77 <|
  consChunk 288 0x7fffffffffffffb235c72f3280000000000000894f0237bd7fffffffffffff40c3a527d5 <|
  consChunk 288 0x800000000000005898bc1dc2800000000000002facba432b7fffffffffffff9a59843b4b <|
  consChunk 288 0x8000000000000021590a25f97fffffffffffffb3d2554f0a7ffffffffffffffa217a63a5 <|
  consChunk 288 0x800000000000000d7618cc187fffffffffffffccbc6b0d858000000000000033a3032b53 <|
  consChunk 288 0x800000000000002a96794bca8000000000000009916f67708000000000000037592ac38c <|
  consChunk 288 0x800000036d1fdbc9834d171380000003435fb47e09519d747ffffffffffffff82c25ad6d <|
  consChunk 288 0x8000000163b658e2717397fb80000001f47f0ad4b055d4d080000002e5ac786c5a94c305 <|
  consChunk 288 0x8000000012ae04b487de442580000000a2acab6fcfd267c9800000010332b393474b301e <|
  consChunk 288 0x80000000243bd867267eb96580000000448e6aae62ec8b6180000000704704fdce01cc07 <|
  consChunk 288 0x8000000003c383d96a67c8b48000000014ac2fa0a25a988a800000000bfcc01531a43199 <|
  consChunk 288 0x800000000adec9a7946c3cad80000000004848a1d77d5eff800000000fbe72ae46dbaa52 <|
  consChunk 288 0x8000000005c5f8a8a38d3c35800000000497f74b07c9ba93800000000307c253ec089a15 <|
  consChunk 288 0x800000000067a4e96590db0f80000000060c150af3c6d76980000000007c88f0416f1ad2 <|
  consChunk 288 0x80000000000000000b6cc0d880000000005071c2500028d180000000039db1c65d175b2b <|
  0x80000000000442d1335e39998000000000044261897391838000000000000000010995ca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4119` pass. -/
theorem node4119_first : firstCheck 4119 node4119 = true := by
  cega

/-- The fields `13` to `24` of the node `4119` pass. -/
theorem node4119_second : fieldsCheck 13 12 4119 node4119 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

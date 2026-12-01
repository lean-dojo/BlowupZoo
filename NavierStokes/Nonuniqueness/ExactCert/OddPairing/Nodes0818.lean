/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0806
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6544` to `6551` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6544` to `6551`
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

* `node6544` to `node6551`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6544_first`, `_second` to `node6551_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6544`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6544 : ℕ :=
  consChunk 288 0x7ffffffffffffff73130ac887fffffffffffffef829a63c88000000000000003087b6c45 <|
  consChunk 288 0x7ffffffffffffffb38bb20d4800000000000000514ff70048000000000000007701651fb <|
  consChunk 288 0x8000000000000002dfc4ef6d7ffffffffffffffe7749f0908000000000000002fd2f2fce <|
  consChunk 288 0x7fffffffffffffff476dcd738000000000000001baf700ef7ffffffffffffffe1aa9f99a <|
  consChunk 288 0x80000000000000012b316c068000000000000000d30752c07ffffffffffffffef4db401a <|
  consChunk 288 0x80000000000000005329bd077fffffffffffffff26c22cc17fffffffffffffffdc492dc0 <|
  consChunk 288 0x80000000000000002b3be9027fffffffffffffff50ef0da980000000000000009ae79a30 <|
  consChunk 288 0x800000000000000081fe35688000000000000000165bad2080000000000000009a3ab6c3 <|
  consChunk 288 0x80000000001e7ba02bc6aebe800000000001eba3d2a4e1b47ffffffffffffffffc26ebeb <|
  consChunk 288 0x800000000002c78d4d042e29800000000005cdddc05a4f62800000000007e043da00c9e5 <|
  consChunk 288 0x8000000000003fe278238d5b800000000000f8263d89bbc9800000000002580762a9ea87 <|
  consChunk 288 0x8000000000004d5c86850472800000000000643939c64dbd800000000000d90910a108e3 <|
  consChunk 288 0x8000000000001272ea8349678000000000001ecd9da0862b8000000000000e7696497055 <|
  consChunk 288 0x800000000000140eb6f62f2f800000000000008146aaae6c80000000000023235b134edc <|
  consChunk 288 0x8000000000000c15a4a34caf80000000000009e14a37baa880000000000003122c1e7a56 <|
  consChunk 288 0x800000000000003921ac3ffb8000000000000a1e0652b38a80000000000000b64f81b7be <|
  consChunk 288 0x80000000000000002e5a74338000000000000002d648436c80000000000006bfa3292696 <|
  0x8000000000006cd6c15666fa80000000000015218ca0e6148000000000000000291d51b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6544` pass. -/
theorem node6544_first : firstCheck 6544 node6544 = true := by
  cega

/-- The fields `13` to `24` of the node `6544` pass. -/
theorem node6544_second : fieldsCheck 13 12 6544 node6544 = true := by
  cega

/-- The stored value of the node `6545`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6545 : ℕ :=
  consChunk 288 0x7ffffffffffffff710bb57d47fffffffffffffef45bf621c800000000000000314f57328 <|
  consChunk 288 0x7ffffffffffffffb26ebd8d4800000000000000527c9093480000000000000078bad65c7 <|
  consChunk 288 0x8000000000000002ea84221c7ffffffffffffffe7172f6ab8000000000000003083cfe8a <|
  consChunk 288 0x7fffffffffffffff44a86c298000000000000001c1768ade7ffffffffffffffe13959b7b <|
  consChunk 288 0x80000000000000012f9f367d8000000000000000d60b5fab7ffffffffffffffef0faa815 <|
  consChunk 288 0x8000000000000000546340aa7fffffffffffffff239b686f7fffffffffffffffdbd561a0 <|
  consChunk 288 0x80000000000000002bd4b6e57fffffffffffffff4e51e0a580000000000000009d1ac24a <|
  consChunk 288 0x800000000000000083e34d97800000000000000016a2a6ee80000000000000009c737b66 <|
  consChunk 288 0x80000000001eeb05b3f3cf5a800000000001f3d1856747437ffffffffffffffffc2403da <|
  consChunk 288 0x800000000002d1e0751549f9800000000005e34e111534d5800000000007fd579cd7ebc5 <|
  consChunk 288 0x80000000000040d513207346800000000000fbc6e6ef9a9c80000000000260c11606cada <|
  consChunk 288 0x8000000000004e810788273780000000000065b4d9ce1455800000000000dc37c54e5609 <|
  consChunk 288 0x80000000000012b5a0bee96c8000000000001f4351349d5d8000000000000eaec8e35d82 <|
  consChunk 288 0x8000000000001459c26ec97e8000000000000082ce0a573980000000000023a93d6534b0 <|
  consChunk 288 0x8000000000000c4431928c3d8000000000000a04e7422824800000000000031e9928803a <|
  consChunk 288 0x8000000000000039bff690c98000000000000a43c3fac33580000000000000b8a0ce64ea <|
  consChunk 288 0x80000000000000002f0f2e1a8000000000000002dcaec17980000000000006d8a8c3528b <|
  0x8000000000006d3b126a1002800000000000154891bbaabd800000000000000029217abc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6545` pass. -/
theorem node6545_first : firstCheck 6545 node6545 = true := by
  cega

/-- The fields `13` to `24` of the node `6545` pass. -/
theorem node6545_second : fieldsCheck 13 12 6545 node6545 = true := by
  cega

/-- The stored value of the node `6546`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6546 : ℕ :=
  consChunk 288 0x7ffffffffffffff6efabaac87fffffffffffffef07e659e8800000000000000321c7e69d <|
  consChunk 288 0x7ffffffffffffffb14bbebf580000000000000053af795888000000000000007a7cb5655 <|
  consChunk 288 0x8000000000000002f585c9b07ffffffffffffffe6b7c2cb28000000000000003138f6f82 <|
  consChunk 288 0x7fffffffffffffff41cc21148000000000000001c82193777ffffffffffffffe0c4f2766 <|
  consChunk 288 0x8000000000000001342bd94d8000000000000000d918e5d57ffffffffffffffeecfb19ea <|
  consChunk 288 0x800000000000000055ac6b607fffffffffffffff20618d6f7fffffffffffffffdb674003 <|
  consChunk 288 0x80000000000000002c6957487fffffffffffffff4ba0f97980000000000000009f54a86a <|
  consChunk 288 0x800000000000000085d19aa8800000000000000016e438be80000000000000009eb9606d <|
  consChunk 288 0x80000000001f5c8287c7cba3800000000001fc40307dd3287ffffffffffffffffc265fb2 <|
  consChunk 288 0x800000000002dc7e7d0f6e18800000000005f944dae91aa18000000000081b1dac776b8c <|
  consChunk 288 0x80000000000041ce713a1d6c800000000000ff87c4e814aa80000000000269bb0050f711 <|
  consChunk 288 0x8000000000004fb0d44af21b800000000000673ffe232a77800000000000df82ad1f0fb9 <|
  consChunk 288 0x80000000000012f916646b538000000000001fbe9f9b1f588000000000000ee9b8227779 <|
  consChunk 288 0x80000000000014a74ec2acb6800000000000008426a894b280000000000024348978d3dc <|
  consChunk 288 0x8000000000000c74d17b78478000000000000a28e80eb221800000000000032c05755d00 <|
  consChunk 288 0x800000000000003a41e188e88000000000000a6abb7796fb80000000000000bac5a767d8 <|
  consChunk 288 0x80000000000000002fc6910e8000000000000002de89770880000000000006f24a96410f <|
  0x8000000000006d9f99c21301800000000000156fcef1f2db80000000000000002925ba1a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6546` pass. -/
theorem node6546_first : firstCheck 6546 node6546 = true := by
  cega

/-- The fields `13` to `24` of the node `6546` pass. -/
theorem node6546_second : fieldsCheck 13 12 6546 node6546 = true := by
  cega

/-- The stored value of the node `6547`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6547 : ℕ :=
  consChunk 288 0x7ffffffffffffff6ce19383b7fffffffffffffeec92613ce80000000000000032edb8d12 <|
  consChunk 288 0x7ffffffffffffffb023e597680000000000000054e7709018000000000000007c45ad7e2 <|
  consChunk 288 0x800000000000000300b9e37b7ffffffffffffffe656b744480000000000000031f15763c <|
  consChunk 288 0x7fffffffffffffff3ee021de8000000000000001ceeca69a7ffffffffffffffe04e4cf02 <|
  consChunk 288 0x800000000000000138cef7808000000000000000dc3069d07ffffffffffffffee8e67152 <|
  consChunk 288 0x800000000000000056fed2037fffffffffffffff1d1927c57fffffffffffffffdafada6f <|
  consChunk 288 0x80000000000000002cfd45ca7fffffffffffffff48e2157f8000000000000000a195b5d2 <|
  consChunk 288 0x800000000000000087c7adfc80000000000000001723e2378000000000000000a1095474 <|
  consChunk 288 0x80000000001fcfc4c23a0ab180000000000204dab6e5fdca7ffffffffffffffffc2b246b <|
  consChunk 288 0x800000000002e7524eaf3f7a8000000000060fa18f7fed10800000000008396bceda6187 <|
  consChunk 288 0x80000000000042ccba1eeda3800000000001035e551f968980000000000272e2d45f4cbe <|
  consChunk 288 0x80000000000050e80130f27480000000000068d51c51153d800000000000e2e0929aba4e <|
  consChunk 288 0x800000000000133d5e81811c800000000000203d6863fb898000000000000f2655dc56a2 <|
  consChunk 288 0x80000000000014f68fc5f0f780000000000000856cb876cb80000000000024c3530b27a0 <|
  consChunk 288 0x8000000000000ca6bf228d658000000000000a4d57f26f13800000000000033a02acb056 <|
  consChunk 288 0x800000000000003ab82b198f8000000000000a928af2949980000000000000bcdb0637f9 <|
  consChunk 288 0x80000000000000003080a7278000000000000002de953652800000000000070c62d3127a <|
  0x8000000000006e044f4f98b7800000000000159741b323d28000000000000000292a1555

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6547` pass. -/
theorem node6547_first : firstCheck 6547 node6547 = true := by
  cega

/-- The fields `13` to `24` of the node `6547` pass. -/
theorem node6547_second : fieldsCheck 13 12 6547 node6547 = true := by
  cega

/-- The stored value of the node `6548`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6548 : ℕ :=
  consChunk 288 0x7ffffffffffffff6ac207e877fffffffffffffee899a694b80000000000000033c149042 <|
  consChunk 288 0x7ffffffffffffffaef8a10528000000000000005622f30fd8000000000000007e14224db <|
  consChunk 288 0x80000000000000030c0d22077ffffffffffffffe5f47ea0080000000000000032aba842f <|
  consChunk 288 0x7fffffffffffffff3bed19828000000000000001d5c9f3b97ffffffffffffffdfd67acbe <|
  consChunk 288 0x80000000000000013d7e7c108000000000000000df5288777ffffffffffffffee4c88e9f <|
  consChunk 288 0x80000000000000005852bb227fffffffffffffff19c7b2a77fffffffffffffffda8b77d2 <|
  consChunk 288 0x80000000000000002d94b29a7fffffffffffffff461c1e858000000000000000a3de6892 <|
  consChunk 288 0x800000000000000089c3cfbe80000000000000001765d7c08000000000000000a35fa427 <|
  consChunk 288 0x8000000000204467a7a8feef8000000000020d88ac41faec7ffffffffffffffffc2ee0b7 <|
  consChunk 288 0x800000000002f24227920d6b800000000006263c628f95f6800000000008580e6e3842e1 <|
  consChunk 288 0x80000000000043cdaf946d3d800000000001073dbd2d02528000000000027c223acbec87 <|
  consChunk 288 0x8000000000005221c3df2f0e8000000000006a6d6e2e3f2b800000000000e64636f2d005 <|
  consChunk 288 0x80000000000013828fbc80f280000000000020bd105583d18000000000000f6358bf9777 <|
  consChunk 288 0x80000000000015468c0d8af08000000000000086c1ea02b08000000000002553414b98cb <|
  consChunk 288 0x8000000000000cd909fdc53a8000000000000a72446a6ffa80000000000003480889ca8f <|
  consChunk 288 0x800000000000003b36a6c11f8000000000000ababac43c0480000000000000bf036e4544 <|
  consChunk 288 0x8000000000000000313d7aab8000000000000002dfdacdac8000000000000726c38cb3ab <|
  0x8000000000006e6935cc551c80000000000015beeb3a8ec28000000000000000292e8a70

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6548` pass. -/
theorem node6548_first : firstCheck 6548 node6548 = true := by
  cega

/-- The fields `13` to `24` of the node `6548` pass. -/
theorem node6548_second : fieldsCheck 13 12 6548 node6548 = true := by
  cega

/-- The stored value of the node `6549`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6549 : ℕ :=
  consChunk 288 0x7ffffffffffffff689dc6b877fffffffffffffee495da3dd80000000000000034958ab61 <|
  consChunk 288 0x7ffffffffffffffadcb4c93f8000000000000005760920e78000000000000007fe68d961 <|
  consChunk 288 0x8000000000000003176d37b17ffffffffffffffe59184aba8000000000000003366b183b <|
  consChunk 288 0x7fffffffffffffff38fb3f7d8000000000000001dcac5d317ffffffffffffffdf5e7fd0e <|
  consChunk 288 0x80000000000000014230d5378000000000000000e27fdc467ffffffffffffffee0acba75 <|
  consChunk 288 0x800000000000000059a0ce897fffffffffffffff167260887fffffffffffffffda1499f4 <|
  consChunk 288 0x80000000000000002e339b807fffffffffffffff4355a3f08000000000000000a62f3d6c <|
  consChunk 288 0x80000000000000008bc46336800000000000000017ae19a78000000000000000a5b8cce8 <|
  consChunk 288 0x800000000020ba0a631303c98000000000021633a645a6377ffffffffffffffffc2e4c4d <|
  consChunk 288 0x800000000002fd3539b55add8000000000063cef0b8c6ec080000000000876d3f3a3e053 <|
  consChunk 288 0x80000000000044cf2b8161658000000000010b1994e9bb3b8000000000028563b3e953bc <|
  consChunk 288 0x80000000000053597d4c2dd18000000000006c02692e8112800000000000e9a8c3c83a5b <|
  consChunk 288 0x80000000000013c8bfefd3f4800000000000213b116dfaf08000000000000f9f835f61d7 <|
  consChunk 288 0x8000000000001596530909798000000000000088460687d280000000000025e21112eb09 <|
  consChunk 288 0x8000000000000d0aca2f5bea8000000000000a97ba6442f880000000000003559200a331 <|
  consChunk 288 0x800000000000003bcfdf5a158000000000000ae2d751a35980000000000000c15f65aefb <|
  consChunk 288 0x800000000000000031fd160f8000000000000002e4fa2ba7800000000000074140af5b23 <|
  0x8000000000006ece578c65a580000000000015e6d029a2d580000000000000002933114d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6549` pass. -/
theorem node6549_first : firstCheck 6549 node6549 = true := by
  cega

/-- The fields `13` to `24` of the node `6549` pass. -/
theorem node6549_second : fieldsCheck 13 12 6549 node6549 = true := by
  cega

/-- The stored value of the node `6550`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6550 : ℕ :=
  consChunk 288 0x7ffffffffffffff667601fd47fffffffffffffee0882199d800000000000000356951843 <|
  consChunk 288 0x7ffffffffffffffac9ce1148800000000000000589f46bc780000000000000081bbd978b <|
  consChunk 288 0x800000000000000322ccf93f7ffffffffffffffe52e1679880000000000000034219240a <|
  consChunk 288 0x7fffffffffffffff361081368000000000000001e38a6bce7ffffffffffffffdee717a4e <|
  consChunk 288 0x800000000000000146df1b558000000000000000e5b8e2de7ffffffffffffffedc9b211d <|
  consChunk 288 0x80000000000000005ae3b59e7fffffffffffffff131cee887fffffffffffffffd992f9b8 <|
  consChunk 288 0x80000000000000002edceca87fffffffffffffff409362038000000000000000a88899be <|
  consChunk 288 0x80000000000000008dc846a7800000000000000017ff93518000000000000000a81247dd <|
  consChunk 288 0x800000000021306654168d2c8000000000021ecc459840bd7ffffffffffffffffc2700fe <|
  consChunk 288 0x8000000000030819388ee515800000000006539d62d38a838000000000089597f029dcef <|
  consChunk 288 0x80000000000045cf9b9f39708000000000010ee8ab007fed8000000000028e97682bd6eb <|
  consChunk 288 0x800000000000548bc1fcda9f8000000000006d8f33f9db18800000000000ed0036d40701 <|
  consChunk 288 0x800000000000140fffe8733a80000000000021b58b172e478000000000000fd9eb242273 <|
  consChunk 288 0x80000000000015e5329e792e800000000000008a103f2af8800000000000266e164392e0 <|
  consChunk 288 0x8000000000000d3b544d97958000000000000abdc3a2ff9980000000000003623b34a16d <|
  consChunk 288 0x800000000000003c913e96c38000000000000b0a8abb01d780000000000000c4068e362c <|
  consChunk 288 0x800000000000000032bf83f78000000000000002efbe70e9800000000000075bb9cfdc95 <|
  0x8000000000006f33d2a2d752800000000000160efd9e5d07800000000000000029379213

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6550` pass. -/
theorem node6550_first : firstCheck 6550 node6550 = true := by
  cega

/-- The fields `13` to `24` of the node `6550` pass. -/
theorem node6550_second : fieldsCheck 13 12 6550 node6550 = true := by
  cega

/-- The stored value of the node `6551`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6551 : ℕ :=
  consChunk 288 0x7ffffffffffffff644b2508c7fffffffffffffedc70d6f2e800000000000000363c2ed88 <|
  consChunk 288 0x7ffffffffffffffab6db9c5680000000000000059deb04618000000000000008393a36a8 <|
  consChunk 288 0x80000000000000032e276f817ffffffffffffffe4ca5004680000000000000034dbf4fbc <|
  consChunk 288 0x7fffffffffffffff332f253d8000000000000001ea60804e7ffffffffffffffde708a86d <|
  consChunk 288 0x80000000000000014b86aa288000000000000000e8fde8a07ffffffffffffffed896f341 <|
  consChunk 288 0x80000000000000005c19510f7fffffffffffffff0fc8c56a7fffffffffffffffd90542b0 <|
  consChunk 288 0x80000000000000002f91da507fffffffffffffff3dd72a318000000000000000aaeaba49 <|
  consChunk 288 0x80000000000000008fcf199a8000000000000000185b74028000000000000000aa6b20b2 <|
  consChunk 288 0x800000000021a7600a3c06bc800000000002274ddd2bf70a7ffffffffffffffffc1804c6 <|
  consChunk 288 0x80000000000312e699ff33258000000000066a3bf62b4661800000000008b44ba2a1470a <|
  consChunk 288 0x80000000000046ce5f6e287d80000000000112a72694989b80000000000297b6d7042f4f <|
  consChunk 288 0x80000000000055b7253c433b8000000000006f11c6a3f3ba800000000000f0493d99f8af <|
  consChunk 288 0x800000000000145858430a11800000000000222bb1f90f5c80000000000010122f111bff <|
  consChunk 288 0x8000000000001632e07b8618800000000000008c2a6addf880000000000026f69f491715 <|
  consChunk 288 0x8000000000000d6a614fe8d18000000000000ae464e4b78d800000000000036dd92ea05d <|
  consChunk 288 0x800000000000003d8062cca58000000000000b31b0c7518180000000000000c702b29435 <|
  consChunk 288 0x80000000000000003384cf33800000000000000300f24673800000000000077621c3ee40 <|
  0x8000000000006f99b4bc3c0280000000000016377a7596fb8000000000000000293c0154

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6551` pass. -/
theorem node6551_first : firstCheck 6551 node6551 = true := by
  cega

/-- The fields `13` to `24` of the node `6551` pass. -/
theorem node6551_second : fieldsCheck 13 12 6551 node6551 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

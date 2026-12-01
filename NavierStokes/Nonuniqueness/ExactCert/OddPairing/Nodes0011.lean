/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `88` to `95` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `88` to `95`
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

* `node0088` to `node0095`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0088_first`, `_second` to `node0095_first`, `_second`: the two tests of a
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

/-- The stored value of the node `88`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0088 : ℕ :=
  consChunk 288 0x8000000000000016e6826f168000000000000018e282f88c7fffffffffffffe8a1a31db4 <|
  consChunk 288 0x800000000000000eb39f7cc87fffffffffffffef00f28c1c7fffffffffffffec53f5714e <|
  consChunk 288 0x7ffffffffffffff6776b54128000000000000003a458a5e17ffffffffffffff41e587d75 <|
  consChunk 288 0x800000000000000361346fd07ffffffffffffffbe8671911800000000000000717dc2dcc <|
  consChunk 288 0x7fffffffffffffffcd3aac958000000000000008b741525880000000000000017e478dd8 <|
  consChunk 288 0x7ffffffffffffffeebeb34597ffffffffffffffc79828be87ffffffffffffffd8fc3356c <|
  consChunk 288 0x8000000000000000a9f152cc7ffffffffffffffd3027718b80000000000000016e27e26c <|
  consChunk 288 0x800000000000000293816faa7ffffffffffffffdfe40bc64800000000000000344e49c33 <|
  consChunk 288 0x800000000115fe80615d72ce8000000000f587fe5acfd9dd8000000000000002b0503aaf <|
  consChunk 288 0x800000000083f77c4ab3ed878000000000b07524ed3e21248000000000f05bcf03c36345 <|
  consChunk 288 0x8000000000064e1552e585b0800000000041d61390093ebd8000000000635338ffa688d5 <|
  consChunk 288 0x80000000000d1d9229d571b780000000001b95313331285780000000002c82914974ee37 <|
  consChunk 288 0x800000000025b740030c8f2480000000000907d51bd1b4b2800000000007807edfbc2bac <|
  consChunk 288 0x80000000000de10d1c87b34c8000000000035431085d5ed28000000000091cee78f337f5 <|
  consChunk 288 0x800000000010484d3f1ee4b78000000000018818ca2bd6c98000000000060c62398976d3 <|
  consChunk 288 0x8000000000057284f15c12e780000000000f6ba0543d0ee88000000000015f7131027e49 <|
  consChunk 288 0x800000000000000008d2e042800000000006b6dbdc8810d480000000000b1b580c3cfd6b <|
  0x80000000000024a232aa1a708000000000002518f9d99d7b800000000000000000cf28e3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `88` pass. -/
theorem node0088_first : firstCheck 88 node0088 = true := by
  cega

/-- The fields `13` to `24` of the node `88` pass. -/
theorem node0088_second : fieldsCheck 13 12 88 node0088 = true := by
  cega

/-- The stored value of the node `89`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0089 : ℕ :=
  consChunk 288 0x8000000000000017464bf7bd8000000000000019543356657fffffffffffffe83281990c <|
  consChunk 288 0x800000000000000ed0fcb23d7fffffffffffffeecef514937fffffffffffffec0c2c8ea6 <|
  consChunk 288 0x7ffffffffffffff6834d10cf8000000000000003a36d92e37ffffffffffffff4157f9be9 <|
  consChunk 288 0x8000000000000003471be1887ffffffffffffffc0ef8c5878000000000000006fb520f87 <|
  consChunk 288 0x7fffffffffffffffff805cde8000000000000008c0792f2c80000000000000014aabd9be <|
  consChunk 288 0x7fffffffffffffff21ebdcdb7ffffffffffffffc5b3c53c97ffffffffffffffdb373edb1 <|
  consChunk 288 0x80000000000000007bdc66ed7ffffffffffffffcf868596180000000000000015802ef48 <|
  consChunk 288 0x8000000000000002a09a4d8f7ffffffffffffffdc76bb0b380000000000000035f36e446 <|
  consChunk 288 0x80000000011ac9cb7d734fae8000000000fa21aaf358de9a8000000000000002e0949cf6 <|
  consChunk 288 0x800000000084914a4e4854e68000000000b238f980e230548000000000f3c6d2e203cfb6 <|
  consChunk 288 0x80000000000633a5e323d8f38000000000411e23db19a324800000000063165d8da5da2b <|
  consChunk 288 0x80000000000cb48f7446f63580000000001ab6414ca7f56a80000000002b88ddf3e13dfa <|
  consChunk 288 0x80000000002580402119c7278000000000091bc8ccea6d7b80000000000734beb7e0e00a <|
  consChunk 288 0x80000000000e71d0e2326552800000000002ff4b26529e4b800000000009707b1b37efb1 <|
  consChunk 288 0x80000000001113db5500c6848000000000016d57e03e36ad800000000005fe02871ebc6b <|
  consChunk 288 0x800000000005d6c3f0a1494a80000000000fce4a13e0bf29800000000001476420fcd83e <|
  consChunk 288 0x800000000000000008fe1d038000000000071c3547a41bac80000000000b3833efc71bf4 <|
  0x80000000000024ff72f99052800000000000257762104d0c800000000000000000d17622

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `89` pass. -/
theorem node0089_first : firstCheck 89 node0089 = true := by
  cega

/-- The fields `13` to `24` of the node `89` pass. -/
theorem node0089_second : fieldsCheck 13 12 89 node0089 = true := by
  cega

/-- The stored value of the node `90`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0090 : ℕ :=
  consChunk 288 0x8000000000000017a655a22b8000000000000019c696ea867fffffffffffffe7c27f78b3 <|
  consChunk 288 0x800000000000000eed314c197fffffffffffffee9db067147fffffffffffffebc4a50b99 <|
  consChunk 288 0x7ffffffffffffff690f016f58000000000000003a1f17a0c7ffffffffffffff40e1c52d3 <|
  consChunk 288 0x80000000000000032bf1ec927ffffffffffffffc3718d6588000000000000006dcf5a476 <|
  consChunk 288 0x800000000000000032991c3e8000000000000008c8a9193c800000000000000115c3ee31 <|
  consChunk 288 0x7fffffffffffffff58ad8f0a7ffffffffffffffc3d38ddc87ffffffffffffffdd8346290 <|
  consChunk 288 0x80000000000000004d6232647ffffffffffffffcc0ddbe10800000000000000141086cea <|
  consChunk 288 0x8000000000000002ac539b637ffffffffffffffd90d76ead8000000000000003787f7d27 <|
  consChunk 288 0x80000000011f9bbec9844c5f8000000000fec5cdddf2c04e8000000000000003101a27c8 <|
  consChunk 288 0x8000000000851dbf654c24768000000000b3f32a7077629d8000000000f72f42f4c22dd2 <|
  consChunk 288 0x80000000000618396543bc9d8000000000405b6b1d24640f800000000062cb514da19942 <|
  consChunk 288 0x80000000000c510afc353323800000000019d81f6a4b437d80000000002a8989f6236e1a <|
  consChunk 288 0x80000000002545b3a74ec7d68000000000093930ca04b449800000000006eb6cb1a1e1c5 <|
  consChunk 288 0x80000000000f014f90cc60f3800000000002af8853fa45b0800000000009cb57143e9571 <|
  consChunk 288 0x800000000011e01bd996b43b800000000001549de0209dcc800000000005f886097d1d64 <|
  consChunk 288 0x8000000000063efbc9018d8b80000000001029f4d58ba9f380000000000136776ce166e1 <|
  consChunk 288 0x800000000000000009298b35800000000007814f98505ef680000000000b4e6b8f7aedcb <|
  0x8000000000002560151c4cd180000000000025d92a6bd222800000000000000000d3c2f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `90` pass. -/
theorem node0090_first : firstCheck 90 node0090 = true := by
  cega

/-- The fields `13` to `24` of the node `90` pass. -/
theorem node0090_second : fieldsCheck 13 12 90 node0090 = true := by
  cega

/-- The stored value of the node `91`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0091 : ℕ :=
  consChunk 288 0x80000000000000180696ba08800000000000001a39a69b497fffffffffffffe751a2476c <|
  consChunk 288 0x800000000000000f0833a0637fffffffffffffee6d2e81057fffffffffffffeb7d687b39 <|
  consChunk 288 0x7ffffffffffffff6a059172680000000000000039fe1f2bb7ffffffffffffff40836626d <|
  consChunk 288 0x80000000000000030fbb28ba7ffffffffffffffc60c2ce938000000000000006bcc6b32e <|
  consChunk 288 0x8000000000000000667572f08000000000000008cfcf86c88000000000000000df9b073e <|
  consChunk 288 0x7fffffffffffffff901b83887ffffffffffffffc1f84e22f7ffffffffffffffdfdfb53cb <|
  consChunk 288 0x80000000000000001e9702a27ffffffffffffffc89a26b478000000000000001293ba029 <|
  consChunk 288 0x8000000000000002b69ba69f7ffffffffffffffd5a9f4afb800000000000000390a9b807 <|
  consChunk 288 0x800000000124730c79f24a7880000000010373565f1eb5f180000000000000033ec54b55 <|
  consChunk 288 0x8000000000859c07fa119a478000000000b5a2a2258c83d58000000000fa93cab70032a3 <|
  consChunk 288 0x800000000005fbcf747e91f680000000003f8dc1883a80eb800000000062718dfb51d7b2 <|
  consChunk 288 0x80000000000bf340d7b9739b800000000018fb1fa9a6f1ac80000000002984bf2f0c6874 <|
  consChunk 288 0x80000000002507cf5576578980000000000960099ceb58e5800000000006a4a8c6f4edc0 <|
  consChunk 288 0x80000000000f8f233fd4b7b48000000000026511d25216c180000000000a2d34a9322e76 <|
  consChunk 288 0x800000000012ac107b65b4798000000000013e06eb9af40e800000000005fba1b0908432 <|
  consChunk 288 0x800000000006aa67fdb6e3338000000000107e22e9cb06f98000000000012c6d57454612 <|
  consChunk 288 0x80000000000000000955292d800000000007e5648f8cf9cf80000000000b5de3abdb167d <|
  0x80000000000025c3bb381fd0800000000000263df50d089d800000000000000000d60f5c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `91` pass. -/
theorem node0091_first : firstCheck 91 node0091 = true := by
  cega

/-- The fields `13` to `24` of the node `91` pass. -/
theorem node0091_second : fieldsCheck 13 12 91 node0091 = true := by
  cega

/-- The stored value of the node `92`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0092 : ℕ :=
  consChunk 288 0x800000000000001866ea4942800000000000001aad3d91827fffffffffffffe6e00c485e <|
  consChunk 288 0x800000000000000f21e6f9c27fffffffffffffee3d8ea6c07fffffffffffffeb3698911f <|
  consChunk 288 0x7ffffffffffffff6b19acea580000000000000039d370d627ffffffffffffff403e57811 <|
  consChunk 288 0x8000000000000002f276c0a67ffffffffffffffc8bfb294080000000000000069ab950b8 <|
  consChunk 288 0x80000000000000009b0c541e8000000000000008d5ec77968000000000000000a8350d83 <|
  consChunk 288 0x7fffffffffffffffc824d33c7ffffffffffffffc02286b597ffffffffffffffe24c0e268 <|
  consChunk 288 0x7fffffffffffffffef8e14e47ffffffffffffffc52cc87d9800000000000000110a19fdb <|
  consChunk 288 0x8000000000000002bf640f447ffffffffffffffd24dd0d008000000000000003a7a4f439 <|
  consChunk 288 0x8000000001294d4cc1454705800000000108282f8dc9bf7d80000000000000036c7c0c97 <|
  consChunk 288 0x8000000000860b128ed5b7698000000000b745c3991e7df48000000000fdf231510ece0e <|
  consChunk 288 0x800000000005de737b49f81d80000000003eb5350a55c40580000000006208912b4d4014 <|
  consChunk 288 0x80000000000b9bdf332dcc3380000000001820148d51dbec8000000000287b1070574d9f <|
  consChunk 288 0x800000000024c6c87a43cb9580000000000990c5b02a49ec80000000000660bebc4e3874 <|
  consChunk 288 0x8000000000101b228269e8a38000000000022018a4f6fa9580000000000a962ecab7f327 <|
  consChunk 288 0x800000000013770fff96c02a80000000000129ad8d5642b0800000000006073f60d5beb2 <|
  consChunk 288 0x800000000007185daeba7679800000000010ca87c189aa088000000000012910f959e40c <|
  consChunk 288 0x80000000000000000980f53f80000000000847c7b02413b580000000000b669cfe58f40c <|
  0x800000000000262950df772f80000000000026a4ad812f15800000000000000000d85b51

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `92` pass. -/
theorem node0092_first : firstCheck 92 node0092 = true := by
  cega

/-- The fields `13` to `24` of the node `92` pass. -/
theorem node0092_second : fieldsCheck 13 12 92 node0092 = true := by
  cega

/-- The stored value of the node `93`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0093 : ℕ :=
  consChunk 288 0x8000000000000018c7150b6d800000000000001b211f52e87fffffffffffffe66df6a5e5 <|
  consChunk 288 0x800000000000000f3a2013c37fffffffffffffee0f00935d7fffffffffffffeaf069df35 <|
  consChunk 288 0x7ffffffffffffff6c4d267ec800000000000000399e4b5cf7ffffffffffffff4014d4352 <|
  consChunk 288 0x8000000000000002d420046a7ffffffffffffffcb8ccd70a800000000000000676b90944 <|
  consChunk 288 0x8000000000000000d0594e8a8000000000000008db016c3d80000000000000006f90b629 <|
  consChunk 288 0x800000000000000000bb2e067ffffffffffffffbe527e46d7ffffffffffffffe4c7dd592 <|
  consChunk 288 0x7fffffffffffffffc05a2df87ffffffffffffffc1c6eca3f8000000000000000f741432c <|
  consChunk 288 0x8000000000000002c6a167167ffffffffffffffcefa986228000000000000003bd63e90b <|
  consChunk 288 0x80000000012e275df08e67d680000000010ce19560b407df800000000000000399258f1e <|
  consChunk 288 0x80000000008669bf95d951d58000000000b8daaa8cdac9e580000000010147b037568a33 <|
  consChunk 288 0x800000000005c03df3f1c2a180000000003dd21beab90f9a8000000000618ffe32eca5be <|
  consChunk 288 0x80000000000b4bfa6f6c28488000000000174849979eec8d8000000000276d7eeab881b7 <|
  consChunk 288 0x80000000002482d50d75238e800000000009cc3ab0de46e68000000000062021d1b2cd66 <|
  consChunk 288 0x800000000010a553aa1a3796800000000001e0d422e159dc80000000000b06b5d0aabffc <|
  consChunk 288 0x80000000001440b353f1e96680000000000117aa8647bafd8000000000061b72732b90b7 <|
  consChunk 288 0x8000000000078844e5d9a8228000000000110efe3f2630f28000000000012c32df8e9ece <|
  consChunk 288 0x800000000000000009acedbd800000000008a7e0b09decb880000000000b68b0034d3817 <|
  0x800000000000268f46fda5f8800000000000270bc4ae3de4800000000000000000daa6d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `93` pass. -/
theorem node0093_first : firstCheck 93 node0093 = true := by
  cega

/-- The fields `13` to `24` of the node `93` pass. -/
theorem node0093_second : fieldsCheck 13 12 93 node0093 = true := by
  cega

/-- The stored value of the node `94`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0094 : ℕ :=
  consChunk 288 0x800000000000001926d07948800000000000001b95033fd37fffffffffffffe5fba6691b <|
  consChunk 288 0x800000000000000f50acf92e7fffffffffffffede1bbdd2f7fffffffffffffeaab1a4068 <|
  consChunk 288 0x7ffffffffffffff6da215c4c800000000000000395dd10537ffffffffffffff40096b805 <|
  consChunk 288 0x8000000000000002b4b0f70c7ffffffffffffffce7451eef800000000000000650ae1f31 <|
  consChunk 288 0x8000000000000001065991978000000000000008df1114c0800000000000000035aaf70a <|
  consChunk 288 0x800000000000000039d0df417ffffffffffffffbc886027b7ffffffffffffffe752aa016 <|
  consChunk 288 0x7fffffffffffffff910e5a337ffffffffffffffbe69a7d998000000000000000dd22b97c <|
  consChunk 288 0x8000000000000002cc4a4d0d7ffffffffffffffcbb1d5cf98000000000000003d1db3fa6 <|
  consChunk 288 0x800000000132fde9eb8abb578000000001119c8d0b423d4d8000000000000003c4a97418 <|
  consChunk 288 0x800000000086b711d784ad598000000000ba5f789802f91c80000000010491656f48a543 <|
  consChunk 288 0x800000000005a15267e9f92280000000003ce515097f99c580000000006107b53a59e609 <|
  consChunk 288 0x80000000000b04e6cd6f36cc800000000016755f54a2c77a8000000000265d6417dd0c4c <|
  consChunk 288 0x8000000000243c2bbddfd16e80000000000a13745c658c48800000000005e35deecb19d6 <|
  consChunk 288 0x8000000000112dd4a723fed2800000000001a77d6fbcccc180000000000b7f654f7eaa7c <|
  consChunk 288 0x80000000001508b273d2f67f80000000000108149cb006e3800000000006385f67b7168e <|
  consChunk 288 0x800000000007f98cbf1dc3dc8000000000114b78358e4b6680000000000135a2654165ba <|
  consChunk 288 0x800000000000000009d910fa80000000000905223557dc6280000000000b64465e04ac69 <|
  0x80000000000026f3f2faac7980000000000027718ff6c7b5800000000000000000dcf1e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `94` pass. -/
theorem node0094_first : firstCheck 94 node0094 = true := by
  cega

/-- The fields `13` to `24` of the node `94` pass. -/
theorem node0094_second : fieldsCheck 13 12 94 node0094 = true := by
  cega

/-- The stored value of the node `95`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0095 : ℕ :=
  consChunk 288 0x800000000000001985d895d0800000000000001c08a305eb7fffffffffffffe5895e8f6c <|
  consChunk 288 0x800000000000000f655e98897fffffffffffffedb5f562717fffffffffffffea66e4f823 <|
  consChunk 288 0x7ffffffffffffff6f1a624368000000000000003911350fc7ffffffffffffff401e7ec5c <|
  consChunk 288 0x800000000000000294254ad97ffffffffffffffd176ec3d280000000000000062883c1b4 <|
  consChunk 288 0x80000000000000013d086afe8000000000000008e21ec6c57ffffffffffffffffa831107 <|
  consChunk 288 0x800000000000000073568f727ffffffffffffffbac461efd7ffffffffffffffe9ebe5de5 <|
  consChunk 288 0x7fffffffffffffff61bea9357ffffffffffffffbb161e5a48000000000000000c24ee07c <|
  consChunk 288 0x8000000000000002d05637b37ffffffffffffffc8751dc8a8000000000000003e4ffcb7e <|
  consChunk 288 0x800000000137ce08de47bc8d8000000001165679b2edcba68000000000000003eeef358d <|
  consChunk 288 0x800000000086f2600a09a7908000000000bbd2ac6857b8c6800000000107ccdbae0d55f6 <|
  consChunk 288 0x80000000000581db6978b52080000000003beefc4a0d610a8000000000606fe3998aca6b <|
  consChunk 288 0x80000000000ac80285ede78e800000000015a9149bf945978000000000254c4a4a413daf <|
  consChunk 288 0x800000000023f303f8cd684f80000000000a67788f7882bd800000000005ab028aa884b9 <|
  consChunk 288 0x800000000011b4bd94483f97800000000001744920b67e6680000000000c00cdef161167 <|
  consChunk 288 0x800000000015ceba45601ade800000000000fb0085fa95ef8000000000065e1d438111d5 <|
  consChunk 288 0x8000000000086b9dbed203e18000000000117feb83f522008000000000014525bc030e4c <|
  consChunk 288 0x80000000000000000a055d488000000000095eff82b0a50a80000000000b5993af62f2b1 <|
  0x8000000000002755ed1dda8080000000000027d4a79cb832800000000000000000df3c78

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `95` pass. -/
theorem node0095_first : firstCheck 95 node0095 = true := by
  cega

/-- The fields `13` to `24` of the node `95` pass. -/
theorem node0095_second : fieldsCheck 13 12 95 node0095 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0887
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7192` to `7199` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7192` to `7199`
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

* `node7192` to `node7199`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7192_first`, `_second` to `node7199_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7192`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7192 : ℕ :=
  consChunk 288 0x80000000000495c85b9d1107800000000005ee2b150f327d7ffffffffffd4b915be2faf9 <|
  consChunk 288 0x8000000000020c43d28ede7e7ffffffffffd9d1f1f8f0b707ffffffffffd4a94e37de61d <|
  consChunk 288 0x7ffffffffffeb8862dfa60cc800000000000aa324047dae17ffffffffffec7e6b232496e <|
  consChunk 288 0x8000000000007eaf89d2c7537fffffffffff6dfd8128d0af800000000000d937d37069f5 <|
  consChunk 288 0x7fffffffffffa9fdf1212c4b7fffffffffff9bc81be4efc880000000000087fc8a153032 <|
  consChunk 288 0x7fffffffffffcd3d093dd69780000000000070aa90f289458000000000000421f8447b7b <|
  consChunk 288 0x7ffffffffffff3afa74168438000000000003d561683882f7fffffffffffb8659bb71896 <|
  consChunk 288 0x7fffffffffffbde4f64efcf17ffffffffffff3536064b7c67fffffffffffbedcd09e8f47 <|
  consChunk 288 0x8000001a67c18f6f6c88b38c800000095252540820bc61e88000000000000177791e4c83 <|
  consChunk 288 0x80000003e33aa3f7c75487cb80000004789686704909e0068000000c8bb09a352da73d40 <|
  consChunk 288 0x8000000043f9eaaab855999f800000010d3c733b5d43157280000002683833dbbbeeb98d <|
  consChunk 288 0x8000000042b84f79edd5c90680000000700e5b8712a189ad80000000fdd05374792b42a6 <|
  consChunk 288 0x8000000016e0778d1d68bf17800000002a9bf4ebc3192c15800000001e7f60f43eec4f54 <|
  consChunk 288 0x800000001fac1a672579961f80000000002ad8b123f8eff980000000164e99c47ca9d7f2 <|
  consChunk 288 0x800000000937d120617a5605800000000b3c84a6966322708000000005a76bb8a54d93ed <|
  consChunk 288 0x80000000005a0f658e2cd4ca800000000cb374453ec9daa18000000000a2b65aeb5aca10 <|
  consChunk 288 0x8000000000000caf8ff634e18000000000104fea64e876eb8000000008ff34e3caf802f6 <|
  0x8000000000268e7c4e69524c80000000002812bc1207ffd58000000000000002e80bb388

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7192` pass. -/
theorem node7192_first : firstCheck 7192 node7192 = true := by
  cega

/-- The fields `13` to `24` of the node `7192` pass. -/
theorem node7192_second : fieldsCheck 13 12 7192 node7192 = true := by
  cega

/-- The stored value of the node `7193`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7193 : ℕ :=
  consChunk 288 0x800000000004549a6f85df0a80000000000580daa53b6abe7ffffffffffd8e45e943f94c <|
  consChunk 288 0x800000000001f05e9bf99f257ffffffffffdc5884e11a4457ffffffffffd7402ce5c20a3 <|
  consChunk 288 0x7ffffffffffecb6ba17ee04b8000000000009fd8de108cdf7ffffffffffedd84199a52d2 <|
  consChunk 288 0x8000000000007896a66846987fffffffffff796ecad9c9fe800000000000ccf6b08eacf4 <|
  consChunk 288 0x7fffffffffffb05c682118cb7fffffffffffa1759e19d33c800000000000813e54656a51 <|
  consChunk 288 0x7fffffffffffcfe83fbf0ebf800000000000694b822be8a280000000000003f11dee7a4d <|
  consChunk 288 0x7ffffffffffff4b859662e2a8000000000003a5a907b35877fffffffffffbbfaee815888 <|
  consChunk 288 0x7fffffffffffc085593a98c27ffffffffffff3904565f0df7fffffffffffc4206440b0b4 <|
  consChunk 288 0x80000018de5874a2d7a5a7e480000008d3133140ecdd14be8000000000000110e05567e1 <|
  consChunk 288 0x80000003a8659021c9ee85c88000000436b9a79e79d3c4da8000000bda1146b4228eaa86 <|
  consChunk 288 0x800000004041f6821031b1d180000000fca2f43eb8755c7e8000000247460dd277603929 <|
  consChunk 288 0x800000003e79bd88098af1348000000069e1f798863cd69580000000efb1a30b18cc83fb <|
  consChunk 288 0x800000001598bed276b6a1ce8000000028891324ed2c2644800000001cee2c9de9bdeb7c <|
  consChunk 288 0x800000001dca9a70dc40592a800000000029e0b71dee15788000000014debccffc01e280 <|
  consChunk 288 0x8000000008c9d5fc95a938a2800000000aa89491e65d990c80000000055c857d43b82454 <|
  consChunk 288 0x8000000000597ac3e2d78ed1800000000bd9a0082de6d47080000000009a7e2c4c2388af <|
  consChunk 288 0x8000000000000c61b5d65d3180000000000fa64396f4bc3b8000000008a093560daf5f62 <|
  0x800000000024fd27ec5644f08000000000267d16f76a088b8000000000000002e36b95d2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7193` pass. -/
theorem node7193_first : firstCheck 7193 node7193 = true := by
  cega

/-- The fields `13` to `24` of the node `7193` pass. -/
theorem node7193_second : fieldsCheck 13 12 7193 node7193 = true := by
  cega

/-- The stored value of the node `7194`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7194 : ℕ :=
  consChunk 288 0x800000000004152734c08de780000000000516eb0f983d2f7ffffffffffdce90ca693457 <|
  consChunk 288 0x800000000001d52d362808df7ffffffffffdecc0d1fcb0287ffffffffffd9c469085fb6e <|
  consChunk 288 0x7ffffffffffeddd89860d5b080000000000095c21cff54c77ffffffffffef26dc77177ad <|
  consChunk 288 0x8000000000007293ff102c4e7fffffffffff847f64cea40b800000000000c113ae0dab31 <|
  consChunk 288 0x7fffffffffffb6780c1c72ec7fffffffffffa6fe5603d23c8000000000007aa6c8a38188 <|
  consChunk 288 0x7fffffffffffd28edfed76af800000000000621cec3985c380000000000003c123718edb <|
  consChunk 288 0x7ffffffffffff5bdfaf49ce48000000000003778616b95a77fffffffffffbf7a11cbe178 <|
  consChunk 288 0x7fffffffffffc3224afed41a7ffffffffffff3c971ce7ee37fffffffffffc93576ce98ed <|
  consChunk 288 0x800000176b9b21fd7a133fa0800000085c914bc016123b9080000000000000b335ac10ab <|
  consChunk 288 0x8000000370c04deefb081bcd80000003f8432a3d357510668000000b30f08b1299cbc0fe <|
  consChunk 288 0x800000003cb7aad0d47a8f3e80000000ed0144146b66a9e18000000227d9286ecb4dea61 <|
  consChunk 288 0x800000003a7d1823dd95c53b8000000064072c6636db583280000000e23ebef8f7d5ffc6 <|
  consChunk 288 0x800000001460d38711047c9080000000268c99c021fa36c5800000001b6ba5cd31821f75 <|
  consChunk 288 0x800000001c01b5ce218dbdd3800000000028f4c9de23258d800000001386ea80c7d82dd1 <|
  consChunk 288 0x8000000008616714405c2d6f800000000a1b67f4306ffcd48000000005140f61a73dc7bf <|
  consChunk 288 0x800000000058ff591b1d5cd2800000000b0d54cb1c13e2ed800000000092b09b180b5483 <|
  consChunk 288 0x8000000000000c15f2b3cb4f80000000000f22a243ceea8d800000000844548d2e4be11c <|
  0x8000000000237438ab7e6da3800000000024efd0ee71b50a8000000000000002de959880

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7194` pass. -/
theorem node7194_first : firstCheck 7194 node7194 = true := by
  cega

/-- The fields `13` to `24` of the node `7194` pass. -/
theorem node7194_second : fieldsCheck 13 12 7194 node7194 = true := by
  cega

/-- The stored value of the node `7195`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7195 : ℕ :=
  consChunk 288 0x800000000003d77a234c82fd800000000004b06a07c31a137ffffffffffe0c6e96cf0798 <|
  consChunk 288 0x800000000001bab4f04671717ffffffffffe12c2edf637377ffffffffffdc3595f7baea5 <|
  consChunk 288 0x7ffffffffffeefc961b4c2448000000000008bf0423d0fcd7fffffffffff06a15d431942 <|
  consChunk 288 0x8000000000006ca9f224c99d7fffffffffff8f2ddb9cff43800000000000b5903739e8ae <|
  consChunk 288 0x7fffffffffffbc50ea9eb45e7fffffffffffac610f37c53c8000000000007436dd2d397d <|
  consChunk 288 0x7fffffffffffd52f9e2b1e2a8000000000005b20a411a4d28000000000000391b3e30239 <|
  consChunk 288 0x7ffffffffffff6c044d166b580000000000034aefa7970cb7fffffffffffc2e23bae4f98 <|
  consChunk 288 0x7fffffffffffc5bb121de3f17ffffffffffff3ff6a758b017fffffffffffce1af03a53aa <|
  consChunk 288 0x800000160ec8ae8d74da321880000007ee6c3442579d12b0800000000000005ea432eeea <|
  consChunk 288 0x800000033c327aa23a51c45180000003bd1ac29181517bfe8000000a901913410f5bcce2 <|
  consChunk 288 0x80000000395a1455b030efc180000000de4ebe507e7ee7be8000000209e895d0217c8d1a <|
  consChunk 288 0x8000000036c01fc63366b3fd800000005e7b574090d2df9080000000d573e352e47c4dbf <|
  consChunk 288 0x8000000013385a21c7a028558000000024a6023e07b5d0468000000019f7d68ab110b462 <|
  consChunk 288 0x800000001a50e9b5d9a72f7f800000000028137dac7bbbd980000000124608060ebdd641 <|
  consChunk 288 0x8000000007fe3cfce522ff2b800000000994d758d1e76f828000000004ce1d2c828a2fa9 <|
  consChunk 288 0x80000000005899aeb81d8f28800000000a4e1fbc7ae0c49180000000008b4f62611d134e <|
  consChunk 288 0x8000000000000bcc2fe5fd6c80000000000ec177652fdb9e8000000007ea7f58fba5dc3b <|
  0x800000000021f3b2bd08ee668000000000236aeef50321d98000000000000002d993c548

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7195` pass. -/
theorem node7195_first : firstCheck 7195 node7195 = true := by
  cega

/-- The fields `13` to `24` of the node `7195` pass. -/
theorem node7195_second : fieldsCheck 13 12 7195 node7195 = true := by
  cega

/-- The stored value of the node `7196`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7196 : ℕ :=
  consChunk 288 0x8000000000039b9cae663d528000000000044d61e67807f47ffffffffffe47dde9300df7 <|
  consChunk 288 0x800000000001a0fa3bbc960d7ffffffffffe378a2149e7097ffffffffffde935bf8ebd00 <|
  consChunk 288 0x7fffffffffff013add4dcc2b80000000000082653e45ef697fffffffffff1a1d2bda5997 <|
  consChunk 288 0x80000000000066daab5b4f547fffffffffff99791a18f52a800000000000aa6d53ada7a4 <|
  consChunk 288 0x7fffffffffffc1e74bdcf7847fffffffffffb19cc3b3f8718000000000006def5e7a9b38 <|
  consChunk 288 0x7fffffffffffd7c93ca755b280000000000054584045270e80000000000003628260c84a <|
  consChunk 288 0x7ffffffffffff7beed7add1080000000000031fdbf8f380e7fffffffffffc632c0961261 <|
  consChunk 288 0x7fffffffffffc84ef8b8546e7ffffffffffff432b489853d7fffffffffffd2cff1d673b6 <|
  consChunk 288 0x80000014c71c1b7231d3e90c8000000788437c625d8d5c28800000000000001347d15d31 <|
  consChunk 288 0x800000030aa2f6e8ed104e3c80000003852742bab379cd6c80000009f752ec2b1a969dc6 <|
  consChunk 288 0x8000000036282c453d512da480000000d0829aad27a51b6780000001ed6aea76b73e217b <|
  consChunk 288 0x800000003340864455127bf880000000593bca233af6ce8280000000c94d10d1886469a4 <|
  consChunk 288 0x80000000121ef134a577b1238000000022d4c33a6fd5e278800000001892bd6fed449a4c <|
  consChunk 288 0x8000000018b7a75f274ec0788000000000273b98c421f12c80000000111afc1f0893d5ff <|
  consChunk 288 0x8000000007a013147b84e25d800000000914b8e9c2de4c1780000000048ac02cc12dd3cb <|
  consChunk 288 0x80000000005846628f96a83080000000099b884b8da905498000000000845c0bb8623a67 <|
  consChunk 288 0x8000000000000b8457fb473080000000000e7f4937b9d2da8000000007931a966403c573 <|
  0x8000000000207b95447436f1800000000021ee70dd9ef37b8000000000000002d4710ee1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7196` pass. -/
theorem node7196_first : firstCheck 7196 node7196 = true := by
  cega

/-- The fields `13` to `24` of the node `7196` pass. -/
theorem node7196_second : fieldsCheck 13 12 7196 node7196 = true := by
  cega

/-- The stored value of the node `7197`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7197 : ℕ :=
  consChunk 288 0x800000000003619662a47f61800000000003edd9dd4b14cd7ffffffffffe80df3aa832a2 <|
  consChunk 288 0x8000000000018800b9ecb1047ffffffffffe5b1313eea5567ffffffffffe0dd76f62daa4 <|
  consChunk 288 0x7fffffffffff122a729e744c8000000000007922b19030b37fffffffffff2ce026e917bc <|
  consChunk 288 0x8000000000006128261256637fffffffffffa36062f3e29b8000000000009fabaf2d9c96 <|
  consChunk 288 0x7fffffffffffc73bad73f1d97fffffffffffb6b099b4232e80000000000067d0f3028414 <|
  consChunk 288 0x7fffffffffffda5a8b05d38e8000000000004dc51bee65688000000000000333499ade01 <|
  consChunk 288 0x7ffffffffffff8b9a9ee3b248000000000002f640a7fa3c57fffffffffffc96b11cd2858 <|
  consChunk 288 0x7fffffffffffcadd4c3b5f437ffffffffffff463d4b3255d7fffffffffffd753d3a69b18 <|
  consChunk 288 0x8000001393cd65fa52332d148000000729b71ced5c5712e47fffffffffffffd12d424f02 <|
  consChunk 288 0x80000002dbf80e80dfc9646d80000003504ec5a1d30bcbad800000096663eed027a798ca <|
  consChunk 288 0x800000003320dab99497dbb880000000c393f952689d8f2380000001d25650f591f285ad <|
  consChunk 288 0x800000002ffbf24da3386353800000005445cff70bd6754e80000000bdc615430017083e <|
  consChunk 288 0x800000001114322fb616113a800000002118515c60d990a580000000173c4e76526393d2 <|
  consChunk 288 0x8000000017355555f6c4d6818000000000266c1245e8d50d800000001004b06f5d8d7a21 <|
  consChunk 288 0x800000000746a7b3c5bec52b80000000089ae0c416c9a79180000000044a073568a13fab <|
  consChunk 288 0x800000000058022395ff566b8000000008f511376e54b34980000000007dd7e655a56acc <|
  consChunk 288 0x8000000000000b3e56aeabeb80000000000e58bfc00b42a980000000073e2d1b80cfcb04 <|
  0x80000000001f80ebeea0c6528000000000207a57eceb14148000000000000002cf1e6fb4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7197` pass. -/
theorem node7197_first : firstCheck 7197 node7197 = true := by
  cega

/-- The fields `13` to `24` of the node `7197` pass. -/
theorem node7197_second : fieldsCheck 13 12 7197 node7197 = true := by
  cega

/-- The stored value of the node `7198`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7198 : ℕ :=
  consChunk 288 0x800000000003296d037f6a2c80000000000391d62930e2a47ffffffffffeb774bed821e3 <|
  consChunk 288 0x8000000000016fcb497676ae7ffffffffffe7d5b832725947ffffffffffe313b5419ec5c <|
  consChunk 288 0x7fffffffffff229607fa5b158000000000007029f11e81f27fffffffffff3ee9d93f2397 <|
  consChunk 288 0x8000000000005b942f8b136c7ffffffffffface34aa2a610800000000000954ba111663f <|
  consChunk 288 0x7fffffffffffcc4ebd69d3657fffffffffffbb9be17fbf0380000000000061dc1ec8af95 <|
  consChunk 288 0x7fffffffffffdce266237a9980000000000047685994a3ad8000000000000303cb650cfd <|
  consChunk 288 0x7ffffffffffff9b02e7ae6038000000000002ce12dd9ffdf7fffffffffffcc8abbfe4d8f <|
  consChunk 288 0x7fffffffffffcd655d2f53b67ffffffffffff4934e3e05057fffffffffffdba621a6f9e9 <|
  consChunk 288 0x8000001274128432b3d42d3480000006d267d348273435667fffffffffffff985243e723 <|
  consChunk 288 0x80000002b0179c3dc83392f8800000031e76d58daafd625b80000008dd10235f93438a02 <|
  consChunk 288 0x800000003042f8ef02a644b780000000b779ed8d42d76f8280000001b8a09b726e5a4890 <|
  consChunk 288 0x800000002cf0028d8e0e3beb800000004f96b00e62f894f780000000b2da9304e11ad09b <|
  consChunk 288 0x800000001017b21f50bd972d800000001f701ffe77d261868000000015f473a7e63257c4 <|
  consChunk 288 0x8000000015c950bba1b26dab800000000025a4118efb7dde800000000f02129c0bc4569e <|
  consChunk 288 0x8000000006f1bc4935571e56800000000827214a07ac793080000000040bfe9075e966cd <|
  consChunk 288 0x800000000057c9b076a024df80000000085a399157741383800000000077c400d33f38c0 <|
  consChunk 288 0x8000000000000afa18dd3fdf80000000000e4aafc768146a8000000006ebbd9c9f1fe740 <|
  0x80000000001e9691132d067a80000000001f64f1f8af1d6f8000000000000002c99eecab

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7198` pass. -/
theorem node7198_first : firstCheck 7198 node7198 = true := by
  cega

/-- The fields `13` to `24` of the node `7198` pass. -/
theorem node7198_second : fieldsCheck 13 12 7198 node7198 = true := by
  cega

/-- The stored value of the node `7199`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7199 : ℕ :=
  consChunk 288 0x800000000002f324a78454c98000000000033958433150697ffffffffffeeba241cdd737 <|
  consChunk 288 0x800000000001585c1280dbab7ffffffffffe9e622f4b3b917ffffffffffe535f66b3ba75 <|
  consChunk 288 0x7fffffffffff327bfaa12496800000000000677c0ad0080e7fffffffffff503a59fb6dfc <|
  consChunk 288 0x800000000000562068da7d537fffffffffffb601b1d384968000000000008b4d32e231b5 <|
  consChunk 288 0x7fffffffffffd12155a8d1697fffffffffffc05e1334c98d8000000000005c11465e75d0 <|
  consChunk 288 0x7fffffffffffdf5fb81bf9da8000000000004142e5e4d73a80000000000002d3d06bba02 <|
  consChunk 288 0x7ffffffffffffaa22f6d12e28000000000002a74774f52987fffffffffffcf9165b8082f <|
  consChunk 288 0x7fffffffffffcfe67f2d49527ffffffffffff4c1a232c8f87fffffffffffdfc699217f7e <|
  consChunk 288 0x8000001167204dc29549dd2c8000000681f77684ef9077607fffffffffffff68a6030de8 <|
  consChunk 288 0x8000000286e72aaf7dd0948b80000002ef848eb2b21d68a4800000085b1a1c1f8527532c <|
  consChunk 288 0x800000002d8d534f5a622fa580000000ac2b872825650b7080000001a03f5300f37b59a8 <|
  consChunk 288 0x800000002a1a508265a0734f800000004b2bb0e9b17b3e6080000000a8860794eb0e0cdf <|
  consChunk 288 0x800000000f290264af3b1972800000001ddba1947c2211558000000014bb0dafef531139 <|
  consChunk 288 0x800000001472ee750546134d800000000024e2edbef6671c800000000e121537748086ae <|
  consChunk 288 0x8000000006a1155d2000f15a8000000007b94b722c86ef0f8000000003d0afeb188e0bd3 <|
  consChunk 288 0x80000000005799d8af79795d8000000007ca7db2590e986c80000000007221249895f069 <|
  consChunk 288 0x8000000000000ab78c7b2a7980000000000e5223f6d3388580000000069bd28ae32d0ca8 <|
  0x80000000001db04d9b05f31980000000001e792bfddf979c8000000000000002c3f340cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7199` pass. -/
theorem node7199_first : firstCheck 7199 node7199 = true := by
  cega

/-- The fields `13` to `24` of the node `7199` pass. -/
theorem node7199_second : fieldsCheck 13 12 7199 node7199 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

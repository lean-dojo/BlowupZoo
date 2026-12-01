/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0294
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2448` to `2455` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2448` to `2455`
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

* `node2448` to `node2455`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2448_first`, `_second` to `node2455_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2448`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2448 : ℕ :=
  consChunk 288 0x7ffffffffffffffd4dab43647ffffffffffffffb1b5bea9c80000000000000017ad659d3 <|
  consChunk 288 0x7ffffffffffffffe9002b10a80000000000000018d4e06de80000000000000023c16b7eb <|
  consChunk 288 0x8000000000000000dd61b17a7fffffffffffffff88a539af8000000000000000e943c192 <|
  consChunk 288 0x7fffffffffffffffc8c48d99800000000000000085435cc87fffffffffffffff6bf9589e <|
  consChunk 288 0x8000000000000000599cefc680000000000000003fed3e7f7fffffffffffffffadf18678 <|
  consChunk 288 0x800000000000000019dc1e3a7fffffffffffffffbdf167f07ffffffffffffffff4d6b848 <|
  consChunk 288 0x80000000000000000cf9830b7fffffffffffffffcbb6ada780000000000000002f06bc4b <|
  consChunk 288 0x800000000000000026fee1b8800000000000000006c8781b80000000000000002f216abc <|
  consChunk 288 0x800000000009ed5c850c3f338000000000396457c8ec26ff7ffffffffffffffffeb15ff4 <|
  consChunk 288 0x800000000000df2f54da37df800000000001c1a335bed7138000000000028b02093b7b0c <|
  consChunk 288 0x80000000000019c1ebd030c68000000000004ba3c4ca0c58800000000000b559f3764efe <|
  consChunk 288 0x800000000000175d758757758000000000001f10cb291d3d8000000000004195636bc4c3 <|
  consChunk 288 0x80000000000005a0021c32dd8000000000000978622b77ec80000000000004686b1f1b5d <|
  consChunk 288 0x8000000000000624db54e2958000000000000029a03117418000000000000a9b70b01050 <|
  consChunk 288 0x80000000000003a6e00bb5b880000000000003001e57b8d480000000000000efdc5672d1 <|
  consChunk 288 0x8000000000000011e14ad966800000000000031a50185ce7800000000000003d2aae32f3 <|
  consChunk 288 0x80000000000000000d52db7980000000000000012a6ff9568000000000000209d3e09c92 <|
  0x80000000000073b5ca8a0680800000000000193a1cfdba108000000000000000126819f1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2448` pass. -/
theorem node2448_first : firstCheck 2448 node2448 = true := by
  cega

/-- The fields `13` to `24` of the node `2448` pass. -/
theorem node2448_second : fieldsCheck 13 12 2448 node2448 = true := by
  cega

/-- The stored value of the node `2449`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2449 : ℕ :=
  consChunk 288 0x7ffffffffffffffd42911b4b7ffffffffffffffb0753cc3180000000000000018157931a <|
  consChunk 288 0x7ffffffffffffffe8a09390d800000000000000193bb31fb8000000000000002455110e0 <|
  consChunk 288 0x8000000000000000e1006da17fffffffffffffff86af9d068000000000000000ed0f87bf <|
  consChunk 288 0x7fffffffffffffffc7d68b68800000000000000087748d907fffffffffffffff6989da36 <|
  consChunk 288 0x80000000000000005b18b97e800000000000000040f03dcb7fffffffffffffffac9667e3 <|
  consChunk 288 0x80000000000000001a4e10717fffffffffffffffbcddf9647ffffffffffffffff4b03690 <|
  consChunk 288 0x80000000000000000d296a657fffffffffffffffcad727c480000000000000002fc4a190 <|
  consChunk 288 0x800000000000000027a06190800000000000000006de2f7180000000000000002fe51a86 <|
  consChunk 288 0x80000000000a131f4bf99a6f800000000039c6b4fa4602467ffffffffffffffffeb115c1 <|
  consChunk 288 0x800000000000e2d45f2a2a5e800000000001c8e64a94a889800000000002956cfe8ea3e7 <|
  consChunk 288 0x8000000000001a2281f290cc8000000000004ce68854173e800000000000b85495370d81 <|
  consChunk 288 0x80000000000017c23636b0268000000000001f9732b3468a80000000000042aca50ae22a <|
  consChunk 288 0x80000000000005b6ace6fb8a80000000000009a213e8294b800000000000047c0ee0087a <|
  consChunk 288 0x800000000000063f0277ee1d800000000000002a1a0fe5b58000000000000ac99c44140d <|
  consChunk 288 0x80000000000003b6fc37480d800000000000030c26fbea8c80000000000000f4584179a3 <|
  consChunk 288 0x80000000000000120ceb52d0800000000000032779e8283e800000000000003deda75922 <|
  consChunk 288 0x80000000000000000d8a978180000000000000012a17f99880000000000002125444ff4e <|
  0x80000000000073f462e5a9ec800000000000195494fed00d8000000000000000127afdc5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2449` pass. -/
theorem node2449_first : firstCheck 2449 node2449 = true := by
  cega

/-- The fields `13` to `24` of the node `2449` pass. -/
theorem node2449_second : fieldsCheck 13 12 2449 node2449 = true := by
  cega

/-- The stored value of the node `2450`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2450 : ℕ :=
  consChunk 288 0x7ffffffffffffffd37359a127ffffffffffffffaf2e8dae1800000000000000188095f4f <|
  consChunk 288 0x7ffffffffffffffe83e6134680000000000000019a549f5580000000000000024ec3b5f9 <|
  consChunk 288 0x8000000000000000e4bce6627fffffffffffffff84ac7ee88000000000000000f0fa9d8d <|
  consChunk 288 0x7fffffffffffffffc6ddc10b800000000000000089b989c47fffffffffffffff6702f39e <|
  consChunk 288 0x80000000000000005ca28fb0800000000000000041f685917fffffffffffffffab2c5677 <|
  consChunk 288 0x80000000000000001ac816db7fffffffffffffffbbc1efde7ffffffffffffffff48d1adc <|
  consChunk 288 0x80000000000000000d568a397fffffffffffffffc9ee879a80000000000000003084e0bc <|
  consChunk 288 0x80000000000000002845b27b800000000000000006f0b44e800000000000000030aeb9bb <|
  consChunk 288 0x80000000000a39bb77a182e080000000003a29e79c38c6c87ffffffffffffffffeb3af2d <|
  consChunk 288 0x800000000000e69d23f9b44e800000000001d0658e70dd48800000000002a02b602e01d4 <|
  consChunk 288 0x8000000000001a86819a10cc8000000000004e38e03556f1800000000000bb6d124e9706 <|
  consChunk 288 0x800000000000182c7392112380000000000020255d1f25d580000000000043d15e805133 <|
  consChunk 288 0x80000000000005cd9907e5fe80000000000009ce9a8707118000000000000491151dce3a <|
  consChunk 288 0x800000000000065a5f4940c4800000000000002a7897ba4a8000000000000afa6f394e69 <|
  consChunk 288 0x80000000000003c820847c6a8000000000000318510d676780000000000000f959631be2 <|
  consChunk 288 0x800000000000001228f9296880000000000003353aa48021800000000000003e9562442b <|
  consChunk 288 0x80000000000000000dc32a7380000000000000012784face800000000000021b1b09c5f1 <|
  0x8000000000007433075b8b60800000000000196f1f25d81f8000000000000000128deff7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2450` pass. -/
theorem node2450_first : firstCheck 2450 node2450 = true := by
  cega

/-- The fields `13` to `24` of the node `2450` pass. -/
theorem node2450_second : fieldsCheck 13 12 2450 node2450 = true := by
  cega

/-- The stored value of the node `2451`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2451 : ℕ :=
  consChunk 288 0x7ffffffffffffffd2ba5d58d7ffffffffffffffade27fe7380000000000000018edf18f1 <|
  consChunk 288 0x7ffffffffffffffe7da3bef38000000000000001a10f3da880000000000000025862d4a0 <|
  consChunk 288 0x8000000000000000e88e4c167fffffffffffffff829f24118000000000000000f4fba34d <|
  consChunk 288 0x7fffffffffffffffc5de255680000000000000008c0c06e37fffffffffffffff646c70e8 <|
  consChunk 288 0x80000000000000005e35d9f68000000000000000430058337fffffffffffffffa9b8b968 <|
  consChunk 288 0x80000000000000001b46af5d7fffffffffffffffba9fcc657ffffffffffffffff46b3fa6 <|
  consChunk 288 0x80000000000000000d82c81c7fffffffffffffffc8fff43d80000000000000003147af4f <|
  consChunk 288 0x800000000000000028ee087380000000000000000701eefb8000000000000000317c9858 <|
  consChunk 288 0x80000000000a6104ed75383580000000003a8de06baf64047ffffffffffffffffeb79da3 <|
  consChunk 288 0x800000000000ea7e106245ee800000000001d80f5ac86738800000000002ab25d543b696 <|
  consChunk 288 0x8000000000001aecdea6c3f78000000000004f95184be41f800000000000be997d81061a <|
  consChunk 288 0x800000000000189a0fced9c180000000000020b8455089dd80000000000044fe969496a8 <|
  consChunk 288 0x80000000000005e4d070d71e80000000000009fccebd27fa80000000000004a6ead9da13 <|
  consChunk 288 0x800000000000067682a4381c800000000000002acb9524a98000000000000b2cdf3a0145 <|
  consChunk 288 0x80000000000003d9e223bbad8000000000000324a281d60c80000000000000fea46eb118 <|
  consChunk 288 0x80000000000000123ea7a3d380000000000003435d200a47800000000000003f322a73f2 <|
  consChunk 288 0x80000000000000000dfc97608000000000000001244247ef800000000000022413a92a09 <|
  0x8000000000007471b2c6a4178000000000001989b94ccaad800000000000000012a0f225

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2451` pass. -/
theorem node2451_first : firstCheck 2451 node2451 = true := by
  cega

/-- The fields `13` to `24` of the node `2451` pass. -/
theorem node2451_second : fieldsCheck 13 12 2451 node2451 = true := by
  cega

/-- The stored value of the node `2452`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2452 : ℕ :=
  consChunk 288 0x7ffffffffffffffd1ff1b3997ffffffffffffffac9210183800000000000000195c970e4 <|
  consChunk 288 0x7ffffffffffffffe774ef9438000000000000001a7dd9e26800000000000000262200d43 <|
  consChunk 288 0x8000000000000000ec69f01c7fffffffffffffff808b85438000000000000000f9073aba <|
  consChunk 288 0x7fffffffffffffffc4dc840c80000000000000008e6463e47fffffffffffffff61cfc5b2 <|
  consChunk 288 0x80000000000000005fcd06308000000000000000440e04f87fffffffffffffffa8421d34 <|
  consChunk 288 0x80000000000000001bc59a627fffffffffffffffb97a98317ffffffffffffffff4480ca4 <|
  consChunk 288 0x80000000000000000db06f8f7fffffffffffffffc80f3f988000000000000000320d4d9f <|
  consChunk 288 0x800000000000000029986cb6800000000000000007142e0e8000000000000000324caa47 <|
  consChunk 288 0x80000000000a88c5ca0102a080000000003af287089d1e087ffffffffffffffffebafdfc <|
  consChunk 288 0x800000000000ee68e0b96b10800000000001dfce0e862f6d800000000002b63f8edf33e9 <|
  consChunk 288 0x8000000000001b544bf09e0780000000000050f42aa56907800000000000c1cda95e9069 <|
  consChunk 288 0x800000000000190870799b59800000000000214c3052bf5e800000000000462e321fb9d4 <|
  consChunk 288 0x80000000000005fc5f149bd08000000000000a2b42f9da0080000000000004bcdab4b8ec <|
  consChunk 288 0x8000000000000692e3ba9e85800000000000002b25c4587d8000000000000b5fa4776f18 <|
  consChunk 288 0x80000000000003ebbd7468e6800000000000033122826e3f8000000000000103ef0f9469 <|
  consChunk 288 0x800000000000001258a16cf980000000000003519fdc93f8800000000000003fd76cd728 <|
  consChunk 288 0x80000000000000000e36e16a800000000000000121d83bc9800000000000022d250de2e4 <|
  0x80000000000074b0659d883280000000000019a463b8fffd800000000000000012b40449

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2452` pass. -/
theorem node2452_first : firstCheck 2452 node2452 = true := by
  cega

/-- The fields `13` to `24` of the node `2452` pass. -/
theorem node2452_second : fieldsCheck 13 12 2452 node2452 = true := by
  cega

/-- The stored value of the node `2453`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2453 : ℕ :=
  consChunk 288 0x7ffffffffffffffd142858a77ffffffffffffffab3e2ed6280000000000000019cb9d4bc <|
  consChunk 288 0x7ffffffffffffffe70f3e8e78000000000000001aeb2f05a80000000000000026bedab5f <|
  consChunk 288 0x8000000000000000f045a0727fffffffffffffff7e756ce58000000000000000fd1288ec <|
  consChunk 288 0x7fffffffffffffffc3dd70a2800000000000000090bb573c7fffffffffffffff5f35f945 <|
  consChunk 288 0x80000000000000006162c2448000000000000000451fd9937fffffffffffffffa6cec421 <|
  consChunk 288 0x80000000000000001c40c8147fffffffffffffffb85539017ffffffffffffffff42106a9 <|
  consChunk 288 0x80000000000000000de1b2fb7fffffffffffffffc7200fa1800000000000000032d5fada <|
  consChunk 288 0x80000000000000002a43f52280000000000000000729a6648000000000000000331cfb2f <|
  consChunk 288 0x80000000000ab0ca5875167880000000003b57bf63ae3bb07ffffffffffffffffebc0163 <|
  consChunk 288 0x800000000000f24fb5d0d3aa800000000001e78cc26350bf800000000002c15c8ca7c853 <|
  consChunk 288 0x8000000000001bbb83a8fe58800000000000524f41ce471e800000000000c4fdca86d4ed <|
  consChunk 288 0x80000000000019750db4705180000000000021dd79f14820800000000000475a4480468e <|
  consChunk 288 0x80000000000006145077581c8000000000000a58917baa7e80000000000004d2339bb734 <|
  consChunk 288 0x80000000000006aefd666e07800000000000002b98a8d96b8000000000000b918002d88f <|
  consChunk 288 0x80000000000003fd32251776800000000000033dd7e2c5198000000000000108ef95dc14 <|
  consChunk 288 0x800000000000001280a5c10e800000000000035fc2fc55c9800000000000004097728911 <|
  consChunk 288 0x80000000000000000e720bc18000000000000001216aa901800000000000023636e32658 <|
  0x80000000000074ef32c9f6d680000000000019bf26e02c71800000000000000012c72065

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2453` pass. -/
theorem node2453_first : firstCheck 2453 node2453 = true := by
  cega

/-- The fields `13` to `24` of the node `2453` pass. -/
theorem node2453_second : fieldsCheck 13 12 2453 node2453 = true := by
  cega

/-- The stored value of the node `2454`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2454 : ℕ :=
  consChunk 288 0x7ffffffffffffffd0854b1f77ffffffffffffffa9e7880f88000000000000001a3a5b98e <|
  consChunk 288 0x7ffffffffffffffe6a9b5f0a8000000000000001b585e786800000000000000275c1c551 <|
  consChunk 288 0x8000000000000000f419f1ae7fffffffffffffff7c5f9b2b80000000000000010115a5b2 <|
  consChunk 288 0x7fffffffffffffffc2e4411c8000000000000000930b90947fffffffffffffff5ca5a206 <|
  consChunk 288 0x800000000000000062f32cda8000000000000000463613d17fffffffffffffffa5634122 <|
  consChunk 288 0x80000000000000001cb53eef7fffffffffffffffb731ca837ffffffffffffffff3f45b61 <|
  consChunk 288 0x80000000000000000e1830327fffffffffffffffc6350dcc800000000000000033a1e925 <|
  consChunk 288 0x80000000000000002aeff9aa80000000000000000743f6bf800000000000000033ec1ee7 <|
  consChunk 288 0x80000000000ad8ecdb17bd1380000000003bbd7025456f017ffffffffffffffffeb95373 <|
  consChunk 288 0x800000000000f6282fdb74b3800000000001ef3bfa1f6ccc800000000002cc67e5702150 <|
  consChunk 288 0x8000000000001c21907d089780000000000053a140882837800000000000c8211c3c649f <|
  consChunk 288 0x80000000000019de03c09313800000000000226965f84742800000000000487e63ad1a0f <|
  consChunk 288 0x800000000000062cad572afd8000000000000a83acde746980000000000004e670b73f5f <|
  consChunk 288 0x80000000000006ca6be914ca800000000000002c30fa972b8000000000000bc1837e54aa <|
  consChunk 288 0x800000000000040de0128309800000000000034ac7b0ab3d800000000000010d6de25e07 <|
  consChunk 288 0x8000000000000012bd9c1392800000000000036d9676980e80000000000000417f94d72a <|
  consChunk 288 0x80000000000000000eae19a38000000000000001239f2e52800000000000023f36f61e0b <|
  0x800000000000752e50553c8380000000000019da1af24444800000000000000012da34e1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2454` pass. -/
theorem node2454_first : firstCheck 2454 node2454 = true := by
  cega

/-- The fields `13` to `24` of the node `2454` pass. -/
theorem node2454_second : fieldsCheck 13 12 2454 node2454 = true := by
  cega

/-- The stored value of the node `2455`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2455 : ℕ :=
  consChunk 288 0x7ffffffffffffffcfc7aded37ffffffffffffffa88e58a408000000000000001aa89116b <|
  consChunk 288 0x7ffffffffffffffe6448c8af8000000000000001bc52e60d80000000000000027f989399 <|
  consChunk 288 0x8000000000000000f7e3f6007fffffffffffffff7a4b21478000000000000001050d6eef <|
  consChunk 288 0x7fffffffffffffffc1f24a8e80000000000000009552f20b7fffffffffffffff5a216212 <|
  consChunk 288 0x8000000000000000647cb9df80000000000000004750d6957fffffffffffffffa4016bee <|
  consChunk 288 0x80000000000000001d21c8b57fffffffffffffffb611217f7ffffffffffffffff3c14a20 <|
  consChunk 288 0x80000000000000000e5493a67fffffffffffffffc54f4aa9800000000000000034713468 <|
  consChunk 288 0x80000000000000002b9c3c2280000000000000000763ca71800000000000000034b985c5 <|
  consChunk 288 0x80000000000b011e8b93b00f80000000003c2388a748f9ab7ffffffffffffffffeb26708 <|
  consChunk 288 0x800000000000f9edddcab194800000000001f6d5483d22e0800000000002d758b0631c65 <|
  consChunk 288 0x8000000000001c860711a6f580000000000054e7f657239a800000000000cb33efcb9df3 <|
  consChunk 288 0x8000000000001a428564974280000000000022eec60bc2ca8000000000004998b2a6de1b <|
  consChunk 288 0x800000000000064579f97a6f8000000000000aac2056bf4980000000000004f9593dab00 <|
  consChunk 288 0x80000000000006e5046fda58800000000000002cf436d1088000000000000bef499e1eb4 <|
  consChunk 288 0x800000000000041d9e3276068000000000000357f43a5cd5800000000000011151518b77 <|
  consChunk 288 0x8000000000000013125b62eb800000000000037b056ff8e3800000000000004295911f7b <|
  consChunk 288 0x80000000000000000eeb0e5d800000000000000128b14a9c80000000000002481d88ca5f <|
  0x800000000000756db8e3a53d80000000000019f53f0faaab800000000000000012ed428d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2455` pass. -/
theorem node2455_first : firstCheck 2455 node2455 = true := by
  cega

/-- The fields `13` to `24` of the node `2455` pass. -/
theorem node2455_second : fieldsCheck 13 12 2455 node2455 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0808
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6560` to `6567` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6560` to `6567`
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

* `node6560` to `node6567`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6560_first`, `_second` to `node6567_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6560`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6560 : ℕ :=
  consChunk 288 0x7ffffffffffffff4f73a2c167fffffffffffffeb5138a1478000000000000003e36d7d52 <|
  consChunk 288 0x7ffffffffffffffa0071163f80000000000000065de7088d80000000000000095505b5bb <|
  consChunk 288 0x80000000000000039b76e7687ffffffffffffffe1076b7578000000000000003bdbc1c6d <|
  consChunk 288 0x7fffffffffffffff17609d1280000000000000022c35935a7ffffffffffffffd9fbf9dcf <|
  consChunk 288 0x8000000000000001786573628000000000000001086f5f587ffffffffffffffeb1ff3f44 <|
  consChunk 288 0x800000000000000067b59d167ffffffffffffffeefc342707fffffffffffffffd3bd6230 <|
  consChunk 288 0x8000000000000000365eefec7fffffffffffffff237313e98000000000000000c1d23526 <|
  consChunk 288 0x8000000000000000a355fb3380000000000000001bc9a0658000000000000000c0f9d7be <|
  consChunk 288 0x8000000000261dd3340eb09c8000000000027a4da895a5ff7ffffffffffffffffb8f03b3 <|
  consChunk 288 0x8000000000037a9b7a371290800000000007436f9ece864e800000000009db103153e761 <|
  consChunk 288 0x8000000000005063ba6ba2e9800000000001369542fc01ba800000000002ef5400043d4e <|
  consChunk 288 0x80000000000060f23c3c513f8000000000007d90bfa13a398000000000010fd56465dfd4 <|
  consChunk 288 0x800000000000170ef40730cb800000000000269951773b8e800000000000122fbbeeabfe <|
  consChunk 288 0x800000000000191c8bed53b980000000000000a0690f17a38000000000002c16def2b15f <|
  consChunk 288 0x8000000000000f2ef2fc29e08000000000000c5725a9a2fe80000000000003dd3e6c446f <|
  consChunk 288 0x80000000000000467912eb1a8000000000000ca956195d8880000000000000e3ad27f747 <|
  consChunk 288 0x80000000000000003afca3fd8000000000000003b329246d8000000000000873da6898c3 <|
  0x800000000000733981fcba8680000000000017aeccab363380000000000000002966f3cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6560` pass. -/
theorem node6560_first : firstCheck 6560 node6560 = true := by
  cega

/-- The fields `13` to `24` of the node `6560` pass. -/
theorem node6560_second : fieldsCheck 13 12 6560 node6560 = true := by
  cega

/-- The stored value of the node `6561`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6561 : ℕ :=
  consChunk 288 0x7ffffffffffffff4cf0284cb7fffffffffffffeb05cbea318000000000000003f34fdc2d <|
  consChunk 288 0x7ffffffffffffff9ea3ea9b98000000000000006753d3d378000000000000009775145cc <|
  consChunk 288 0x8000000000000003a8e4ee0f7ffffffffffffffe092229d18000000000000003cb7dd6de <|
  consChunk 288 0x7fffffffffffffff13ddd4c680000000000000023459b22a7ffffffffffffffd96e473fa <|
  consChunk 288 0x80000000000000017df7496680000000000000010c26ae2d7ffffffffffffffead25caab <|
  consChunk 288 0x800000000000000069434d0b7ffffffffffffffeebd603427fffffffffffffffd33a2b36 <|
  consChunk 288 0x80000000000000003714d2187fffffffffffffff2026059e8000000000000000c4864f56 <|
  consChunk 288 0x8000000000000000a5b213be80000000000000001c1858618000000000000000c3bc71b8 <|
  consChunk 288 0x800000000026a7a1df2991d880000000000284c7040f7c867ffffffffffffffffb942412 <|
  consChunk 288 0x80000000000387833a92b6348000000000075e211ffa93b1800000000009ff390dcdc1e1 <|
  consChunk 288 0x8000000000005194d06d05048000000000013b25f33e5a86800000000002fa3f323e7748 <|
  consChunk 288 0x80000000000062646394cc858000000000007f7214dfed3980000000000113d777f10426 <|
  consChunk 288 0x8000000000001760b6346f63800000000000272fae88adb18000000000001277e10102d2 <|
  consChunk 288 0x800000000000197ae2f2e0c080000000000000a20279ee248000000000002cc0de7a6f1d <|
  consChunk 288 0x8000000000000f6a668ed7f98000000000000c82be6ee4bd80000000000003edc05ade53 <|
  consChunk 288 0x800000000000004710e665418000000000000cd8b8aa73d680000000000000e643a891c6 <|
  consChunk 288 0x80000000000000003be10b1d8000000000000003b6e198418000000000000893086d7316 <|
  0x80000000000073a1de0c58e980000000000017d9c3b0c9658000000000000000296c06ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6561` pass. -/
theorem node6561_first : firstCheck 6561 node6561 = true := by
  cega

/-- The fields `13` to `24` of the node `6561` pass. -/
theorem node6561_second : fieldsCheck 13 12 6561 node6561 = true := by
  cega

/-- The stored value of the node `6562`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6562 : ℕ :=
  consChunk 288 0x7ffffffffffffff4a665bb757fffffffffffffeab98124378000000000000004034c0b11 <|
  consChunk 288 0x7ffffffffffffff9d3db17b580000000000000068cc5b351800000000000000999f335ce <|
  consChunk 288 0x8000000000000003b66a983f7ffffffffffffffe01bbedb18000000000000003d955e766 <|
  consChunk 288 0x7fffffffffffffff1058909080000000000000023c89eb317ffffffffffffffd8dfee9e4 <|
  consChunk 288 0x80000000000000018390f6ee80000000000000010feaf8257ffffffffffffffea849bf4a <|
  consChunk 288 0x80000000000000006acd5b0c7ffffffffffffffee7e1d7b87fffffffffffffffd2b034f5 <|
  consChunk 288 0x800000000000000037d1c2bb7fffffffffffffff1cd542008000000000000000c743c759 <|
  consChunk 288 0x8000000000000000a814357180000000000000001c6cadc78000000000000000c683f7d4 <|
  consChunk 288 0x80000000002732c91eeb79438000000000028f478c33b63b7ffffffffffffffffb95b28a <|
  consChunk 288 0x8000000000039479d699407180000000000778ffcf03041280000000000a23a101b62f4f <|
  consChunk 288 0x80000000000052c783a49fb58000000000013fb7faedd90c800000000003053677836ef7 <|
  consChunk 288 0x80000000000063d637b7787d80000000000081526911de8580000000000117dac2ce23b9 <|
  consChunk 288 0x80000000000017b39a35c43580000000000027c53aeaca7280000000000012bf97606abb <|
  consChunk 288 0x80000000000019d966c6786680000000000000a3c4d8059a8000000000002d6a91ab4392 <|
  consChunk 288 0x8000000000000fa59fb1f0188000000000000caef2d1896780000000000003fdeb9eb0f2 <|
  consChunk 288 0x8000000000000047bfd119fc8000000000000d0838200b5180000000000000e9084252a7 <|
  consChunk 288 0x80000000000000003cc8d1b08000000000000003bdff734980000000000008b26bbb8eb1 <|
  0x800000000000740a74b82b398000000000001804f8f0b59e800000000000000029713072

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6562` pass. -/
theorem node6562_first : firstCheck 6562 node6562 = true := by
  cega

/-- The fields `13` to `24` of the node `6562` pass. -/
theorem node6562_second : fieldsCheck 13 12 6562 node6562 = true := by
  cega

/-- The stored value of the node `6563`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6563 : ℕ :=
  consChunk 288 0x7ffffffffffffff47d7c4e9e7fffffffffffffea6c6fe45f8000000000000004134a0a49 <|
  consChunk 288 0x7ffffffffffffff9bd5a3d498000000000000006a46b6fc78000000000000009bcd54e91 <|
  consChunk 288 0x8000000000000003c3f719147ffffffffffffffdfa4a287c8000000000000003e73260dc <|
  consChunk 288 0x7fffffffffffffff0cd85dc1800000000000000244ba2d657ffffffffffffffd851df125 <|
  consChunk 288 0x80000000000000018929af12800000000000000113bcd87a7ffffffffffffffea37585b0 <|
  consChunk 288 0x80000000000000006c4cfc427ffffffffffffffee3eb84dc7fffffffffffffffd21b5581 <|
  consChunk 288 0x8000000000000000389977a17fffffffffffffff1986d1b88000000000000000ca0b1a43 <|
  consChunk 288 0x8000000000000000aa7aec5680000000000000001cca56658000000000000000c94d30b6 <|
  consChunk 288 0x800000000027beef53cafbc180000000000299bb0c4667f37ffffffffffffffffb90a321 <|
  consChunk 288 0x800000000003a16825fad07f80000000000793e803b7b36f80000000000a4819df63779d <|
  consChunk 288 0x80000000000053f9d5af75ef800000000001443fbc7e8a228000000000031025c2685341 <|
  consChunk 288 0x800000000000654365e86838800000000000832b9c1335088000000000011bd5243812e7 <|
  consChunk 288 0x8000000000001807b51a4d50800000000000285798341d428000000000001305b698d1da <|
  consChunk 288 0x8000000000001a373659632480000000000000a5cdb5559d8000000000002e11db34a5c2 <|
  consChunk 288 0x8000000000000fdfc5b837368000000000000cdbcf2411d1800000000000040d42a08702 <|
  consChunk 288 0x800000000000004896f564868000000000000d376818318180000000000000ec191338a2 <|
  consChunk 288 0x80000000000000003db404bf8000000000000003cadf1e6380000000000008d1db500e2f <|
  0x800000000000747359ba5d678000000000001830765c4e63800000000000000029765fdb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6563` pass. -/
theorem node6563_first : firstCheck 6563 node6563 = true := by
  cega

/-- The fields `13` to `24` of the node `6563` pass. -/
theorem node6563_second : fieldsCheck 13 12 6563 node6563 = true := by
  cega

/-- The stored value of the node `6564`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6564 : ℕ :=
  consChunk 288 0x7ffffffffffffff4545285067fffffffffffffea1ea3441a8000000000000004233d89f8 <|
  consChunk 288 0x7ffffffffffffff9a6c6489d8000000000000006bc23aa1a8000000000000009dfec5e61 <|
  consChunk 288 0x8000000000000003d181b3ea7ffffffffffffffdf2cffbe48000000000000003f509e5a3 <|
  consChunk 288 0x7fffffffffffffff096132b880000000000000024ce4258b7ffffffffffffffd7c496582 <|
  consChunk 288 0x80000000000000018ebcd55d8000000000000001179cbac77ffffffffffffffe9eaea1b8 <|
  consChunk 288 0x80000000000000006dbe8e2d7ffffffffffffffedff585ad7fffffffffffffffd1794c7a <|
  consChunk 288 0x8000000000000000396df7107fffffffffffffff163ddf718000000000000000ccdc9e1b <|
  consChunk 288 0x8000000000000000ace5835580000000000000001d3354068000000000000000cc166e84 <|
  consChunk 288 0x8000000000284be4fab3cc39800000000002a41813ddb9bf7ffffffffffffffffb834f14 <|
  consChunk 288 0x800000000003ae417d219178800000000007aec66129f54c80000000000a6c8aa052eb7d <|
  consChunk 288 0x800000000000552ab47df60e80000000000148b6ce4c33648000000000031b0220bba047 <|
  consChunk 288 0x80000000000066a98cbe912180000000000084fa4bac79578000000000011fc10c27ff2e <|
  consChunk 288 0x800000000000185d13e9ddf680000000000028e57555c81e80000000000013499c1f3357 <|
  consChunk 288 0x8000000000001a93d5a1d97e80000000000000a82d636fc38000000000002eb591c7534b <|
  consChunk 288 0x800000000000101861b0ee678000000000000d095ac663b9800000000000041b7ec355da <|
  consChunk 288 0x80000000000000499fb23ce88000000000000d660c77353f80000000000000ef86867eab <|
  consChunk 288 0x80000000000000003ea2b18d8000000000000003decb7b1b80000000000008f140ee38fe <|
  0x80000000000074dca7ddb99d800000000000185c4815b68b8000000000000000297b8183

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6564` pass. -/
theorem node6564_first : firstCheck 6564 node6564 = true := by
  cega

/-- The fields `13` to `24` of the node `6564` pass. -/
theorem node6564_second : fieldsCheck 13 12 6564 node6564 = true := by
  cega

/-- The stored value of the node `6565`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6565 : ℕ :=
  consChunk 288 0x7ffffffffffffff42ae5329d7fffffffffffffe9d0168c0180000000000000043328f2a9 <|
  consChunk 288 0x7ffffffffffffff9901d24458000000000000006d3f08494800000000000000a033b28ca <|
  consChunk 288 0x8000000000000003df0be44a7ffffffffffffffdeb4cb773800000000000000402ddf332 <|
  consChunk 288 0x7fffffffffffffff05f27a8080000000000000025508c9aa7ffffffffffffffd73802609 <|
  consChunk 288 0x8000000000000001944b1dc980000000000000011b8acbc27ffffffffffffffe99f4610c <|
  consChunk 288 0x80000000000000006f2270e07ffffffffffffffedbff6e857fffffffffffffffd0ca473b <|
  consChunk 288 0x80000000000000003a4f222b7fffffffffffffff12f9f33d8000000000000000cfb874c3 <|
  consChunk 288 0x8000000000000000af54349080000000000000001da77e7a8000000000000000cedff8e0 <|
  consChunk 288 0x800000000028d9b104370fa1800000000002ae626a367ad47ffffffffffffffffb6dd6cb <|
  consChunk 288 0x800000000003bb06c681ee7c800000000007c99c9e80941080000000000a90f597d9fb14 <|
  consChunk 288 0x800000000000565a3de39a538000000000014d1d893d8fc480000000000325cc688bb14c <|
  consChunk 288 0x8000000000006808cff1e46c80000000000086bea5c1139c800000000001239ed548ba3a <|
  consChunk 288 0x80000000000018b3b971cf1d800000000000296ee06aa480800000000000138b530239f7 <|
  consChunk 288 0x8000000000001aef4bd3c7e680000000000000aae38fb01c8000000000002f55c8506a98 <|
  consChunk 288 0x800000000000104f7b633efb8000000000000d3796e866088000000000000428a1d8fdd9 <|
  consChunk 288 0x800000000000004ad9bd7d078000000000000d94281aa89980000000000000f34fd14855 <|
  consChunk 288 0x80000000000000003f94e5918000000000000003f9df037c80000000000009109eb8998a <|
  0x80000000000075464cc1d10380000000000018886666360780000000000000002980a3c2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6565` pass. -/
theorem node6565_first : firstCheck 6565 node6565 = true := by
  cega

/-- The fields `13` to `24` of the node `6565` pass. -/
theorem node6565_second : fieldsCheck 13 12 6565 node6565 = true := by
  cega

/-- The stored value of the node `6566`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6566 : ℕ :=
  consChunk 288 0x7ffffffffffffff40121d4677fffffffffffffe980b5487f8000000000000004431d3e7a <|
  consChunk 288 0x7ffffffffffffff9795089768000000000000006ebe0f974800000000000000a26d25207 <|
  consChunk 288 0x8000000000000003eca1500c7ffffffffffffffde3bbdda4800000000000000410bad489 <|
  consChunk 288 0x7fffffffffffffff02871c2280000000000000025d3051247ffffffffffffffd6ab81fbf <|
  consChunk 288 0x800000000000000199da867b80000000000000011f86f79d7ffffffffffffffe953fe19f <|
  consChunk 288 0x8000000000000000707d03267ffffffffffffffed805f1247fffffffffffffffd010de7e <|
  consChunk 288 0x80000000000000003b3ab6267fffffffffffffff0fb6f74e8000000000000000d29e8a28 <|
  consChunk 288 0x8000000000000000b1c825f980000000000000001e2485838000000000000000d1ac0a75 <|
  consChunk 288 0x800000000029689163afdd27800000000002b8aa9ebb973c7ffffffffffffffffb522150 <|
  consChunk 288 0x800000000003c7c6a621835b800000000007e481bb618b0180000000000ab578b605ed2f <|
  consChunk 288 0x8000000000005789c0ce42de800000000001517b1c49055e8000000000033091533e2d9b <|
  consChunk 288 0x8000000000006963de16c584800000000000887c716f8a818000000000012774d2b86ea2 <|
  consChunk 288 0x800000000000190b9e517e6480000000000029f54aa88d6180000000000013cb95037671 <|
  consChunk 288 0x8000000000001b4a24ec5ef480000000000000addf14154b8000000000002ff3d0700f4f <|
  consChunk 288 0x80000000000010859a3cf2b08000000000000d667eaf5d5c8000000000000434f708c1dc <|
  consChunk 288 0x800000000000004c3b09f4508000000000000dc1fdd8e69780000000000000f762dd9014 <|
  consChunk 288 0x8000000000000000408aae7780000000000000041af3ec1980000000000009300f8e5320 <|
  0x80000000000075b029f1ec2a80000000000018b4c429bdab80000000000000002985ddb4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6566` pass. -/
theorem node6566_first : firstCheck 6566 node6566 = true := by
  cega

/-- The fields `13` to `24` of the node `6566` pass. -/
theorem node6566_second : fieldsCheck 13 12 6566 node6566 = true := by
  cega

/-- The stored value of the node `6567`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6567 : ℕ :=
  consChunk 288 0x7ffffffffffffff3d6ea09407fffffffffffffe9305ed01e800000000000000453369fed <|
  consChunk 288 0x7ffffffffffffff96248be9b8000000000000007040df71d800000000000000a4acd3fc5 <|
  consChunk 288 0x8000000000000003fa557ec67ffffffffffffffddc15fe4280000000000000041eb53621 <|
  consChunk 288 0x7ffffffffffffffeff167f8480000000000000026568956b7ffffffffffffffd61e04eb5 <|
  consChunk 288 0x80000000000000019f75288580000000000000012390f6a57ffffffffffffffe9085739d <|
  consChunk 288 0x800000000000000071d5be3d7ffffffffffffffed40382ac7fffffffffffffffcf518c16 <|
  consChunk 288 0x80000000000000003c2cc5b97fffffffffffffff0c6e07b58000000000000000d58e9e5b <|
  consChunk 288 0x8000000000000000b443323280000000000000001ea66be68000000000000000d47e6106 <|
  consChunk 288 0x800000000029f8ef7bfc7dda800000000002c30ab49d8d3b7ffffffffffffffffb33780c <|
  consChunk 288 0x800000000003d49a8d6599bc800000000007ff9d79e2179d80000000000ada47a81eaa75 <|
  consChunk 288 0x80000000000058bb7a80049580000000000155dc177989bd8000000000033b66f1d66ed3 <|
  consChunk 288 0x8000000000006abf63fc86938000000000008a3a487d93508000000000012b4e07226846 <|
  consChunk 288 0x8000000000001964b33bb6b88000000000002a7b3bd4e1d1800000000000140ba3f520a2 <|
  consChunk 288 0x8000000000001ba55571d34480000000000000b10120d6468000000000003091f51c41fc <|
  consChunk 288 0x80000000000010bba957a9768000000000000d9608a413f48000000000000441029cfad1 <|
  consChunk 288 0x800000000000004db18cfbb58000000000000df0031e975780000000000000fb9fbd7e13 <|
  consChunk 288 0x800000000000000041841a1f80000000000000043fac0e6e800000000000094fc1d95bf1 <|
  0x800000000000761a367b393d80000000000018e15d55abb38000000000000000298b36c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6567` pass. -/
theorem node6567_first : firstCheck 6567 node6567 = true := by
  cega

/-- The fields `13` to `24` of the node `6567` pass. -/
theorem node6567_second : fieldsCheck 13 12 6567 node6567 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

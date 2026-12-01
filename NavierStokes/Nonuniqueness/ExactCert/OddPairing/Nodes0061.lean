/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0049
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `488` to `495` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `488` to `495`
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

* `node0488` to `node0495`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0488_first`, `_second` to `node0495_first`, `_second`: the two tests of a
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

/-- The stored value of the node `488`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0488 : ℕ :=
  consChunk 288 0x8000000000000068ab62a63b7fffffffffffffe429e9e3b080000000000000b7c05b9bbc <|
  consChunk 288 0x7fffffffffffffcbed6f34b3800000000000002ced54d96d7fffffffffffffd29825c836 <|
  consChunk 288 0x7fffffffffffffd0378c206f800000000000000dabc5d4ce7ffffffffffffff0a21ef5b5 <|
  consChunk 288 0x7fffffffffffffedfd53a137800000000000002068f4fb5c800000000000000762b57a64 <|
  consChunk 288 0x7fffffffffffffed8a1f00098000000000000005fe8680997fffffffffffffed1dac44fe <|
  consChunk 288 0x7fffffffffffffea981701128000000000000018893f59867ffffffffffffffd6f1c61ee <|
  consChunk 288 0x7ffffffffffffffb53e9a0fe7ffffffffffffffc04462d398000000000000005d31796e0 <|
  consChunk 288 0x7ffffffffffffffe8c6148677fffffffffffffef1ed2dceb800000000000001706800384 <|
  consChunk 288 0x8000000000345276d00c0a00800000000463f1779723e8e78000000000000005c4905fd6 <|
  consChunk 288 0x80000000004b2dc5c019f14980000000003a5c0344394b1e80000000014598f198555eee <|
  consChunk 288 0x8000000000066d659a0d498e80000000000ab734f7fb622a80000000005ca1a17129727a <|
  consChunk 288 0x800000000024a3bc79a7a71c8000000000048bdc95356cdd800000000046ebdaa4359b20 <|
  consChunk 288 0x8000000000090602e96b699180000000000ba531a8a554a680000000000d4109b5022263 <|
  consChunk 288 0x80000000001c81e3d74e6d7e80000000000568e056f12f7e80000000000e4c59c1971487 <|
  consChunk 288 0x80000000000577eb88bdfb408000000000038fb35fff90a180000000000cf4eb85f93428 <|
  consChunk 288 0x800000000009665a0922893c80000000001b633c10925e088000000000056960345b46cf <|
  consChunk 288 0x800000000000000140bba6c6800000000001ba76912749a0800000000005ddf89e975561 <|
  0x8000000000008de9441cceda8000000000008a4fb64f62088000000000000000078831a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `488` pass. -/
theorem node0488_first : firstCheck 488 node0488 = true := by
  cega

/-- The fields `13` to `24` of the node `488` pass. -/
theorem node0488_second : fieldsCheck 13 12 488 node0488 = true := by
  cega

/-- The stored value of the node `489`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0489 : ℕ :=
  consChunk 288 0x800000000000006a49e25a157fffffffffffffe478c46ecb80000000000000b9faadbca1 <|
  consChunk 288 0x7fffffffffffffcbc34aa9fb800000000000002e24d0abf87fffffffffffffd2c20e841e <|
  consChunk 288 0x7fffffffffffffcfbff61dd3800000000000000e1a5f8f8c7fffffffffffffef7ce80ee1 <|
  consChunk 288 0x7fffffffffffffedeef789a0800000000000002143ae3d9c80000000000000066e957d17 <|
  consChunk 288 0x7fffffffffffffec77551dc980000000000000061a23d9287fffffffffffffedb803d389 <|
  consChunk 288 0x7fffffffffffffeabf318af98000000000000018b33551d97ffffffffffffffd2d97a78a <|
  consChunk 288 0x7ffffffffffffffad36476707ffffffffffffffae9bb164b8000000000000005fca086fe <|
  consChunk 288 0x7ffffffffffffffdb08dac827fffffffffffffef185966f3800000000000001746182528 <|
  consChunk 288 0x800000000032e4be49d652ca800000000463372dacd7318d800000000000000521b19686 <|
  consChunk 288 0x80000000004d192cb0b74f7280000000003873d1b701801a80000000014751400e5f409c <|
  consChunk 288 0x800000000006a3235eb16ff480000000000b9337e946e28d80000000005b056520517e68 <|
  consChunk 288 0x8000000000258818b3b735bd800000000004389844eff3df8000000000467e89d2a0bb05 <|
  consChunk 288 0x80000000000902745406a6bc80000000000ab55d5e6ddafb80000000000d0e71a76f3816 <|
  consChunk 288 0x80000000001c4229dc5daf438000000000058ca7c969622180000000000f36976c7ec8cb <|
  consChunk 288 0x800000000005cefb9a49eabd8000000000037f1871b2c94d80000000000c7286a871af78 <|
  consChunk 288 0x8000000000093a87a9064cd180000000001b313a4887eaad800000000005a43cdcf4dc35 <|
  consChunk 288 0x800000000000000146a8f8138000000000018be684a39db5800000000005fe7311bc4f57 <|
  0x8000000000008e1074662cc48000000000008a6ce3ac675b8000000000000000079a9e8e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `489` pass. -/
theorem node0489_first : firstCheck 489 node0489 = true := by
  cega

/-- The fields `13` to `24` of the node `489` pass. -/
theorem node0489_second : fieldsCheck 13 12 489 node0489 = true := by
  cega

/-- The stored value of the node `490`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0490 : ℕ :=
  consChunk 288 0x800000000000006becc1df977fffffffffffffe4cd1bafb080000000000000bc36ca5338 <|
  consChunk 288 0x7fffffffffffffcb9f85500c800000000000002f5e572c317fffffffffffffd2ef9abc1c <|
  consChunk 288 0x7fffffffffffffcf4d2259cf800000000000000e8a066d527fffffffffffffee51a01da9 <|
  consChunk 288 0x7fffffffffffffede664791880000000000000221b8066c2800000000000000573d35a6f <|
  consChunk 288 0x7fffffffffffffeb62ed35ee800000000000000636308b2c7fffffffffffffee5b91898a <|
  consChunk 288 0x7fffffffffffffeaef9801848000000000000018d78104437ffffffffffffffcee707db8 <|
  consChunk 288 0x7ffffffffffffffa549735977ffffffffffffff9ca100a33800000000000000626059c95 <|
  consChunk 288 0x7ffffffffffffffcce442f807fffffffffffffef1a87f81380000000000000177ca5bb6b <|
  consChunk 288 0x8000000000317d821f2851b28000000004627fc4f123fbac8000000000000004799594ae <|
  consChunk 288 0x80000000004f05dfce5b45fa80000000003690c9be934565800000000148fe3d193672ce <|
  consChunk 288 0x800000000006d89e0ed4496980000000000c7baa9d97d4268000000000596335288bd819 <|
  consChunk 288 0x80000000002662f9ebd7665b800000000003f67190038d17800000000045fffa220e48fc <|
  consChunk 288 0x800000000008fec586b9061e800000000009cd27b996854180000000000cd73e726865c1 <|
  consChunk 288 0x80000000001bf8c457bde564800000000005b08f732c0d3780000000001025f99daf0a6a <|
  consChunk 288 0x80000000000636bf970317b68000000000036f15d3b0d84b80000000000beb190eb83831 <|
  consChunk 288 0x800000000009085e54cd7c8180000000001aefc51c9a1088800000000005e09f11a9a8ac <|
  consChunk 288 0x80000000000000014cb2e8c7800000000001653a66131b438000000000062c1aa8cff9ca <|
  0x8000000000008e37c0104a7e8000000000008a8a1b286d93800000000000000007ad2aae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `490` pass. -/
theorem node0490_first : firstCheck 490 node0490 = true := by
  cega

/-- The fields `13` to `24` of the node `490` pass. -/
theorem node0490_second : fieldsCheck 13 12 490 node0490 = true := by
  cega

/-- The stored value of the node `491`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0491 : ℕ :=
  consChunk 288 0x800000000000006d9445ad277fffffffffffffe52746bca480000000000000be746c9f92 <|
  consChunk 288 0x7fffffffffffffcb8276b0058000000000000030999e69ef7fffffffffffffd3209b2558 <|
  consChunk 288 0x7fffffffffffffcedf18904a800000000000000efabdf26e7fffffffffffffed2027044f <|
  consChunk 288 0x7fffffffffffffede3d7262b8000000000000022f0069d0f800000000000000472a62aef <|
  consChunk 288 0x7fffffffffffffea4d24cebe800000000000000652a5fcc47fffffffffffffef086e29ce <|
  consChunk 288 0x7fffffffffffffeb295b813f8000000000000018f5feb2617ffffffffffffffcb1d09d58 <|
  consChunk 288 0x7ffffffffffffff9d7d7f2c87ffffffffffffff8a5b394ab80000000000000064f43ed59 <|
  consChunk 288 0x7ffffffffffffffbe5cfac357fffffffffffffef258c5d048000000000000017a9c353c5 <|
  consChunk 288 0x8000000000301c03cdb3d0ea800000000461c779d9a196228000000000000003cc864af5 <|
  consChunk 288 0x800000000050f2a818e6d114800000000034b3eb265a481c80000000014aa2053c40850f <|
  consChunk 288 0x8000000000070dd3c07ce42680000000000d70682ebc9099800000000057ba92e8a5ea32 <|
  consChunk 288 0x800000000027336b55153b77800000000003c5a6b4d25e3f8000000000457115ed0eccfc <|
  consChunk 288 0x800000000008faf3c6adf246800000000008ed33be60e25d80000000000c9b88f89a4b9e <|
  consChunk 288 0x80000000001ba609a8334047800000000005d47ab360cf0c8000000000111998920cdec7 <|
  consChunk 288 0x800000000006aea9917503f88000000000035fac9e39c69780000000000b5f90efb29fa6 <|
  consChunk 288 0x800000000008d0497463f4ce80000000001a9f03045a89458000000000061e1971463700 <|
  consChunk 288 0x800000000000000152d9fd338000000000014694b40e0c0380000000000666dfe921ac35 <|
  0x8000000000008e5ed3c994728000000000008aa7095e7533800000000000000007bfd636

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `491` pass. -/
theorem node0491_first : firstCheck 491 node0491 = true := by
  cega

/-- The fields `13` to `24` of the node `491` pass. -/
theorem node0491_second : fieldsCheck 13 12 491 node0491 = true := by
  cega

/-- The stored value of the node `492`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0492 : ℕ :=
  consChunk 288 0x800000000000006f405c085e7fffffffffffffe587425e2380000000000000c0b3a54a7a <|
  consChunk 288 0x7fffffffffffffcb6c392d7b8000000000000031d69ecf907fffffffffffffd3552b5767 <|
  consChunk 288 0x7fffffffffffffce760f8b5e800000000000000f6c77178a7fffffffffffffebe891cc8f <|
  consChunk 288 0x7fffffffffffffede778046f8000000000000023c0fb011680000000000000036b1e8810 <|
  consChunk 288 0x7fffffffffffffe93652979080000000000000066f8009497fffffffffffffefbe94d67e <|
  consChunk 288 0x7fffffffffffffeb6c9902ed80000000000000190e7cd3d77ffffffffffffffc77e925f0 <|
  consChunk 288 0x7ffffffffffffff95d778a097ffffffffffffff77d08bbe98000000000000006785c2416 <|
  consChunk 288 0x7ffffffffffffffaf7884ed17fffffffffffffef3989af508000000000000017cd193ea4 <|
  consChunk 288 0x80000000002ebf876ccb9e1c8000000004610a383530dc5b80000000000000031ad783f6 <|
  consChunk 288 0x800000000052de2d04d02735800000000032de3938796b9780000000014c3ef5695ba20e <|
  consChunk 288 0x80000000000742c63ea5fbfb80000000000e71589b2801ee8000000000560af360a4c300 <|
  consChunk 288 0x800000000027f875b951bfbe800000000003a660bea4063f800000000044d2dd5d65224a <|
  consChunk 288 0x800000000008f6fc26e7bc3a8000000000081620a45cd51480000000000c5b6c2725ff28 <|
  consChunk 288 0x80000000001b4a5a4112fd78800000000005f85215ff63a3800000000012108d8a9c0f39 <|
  consChunk 288 0x800000000007360e6b13b5fa80000000000350dde8e3a35780000000000ad0e1cb114777 <|
  consChunk 288 0x80000000000892beaa95f48a80000000001a3f3184f1a1248000000000065c3ce2bf8f42 <|
  consChunk 288 0x8000000000000001591ebc258000000000013008a3865610800000000006ae9b2614ab9d <|
  0x8000000000008e85681676ba8000000000008ac366bf9473800000000000000007d2a155

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `492` pass. -/
theorem node0492_first : firstCheck 492 node0492 = true := by
  cega

/-- The fields `13` to `24` of the node `492` pass. -/
theorem node0492_second : fieldsCheck 13 12 492 node0492 = true := by
  cega

/-- The stored value of the node `493`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0493 : ℕ :=
  consChunk 288 0x8000000000000070f09fbb887fffffffffffffe5ecb46a8480000000000000c2f4d78eec <|
  consChunk 288 0x7fffffffffffffcb5cab1dfc800000000000003315919dc57fffffffffffffd38dafae06 <|
  consChunk 288 0x7fffffffffffffce126cbc4e800000000000000fdf1079977fffffffffffffeaab29fab6 <|
  consChunk 288 0x7fffffffffffffedf15b174680000000000000248e36b9e080000000000000025d26afa0 <|
  consChunk 288 0x7fffffffffffffe81ee6536e80000000000000068cbc74117ffffffffffffff07de2ec7f <|
  consChunk 288 0x7fffffffffffffebb979937c800000000000001920bc86a47ffffffffffffffc40f3133d <|
  consChunk 288 0x7ffffffffffffff8e5c0e6957ffffffffffffff65066f06a8000000000000006a151e0d4 <|
  consChunk 288 0x7ffffffffffffffa03d2ff887fffffffffffffef5697b25d8000000000000017e65d5e72 <|
  consChunk 288 0x80000000002d677cd8aafe1580000000046044823be06617800000000000000264e72480 <|
  consChunk 288 0x800000000054c72cc2ebc992800000000031108ceeb81fbb80000000014dd72042114425 <|
  consChunk 288 0x8000000000077775ffd8c28c80000000000f7e61b8fe034f80000000005453f6ade21ca9 <|
  consChunk 288 0x800000000028b1347197cf0a80000000000398b023397011800000000044263ca6c02280 <|
  consChunk 288 0x800000000008f2db6785f07580000000000748917211e34080000000000c170d0c591ae8 <|
  consChunk 288 0x80000000001ae61a4f85ac228000000000061c01626228da80000000001309ec83c62434 <|
  consChunk 288 0x800000000007cc27fe909e3180000000000342aabd96bc1780000000000a3ffceecccd0c <|
  consChunk 288 0x800000000008503fb36b1dfe800000000019d0a8776eb0e38000000000069a9b5e931db6 <|
  consChunk 288 0x80000000000000015f81aef0800000000001219a68b83486800000000007030c72108c50 <|
  0x8000000000008eab3fbe0cbc8000000000008adef5ffa766800000000000000007e58c39

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `493` pass. -/
theorem node0493_first : firstCheck 493 node0493 = true := by
  cega

/-- The fields `13` to `24` of the node `493` pass. -/
theorem node0493_second : fieldsCheck 13 12 493 node0493 = true := by
  cega

/-- The stored value of the node `494`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0494 : ℕ :=
  consChunk 288 0x8000000000000072a46cdea47fffffffffffffe65702040180000000000000c538a48107 <|
  consChunk 288 0x7fffffffffffffcb537cdfcb800000000000003456e140767fffffffffffffd3cac3624d <|
  consChunk 288 0x7fffffffffffffcdb4b9b1318000000000000010525a71697fffffffffffffe96861b853 <|
  consChunk 288 0x7fffffffffffffee018407ba800000000000002557ab25968000000000000001488b650d <|
  consChunk 288 0x7fffffffffffffe70763c16f8000000000000006aa59df1c7ffffffffffffff1461dae24 <|
  consChunk 288 0x7fffffffffffffec102f26ba80000000000000192c752d7e7ffffffffffffffc0d2e00a6 <|
  consChunk 288 0x7ffffffffffffff870f9a6527ffffffffffffff5201d72518000000000000006ca2a7b05 <|
  consChunk 288 0x7ffffffffffffff90b1f3f237fffffffffffffef7cc3aa248000000000000017f5509a75 <|
  consChunk 288 0x80000000002c139da5c9d04a80000000045f74355735653f8000000000000001ab1c3569 <|
  consChunk 288 0x800000000056acb07e800b3a80000000002f4b7237e4711a80000000014f6bd40a696eb4 <|
  consChunk 288 0x800000000007abdd52a0881a80000000001097562da51875800000000052959502c452cf <|
  consChunk 288 0x8000000000295ce8682e82f68000000000039c8dedde7e578000000000436be90c348b52 <|
  consChunk 288 0x800000000008ee8de5cad2bb8000000000068530d734f8a080000000000bcea17bd91784 <|
  consChunk 288 0x80000000001a79ac825bded88000000000063f7583e8c43380000000001404bda611fdb3 <|
  consChunk 288 0x8000000000087018a821d2108000000000033514075d2978800000000009adcbec125e50 <|
  consChunk 288 0x800000000008095b7e8e780d80000000001953dc695eae51800000000006d8caf071c7e5 <|
  consChunk 288 0x8000000000000001660361868000000000011b3f0113946180000000000763db7bd95dcf <|
  0x8000000000008ed037db42128000000000008af994267f8a800000000000000007f89713

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `494` pass. -/
theorem node0494_first : firstCheck 494 node0494 = true := by
  cega

/-- The fields `13` to `24` of the node `494` pass. -/
theorem node0494_second : fieldsCheck 13 12 494 node0494 = true := by
  cega

/-- The stored value of the node `495`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0495 : ℕ :=
  consChunk 288 0x80000000000000745b0343e47fffffffffffffe6c573f81680000000000000c77fc8e098 <|
  consChunk 288 0x7fffffffffffffcb5048f10780000000000000359b0ed2327fffffffffffffd40d1aac03 <|
  consChunk 288 0x7fffffffffffffcd5d91a0328000000000000010c61e35297fffffffffffffe820bf58fe <|
  consChunk 288 0x7fffffffffffffee17ed9e3b80000000000000261d55a1c880000000000000002d0bb19a <|
  consChunk 288 0x7fffffffffffffe5f05991168000000000000006c85680977ffffffffffffff216fc896b <|
  consChunk 288 0x7fffffffffffffec70eea8438000000000000019315a7c627ffffffffffffffbdcdd769a <|
  consChunk 288 0x7ffffffffffffff7ff63f1217ffffffffffffff3ec796f8b8000000000000006f2eb6c00 <|
  consChunk 288 0x7ffffffffffffff80de3e6c47fffffffffffffefac1278458000000000000017f9ba8e9d <|
  consChunk 288 0x80000000002ac3fa1b4fd85180000000045e9901eb66c3228000000000000000ede4e175 <|
  consChunk 288 0x8000000000588e30f39aa30980000000002d8f17ce21abc9800000000150fd4ca88765ab <|
  consChunk 288 0x800000000007dfece1d5e99a800000000011bbe6c826c170800000000050d03794c1f69b <|
  consChunk 288 0x800000000029fb04e0aa5f08800000000003b1e0dcb18424800000000042a44c7ae50c4d <|
  consChunk 288 0x800000000008ea0fa185f108800000000005ccb07e6f8f4f80000000000b8273c1121e31 <|
  consChunk 288 0x80000000001a056f104b8194800000000006629ad6c46ec8800000000014fff866ddb5c8 <|
  consChunk 288 0x80000000000920ef701045f8800000000003281a81436df98000000000091b2deb6c96e7 <|
  consChunk 288 0x800000000007beae049efa21800000000018c95f7324f2a880000000000716685e14ef96 <|
  consChunk 288 0x80000000000000016ca462828000000000011cdba2bbc20f800000000007d097752bce3d <|
  0x8000000000008ef44a8091ae8000000000008b133b33a4058000000000000000080bc212

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `495` pass. -/
theorem node0495_first : firstCheck 495 node0495 = true := by
  cega

/-- The fields `13` to `24` of the node `495` pass. -/
theorem node0495_second : fieldsCheck 13 12 495 node0495 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

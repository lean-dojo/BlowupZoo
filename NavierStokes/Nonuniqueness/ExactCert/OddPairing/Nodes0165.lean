/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0153
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1320` to `1327` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1320` to `1327`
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

* `node1320` to `node1327`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1320_first`, `_second` to `node1327_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1320`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1320 : ℕ :=
  consChunk 288 0x80000000000000040a78cd37800000000000001640cdbe977fffffffffffffec2e2087d9 <|
  consChunk 288 0x80000000000000034a4665a37ffffffffffffffb816bbf8c7ffffffffffffff9cd28d4a5 <|
  consChunk 288 0x7ffffffffffffffe1980d7a38000000000000001c782485f7ffffffffffffffd6b216876 <|
  consChunk 288 0x8000000000000000e7d9e7fc7fffffffffffffff097272c28000000000000001d168d5d4 <|
  consChunk 288 0x7fffffffffffffff431f85ae7fffffffffffffff4b8209128000000000000000e54576e0 <|
  consChunk 288 0x7fffffffffffffffc8279f8b8000000000000000d443cdfc7fffffffffffffffffc89e34 <|
  consChunk 288 0x7fffffffffffffffe4b906ca80000000000000007edce0947fffffffffffffff91f67732 <|
  consChunk 288 0x7fffffffffffffffa19be9c47fffffffffffffffe3214c047fffffffffffffff79592cd5 <|
  consChunk 288 0x80000000000000009926407280000000000000008c31e9197ffffffffffffffffc991e0a <|
  consChunk 288 0x800000000000000053035948800000000000000067b3286b80000000000000008af59782 <|
  consChunk 288 0x800000000000000006151b4a800000000000000032fd10ca800000000000000044e1b980 <|
  consChunk 288 0x800000000000000012f7089680000000000000001df4cbc48000000000000000289b84f5 <|
  consChunk 288 0x80000000000000000062781980000000000000000d4dd0a380000000000000000710098e <|
  consChunk 288 0x80000000000000000430d7e08000000000000000014300bc80000000000000000a04ab20 <|
  consChunk 288 0x800000000000000004da03e0800000000000000000865eee8000000000000000048b2cdc <|
  consChunk 288 0x80000000000000000105bcfd80000000000000000277e65d800000000000000000eaafae <|
  consChunk 288 0x80000000000000024da6f0c8800000000000000000a7b6a880000000000000000134b0ee <|
  0x80000000000000a04fa6fd5e800000000000076947edd8578000000000000001a7a016f2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1320` pass. -/
theorem node1320_first : firstCheck 1320 node1320 = true := by
  cega

/-- The fields `13` to `24` of the node `1320` pass. -/
theorem node1320_second : fieldsCheck 13 12 1320 node1320 = true := by
  cega

/-- The stored value of the node `1321`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1321 : ℕ :=
  consChunk 288 0x8000000000000003f94d354d8000000000000015e66061c97fffffffffffffec7eb020da <|
  consChunk 288 0x80000000000000033c50fbae7ffffffffffffffb9443df7a7ffffffffffffff9e6eb8e19 <|
  consChunk 288 0x7ffffffffffffffe21bffc058000000000000001c01f393b7ffffffffffffffd7628be51 <|
  consChunk 288 0x8000000000000000e3f16fdc7fffffffffffffff0dc064578000000000000001c98faf6b <|
  consChunk 288 0x7fffffffffffffff4667bee77fffffffffffffff4e54178d8000000000000000e14c6087 <|
  consChunk 288 0x7fffffffffffffffc945074f8000000000000000d0c1d06e7fffffffffffffffffedac56 <|
  consChunk 288 0x7fffffffffffffffe506a41480000000000000007ca746447fffffffffffffff93adc4f3 <|
  consChunk 288 0x7fffffffffffffffa325c52a7fffffffffffffffe374e1357fffffffffffffff7b94eef4 <|
  consChunk 288 0x800000000000000094ff001e800000000000000085d16c097ffffffffffffffffcc1b8b2 <|
  consChunk 288 0x8000000000000000588e8ec180000000000000006af6b77780000000000000008a25654c <|
  consChunk 288 0x8000000000000000070ec39980000000000000003a6a263880000000000000004c43776c <|
  consChunk 288 0x800000000000000017cec0c0800000000000000024ca76c780000000000000003062eaef <|
  consChunk 288 0x8000000000000000003d7d318000000000000000110d91368000000000000000090d7dd8 <|
  consChunk 288 0x80000000000000000476f88780000000000000000222cc9780000000000000000c9ec9c7 <|
  consChunk 288 0x8000000000000000060bd6da800000000000000000514ce48000000000000000067a38f2 <|
  consChunk 288 0x800000000000000001b975ef8000000000000000025cbb3a8000000000000000019f91b8 <|
  consChunk 288 0x800000000000000244644b5880000000000000000120f631800000000000000000eca643 <|
  0x80000000000000bc7c11a5098000000000000759ce990aef8000000000000001a7a30cbb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1321` pass. -/
theorem node1321_first : firstCheck 1321 node1321 = true := by
  cega

/-- The fields `13` to `24` of the node `1321` pass. -/
theorem node1321_second : fieldsCheck 13 12 1321 node1321 = true := by
  cega

/-- The stored value of the node `1322`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1322 : ℕ :=
  consChunk 288 0x8000000000000003e91ffcab80000000000000158e2e01357fffffffffffffeccd39db54 <|
  consChunk 288 0x80000000000000032f2680667ffffffffffffffba633df537ffffffffffffff9ff9d821a <|
  consChunk 288 0x7ffffffffffffffe2964127d8000000000000001b908a7a07ffffffffffffffd8081c719 <|
  consChunk 288 0x8000000000000000e04f01357fffffffffffffff11a63f998000000000000001c241363a <|
  consChunk 288 0x7fffffffffffffff49638f687fffffffffffffff511d29318000000000000000ddace255 <|
  consChunk 288 0x7fffffffffffffffca2eb2728000000000000000cd70f1f67ffffffffffffffffff56314 <|
  consChunk 288 0x7fffffffffffffffe56c54d280000000000000007aa59ab27fffffffffffffff95606cf7 <|
  consChunk 288 0x7fffffffffffffffa49e814f7fffffffffffffffe3e0843d7fffffffffffffff7db003d8 <|
  consChunk 288 0x80000000000000006dfbc124800000000000000060c0f0cb7ffffffffffffffffcd4b21b <|
  consChunk 288 0x8000000000000000479de0f7800000000000000053b974118000000000000000683ad7e8 <|
  consChunk 288 0x80000000000000000614cdfa8000000000000000325d2af380000000000000003fb4679f <|
  consChunk 288 0x800000000000000015d60b2c800000000000000021231a4180000000000000002a883e5b <|
  consChunk 288 0x80000000000000000012ffe480000000000000000fda5800800000000000000008612f50 <|
  consChunk 288 0x80000000000000000399ad18800000000000000002479bc580000000000000000b9953b3 <|
  consChunk 288 0x8000000000000000058b3ccb80000000000000000015ea5980000000000000000662a6eb <|
  consChunk 288 0x800000000000000001da7e27800000000000000001b65f7b800000000000000001c37713 <|
  consChunk 288 0x80000000000000023b49589a80000000000000000135b5fe8000000000000000007e9334 <|
  0x80000000000000be44bab874800000000000074a7de1a9758000000000000001a7a556d2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1322` pass. -/
theorem node1322_first : firstCheck 1322 node1322 = true := by
  cega

/-- The fields `13` to `24` of the node `1322` pass. -/
theorem node1322_second : fieldsCheck 13 12 1322 node1322 = true := by
  cega

/-- The stored value of the node `1323`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1323 : ℕ :=
  consChunk 288 0x8000000000000003d9f69aaf80000000000000153837b47b7fffffffffffffed19bdd221 <|
  consChunk 288 0x800000000000000322cb48267ffffffffffffffbb73769df7ffffffffffffffa173a0721 <|
  consChunk 288 0x7ffffffffffffffe30698cbe8000000000000001b23fe6c07ffffffffffffffd8a2876fb <|
  consChunk 288 0x8000000000000000dcf406c77fffffffffffffff1521609f8000000000000001bb80eaed <|
  consChunk 288 0x7fffffffffffffff4c10ff3a7fffffffffffffff53dd7c6e8000000000000000da6988a7 <|
  consChunk 288 0x7fffffffffffffffcae30bd98000000000000000ca5236137fffffffffffffffffdefaaf <|
  consChunk 288 0x7fffffffffffffffe5ead6cb800000000000000078d953937fffffffffffffff970e9340 <|
  consChunk 288 0x7fffffffffffffffa605b58c7fffffffffffffffe46509b47fffffffffffffff7fa9b10a <|
  consChunk 288 0x8000000000000000443002e280000000000000003b7614337ffffffffffffffffcd15dcf <|
  consChunk 288 0x80000000000000002e3bd9f88000000000000000352538c78000000000000000411f0f00 <|
  consChunk 288 0x800000000000000003f447cc8000000000000000219774f9800000000000000029a56336 <|
  consChunk 288 0x80000000000000000eb8f4348000000000000000160d6b2580000000000000001be34299 <|
  consChunk 288 0x800000000000000000058fa380000000000000000aba05a48000000000000000059c09a0 <|
  consChunk 288 0x8000000000000000024ff3bd80000000000000000194124f800000000000000007d1d8d3 <|
  consChunk 288 0x800000000000000003c5fa7c80000000000000000004a2a58000000000000000045ace66 <|
  consChunk 288 0x8000000000000000014ec6d28000000000000000010d97d48000000000000000013975b4 <|
  consChunk 288 0x800000000000000232555ea2800000000000000000d536a180000000000000000044da6b <|
  0x80000000000000a72e0773c4800000000000073b6d8c8c4d8000000000000001a7a16695

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1323` pass. -/
theorem node1323_first : firstCheck 1323 node1323 = true := by
  cega

/-- The fields `13` to `24` of the node `1323` pass. -/
theorem node1323_second : fieldsCheck 13 12 1323 node1323 = true := by
  cega

/-- The stored value of the node `1324`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1324 : ℕ :=
  consChunk 288 0x8000000000000003cbad3e9b8000000000000014e4547f497fffffffffffffed646358b8 <|
  consChunk 288 0x80000000000000031722f76f7ffffffffffffffbc76cbf8b7ffffffffffffffa2de1a73f <|
  consChunk 288 0x7ffffffffffffffe36e81ffa8000000000000001abbc00717ffffffffffffffd9335cdb2 <|
  consChunk 288 0x8000000000000000d9d5d1f47fffffffffffffff1842a3658000000000000001b53a456a <|
  consChunk 288 0x7fffffffffffffff4e7c4c107fffffffffffffff56949ef88000000000000000d774436c <|
  consChunk 288 0x7fffffffffffffffcb6b33188000000000000000c75ed7497fffffffffffffffffb028f1 <|
  consChunk 288 0x7fffffffffffffffe67d2a448000000000000000773a312f7fffffffffffffff98b7c2ba <|
  consChunk 288 0x7fffffffffffffffa75d68f07fffffffffffffffe4fd7ec47fffffffffffffff818684db <|
  consChunk 288 0x80000000000000003a2bd870800000000000000034c5d4ef7ffffffffffffffffcbbd24f <|
  consChunk 288 0x8000000000000000218194b78000000000000000288e8ad48000000000000000352d5555 <|
  consChunk 288 0x8000000000000000026d43c88000000000000000161a623d80000000000000001c6ef7aa <|
  consChunk 288 0x80000000000000000863c9c780000000000000000cbc28db8000000000000000108e782d <|
  consChunk 288 0x800000000000000000200335800000000000000005f0e4028000000000000000030a007b <|
  consChunk 288 0x800000000000000001ab4ee18000000000000000009cb8b38000000000000000046d6fac <|
  consChunk 288 0x800000000000000002368bcc8000000000000000002b7f9f80000000000000000211dfea <|
  consChunk 288 0x8000000000000000008a78bb800000000000000000edf99b800000000000000000738fd4 <|
  consChunk 288 0x80000000000000022987a7428000000000000000004f03fb8000000000000000006f6682 <|
  0x80000000000000aa5d8b0e23800000000000072c878cdd178000000000000001a79c113d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1324` pass. -/
theorem node1324_first : firstCheck 1324 node1324 = true := by
  cega

/-- The fields `13` to `24` of the node `1324` pass. -/
theorem node1324_second : fieldsCheck 13 12 1324 node1324 = true := by
  cega

/-- The stored value of the node `1325`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1325 : ℕ :=
  consChunk 288 0x8000000000000003bdfec92d8000000000000014923934317fffffffffffffedad715374 <|
  consChunk 288 0x80000000000000030bf6d1887ffffffffffffffbd70e0d287ffffffffffffffa43d30d99 <|
  consChunk 288 0x7ffffffffffffffe3d0d70a08000000000000001a56ba6db7ffffffffffffffd9bda40a9 <|
  consChunk 288 0x8000000000000000d6dfffd87fffffffffffffff1b2a927a8000000000000001af4550cc <|
  consChunk 288 0x7fffffffffffffff50bd24327fffffffffffffff594194ba8000000000000000d4b194c2 <|
  consChunk 288 0x7fffffffffffffffcbd8e6178000000000000000c489c8057fffffffffffffffff73d114 <|
  consChunk 288 0x7fffffffffffffffe719ba45800000000000000075b81c9b7fffffffffffffff9a5b0fd9 <|
  consChunk 288 0x7fffffffffffffffa8a9a0ea7fffffffffffffffe5a04eda7fffffffffffffff834f52a9 <|
  consChunk 288 0x80000000000000005896921280000000000000005291c4547ffffffffffffffffc9bf843 <|
  consChunk 288 0x80000000000000002c3899e7800000000000000038a0566580000000000000004e9c4302 <|
  consChunk 288 0x800000000000000002c2c2318000000000000000199ae4fb800000000000000023356924 <|
  consChunk 288 0x80000000000000000820f4f980000000000000000cf2d3a5800000000000000011f24e55 <|
  consChunk 288 0x8000000000000000004cadda8000000000000000057d23bb800000000000000002cdd9d6 <|
  consChunk 288 0x80000000000000000236bf0d8000000000000000002d955c80000000000000000441023d <|
  consChunk 288 0x8000000000000000022bd86e8000000000000000006ac2d58000000000000000016c8ed9 <|
  consChunk 288 0x80000000000000000030188480000000000000000173441080000000000000000014c638 <|
  consChunk 288 0x800000000000000220df7ff58000000000000000001175a5800000000000000000dc59f2 <|
  0x80000000000000ac34253968800000000000071dbbcd204c8000000000000001a798f2e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1325` pass. -/
theorem node1325_first : firstCheck 1325 node1325 = true := by
  cega

/-- The fields `13` to `24` of the node `1325` pass. -/
theorem node1325_second : fieldsCheck 13 12 1325 node1325 = true := by
  cega

/-- The stored value of the node `1326`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1326 : ℕ :=
  consChunk 288 0x8000000000000003b093db0680000000000000144187a4517fffffffffffffedf53fd4fe <|
  consChunk 288 0x80000000000000030101a31d7ffffffffffffffbe664d2617ffffffffffffffa595d8a4b <|
  consChunk 288 0x7ffffffffffffffe431314e580000000000000019f38eccc7ffffffffffffffda4532813 <|
  consChunk 288 0x8000000000000000d3f8ee367fffffffffffffff1e0240d08000000000000001a96f68d5 <|
  consChunk 288 0x7fffffffffffffff52f173307fffffffffffffff5be31bbd8000000000000000d1fe9a9b <|
  consChunk 288 0x7fffffffffffffffcc4295de8000000000000000c1c289747fffffffffffffffff379a61 <|
  consChunk 288 0x7fffffffffffffffe7b47dda8000000000000000743eb0a27fffffffffffffff9bf7542b <|
  consChunk 288 0x7fffffffffffffffa9ef83307fffffffffffffffe64165187fffffffffffffff850f46b4 <|
  consChunk 288 0x800000000000000086e832b880000000000000007ccc28157ffffffffffffffffc7bc9f8 <|
  consChunk 288 0x800000000000000045e31aed8000000000000000587a8f09800000000000000078f2ee07 <|
  consChunk 288 0x800000000000000004b06add80000000000000002974a3cd800000000000000038aac456 <|
  consChunk 288 0x80000000000000000e3a229e8000000000000000169c985480000000000000001f01bb1d <|
  consChunk 288 0x8000000000000000006717f6800000000000000009cadba48000000000000000051e31c9 <|
  consChunk 288 0x8000000000000000038350b7800000000000000000a268bb8000000000000000077a98e3 <|
  consChunk 288 0x800000000000000003b4415e8000000000000000008ed56b800000000000000002f5d03f <|
  consChunk 288 0x8000000000000000008ac2ed80000000000000000231e3b58000000000000000006b1fd0 <|
  consChunk 288 0x8000000000000002185c39d28000000000000000004f095980000000000000000133706d <|
  0x80000000000000ac95e5ac19800000000000070f05386dbd8000000000000001a7993043

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1326` pass. -/
theorem node1326_first : firstCheck 1326 node1326 = true := by
  cega

/-- The fields `13` to `24` of the node `1326` pass. -/
theorem node1326_second : fieldsCheck 13 12 1326 node1326 = true := by
  cega

/-- The stored value of the node `1327`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1327 : ℕ :=
  consChunk 288 0x8000000000000003a315a21b8000000000000013f1e1bdf97fffffffffffffee3c263065 <|
  consChunk 288 0x8000000000000002f5fea5237ffffffffffffffbf5ba224b7ffffffffffffffa6ed029a8 <|
  consChunk 288 0x7ffffffffffffffe4932244b8000000000000001990df1967ffffffffffffffdacdd8685 <|
  consChunk 288 0x8000000000000000d10743a67fffffffffffffff20f263eb8000000000000001a3862938 <|
  consChunk 288 0x7fffffffffffffff5536e7167fffffffffffffff5e77fdee8000000000000000cf389cf7 <|
  consChunk 288 0x7fffffffffffffffccbe84be8000000000000000bef8b73d7fffffffffffffffff08f629 <|
  consChunk 288 0x7fffffffffffffffe84199a9800000000000000072b9a4e57fffffffffffffff9d8b7592 <|
  consChunk 288 0x7fffffffffffffffab343c2a7fffffffffffffffe6d4d0bf7fffffffffffffff86d17e9f <|
  consChunk 288 0x80000000000000009f50ed9a800000000000000090fed37b7ffffffffffffffffc652671 <|
  consChunk 288 0x80000000000000005993874e80000000000000006e1cdfd6800000000000000091a171aa <|
  consChunk 288 0x800000000000000006a15184800000000000000038c04c3580000000000000004b4f5947 <|
  consChunk 288 0x800000000000000015b5b1d3800000000000000021d4716380000000000000002d0c72a8 <|
  consChunk 288 0x80000000000000000059be7580000000000000000f5722f480000000000000000816c801 <|
  consChunk 288 0x800000000000000004819ca28000000000000000019b56f980000000000000000b786f15 <|
  consChunk 288 0x8000000000000000059013dd8000000000000000007a5a838000000000000000056be608 <|
  consChunk 288 0x8000000000000000015065ea8000000000000000028e431b8000000000000000012fa9bc <|
  consChunk 288 0x80000000000000020ffd297f800000000000000000d503cd8000000000000000012dcfbe <|
  0x80000000000000ac63d4458880000000000007006210f33a8000000000000001a79d2eaf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1327` pass. -/
theorem node1327_first : firstCheck 1327 node1327 = true := by
  cega

/-- The fields `13` to `24` of the node `1327` pass. -/
theorem node1327_second : fieldsCheck 13 12 1327 node1327 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

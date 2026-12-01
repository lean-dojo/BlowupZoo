/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0804
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6528` to `6535` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6528` to `6535`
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

* `node6528` to `node6535`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6528_first`, `_second` to `node6535_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6528`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6528 : ℕ :=
  consChunk 288 0x7ffffffffffffff8fe06d1767ffffffffffffff2e5454ea080000000000000025baedfbc <|
  consChunk 288 0x7ffffffffffffffc3424be6e80000000000000040b5c48f88000000000000005e916e1b0 <|
  consChunk 288 0x800000000000000248d139bd7ffffffffffffffec97c8688800000000000000261ae8445 <|
  consChunk 288 0x7fffffffffffffff6db40f0f80000000000000016004969e7ffffffffffffffe7d9a5745 <|
  consChunk 288 0x8000000000000000ed6462738000000000000000a7c355ad7fffffffffffffff2aca4248 <|
  consChunk 288 0x800000000000000042a7f8397fffffffffffffff531a85407fffffffffffffffe37ee681 <|
  consChunk 288 0x8000000000000000221e53f27fffffffffffffff753be62680000000000000007b4e1bf0 <|
  consChunk 288 0x8000000000000000672a54a7800000000000000011c4368180000000000000007ae7876f <|
  consChunk 288 0x8000000000184c1cc839c03b8000000000017be33f8a61bc7ffffffffffffffffcd92bdb <|
  consChunk 288 0x800000000002371f969ae349800000000004a011ea5eac7b8000000000064681529a1268 <|
  consChunk 288 0x80000000000032a9cd5579a9800000000000c5eede959bd4800000000001de1b420cac90 <|
  consChunk 288 0x8000000000003da9e20b8ee18000000000004fec1f6d4a5f800000000000ad0188a1387a <|
  consChunk 288 0x8000000000000eb27d38c96880000000000018944a92a1918000000000000b81d29ac16e <|
  consChunk 288 0x8000000000000ffde2465e438000000000000066853d043f8000000000001bfb5ec84c29 <|
  consChunk 288 0x800000000000099dcc7322b280000000000007e0248a908d8000000000000273827eca5c <|
  consChunk 288 0x800000000000002d5feb61bd800000000000081197887263800000000000009028a8bb3a <|
  consChunk 288 0x8000000000000000245ab41e80000000000000021628304a800000000000055f9ef4e8cb <|
  0x80000000000066b5bb8e59c480000000000012d1a4ea274b800000000000000028defc7b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6528` pass. -/
theorem node6528_first : firstCheck 6528 node6528 = true := by
  cega

/-- The fields `13` to `24` of the node `6528` pass. -/
theorem node6528_second : fieldsCheck 13 12 6528 node6528 = true := by
  cega

/-- The stored value of the node `6529`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6529 : ℕ :=
  consChunk 288 0x7ffffffffffffff8e444d5617ffffffffffffff2b4a5a1a28000000000000002651594d1 <|
  consChunk 288 0x7ffffffffffffffc262e1d4980000000000000041a22ba7a8000000000000005fee70dba <|
  consChunk 288 0x80000000000000025126b7be7ffffffffffffffec4eeef8380000000000000026a471454 <|
  consChunk 288 0x7fffffffffffffff6ba181e18000000000000001650471b87ffffffffffffffe782cf25f <|
  consChunk 288 0x8000000000000000f0c74bb48000000000000000aa35fe3f7fffffffffffffff27d99148 <|
  consChunk 288 0x800000000000000043852f4e7fffffffffffffff50a69d0a7fffffffffffffffe30aca31 <|
  consChunk 288 0x800000000000000022ab9d0b7fffffffffffffff7341849680000000000000007d1863b9 <|
  consChunk 288 0x800000000000000068a9487580000000000000001210cb8780000000000000007ca3f7ed <|
  consChunk 288 0x800000000018a4a8fd79fba780000000000181e9a68978377ffffffffffffffffcc658b5 <|
  consChunk 288 0x8000000000023f0aa7ae7824800000000004b0bf51f57a5f8000000000065d2d980be057 <|
  consChunk 288 0x80000000000033630ddae291800000000000c8a62e650d7a800000000001e4c876b328b7 <|
  consChunk 288 0x8000000000003e813b9f9d148000000000005101455a91bd800000000000af6304d0ffc8 <|
  consChunk 288 0x8000000000000ee9035a8a4d80000000000018e7f460d92f8000000000000ba95f501562 <|
  consChunk 288 0x80000000000010365465733b80000000000000685bd2b81f8000000000001c5d13d0d409 <|
  consChunk 288 0x80000000000009bf284f3fb680000000000007fd4c16530d800000000000027b2774e273 <|
  consChunk 288 0x800000000000002e3b73ba98800000000000082e17681e088000000000000092a3bd7354 <|
  consChunk 288 0x800000000000000024e9c3cf8000000000000002286c3e1d80000000000005731162b518 <|
  0x8000000000006715c8e84fd580000000000012f4e35de28a800000000000000028e2b514

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6529` pass. -/
theorem node6529_first : firstCheck 6529 node6529 = true := by
  cega

/-- The fields `13` to `24` of the node `6529` pass. -/
theorem node6529_second : fieldsCheck 13 12 6529 node6529 = true := by
  cega

/-- The stored value of the node `6530`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6530 : ℕ :=
  consChunk 288 0x7ffffffffffffff8c9f7b3f77ffffffffffffff28329dc1480000000000000026ed08740 <|
  consChunk 288 0x7ffffffffffffffc17de9c07800000000000000429465be980000000000000061530b1f0 <|
  consChunk 288 0x800000000000000259bac7587ffffffffffffffec04473b680000000000000027320aebd <|
  consChunk 288 0x7fffffffffffffff6978943a80000000000000016a2daba17ffffffffffffffe728f4cea <|
  consChunk 288 0x8000000000000000f4479fe48000000000000000acb041697fffffffffffffff24ca7aba <|
  consChunk 288 0x80000000000000004472784b7fffffffffffffff4e20b95e7fffffffffffffffe29d3a6e <|
  consChunk 288 0x80000000000000002333c47f7fffffffffffffff7134233980000000000000007ee81902 <|
  consChunk 288 0x80000000000000006a308d29800000000000000012573bc680000000000000007e6cc2c1 <|
  consChunk 288 0x800000000018ff132401784c8000000000018832b4262e027ffffffffffffffffcb930db <|
  consChunk 288 0x800000000002473cf092ff11800000000004c1ea3e0d7f438000000000067480171ed364 <|
  consChunk 288 0x8000000000003422b9869d68800000000000cb7cb61de3df800000000001ebb2de459c53 <|
  consChunk 288 0x8000000000003f63a5e7b4718000000000005225af602a3f800000000000b1dfe4001077 <|
  consChunk 288 0x8000000000000f2020226c7b80000000000019412c31fa068000000000000bd3a9f22d04 <|
  consChunk 288 0x8000000000001071327fab018000000000000069ffa7af278000000000001cc41d630db7 <|
  consChunk 288 0x80000000000009e293bdb4e7800000000000081ac1a1e0e78000000000000283ce1bf71a <|
  consChunk 288 0x800000000000002ef828659d800000000000084bc5900a828000000000000094ecc335a3 <|
  consChunk 288 0x8000000000000000257aee5f800000000000000235d4f34880000000000005871690b9ea <|
  0x80000000000067762f954ec4800000000000131864b0a030800000000000000028e66033

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6530` pass. -/
theorem node6530_first : firstCheck 6530 node6530 = true := by
  cega

/-- The fields `13` to `24` of the node `6530` pass. -/
theorem node6530_second : fieldsCheck 13 12 6530 node6530 = true := by
  cega

/-- The stored value of the node `6531`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6531 : ℕ :=
  consChunk 288 0x7ffffffffffffff8af174f367ffffffffffffff250c8934e800000000000000278e6baa3 <|
  consChunk 288 0x7ffffffffffffffc092ffe39800000000000000438cdbb3d80000000000000062bfb297b <|
  consChunk 288 0x8000000000000002629278ba7ffffffffffffffebb7b189980000000000000027c40b181 <|
  consChunk 288 0x7fffffffffffffff6737195d80000000000000016f83dbe97ffffffffffffffe6cbd0456 <|
  consChunk 288 0x8000000000000000f7e7fac48000000000000000af3217567fffffffffffffff2199fe6c <|
  consChunk 288 0x80000000000000004571b8857fffffffffffffff4b876a147fffffffffffffffe23753d6 <|
  consChunk 288 0x800000000000000023b5cf037fffffffffffffff6f11fdc0800000000000000080bd30e3 <|
  consChunk 288 0x80000000000000006bc09ba780000000000000001296889480000000000000008042e18c <|
  consChunk 288 0x8000000000195b7a2e7cd5598000000000018ec2ca3bb39a7ffffffffffffffffcb28b12 <|
  consChunk 288 0x8000000000024fbd69f8ed4f800000000004d39dbb997fc08000000000068c871dd5a40c <|
  consChunk 288 0x80000000000034e968967d3c800000000000ce75e25224c2800000000001f2e07cdbcc2d <|
  consChunk 288 0x8000000000004052624c7dc4800000000000535b22f47856800000000000b47b1e772a77 <|
  consChunk 288 0x8000000000000f57d0abd80e80000000000019a0a0515c0b8000000000000c0105a3e28f <|
  consChunk 288 0x80000000000010aebee3a0ce800000000000006b67c797148000000000001d31173e03c0 <|
  consChunk 288 0x8000000000000a084c3abaad8000000000000838834f5ca2800000000000028d9971d40c <|
  consChunk 288 0x800000000000002f90c167d6800000000000086ac2212bba8000000000000096fb092173 <|
  consChunk 288 0x8000000000000000260e3baa80000000000000023d5d7a77800000000000059bbae1ce02 <|
  0x80000000000067d6fde33cc9800000000000133c2f2a5807800000000000000028e9f1b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6531` pass. -/
theorem node6531_first : firstCheck 6531 node6531 = true := by
  cega

/-- The fields `13` to `24` of the node `6531` pass. -/
theorem node6531_second : fieldsCheck 13 12 6531 node6531 = true := by
  cega

/-- The stored value of the node `6532`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6532 : ℕ :=
  consChunk 288 0x7ffffffffffffff893a7f7337ffffffffffffff21d850de380000000000000028353599c <|
  consChunk 288 0x7ffffffffffffffbfa25e6b6800000000000000448b4fef080000000000000064342952c <|
  consChunk 288 0x80000000000000026baaa0e47ffffffffffffffeb693f7b0800000000000000285a3baab <|
  consChunk 288 0x7fffffffffffffff64de8ea280000000000000017504bb807ffffffffffffffe66b8f572 <|
  consChunk 288 0x8000000000000000fba6b0208000000000000000b1bbabe57fffffffffffffff1e4a1ef0 <|
  consChunk 288 0x8000000000000000468198e77fffffffffffffff48db95907fffffffffffffffe1d83cf0 <|
  consChunk 288 0x800000000000000024327d007fffffffffffffff6cdc3dac80000000000000008297cb57 <|
  consChunk 288 0x80000000000000006d592cc1800000000000000012cf726e80000000000000008225b9c5 <|
  consChunk 288 0x800000000019b9d1366a79e480000000000195942a84ddf07ffffffffffffffffcb1ced4 <|
  consChunk 288 0x80000000000258882e9b8287800000000004e5d3ef5ac169800000000006a53b0c5a0449 <|
  consChunk 288 0x80000000000035b6c0bda944800000000000d18fbd08fddf800000000001fa4deb26ed71 <|
  consChunk 288 0x800000000000414cb278276580000000000054a092c158dc800000000000b732f6c2c84c <|
  consChunk 288 0x8000000000000f901a5535d58000000000001a05ea29a6988000000000000c313cf01735 <|
  consChunk 288 0x80000000000010eed3290940800000000000006c99d29c4d8000000000001da3a2b74ff1 <|
  consChunk 288 0x8000000000000a302b3fdd9e800000000000085694335a29800000000000029874e1d451 <|
  consChunk 288 0x800000000000003008ad0628800000000000088afae0cbe38000000000000098d4a91f44 <|
  consChunk 288 0x800000000000000026a3b3ad80000000000000023f93d37f80000000000005b0f717972e <|
  0x80000000000068380e2a95038000000000001360336eb35a800000000000000028ed8b9d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6532` pass. -/
theorem node6532_first : firstCheck 6532 node6532 = true := by
  cega

/-- The fields `13` to `24` of the node `6532` pass. -/
theorem node6532_second : fieldsCheck 13 12 6532 node6532 = true := by
  cega

/-- The stored value of the node `6533`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6533 : ℕ :=
  consChunk 288 0x7ffffffffffffff877b966c97ffffffffffffff1e96e400180000000000000028e06b583 <|
  consChunk 288 0x7ffffffffffffffbeacd0c6b800000000000000458eebbe880000000000000065af8c274 <|
  consChunk 288 0x800000000000000274f8823e7ffffffffffffffeb192ff9880000000000000028f3e5a98 <|
  consChunk 288 0x7fffffffffffffff6273cfa680000000000000017aa89b987ffffffffffffffe608ca911 <|
  consChunk 288 0x8000000000000000ff7e22cb8000000000000000b44d5bdb7fffffffffffffff1ae17c5d <|
  consChunk 288 0x8000000000000000479dc71d7fffffffffffffff462048d47fffffffffffffffe17d4db7 <|
  consChunk 288 0x800000000000000024ac28407fffffffffffffff6a96be8f80000000000000008478312a <|
  consChunk 288 0x80000000000000006ef949eb8000000000000000130455e3800000000000000084133cf7 <|
  consChunk 288 0x80000000001a19e28bc7e0978000000000019c982d3c235d7ffffffffffffffffcb5106a <|
  consChunk 288 0x800000000002618f4404ca12800000000004f8774d646cb4800000000006be7fee1b3913 <|
  consChunk 288 0x800000000000368987664132800000000000d4c34f44560f80000000000201ef04cc04d7 <|
  consChunk 288 0x800000000000424ffc7296f180000000000055f251b62c7f800000000000ba014ff09122 <|
  consChunk 288 0x8000000000000fc90a42deba8000000000001a6fa142183d8000000000000c639bcd5a2f <|
  consChunk 288 0x8000000000001130e7cf0db1800000000000006da8cee31c8000000000001e1a78ab1cc0 <|
  consChunk 288 0x8000000000000a59ad8be7a78000000000000874fc16bc1280000000000002a417c4755c <|
  consChunk 288 0x80000000000000306b4c2d9180000000000008ac2ef1159e800000000000009a8d47b9a3 <|
  consChunk 288 0x8000000000000000273b5e8880000000000000023e66bd1a80000000000005c6b1f922b2 <|
  0x80000000000068994d1008d5800000000000138469cfd382800000000000000028f13ed0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6533` pass. -/
theorem node6533_first : firstCheck 6533 node6533 = true := by
  cega

/-- The fields `13` to `24` of the node `6533` pass. -/
theorem node6533_second : fieldsCheck 13 12 6533 node6533 = true := by
  cega

/-- The stored value of the node `6534`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6534 : ℕ :=
  consChunk 288 0x7ffffffffffffff85b6339ca7ffffffffffffff1b49b31ea800000000000000298e9ac2a <|
  consChunk 288 0x7ffffffffffffffbdb386d5680000000000000046966e8ef800000000000000673085b07 <|
  consChunk 288 0x80000000000000027e6c219e7ffffffffffffffeac7e14c1800000000000000298ff8de4 <|
  consChunk 288 0x7fffffffffffffff5ffe0bf8800000000000000180640e567ffffffffffffffe5a464751 <|
  consChunk 288 0x80000000000000010365fa9b8000000000000000b6e7a7677fffffffffffffff1769ea0d <|
  consChunk 288 0x800000000000000048bfdf587fffffffffffffff435a0dd87fffffffffffffffe1229d42 <|
  consChunk 288 0x8000000000000000252647317fffffffffffffff684739c68000000000000000865ec8fe <|
  consChunk 288 0x8000000000000000709f84d080000000000000001338ad7d800000000000000086085b20 <|
  consChunk 288 0x80000000001a7b5bad85f95f800000000001a3ba5b9b79397ffffffffffffffffcb977e7 <|
  consChunk 288 0x8000000000026abd8f1110918000000000050b6735f36f36800000000006d82b78f04c5b <|
  consChunk 288 0x800000000000375fe46d5b9e800000000000d8061493c65c80000000000209b178d5a5e5 <|
  consChunk 288 0x80000000000043585461ff57800000000000574ad509b163800000000000bcdcf3b6bc0d <|
  consChunk 288 0x8000000000001002b31e01e98000000000001adba4c6e6898000000000000c97144cdf04 <|
  consChunk 288 0x80000000000011743092ae73800000000000006eb0c48e038000000000001e93acf87cf0 <|
  consChunk 288 0x8000000000000a840e0c60898000000000000893c61bddea80000000000002b01382f698 <|
  consChunk 288 0x8000000000000030c93bdfb280000000000008cdfc6c544b800000000000009c41a6df06 <|
  consChunk 288 0x800000000000000027d5447f80000000000000023c84177880000000000005dcc5c283fa <|
  0x80000000000068fab58f9a4b80000000000013a8d0d942f9800000000000000028f50ed0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6534` pass. -/
theorem node6534_first : firstCheck 6534 node6534 = true := by
  cega

/-- The fields `13` to `24` of the node `6534` pass. -/
theorem node6534_second : fieldsCheck 13 12 6534 node6534 = true := by
  cega

/-- The stored value of the node `6535`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6535 : ℕ :=
  consChunk 288 0x7ffffffffffffff83ebf9a3b7ffffffffffffff17f2591288000000000000002a3e2bda1 <|
  consChunk 288 0x7ffffffffffffffbcb7d159480000000000000047a0751af80000000000000068b59b27f <|
  consChunk 288 0x800000000000000287f3caf77ffffffffffffffea75bc0848000000000000002a2d47a65 <|
  consChunk 288 0x7fffffffffffffff5d8535ec8000000000000001862a687f7ffffffffffffffe53f57f2d <|
  consChunk 288 0x80000000000000010754f88b8000000000000000b98b1cbb7fffffffffffffff13ee4b0c <|
  consChunk 288 0x800000000000000049e0cdc17fffffffffffffff408debb57fffffffffffffffe0c3d7fc <|
  consChunk 288 0x800000000000000025a4afe47fffffffffffffff65f4061f8000000000000000884c05a4 <|
  consChunk 288 0x8000000000000000724a4a0a80000000000000001370531280000000000000008801af69 <|
  consChunk 288 0x80000000001adddfb732e533800000000001aae4d18778c77ffffffffffffffffcbbdd8a <|
  consChunk 288 0x80000000000273fb5ed25b688000000000051e7f0acee597800000000006f20e3d5c48e7 <|
  consChunk 288 0x8000000000003837c83251db800000000000db4c3973374a8000000000021180bb098a9f <|
  consChunk 288 0x8000000000004461521e5c7080000000000058a3e120513f800000000000bfbb8a155ca4 <|
  consChunk 288 0x800000000000103d29855ffc8000000000001b478e6e470c8000000000000cca77729dec <|
  consChunk 288 0x80000000000011b7c800e48c800000000000006fd0691ab78000000000001f0d1702d584 <|
  consChunk 288 0x8000000000000aae6f84539780000000000008b2fe8b622a80000000000002bbea598428 <|
  consChunk 288 0x80000000000000313484262780000000000008eff5397f9c800000000000009e113f1efb <|
  consChunk 288 0x800000000000000028716dfd80000000000000023c99cb3f80000000000005f3083fa20e <|
  0x800000000000695c4e2bff3880000000000013cd6af83f76800000000000000028f8f706

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6535` pass. -/
theorem node6535_first : firstCheck 6535 node6535 = true := by
  cega

/-- The fields `13` to `24` of the node `6535` pass. -/
theorem node6535_second : fieldsCheck 13 12 6535 node6535 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

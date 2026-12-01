/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0032
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `352` to `359` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `352` to `359`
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

* `node0352` to `node0359`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0352_first`, `_second` to `node0359_first`, `_second`: the two tests of a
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

/-- The stored value of the node `352`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0352 : ℕ :=
  consChunk 288 0x800000000000000180c88894800000000000000de0b53cd97fffffffffffffebd141a586 <|
  consChunk 288 0x7ffffffffffffffdbe25d5348000000000000004e56cb48f80000000000000042ef24bd7 <|
  consChunk 288 0x7ffffffffffffffd4b2468f68000000000000000d75619e77fffffffffffffff33899528 <|
  consChunk 288 0x7fffffffffffffff8481df1a7fffffffffffffff29bb4aa9800000000000000239249d6f <|
  consChunk 288 0x80000000000000020f66a8bf8000000000000000e65d3e4a7fffffffffffffff5a72cfef <|
  consChunk 288 0x8000000000000000879a22ba7ffffffffffffffe1b2785337ffffffffffffffe90cfd0f3 <|
  consChunk 288 0x7ffffffffffffffeaee9cf4680000000000000006edc60467ffffffffffffffff1d3a449 <|
  consChunk 288 0x7ffffffffffffffe86d181dc7fffffffffffffff5c65e3627ffffffffffffffda1224b16 <|
  consChunk 288 0x8000000001938100c43f232e80000000045d33d5835cd9837fffffffffffffffe76b9f46 <|
  consChunk 288 0x8000000000772e8335f7cd7e8000000000b734e158de772e800000000016e2db46797880 <|
  consChunk 288 0x800000000006d8f7d8a9ced08000000000348b6e9969868780000000000762a3f6541f69 <|
  consChunk 288 0x80000000000d75031ee7d01380000000000a22891ede34ee800000000044c87fac393209 <|
  consChunk 288 0x8000000000132c572d6fb6668000000000267b940961137980000000000afa75cf0e46e4 <|
  consChunk 288 0x8000000000052c01add1320480000000000f0ce161920c5780000000000a62e051c4ab18 <|
  consChunk 288 0x80000000000da8b2d1b6ecf380000000000c87a9b175e65d80000000000874b1d60917bd <|
  consChunk 288 0x800000000005600563599fea80000000000c55673e0ff4eb800000000019f906e3da646c <|
  consChunk 288 0x80000000000000002bfbc7678000000000051549347e867e800000000003f98c21a7acdc <|
  0x80000000000073c22999d66d8000000000007383639e645580000000000000000318f787

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `352` pass. -/
theorem node0352_first : firstCheck 352 node0352 = true := by
  cega

/-- The fields `13` to `24` of the node `352` pass. -/
theorem node0352_second : fieldsCheck 13 12 352 node0352 = true := by
  cega

/-- The stored value of the node `353`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0353 : ℕ :=
  consChunk 288 0x80000000000000017b066b47800000000000000d4d6e4d587fffffffffffffecb40cb6b5 <|
  consChunk 288 0x7ffffffffffffffdd41f98b880000000000000049fdc79878000000000000003e9597588 <|
  consChunk 288 0x7ffffffffffffffd7815635f8000000000000000cb61e5867fffffffffffffff4d7c16e1 <|
  consChunk 288 0x7fffffffffffffff913ddc557fffffffffffffff26094453800000000000000220e2fc17 <|
  consChunk 288 0x8000000000000001fdf764e68000000000000000fe59c0e97fffffffffffffff71ca4a90 <|
  consChunk 288 0x80000000000000009029b8f67ffffffffffffffe2c79a8eb7ffffffffffffffe8cf43a86 <|
  consChunk 288 0x7ffffffffffffffe9b659374800000000000000065cbccbc7fffffffffffffffd88c73f2 <|
  consChunk 288 0x7ffffffffffffffe9bb517c27fffffffffffffff599682c07ffffffffffffffdaf1499cb <|
  consChunk 288 0x80000000019050f73b646fd680000000045e1682169962e77fffffffffffffffda8ffe3a <|
  consChunk 288 0x80000000007574300b147b428000000000b8ce9baefcb184800000000017ce016cad6496 <|
  consChunk 288 0x800000000006f9088d841de78000000000360d7116f11f4980000000000710cff9b0b656 <|
  consChunk 288 0x80000000000e5c65161d015b8000000000094e9666f69bd5800000000043eee7bdf1e9b4 <|
  consChunk 288 0x8000000000130b4eceb956a18000000000265920199f43e280000000000b6248c011492f <|
  consChunk 288 0x800000000004fe0f266910df80000000000e7c255f663bf0800000000009e1ba3eae7682 <|
  consChunk 288 0x80000000000e31deff9366d780000000000c93ebc1c88a95800000000009461437d33b97 <|
  consChunk 288 0x800000000004e7f6ace7aca180000000000c306db09b9f358000000000198d1be30cc0de <|
  consChunk 288 0x80000000000000002c4c09f38000000000058e4706e1978c800000000003a3f1d461143b <|
  0x80000000000073fcb50e068e80000000000073ba89b55ebf8000000000000000031a9cbe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `353` pass. -/
theorem node0353_first : firstCheck 353 node0353 = true := by
  cega

/-- The fields `13` to `24` of the node `353` pass. -/
theorem node0353_second : fieldsCheck 13 12 353 node0353 = true := by
  cega

/-- The stored value of the node `354`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0354 : ℕ :=
  consChunk 288 0x8000000000000001775d5330800000000000000cb9f92f4c7fffffffffffffed99100e02 <|
  consChunk 288 0x7ffffffffffffffde81e65cd80000000000000045a78a27f8000000000000003a2039e8d <|
  consChunk 288 0x7ffffffffffffffda545368f8000000000000000bedbb1607fffffffffffffff69634f2d <|
  consChunk 288 0x7fffffffffffffff9f0c1a1a7fffffffffffffff2088f2d280000000000000020a3f5f2c <|
  consChunk 288 0x8000000000000001ed43b5178000000000000001162c1c717fffffffffffffff899e8693 <|
  consChunk 288 0x80000000000000009a81b9d37ffffffffffffffe3d1544267ffffffffffffffe8a535b75 <|
  consChunk 288 0x7ffffffffffffffe88577c2880000000000000005b712e897fffffffffffffffbf4d13ec <|
  consChunk 288 0x7ffffffffffffffeaf950a667fffffffffffffff5829f14b7ffffffffffffffdbd41f882 <|
  consChunk 288 0x80000000018d2574cdd8097e80000000045efdf884b3d8bc7fffffffffffffffcc4e36bb <|
  consChunk 288 0x800000000073b0ad64c75d198000000000ba5c0823d44d89800000000018c27d53c3e055 <|
  consChunk 288 0x800000000007181fe1ee91688000000000378ebbfb01bec3800000000006cdc5a1ab00cc <|
  consChunk 288 0x80000000000f491e1d75caa380000000000888edef49954b800000000043093e2786989d <|
  consChunk 288 0x800000000012e9ce6ffad5ee800000000026266f947792c980000000000bc76da47d0264 <|
  consChunk 288 0x800000000004d33d81bac31f80000000000df0d4210a62178000000000096271fbf5ce34 <|
  consChunk 288 0x80000000000eb2d1c450dd2180000000000ca0432d7d353380000000000a20c90c644629 <|
  consChunk 288 0x80000000000478acfb54973380000000000c0585c85e694380000000001918291aa65e42 <|
  consChunk 288 0x80000000000000002c9e727d8000000000060f4c8cc1330f80000000000355d5196d7bfa <|
  0x8000000000007437d73eee5280000000000073f23e8eecb18000000000000000031c38b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `354` pass. -/
theorem node0354_first : firstCheck 354 node0354 = true := by
  cega

/-- The fields `13` to `24` of the node `354` pass. -/
theorem node0354_second : fieldsCheck 13 12 354 node0354 = true := by
  cega

/-- The stored value of the node `355`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0355 : ℕ :=
  consChunk 288 0x80000000000000017665534d800000000000000c26f4f7f27fffffffffffffee7fb8d5ef <|
  consChunk 288 0x7ffffffffffffffdfa7af044800000000000000414df8ea0800000000000000358778bc1 <|
  consChunk 288 0x7ffffffffffffffdd256d5758000000000000000b1e41fda7fffffffffffffff86e7b46f <|
  consChunk 288 0x7fffffffffffffffae01c7d27fffffffffffffff190bb7f98000000000000001f587f68d <|
  consChunk 288 0x8000000000000001dd3e468480000000000000012dc93c787fffffffffffffffa201c5bd <|
  consChunk 288 0x8000000000000000a68b90857ffffffffffffffe4d0bc0077ffffffffffffffe88ed62be <|
  consChunk 288 0x7ffffffffffffffe75d908ae80000000000000004ff973587fffffffffffffffa6123349 <|
  consChunk 288 0x7ffffffffffffffec25656277fffffffffffffff58378c5c7ffffffffffffffdcb7e8446 <|
  consChunk 288 0x800000000189ffabc1aa584880000000045fec6f77c491857fffffffffffffffbca2c99d <|
  consChunk 288 0x800000000071e39635d5e7278000000000bbdbb4b0aa9319800000000019bf697aefe583 <|
  consChunk 288 0x800000000007363ef3110e668000000000390f5ce3879e8f80000000000699bf36317b57 <|
  consChunk 288 0x8000000000103a41abe8ad98800000000007d2140d3b658f8000000000421869942823cf <|
  consChunk 288 0x800000000012c7da824449ad800000000025e36a44ae3df380000000000c2976acb68a27 <|
  consChunk 288 0x800000000004aba78c1b7d9e80000000000d6b2a038bb300800000000008e5c81178f824 <|
  consChunk 288 0x80000000000f2ad06372460080000000000caca54939072480000000000b040d6e6d48bb <|
  consChunk 288 0x80000000000412e1f67b13f480000000000bd5374940fa3e8000000000189ab64563f029 <|
  consChunk 288 0x80000000000000002cf30e0280000000000697a673252d068000000000030f81589405ea <|
  0x8000000000007473b998464b800000000000742aab8cb4e18000000000000000031dcb42

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `355` pass. -/
theorem node0355_first : firstCheck 355 node0355 = true := by
  cega

/-- The fields `13` to `24` of the node `355` pass. -/
theorem node0355_second : fieldsCheck 13 12 355 node0355 = true := by
  cega

/-- The stored value of the node `356`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0356 : ℕ :=
  consChunk 288 0x8000000000000001789bae72800000000000000b94e47fed7fffffffffffffef678f5559 <|
  consChunk 288 0x7ffffffffffffffe0b7bfc068000000000000003cec3e87e80000000000000030c530df5 <|
  consChunk 288 0x7ffffffffffffffdfefa8fa28000000000000000a496ab217fffffffffffffffa5c08deb <|
  consChunk 288 0x7fffffffffffffffbe2e19447fffffffffffffff0f6cadc18000000000000001e2ff0ed3 <|
  consChunk 288 0x8000000000000001cddfec0a800000000000000145275c5d7fffffffffffffffbafe6e35 <|
  consChunk 288 0x8000000000000000b43368867ffffffffffffffe5c6aa5a17ffffffffffffffe88c3a4f5 <|
  consChunk 288 0x7ffffffffffffffe6402b1448000000000000000438e34f27fffffffffffffff8cda1032 <|
  consChunk 288 0x7ffffffffffffffed3e1f1637fffffffffffffff59d473897ffffffffffffffdd9a20fd2 <|
  consChunk 288 0x800000000186df66a8f53e1c800000000460e1b953de857f7fffffffffffffffab8cc6e6 <|
  consChunk 288 0x8000000000700d4ad79d1b668000000000bd4d4e4cb21cda80000000001ac45ed8a0d916 <|
  consChunk 288 0x80000000000753587979c28080000000003a8ee305a4fc4880000000000674f46478b3bf <|
  consChunk 288 0x8000000000112f06fc5ba3f58000000000072a629fbcef308000000000411cd4de501981 <|
  consChunk 288 0x800000000012a5785f58d3208000000000259044b484a44880000000000c880cdaa7f635 <|
  consChunk 288 0x8000000000048762d2e818e980000000000ceb6b2dafaff28000000000086c8e1ac112a7 <|
  consChunk 288 0x80000000000f991c0d635a5880000000000cb90771c086c680000000000bef046954c11e <|
  consChunk 288 0x800000000003b73c5194ea4980000000000ba00a0cea8a02800000000018154686745fca <|
  consChunk 288 0x80000000000000002d49e9b28000000000072695dd587627800000000002d12ff03ba077 <|
  0x80000000000074b054d12d528000000000007463c95ba9be8000000000000000031f5457

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `356` pass. -/
theorem node0356_first : firstCheck 356 node0356 = true := by
  cega

/-- The fields `13` to `24` of the node `356` pass. -/
theorem node0356_second : fieldsCheck 13 12 356 node0356 = true := by
  cega

/-- The stored value of the node `357`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0357 : ℕ :=
  consChunk 288 0x80000000000000017e48f40f800000000000000b04130b357ffffffffffffff050512840 <|
  consChunk 288 0x7ffffffffffffffe1b44dc518000000000000003880024d98000000000000002bd612290 <|
  consChunk 288 0x7ffffffffffffffe2afb2c6e8000000000000000970488d67fffffffffffffffc5c2aa06 <|
  consChunk 288 0x7fffffffffffffffcf9510587fffffffffffffff039937398000000000000001d2d005a6 <|
  consChunk 288 0x8000000000000001bf2dcb6e80000000000000015c3f52fa7fffffffffffffffd48ff9e1 <|
  consChunk 288 0x8000000000000000c36bfd8c7ffffffffffffffe6b373eba7ffffffffffffffe89da17a7 <|
  consChunk 288 0x7ffffffffffffffe52ead0af800000000000000036515af97fffffffffffffff73a600f9 <|
  consChunk 288 0x7ffffffffffffffee4275c437fffffffffffffff5d1237e77ffffffffffffffde78bafc3 <|
  consChunk 288 0x800000000183c31dd4d2be78800000000461db5174ccb0f77fffffffffffffff990ed89d <|
  consChunk 288 0x80000000006e2eea2ded87af8000000000beb1a9ec12191680000000001bd18d131fa768 <|
  consChunk 288 0x8000000000076f50bb3de16680000000003c0c57370cc2288000000000065f8bdae9f4cf <|
  consChunk 288 0x80000000001226d11e99da6f80000000000692142c1b138c8000000000401673dd1caa6d <|
  consChunk 288 0x80000000001282ae307447468000000000252d7fda9c20a980000000000ce2f100aa8cfd <|
  consChunk 288 0x800000000004667d6648e39480000000000c71e25ff52a36800000000007f7a09b3b292b <|
  consChunk 288 0x80000000000ffcf1bd99dbe180000000000cc55f1391d62c80000000000ce0b407f215be <|
  consChunk 288 0x8000000000036650e96b5e7180000000000b66856f6ebdd58000000000178858d99dfa3f <|
  consChunk 288 0x80000000000000002da312f1800000000007bb52f1e4dcbb8000000000029b08fdbcc58a <|
  0x80000000000074ed64693119800000000000749d5371109980000000000000000320d3d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `357` pass. -/
theorem node0357_first : firstCheck 357 node0357 = true := by
  cega

/-- The fields `13` to `24` of the node `357` pass. -/
theorem node0357_second : fieldsCheck 13 12 357 node0357 = true := by
  cega

/-- The stored value of the node `358`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0358 : ℕ :=
  consChunk 288 0x8000000000000001877272f9800000000000000a7484eb247ffffffffffffff139fffb78 <|
  consChunk 288 0x7ffffffffffffffe29cb9b91800000000000000340a178cc80000000000000026ba6652c <|
  consChunk 288 0x7ffffffffffffffe56454cda80000000000000008931caa67fffffffffffffffe6e8a561 <|
  consChunk 288 0x7fffffffffffffffe22c8ee97ffffffffffffffef595d2fb8000000000000001c5090fb0 <|
  consChunk 288 0x8000000000000001b13cd1fd8000000000000001730d4e387fffffffffffffffee9effd8 <|
  consChunk 288 0x8000000000000000d430c0017ffffffffffffffe796c22547ffffffffffffffe8c3824ef <|
  consChunk 288 0x7ffffffffffffffe42a5020d8000000000000000285aa0597fffffffffffffff5a7b5094 <|
  consChunk 288 0x7ffffffffffffffef31e13cc7fffffffffffffff61fe18b27ffffffffffffffdf523c078 <|
  consChunk 288 0x800000000180a856336d3e64800000000462d4ecb5e87ad07fffffffffffffff852fd90c <|
  consChunk 288 0x80000000006c4a20eafa823c8000000000c00a8bbadfd06e80000000001ce7b016751004 <|
  consChunk 288 0x8000000000078a00d7e3e78880000000003d86523722aa6e80000000000659902b83e80c <|
  consChunk 288 0x800000000013212be10178d6800000000006095337babc7580000000003f04e3ad84112d <|
  consChunk 288 0x8000000000125f82b85e553c800000000024bbda89dbc69180000000000d39f7db0d448d <|
  consChunk 288 0x80000000000448fc380ca45480000000000bfedd20e4e79580000000000787ddb987ac58 <|
  consChunk 288 0x800000000010558f37378f4e80000000000cd1a1b247678e80000000000dd806db6b52a0 <|
  consChunk 288 0x80000000000320a4a0f350ea80000000000b293184f773b0800000000016f46b7d6bb949 <|
  consChunk 288 0x80000000000000002dfe9759800000000008550e580bc2d18000000000026d246a0212b1 <|
  0x800000000000752a8294724d80000000000074d6e3f6a7c980000000000000000322499b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `358` pass. -/
theorem node0358_first : firstCheck 358 node0358 = true := by
  cega

/-- The fields `13` to `24` of the node `358` pass. -/
theorem node0358_second : fieldsCheck 13 12 358 node0358 = true := by
  cega

/-- The stored value of the node `359`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0359 : ℕ :=
  consChunk 288 0x800000000000000193da323d8000000000000009e5f778777ffffffffffffff224e19171 <|
  consChunk 288 0x7ffffffffffffffe36d8f4768000000000000002f8e7e047800000000000000217611846 <|
  consChunk 288 0x7ffffffffffffffe80e776d080000000000000007b155cf380000000000000000952f26c <|
  consChunk 288 0x7ffffffffffffffff5dc55837ffffffffffffffee57e20c78000000000000001b99b2c61 <|
  consChunk 288 0x8000000000000001a431ac2d80000000000000018990d5dc800000000000000009013825 <|
  consChunk 288 0x8000000000000000e685d53f7ffffffffffffffe86f937907ffffffffffffffe8fe8a788 <|
  consChunk 288 0x7ffffffffffffffe334213c3800000000000000019b784bb7fffffffffffffff41633e1b <|
  consChunk 288 0x7fffffffffffffff00c599177fffffffffffffff68a0f4d67ffffffffffffffe025bf85d <|
  consChunk 288 0x80000000017d8c3349369631800000000463c96c9928102d7fffffffffffffff6ffad3f4 <|
  consChunk 288 0x80000000006a60da615c21a18000000000c15a38cce9691e80000000001e07e3e9ac0a92 <|
  consChunk 288 0x800000000007a33cb18a591b80000000003efb2c89417e0c80000000000662eb597a983e <|
  consChunk 288 0x8000000000141dbddd47491480000000000590494d091de880000000003de79e756f5851 <|
  consChunk 288 0x8000000000123bfd0abdfec98000000000243c3810412b6580000000000d8d02146ed126 <|
  consChunk 288 0x8000000000042eda9810735a80000000000b92a642367efa8000000000071e1b31ec4fc9 <|
  consChunk 288 0x800000000010a23c41bbe57a80000000000cddc4f02e0bc080000000000ed3d22eb6daab <|
  consChunk 288 0x800000000002e6ae26a060ac80000000000ae8996cce72e88000000000165a0156ce1fae <|
  consChunk 288 0x80000000000000002e5c84b7800000000008f2f17913e352800000000002478ae494aaef <|
  0x8000000000007567425e562380000000000075100ded5d2880000000000000000323b590

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `359` pass. -/
theorem node0359_first : firstCheck 359 node0359 = true := by
  cega

/-- The fields `13` to `24` of the node `359` pass. -/
theorem node0359_second : fieldsCheck 13 12 359 node0359 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0131
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1144` to `1151` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1144` to `1151`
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

* `node1144` to `node1151`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1144_first`, `_second` to `node1151_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1144`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1144 : ℕ :=
  consChunk 288 0x800000000000007f21f52d90800000000000021f49f04add7ffffffffffffdce06622f6d <|
  consChunk 288 0x8000000000000045cea8d9ca7fffffffffffff7a51d1896e7fffffffffffff70fb38f621 <|
  consChunk 288 0x7fffffffffffffd9a652aa54800000000000001ef98f74c87fffffffffffffaa0f420f47 <|
  consChunk 288 0x800000000000001af991168c7ffffffffffffff7993ad7c5800000000000003d9b6eaeda <|
  consChunk 288 0x7ffffffffffffffed41b93e37fffffffffffffebb9384eb080000000000000268395266f <|
  consChunk 288 0x7ffffffffffffff097f7a33e800000000000001eeb5fd20f7ffffffffffffffe335f24cb <|
  consChunk 288 0x8000000000000003ddfe2ff77ffffffffffffffe9d62360b7ffffffffffffff28abb8e3a <|
  consChunk 288 0x7fffffffffffffff2f77bfe57ffffffffffffffc242113657fffffffffffffe83fcfb988 <|
  consChunk 288 0x800000000000c26a8e011c96800000000001595f164d7a7c80000000000000049ea9f2d5 <|
  consChunk 288 0x8000000000002e29a4b09cd3800000000000365c8a685ff28000000000004d8a4076a771 <|
  consChunk 288 0x80000000000030ba98293f8f8000000000003c2fcdd5ee0380000000000029c42cf67ea6 <|
  consChunk 288 0x8000000000002d01aca7d4ea80000000000021aec9266cb280000000000014a0701353f7 <|
  consChunk 288 0x80000000000000a5b759c2fd8000000000002f75ae36a7828000000000000738b22f41b1 <|
  consChunk 288 0x8000000000000e74b086e8da80000000000001c2fe5531f18000000000003b763b403b7b <|
  consChunk 288 0x8000000000002b564bfaaff08000000000000179e80676c6800000000000184e191ea21e <|
  consChunk 288 0x80000000000001138f4cd2f180000000000015136397648e800000000000083c5677abdd <|
  consChunk 288 0x800000000000003bd4a677ed80000000000009f671c2082380000000000010bc8e7b50b5 <|
  0x800000000000396e3028f8ec8000000000002b800b00c54f80000000000000019d91257c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1144` pass. -/
theorem node1144_first : firstCheck 1144 node1144 = true := by
  cega

/-- The fields `13` to `24` of the node `1144` pass. -/
theorem node1144_second : fieldsCheck 13 12 1144 node1144 = true := by
  cega

/-- The stored value of the node `1145`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1145 : ℕ :=
  consChunk 288 0x800000000000007bf857131880000000000002138238722f7ffffffffffffddb4cd8d6fa <|
  consChunk 288 0x80000000000000446a4281087fffffffffffff7d8d5b03b67fffffffffffff73fb70b346 <|
  consChunk 288 0x7fffffffffffffda6387b9c2800000000000001e6a4562e77fffffffffffffac3819b252 <|
  consChunk 288 0x800000000000001a555d6be87ffffffffffffff79df45192800000000000003c0c5b71f5 <|
  consChunk 288 0x7ffffffffffffffeb05e363f7fffffffffffffec31b3867f80000000000000257b391ed3 <|
  consChunk 288 0x7ffffffffffffff10c848d8e800000000000001e2440ebfc7ffffffffffffffe3e20bcc9 <|
  consChunk 288 0x8000000000000003bd8780587ffffffffffffffec4b9dd6c7ffffffffffffff2dbfffd83 <|
  consChunk 288 0x7fffffffffffffff20819fff7ffffffffffffffc375f12b77fffffffffffffe8df8d48fe <|
  consChunk 288 0x800000000000b979213055d38000000000014989dd32f27680000000000000047b4c8458 <|
  consChunk 288 0x8000000000002c2a9a3644f380000000000033e545a12f528000000000004a1b8f828434 <|
  consChunk 288 0x8000000000002ebbe2f8d10080000000000039b38c6a94bd80000000000027eccfaa59a4 <|
  consChunk 288 0x8000000000002b25f0d542aa800000000000204d0450494e80000000000013b64499ab97 <|
  consChunk 288 0x800000000000009f0b4ea8f58000000000002d8475ede29e80000000000006c7ccdd6d38 <|
  consChunk 288 0x8000000000000df0d28084d380000000000001a90fdba239800000000000392998fd16fe <|
  consChunk 288 0x80000000000029ab4fbddd29800000000000016b1fa45f3c80000000000017422b6007ed <|
  consChunk 288 0x80000000000001011bb13a09800000000000144954491ab680000000000007f7f5c98c78 <|
  consChunk 288 0x800000000000003a7c351ea88000000000000982f8021c6b8000000000001018f40d8527 <|
  0x80000000000038ce21e46cca8000000000002ae79c648f0980000000000000019e05bca3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1145` pass. -/
theorem node1145_first : firstCheck 1145 node1145 = true := by
  cega

/-- The fields `13` to `24` of the node `1145` pass. -/
theorem node1145_second : fieldsCheck 13 12 1145 node1145 = true := by
  cega

/-- The stored value of the node `1146`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1146 : ℕ :=
  consChunk 288 0x8000000000000078e46e54728000000000000208083db2ed7ffffffffffffde83b49b7ff <|
  consChunk 288 0x80000000000000430f88f9007fffffffffffff80b2fb9b237fffffffffffff76e782727f <|
  consChunk 288 0x7fffffffffffffdb1b5483fb800000000000001ddee7473d7fffffffffffffae5251c62f <|
  consChunk 288 0x8000000000000019b50b7b6d7ffffffffffffff7a1c628d2800000000000003a87bc2c42 <|
  consChunk 288 0x7ffffffffffffffe8cdac54b7fffffffffffffeca7421569800000000000002479dd4d91 <|
  consChunk 288 0x7ffffffffffffff17dc552af800000000000001d61ebcd507ffffffffffffffe48ee0cb0 <|
  consChunk 288 0x80000000000000039d8c9bb27ffffffffffffffeeb8da7b17ffffffffffffff32b3ec745 <|
  consChunk 288 0x7fffffffffffffff11a273107ffffffffffffffc4a8ccf387fffffffffffffe97b6963bf <|
  consChunk 288 0x800000000000b0dd5c2508688000000000013a3752f22b27800000000000000458a45ab5 <|
  consChunk 288 0x8000000000002a3a134f80a1800000000000318666dd10bd80000000000046c6f49683e4 <|
  consChunk 288 0x8000000000002ccde6e8cb9a8000000000003748e4493ea68000000000002626be6f57ec <|
  consChunk 288 0x800000000000295856f4b16e8000000000001ef45951e97980000000000012d4a950f3f2 <|
  consChunk 288 0x8000000000000098872528878000000000002ba224c82e4b800000000000065c087d960b <|
  consChunk 288 0x8000000000000d6f39ef394a800000000000019057a5040d80000000000036ed1ad7a90c <|
  consChunk 288 0x800000000000280c33b7c00e800000000000015cc669ce99800000000000163f7fbb5315 <|
  consChunk 288 0x80000000000000efd25087d580000000000013840931429880000000000007b4911bd44c <|
  consChunk 288 0x80000000000000392c98d7b28000000000000914282618f88000000000000f799ff20930 <|
  0x800000000000383201ccc4138000000000002a5195e7e56e80000000000000019e7c69d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1146` pass. -/
theorem node1146_first : firstCheck 1146 node1146 = true := by
  cega

/-- The fields `13` to `24` of the node `1146` pass. -/
theorem node1146_second : fieldsCheck 13 12 1146 node1146 = true := by
  cega

/-- The stored value of the node `1147`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1147 : ℕ :=
  consChunk 288 0x8000000000000075e688fcc780000000000001fcdaa3897f7ffffffffffffdf4d3534389 <|
  consChunk 288 0x8000000000000041bee8d2b47fffffffffffff83c28d47fa7fffffffffffff79bf35bec6 <|
  consChunk 288 0x7fffffffffffffdbcd4b2bb4800000000000001d57934eff7fffffffffffffb05dae8e7f <|
  consChunk 288 0x800000000000001918c95dbe7ffffffffffffff7a450141980000000000000390dcfdf41 <|
  consChunk 288 0x7ffffffffffffffe6945516c7fffffffffffffed19fc10ef80000000000000237fad7d29 <|
  consChunk 288 0x7ffffffffffffff1eb96c66e800000000000001ca46f19367ffffffffffffffe539dbae9 <|
  consChunk 288 0x80000000000000037e2eeeda7fffffffffffffff1213bc7a7ffffffffffffff3788aafdf <|
  consChunk 288 0x7fffffffffffffff02d079907ffffffffffffffc5dc7e7a77fffffffffffffea135dd29b <|
  consChunk 288 0x800000000000a898528dbb3c8000000000012b60560793b2800000000000000436927c89 <|
  consChunk 288 0x8000000000002856544754768000000000002f40d477ed5c8000000000004389b72b9b48 <|
  consChunk 288 0x8000000000002af07907f33980000000000034ee1b244fc88000000000002472bb02d055 <|
  consChunk 288 0x8000000000002799723054b98000000000001da3bbbc0e3b80000000000011fc241270d3 <|
  consChunk 288 0x80000000000000922c26fb7c80000000000029cdafe7a9ce80000000000005f51377b5b7 <|
  consChunk 288 0x8000000000000cefc1a6309e8000000000000178bcd7390a80000000000034c118175f0c <|
  consChunk 288 0x800000000000267917d3f87e800000000000014edb28147b8000000000001545845243ed <|
  consChunk 288 0x80000000000000dfa41b465f80000000000012c3586c74f48000000000000772150e695f <|
  consChunk 288 0x8000000000000037e58fef2c80000000000008a9e4d6e5788000000000000ede92a2c806 <|
  0x80000000000037957eb68f8980000000000029bd9091865d80000000000000019ef8b929

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1147` pass. -/
theorem node1147_first : firstCheck 1147 node1147 = true := by
  cega

/-- The fields `13` to `24` of the node `1147` pass. -/
theorem node1147_second : fieldsCheck 13 12 1147 node1147 = true := by
  cega

/-- The stored value of the node `1148`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1148 : ℕ :=
  consChunk 288 0x8000000000000072fe94c01980000000000001f1f7c40cd77ffffffffffffe0116e3c0d8 <|
  consChunk 288 0x8000000000000040788436227fffffffffffff86bc3810927fffffffffffff7c82a1eb95 <|
  consChunk 288 0x7fffffffffffffdc793e4fa9800000000000001cd451c5517fffffffffffffb25a357ad8 <|
  consChunk 288 0x800000000000001880a83e3d7ffffffffffffff7a5605f9880000000000000379ea04b2c <|
  consChunk 288 0x7ffffffffffffffe4572e36a7fffffffffffffed89f7505580000000000000228cb06c9e <|
  consChunk 288 0x7ffffffffffffff255eedcd1800000000000001bebc70ea07ffffffffffffffe5e16f6ae <|
  consChunk 288 0x80000000000000035f8126af7fffffffffffffff386cf4577ffffffffffffff3c3f4b023 <|
  consChunk 288 0x7ffffffffffffffef4063fd77ffffffffffffffc712009177fffffffffffffeaa7715c95 <|
  consChunk 288 0x800000000000a0a88942d4368000000000011d00aea6915280000000000000041502860e <|
  consChunk 288 0x800000000000267e9337e9d28000000000002d145d3b860380000000000040629abfcd20 <|
  consChunk 288 0x8000000000002923368ec75680000000000032a24e0485ef80000000000022d0bdf2c200 <|
  consChunk 288 0x80000000000025e95585b4c48000000000001c5aa8b41830800000000000112cc500a15c <|
  consChunk 288 0x800000000000008bfbce448980000000000028066b0c1a158000000000000592b3d704f9 <|
  consChunk 288 0x8000000000000c725fb0b3ed80000000000001622c0d371880000000000032a584d0a470 <|
  consChunk 288 0x80000000000024f1e39fb05180000000000001415c355ae88000000000001453ca05031e <|
  consChunk 288 0x80000000000000d08125ab0280000000000012072ab9f6758000000000000730780e247b <|
  consChunk 288 0x8000000000000036a6dad59a800000000000084407a698d18000000000000e47c137e37c <|
  0x80000000000036f7d5930902800000000000292ba9f1900d80000000000000019f7936a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1148` pass. -/
theorem node1148_first : firstCheck 1148 node1148 = true := by
  cega

/-- The fields `13` to `24` of the node `1148` pass. -/
theorem node1148_second : fieldsCheck 13 12 1148 node1148 = true := by
  cega

/-- The stored value of the node `1149`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1149 : ℕ :=
  consChunk 288 0x80000000000000702c0521d780000000000001e75d91f1da7ffffffffffffe0d085152a1 <|
  consChunk 288 0x800000000000003f3c1dd82a7fffffffffffff89a0885d1d7fffffffffffff7f3246f060 <|
  consChunk 288 0x7fffffffffffffdd1f521f4f800000000000001c550d9d197fffffffffffffb4483ffc93 <|
  consChunk 288 0x8000000000000017ec95205e7ffffffffffffff7a50072bc800000000000003639f22b7e <|
  consChunk 288 0x7ffffffffffffffe2162dd377fffffffffffffedf746efe68000000000000021a0bd01ff <|
  consChunk 288 0x7ffffffffffffff2bce33f09800000000000001b37d8a7ed7ffffffffffffffe685549e6 <|
  consChunk 288 0x80000000000000034183cc5d7fffffffffffffff5e9e307c7ffffffffffffff40d8b7182 <|
  consChunk 288 0x7ffffffffffffffee5445c107ffffffffffffffc84936df77fffffffffffffeb37bb0cdf <|
  consChunk 288 0x8000000000009909ffc0b20a8000000000010f171a3ea3f18000000000000003f3edd921 <|
  consChunk 288 0x80000000000024b302560dca8000000000002affb5bbe99a8000000000003d51e2d6cd94 <|
  consChunk 288 0x800000000000276585e10d3d800000000000306582050b95800000000000213ff34407fd <|
  consChunk 288 0x8000000000002447904bc56e8000000000001b19357b78c58000000000001066255c5c02 <|
  consChunk 288 0x8000000000000085f742664b800000000000264c145da2bc8000000000000534c9b80b3a <|
  consChunk 288 0x8000000000000bf72709a7f2800000000000014c98d83abb8000000000003099ee607418 <|
  consChunk 288 0x8000000000002376445f92d980000000000001344737a592800000000000136a0b5a24f4 <|
  consChunk 288 0x80000000000000c258d7fa2f800000000000114f7c5f5d1380000000000006efbd455ede <|
  consChunk 288 0x8000000000000035703c0c0f80000000000007e260bf14a18000000000000db515668f00 <|
  0x800000000000365aef4b8ca4800000000000289c322134d580000000000000019ffa539b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1149` pass. -/
theorem node1149_first : firstCheck 1149 node1149 = true := by
  cega

/-- The fields `13` to `24` of the node `1149` pass. -/
theorem node1149_second : fieldsCheck 13 12 1149 node1149 = true := by
  cega

/-- The stored value of the node `1150`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1150 : ℕ :=
  consChunk 288 0x800000000000006d6dd50a3180000000000001dd099504677ffffffffffffe18aa574b22 <|
  consChunk 288 0x800000000000003e091915517fffffffffffff8c706e84a67fffffffffffff81cf0e9259 <|
  consChunk 288 0x7fffffffffffffddbffb8640800000000000001bd99393167fffffffffffffb6287b7e71 <|
  consChunk 288 0x80000000000000175c5990fe7ffffffffffffff7a3746f488000000000000034df44ddeb <|
  consChunk 288 0x7ffffffffffffffdfd3f1f637fffffffffffffee61fb4b1b8000000000000020bb7a27ee <|
  consChunk 288 0x7ffffffffffffff320a8e37b800000000000001a8871ee267ffffffffffffffe7268132a <|
  consChunk 288 0x80000000000000032425c3617fffffffffffffff848fcd437ffffffffffffff4555b340e <|
  consChunk 288 0x7ffffffffffffffed691d2857ffffffffffffffc980f27df7fffffffffffffebc461d1dc <|
  consChunk 288 0x80000000000091b6bd86e04f80000000000101a4afd87ab58000000000000003d35bd571 <|
  consChunk 288 0x80000000000022f49da346fe8000000000002900abd4abc48000000000003a58fd04b281 <|
  consChunk 288 0x80000000000025b6a348af5f8000000000002e387dffb6c88000000000001fbedd7781bf <|
  consChunk 288 0x80000000000022b344a2a0f280000000000019dff917e9bd8000000000000fa77b762cd2 <|
  consChunk 288 0x80000000000000801ef11542800000000000249ec7a6835180000000000004db4b59dbc0 <|
  consChunk 288 0x8000000000000b7e428d6c3b8000000000000137fd8940fa8000000000002e9d8ce6ed9d <|
  consChunk 288 0x8000000000002205b737be978000000000000127991b9fba800000000000128829d54cdd <|
  consChunk 288 0x80000000000000b51a3ea222800000000000109c59a884f880000000000006aff467c4aa <|
  consChunk 288 0x80000000000000344178111b8000000000000784b8b751df8000000000000d266fecc4ae <|
  0x80000000000035bc9254926c800000000000280ecac510af8000000000000001a07f6264

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1150` pass. -/
theorem node1150_first : firstCheck 1150 node1150 = true := by
  cega

/-- The fields `13` to `24` of the node `1150` pass. -/
theorem node1150_second : fieldsCheck 13 12 1150 node1150 = true := by
  cega

/-- The stored value of the node `1151`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1151 : ℕ :=
  consChunk 288 0x800000000000006ac2a30e0580000000000001d2f9015fc67ffffffffffffe23fff9e3fd <|
  consChunk 288 0x800000000000003cde8ee1517fffffffffffff8f2d28006b7fffffffffffff845a35f1e2 <|
  consChunk 288 0x7fffffffffffffde5beddaf2800000000000001b6197fde47fffffffffffffb7fbd6c13b <|
  consChunk 288 0x8000000000000016cfa4029b7ffffffffffffff7a12e2d1a80000000000000338de1534d <|
  consChunk 288 0x7ffffffffffffffdd9530cd27fffffffffffffeeca226e5c800000000000001fdc693b61 <|
  consChunk 288 0x7ffffffffffffff3818cd4ce8000000000000019dd4f5c0d7ffffffffffffffe7c6dd322 <|
  consChunk 288 0x8000000000000003074881c17fffffffffffffffaa1337eb7ffffffffffffff49b6e22c4 <|
  consChunk 288 0x7ffffffffffffffec7fb0fb67ffffffffffffffcab73180c7fffffffffffffec4d9896c9 <|
  consChunk 288 0x8000000000008aa7c7d5481f800000000000f4abd189493e8000000000000003b35f1719 <|
  consChunk 288 0x8000000000002144ccee83af8000000000002714872eba2c8000000000003779f03a30a3 <|
  consChunk 288 0x8000000000002415b6356a5d8000000000002c1c78c3685c8000000000001e4b970bd4f3 <|
  consChunk 288 0x800000000000212b515bfa4880000000000018afd75defaa8000000000000eefbe570463 <|
  consChunk 288 0x800000000000007a72690bf980000000000022fedc8e6aff80000000000004863bc1749a <|
  consChunk 288 0x8000000000000b07eab7f0358000000000000124592e91768000000000002caf64dc6674 <|
  consChunk 288 0x800000000000209f9ca0b45e800000000000011b4e4e37bb80000000000011ae2277c7f2 <|
  consChunk 288 0x80000000000000a8b43d132a8000000000000fedd8285b5c8000000000000671365f4cac <|
  consChunk 288 0x80000000000000331a554e89800000000000072ad3fcdf6b8000000000000c9bacf2efeb <|
  0x800000000000351e006c0fdf80000000000027839f0bdba48000000000000001a106400e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1151` pass. -/
theorem node1151_first : firstCheck 1151 node1151 = true := by
  cega

/-- The fields `13` to `24` of the node `1151` pass. -/
theorem node1151_second : fieldsCheck 13 12 1151 node1151 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0332
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2752` to `2759` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2752` to `2759`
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

* `node2752` to `node2759`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2752_first`, `_second` to `node2759_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2752`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2752 : ℕ :=
  consChunk 288 0x7fffffffffffff5b75bed1bf7ffffffffffffeb9db31b514800000000000006851ff2777 <|
  consChunk 288 0x7fffffffffffff9fca271dd6800000000000005e30da13d280000000000000945756e2dc <|
  consChunk 288 0x8000000000000038ec6f6fc77fffffffffffffdb178afd6f8000000000000034b8a27290 <|
  consChunk 288 0x7fffffffffffffef5299709380000000000000226b0e74d57fffffffffffffdd16bcc2af <|
  consChunk 288 0x8000000000000019123798868000000000000010161fb90e7fffffffffffffef3e2bc41a <|
  consChunk 288 0x8000000000000003f81c7d5e7ffffffffffffff031eba4227ffffffffffffffe50f0a4a4 <|
  consChunk 288 0x8000000000000003f96ac7937ffffffffffffff099ecead9800000000000000b1dae6052 <|
  consChunk 288 0x800000000000000ad10769588000000000000001da63bf07800000000000000a64f48232 <|
  consChunk 288 0x800000000215839eae6ce3d68000000001e0a180d0192d92800000000000000091acfa10 <|
  consChunk 288 0x800000000032befafdf47c568000000000670d9c67876eba80000000009115e3eb149624 <|
  consChunk 288 0x800000000005a3b016d3af9a8000000000113b89afd541d5800000000029fcc05c8444f3 <|
  consChunk 288 0x800000000005664cfe59b3aa80000000000718018fcb022980000000000f0d2e513c8f2d <|
  consChunk 288 0x80000000000149c3192f5bb080000000000236aa8c06d54480000000000122375c027b4d <|
  consChunk 288 0x8000000000016868dd98fef38000000000000ce249cc2fe98000000000028b6bc526f1ad <|
  consChunk 288 0x800000000000e8d718e6b801800000000000ac72b6c83a1780000000000040c69515144f <|
  consChunk 288 0x800000000000049577113af8800000000000b6ff8242ac1d8000000000000f8630753db3 <|
  consChunk 288 0x8000000000000005c6428f9880000000000003440c9ac2ba8000000000007bd9b6cc2ebe <|
  0x800000000000e18c38a234698000000000005c6f58c97288800000000000000036d07cc9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2752` pass. -/
theorem node2752_first : firstCheck 2752 node2752 = true := by
  cega

/-- The fields `13` to `24` of the node `2752` pass. -/
theorem node2752_second : fieldsCheck 13 12 2752 node2752 = true := by
  cega

/-- The stored value of the node `2753`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2753 : ℕ :=
  consChunk 288 0x7fffffffffffff5973da79307ffffffffffffeb58da7491e8000000000000069964f59a5 <|
  consChunk 288 0x7fffffffffffff9e84fd260e800000000000005f54cba96a80000000000000964b142633 <|
  consChunk 288 0x8000000000000039a9f1312e7fffffffffffffda8d469f12800000000000003554d6ebaa <|
  consChunk 288 0x7fffffffffffffef13c65e588000000000000022dd5bfb697fffffffffffffdcab5b6e24 <|
  consChunk 288 0x80000000000000196ae8434c80000000000000104b8223a17fffffffffffffef12ee4d74 <|
  consChunk 288 0x8000000000000003fd3069d27ffffffffffffff0007967297ffffffffffffffe4edfd27a <|
  consChunk 288 0x8000000000000004081cf2f97ffffffffffffff0617542e1800000000000000b40bb4cba <|
  consChunk 288 0x800000000000000af79c12728000000000000001e1fb296f800000000000000a82a95844 <|
  consChunk 288 0x80000000021c31371f7fb0ae8000000001e479b76311a19f8000000000000000968d3990 <|
  consChunk 288 0x8000000000335ec3dbc7463d800000000068531feee82a86800000000092dce10708f817 <|
  consChunk 288 0x800000000005b6942b60db6f80000000001171c0860e409180000000002a80ea87d48ece <|
  consChunk 288 0x8000000000057729af502d818000000000072e1f65d9c8f480000000000f3c36ab0608a6 <|
  consChunk 288 0x8000000000014dd6be2108078000000000023de3129ad96b800000000001260a35c84836 <|
  consChunk 288 0x8000000000016cd29b4caadd8000000000000d21408754658000000000029380d4159fdc <|
  consChunk 288 0x800000000000ebcce0b21aa7800000000000ae91bcc000eb80000000000041bd7bb69294 <|
  consChunk 288 0x80000000000004aaa8830de0800000000000b94bd7f29d558000000000000fbec19fab9a <|
  consChunk 288 0x8000000000000005dfc3531e8000000000000360a66a6fa88000000000007d671658205a <|
  0x800000000000e21b129651238000000000005ce3aa0872c48000000000000000370a1fe2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2753` pass. -/
theorem node2753_first : firstCheck 2753 node2753 = true := by
  cega

/-- The fields `13` to `24` of the node `2753` pass. -/
theorem node2753_second : fieldsCheck 13 12 2753 node2753 = true := by
  cega

/-- The stored value of the node `2754`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2754 : ℕ :=
  consChunk 288 0x7fffffffffffff576b4568647ffffffffffffeb1309fd073800000000000006adee25d0e <|
  consChunk 288 0x7fffffffffffff9d3ac5175680000000000000607cb6b7cf80000000000000984642b907 <|
  consChunk 288 0x800000000000003a6a8233f27fffffffffffffda00a072268000000000000035f3373b98 <|
  consChunk 288 0x7fffffffffffffeed3ad16ec80000000000000235190a0517fffffffffffffdc3e498fed <|
  consChunk 288 0x8000000000000019c53263f280000000000000108191189f7fffffffffffffeee717cd74 <|
  consChunk 288 0x8000000000000004025aa2ae7fffffffffffffefce4d3d8f7ffffffffffffffe4d065a7b <|
  consChunk 288 0x800000000000000416e69e967ffffffffffffff027e81459800000000000000b642dafe2 <|
  consChunk 288 0x800000000000000b1ed195738000000000000001e997364c800000000000000aa0bc59df <|
  consChunk 288 0x800000000222f7b2275b7cd78000000001e85c6d2ba33a4d80000000000000009baff761 <|
  consChunk 288 0x8000000000340156cbac64e78000000000699ddf6b645952800000000094ab1e1e77a815 <|
  consChunk 288 0x800000000005c9cbe6e67400800000000011a90abc21dcb780000000002b0761efc6f3ed <|
  consChunk 288 0x800000000005886045b8441080000000000744b7cefc617f80000000000f6c28c132509a <|
  consChunk 288 0x80000000000151f6a5ebc7448000000000024549e980d0c580000000000129f494307105 <|
  consChunk 288 0x8000000000017151db4b88638000000000000d60b4ab6e728000000000029bc1de5ee4e3 <|
  consChunk 288 0x800000000000eed3d55a7189800000000000b0b71a85d2c780000000000042bd38d4f4d7 <|
  consChunk 288 0x80000000000004bfc57f50f0800000000000bba3a7d2d12d8000000000000ff72d979380 <|
  consChunk 288 0x8000000000000005f9bfde0d800000000000037e31ea3acd8000000000007efaf352fd16 <|
  0x800000000000e2aa87a396218000000000005d58ce51bc83800000000000000037441cdc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2754` pass. -/
theorem node2754_first : firstCheck 2754 node2754 = true := by
  cega

/-- The fields `13` to `24` of the node `2754` pass. -/
theorem node2754_second : fieldsCheck 13 12 2754 node2754 = true := by
  cega

/-- The stored value of the node `2755`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2755 : ℕ :=
  consChunk 288 0x7fffffffffffff555bb7ba797ffffffffffffeacc3ab5e77800000000000006c2bf39b0b <|
  consChunk 288 0x7fffffffffffff9beb3fbde58000000000000061a8d3ff98800000000000009a49304353 <|
  consChunk 288 0x800000000000003b2e530a517fffffffffffffd971803a5a800000000000003693efa204 <|
  consChunk 288 0x7fffffffffffffee9237ba8a8000000000000023c7ceadf07fffffffffffffdbcf61dd06 <|
  consChunk 288 0x800000000000001a2130708f8000000000000010b84d74b57fffffffffffffeeba91448c <|
  consChunk 288 0x800000000000000407a911c07fffffffffffffef9b5a9a8e7ffffffffffffffe4b6ec6df <|
  consChunk 288 0x800000000000000425bffa1e7fffffffffffffefed332db1800000000000000b88056038 <|
  consChunk 288 0x800000000000000b46ada2968000000000000001f1302185800000000000000abf3531cc <|
  consChunk 288 0x800000000229d835fddb86728000000001ec4a1ee98d34828000000000000000a11dbc98 <|
  consChunk 288 0x800000000034a6f23f44e4ff80000000006aee3d47cc2435800000000096811ed8bb56c4 <|
  consChunk 288 0x800000000005dd5d26aeea65800000000011e186313f4dc780000000002b905b58b53707 <|
  consChunk 288 0x80000000000599fba4a58a858000000000075bda1f99e00f80000000000f9d1e3798bc10 <|
  consChunk 288 0x8000000000015622ce416a118000000000024ce513baff158000000000012df94ebb3b26 <|
  consChunk 288 0x80000000000175e8dde578158000000000000da0696d69b5800000000002a43432aa2ce3 <|
  consChunk 288 0x800000000000f1ee13a2d02a800000000000b2e2cd4a649680000000000043c70caaf153 <|
  consChunk 288 0x80000000000004d4a8b53a1c800000000000be0811536672800000000000102f30fe0803 <|
  consChunk 288 0x8000000000000006143acd61800000000000039cb1084aab8000000000008095bfc2aec6 <|
  0x800000000000e33aaf27bd888000000000005dceda00dbb88000000000000000377e69cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2755` pass. -/
theorem node2755_first : firstCheck 2755 node2755 = true := by
  cega

/-- The fields `13` to `24` of the node `2755` pass. -/
theorem node2755_second : fieldsCheck 13 12 2755 node2755 = true := by
  cega

/-- The stored value of the node `2756`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2756 : ℕ :=
  consChunk 288 0x7fffffffffffff534524746a7ffffffffffffea8469793fa800000000000006d7d86f2bf <|
  consChunk 288 0x7fffffffffffff9a965d88c58000000000000062d92aebf2800000000000009c53f43479 <|
  consChunk 288 0x800000000000003bf56c7acc7fffffffffffffd8dfdc27de80000000000000373702cef0 <|
  consChunk 288 0x7fffffffffffffee4f61815b8000000000000024401bbf3f7fffffffffffffdb5ea1418c <|
  consChunk 288 0x800000000000001a7ee7f9348000000000000010efb929f07fffffffffffffee8d5b6f8b <|
  consChunk 288 0x80000000000000040d1a447b7fffffffffffffef679fe2157ffffffffffffffe4a1a6d0c <|
  consChunk 288 0x800000000000000434a959db7fffffffffffffefb152a64e800000000000000bac430b0f <|
  consChunk 288 0x800000000000000b6f3225ca8000000000000001f8c68eb0800000000000000ade142c35 <|
  consChunk 288 0x800000000230d31b92ed23198000000001f042f2a1bed3088000000000000000a6d82016 <|
  consChunk 288 0x8000000000354fa00bb4448d80000000006c444b0691800b8000000000985efc5675941d <|
  consChunk 288 0x800000000005f1491b5ec5128000000000121b36c49813c280000000002c1bde3d7d9240 <|
  consChunk 288 0x800000000005abfcfc89e7d08000000000077387f502ddd080000000000fcf1a04c02184 <|
  consChunk 288 0x8000000000015a5b5f32b74480000000000254b54941ad1d8000000000013218b222f1bf <|
  consChunk 288 0x8000000000017a97ede8a5338000000000000de06753687b800000000002acd85e9b8b29 <|
  consChunk 288 0x800000000000f51bd109b1a2800000000000b514ead14ffb80000000000044db212a6dec <|
  consChunk 288 0x80000000000004e9549f63d3800000000000c07942c8cf798000000000001066ccc635ff <|
  consChunk 288 0x80000000000000062f36cddd80000000000003bc2cc3abfa80000000000082378cc9fe9a <|
  0x800000000000e3cb73b0dff58000000000005e45bda35447800000000000000037b9120b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2756` pass. -/
theorem node2756_first : firstCheck 2756 node2756 = true := by
  cega

/-- The fields `13` to `24` of the node `2756` pass. -/
theorem node2756_second : fieldsCheck 13 12 2756 node2756 = true := by
  cega

/-- The stored value of the node `2757`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2757 : ℕ :=
  consChunk 288 0x7fffffffffffff5127ba294c7ffffffffffffea3b970b0b8800000000000006ed3686110 <|
  consChunk 288 0x7fffffffffffff993c3f3c5f80000000000000640d90deb4800000000000009e666ef2a5 <|
  consChunk 288 0x800000000000003cbfaed9fe7fffffffffffffd84bb906468000000000000037dc4938ca <|
  consChunk 288 0x7fffffffffffffee0b36dfa18000000000000024ba602a1d7fffffffffffffdaec2764ce <|
  consChunk 288 0x800000000000001ade4949e2800000000000001127d757927fffffffffffffee5f8f3311 <|
  consChunk 288 0x8000000000000004129d22d47fffffffffffffef332695517ffffffffffffffe49014820 <|
  consChunk 288 0x800000000000000443ab64a87fffffffffffffef745113df800000000000000bd0e84c4e <|
  consChunk 288 0x800000000000000b985d513d80000000000000020063b117800000000000000afd521079 <|
  consChunk 288 0x800000000237e7e9928b5fae8000000001f446b42e80bbcc8000000000000000acd99f7d <|
  consChunk 288 0x800000000035fb344d467e5a80000000006d9fc77759504780000000009a446301a09412 <|
  consChunk 288 0x800000000006058c2fe15d3f8000000000125605c854d64d80000000002ca9c3d80276de <|
  consChunk 288 0x800000000005be5b91c193f38000000000078bb4ed679f6a8000000000100207f4a975f5 <|
  consChunk 288 0x8000000000015ea0aca0d36e8000000000025cb5db2e3d81800000000001365076043191 <|
  consChunk 288 0x8000000000017f5d565839128000000000000e20fdb378ad800000000002b5aa140d88dd <|
  consChunk 288 0x800000000000f85b520f874a800000000000b74da2258d9d80000000000045f88484c17b <|
  consChunk 288 0x80000000000004fdf45d9c37800000000000c2f6747b8cd6800000000000109e47910d25 <|
  consChunk 288 0x80000000000000064ab69c7980000000000003dcb5a198e780000000000083e0097e81e9 <|
  0x800000000000e45cd61138808000000000005ebd7b26c802800000000000000037f416a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2757` pass. -/
theorem node2757_first : firstCheck 2757 node2757 = true := by
  cega

/-- The fields `13` to `24` of the node `2757` pass. -/
theorem node2757_second : fieldsCheck 13 12 2757 node2757 = true := by
  cega

/-- The stored value of the node `2758`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2758 : ℕ :=
  consChunk 288 0x7fffffffffffff4f03d6a8787ffffffffffffe9f1c74e6d980000000000000702d37ce21 <|
  consChunk 288 0x7fffffffffffff97dd2c15ec800000000000006545b35eac80000000000000a08055138a <|
  consChunk 288 0x800000000000003d8cda35d07fffffffffffffd7b527325b800000000000003883799ef6 <|
  consChunk 288 0x7fffffffffffffedc5d1e2078000000000000025366cc8fc7fffffffffffffda782f9e31 <|
  consChunk 288 0x800000000000001b3f33b153800000000000001160ac22537fffffffffffffee3158c9df <|
  consChunk 288 0x8000000000000004181409e57fffffffffffffeefe0113ca7ffffffffffffffe4813df29 <|
  consChunk 288 0x800000000000000452d572d57fffffffffffffef36449434800000000000000bf5f792bd <|
  consChunk 288 0x800000000000000bc22a7a4d80000000000000020817983c800000000000000b1ce19c33 <|
  consChunk 288 0x80000000023f157d658529b18000000001f854e587f8f2e38000000000000000b31705e4 <|
  consChunk 288 0x800000000036a957ff1f2dab80000000006f002ef058bbd980000000009c30a818f5588e <|
  consChunk 288 0x8000000000061a1efa83865d80000000001291c73a2e900380000000002d39c038a36097 <|
  consChunk 288 0x800000000005d106a9692c8a800000000007a44968fc7cd380000000001035c132993404 <|
  consChunk 288 0x80000000000162f32e51226b80000000000264ddc3b51f298000000000013a9c41a19017 <|
  consChunk 288 0x8000000000018435c7755cb88000000000000e62b46d6434800000000002bea11b90a80d <|
  consChunk 288 0x800000000000fba94c01066a800000000000b98d36e71d18800000000000471d60c3bd3b <|
  consChunk 288 0x8000000000000512d368ff2e800000000000c57e196019cf80000000000010d61f8c7977 <|
  consChunk 288 0x800000000000000666bd06d480000000000003fe6261a001800000000000858e97256f0a <|
  0x800000000000e4eec6c85a998000000000005f3605caad1d8000000000000000382f8185

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2758` pass. -/
theorem node2758_first : firstCheck 2758 node2758 = true := by
  cega

/-- The fields `13` to `24` of the node `2758` pass. -/
theorem node2758_second : fieldsCheck 13 12 2758 node2758 = true := by
  cega

/-- The stored value of the node `2759`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2759 : ℕ :=
  consChunk 288 0x7fffffffffffff4cd9f03f077ffffffffffffe9a6ffc800580000000000000718a7e8ccb <|
  consChunk 288 0x7fffffffffffff96797f60608000000000000066812b104b80000000000000a2a1445795 <|
  consChunk 288 0x800000000000003e5c9da9db7fffffffffffffd71c3cf5ce80000000000000392c38f947 <|
  consChunk 288 0x7fffffffffffffed7f5382578000000000000025b405f97a7fffffffffffffda0303ce13 <|
  consChunk 288 0x800000000000001ba17d902780000000000000119a3c54707fffffffffffffee02eeb402 <|
  consChunk 288 0x80000000000000041d5aa6f07fffffffffffffeec84667f67ffffffffffffffe473ed360 <|
  consChunk 288 0x8000000000000004623a73987fffffffffffffeef7494471800000000000000c1b73d61b <|
  consChunk 288 0x800000000000000bec939c9980000000000000020ff5f9b6800000000000000b3cb250b3 <|
  consChunk 288 0x8000000002465a59da2f8a008000000001fc6cdf72dd68b38000000000000000b98217f3 <|
  consChunk 288 0x800000000037599d1c2ce25280000000007064da3d4bbb6380000000009e22f2895dda52 <|
  consChunk 288 0x8000000000062ef807518d09800000000012ce43b2144c7d80000000002dcb739450f359 <|
  consChunk 288 0x800000000005e3e93a2bc1b2800000000007bd27c60a1d6f8000000000106a14efc251cd <|
  consChunk 288 0x8000000000016753702365fa8000000000026d21ab92a2ce8000000000013ef6a51bf3d0 <|
  consChunk 288 0x800000000001891d165b15768000000000000ea63125b970800000000002c7b323ec0d7d <|
  consChunk 288 0x800000000000ff019ed82c76800000000000bbd3f80a7e1c800000000000484765d29ec1 <|
  consChunk 288 0x80000000000005284e1c9a81800000000000c80e3b562672800000000000110ef007caa1 <|
  consChunk 288 0x8000000000000006834ceba580000000000004214d63c43680000000000087426e9e91cc <|
  0x800000000000e5814f7d0deb8000000000005faf68225c3b8000000000000000386b4eeb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2759` pass. -/
theorem node2759_first : firstCheck 2759 node2759 = true := by
  cega

/-- The fields `13` to `24` of the node `2759` pass. -/
theorem node2759_second : fieldsCheck 13 12 2759 node2759 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

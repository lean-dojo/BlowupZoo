/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0007
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `152` to `159` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `152` to `159`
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

* `node0152` to `node0159`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0152_first`, `_second` to `node0159_first`, `_second`: the two tests of a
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

/-- The stored value of the node `152`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0152 : ℕ :=
  consChunk 288 0x80000000000000290f8a782980000000000000332f22fe1d7fffffffffffffccd65b27c9 <|
  consChunk 288 0x800000000000000888ddf0507fffffffffffffee258aed4b7fffffffffffffe360290b73 <|
  consChunk 288 0x8000000000000005fa7f1b267ffffffffffffffeab72a7327fffffffffffffff596b225f <|
  consChunk 288 0x7ffffffffffffffa574879b7800000000000000a942c48877ffffffffffffff6594e3042 <|
  consChunk 288 0x80000000000000075837d68980000000000000047b0ae1957ffffffffffffff4fc7c7727 <|
  consChunk 288 0x80000000000000050a9e0daa7ffffffffffffffd69fcec5880000000000000069b30d61d <|
  consChunk 288 0x7ffffffffffffffd196e482f7ffffffffffffffd8895fd3d7ffffffffffffff9bda3c49c <|
  consChunk 288 0x7ffffffffffffffa348b36e97ffffffffffffffdc30c777e7ffffffffffffffc57632cc7 <|
  consChunk 288 0x800000000226fbc5a34b234380000000022938fcffc19af0800000000000000015c43f76 <|
  consChunk 288 0x8000000000466e0dcc2054ea8000000000aca4502c204f6580000000016801cb32479923 <|
  consChunk 288 0x800000000003de5e2cc7e411800000000011a2d468d4ac6680000000001a50c2a94286f3 <|
  consChunk 288 0x80000000002af2f41c3c35a280000000002d277a1249e8cf80000000002138b63d8749f9 <|
  consChunk 288 0x800000000018f7c30902a04e80000000002882d68452e9a980000000000b3f17d41d3b5f <|
  consChunk 288 0x80000000000b0a620d2626d78000000000096de0967c5247800000000014313f9bf9f368 <|
  consChunk 288 0x800000000006447a1d69ef5a80000000000c927d2e419f7380000000000660cf8cd456fb <|
  consChunk 288 0x8000000000026897476b9bc280000000000f0df5d6e7be1980000000000403e0bb3824ea <|
  consChunk 288 0x8000000000000000142579ac800000000001eaf8eceb2b7d8000000000172b2ee10a8897 <|
  0x80000000000039dcba2789b58000000000003a797df0bbd18000000000000000015cf60b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `152` pass. -/
theorem node0152_first : firstCheck 152 node0152 = true := by
  cega

/-- The fields `13` to `24` of the node `152` pass. -/
theorem node0152_second : fieldsCheck 13 12 152 node0152 = true := by
  cega

/-- The stored value of the node `153`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0153 : ℕ :=
  consChunk 288 0x800000000000002930e6baa680000000000000337fa2a23e7fffffffffffffcc7562e0ce <|
  consChunk 288 0x80000000000000083b0498467fffffffffffffee585264867fffffffffffffe36d5b6dab <|
  consChunk 288 0x80000000000000065060fc137ffffffffffffffe8acb8c337fffffffffffffffb05d0ad5 <|
  consChunk 288 0x7ffffffffffffffa48785f98800000000000000ab7ddbf0b7ffffffffffffff616880ee9 <|
  consChunk 288 0x800000000000000737921e0480000000000000045a3ca5007ffffffffffffff4fc68b4c3 <|
  consChunk 288 0x8000000000000004e029ec237ffffffffffffffd9e8145768000000000000006a05d4a0a <|
  consChunk 288 0x7ffffffffffffffd3fe148f47ffffffffffffffdd4c3f1c37ffffffffffffff9a9ec15fd <|
  consChunk 288 0x7ffffffffffffffa0af802657ffffffffffffffdfdcdded87ffffffffffffffc1655d1f7 <|
  consChunk 288 0x80000000022a2510215cc60b80000000022dd60df801d8957fffffffffffffffdca0c9e1 <|
  consChunk 288 0x800000000044ab9e7b5b990a8000000000aaded52574c551800000000167e37d5695e52c <|
  consChunk 288 0x80000000000405fc137ebaa6800000000012070615a2918980000000001989ab441c1106 <|
  consChunk 288 0x80000000002b45861ce2759480000000002e342921b6637b80000000002270ce8f23cad1 <|
  consChunk 288 0x8000000000190dbf36520c72800000000027f9e802e457e680000000000b38b570b516a4 <|
  consChunk 288 0x80000000000aa316a2ab436e80000000000970ae37a9385f8000000000136126a417e8ca <|
  consChunk 288 0x800000000006089a92dbee8c80000000000cddc53f95d5558000000000060b6764ca99d1 <|
  consChunk 288 0x800000000002541ab497d14a80000000000fd20e969dc08c800000000003fd7c8ec6f059 <|
  consChunk 288 0x80000000000000001450eb078000000000020a54abf1153e800000000017da99f267911d <|
  0x8000000000003a310976942b8000000000003ace4d87df5a8000000000000000015f0a35

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `153` pass. -/
theorem node0153_first : firstCheck 153 node0153 = true := by
  cega

/-- The fields `13` to `24` of the node `153` pass. -/
theorem node0153_second : fieldsCheck 13 12 153 node0153 = true := by
  cega

/-- The stored value of the node `154`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0154 : ℕ :=
  consChunk 288 0x800000000000002950ece6878000000000000033cf2c48ea7fffffffffffffcc150bd81f <|
  consChunk 288 0x8000000000000007ec234c677fffffffffffffee8c7fc9697fffffffffffffe37c08a383 <|
  consChunk 288 0x8000000000000006a5a593537ffffffffffffffe6a25f432800000000000000007a85564 <|
  consChunk 288 0x7ffffffffffffffa3b380d5f800000000000000ad974671c7ffffffffffffff5d54fbb60 <|
  consChunk 288 0x80000000000000071467810c8000000000000004395b81657ffffffffffffff4fefe7b2b <|
  consChunk 288 0x8000000000000004b3a49f937ffffffffffffffdd43ab5318000000000000006a407337f <|
  consChunk 288 0x7ffffffffffffffd67713ea27ffffffffffffffe22291c7e7ffffffffffffff997165cdb <|
  consChunk 288 0x7ffffffffffffff9e361f1137ffffffffffffffe3900d1b37ffffffffffffffbd603070f <|
  consChunk 288 0x80000000022d482d2c07b1408000000002327486a37279287fffffffffffffffa3eeede4 <|
  consChunk 288 0x800000000042ecb9a966fd638000000000a912b1b5e6842f800000000167b927c5e8e7d4 <|
  consChunk 288 0x8000000000042f00790ca67e80000000001277c370a9b78c800000000018cef730adefbd <|
  consChunk 288 0x80000000002b8ab87293e3b180000000002f393e965c1e76800000000023ad731521b12e <|
  consChunk 288 0x8000000000192610161c09b0800000000027632c7ba6092f80000000000b2dc00ab80b40 <|
  consChunk 288 0x80000000000a419711f7a1ae8000000000097056f06174948000000000128ea273d81862 <|
  consChunk 288 0x800000000005dc6bc76cb52480000000000d281fe623b94e800000000005bb0590d5fb56 <|
  consChunk 288 0x800000000002467266c205888000000000109ca31f0eb305800000000003fa0f284f3ffc <|
  consChunk 288 0x8000000000000000147c30fd8000000000022e770b0c763b800000000018825d75c684e3 <|
  0x8000000000003a86014972e58000000000003b23c3c86cd5800000000000000001611ccf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `154` pass. -/
theorem node0154_first : firstCheck 154 node0154 = true := by
  cega

/-- The fields `13` to `24` of the node `154` pass. -/
theorem node0154_second : fieldsCheck 13 12 154 node0154 = true := by
  cega

/-- The stored value of the node `155`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0155 : ℕ :=
  consChunk 288 0x80000000000000296ff69a5580000000000000341e1d03097fffffffffffffcbb4fc83cb <|
  consChunk 288 0x80000000000000079c8058c47fffffffffffffeec1c9f7ce7fffffffffffffe38be1d54a <|
  consChunk 288 0x8000000000000006fa0facbe7ffffffffffffffe4998c1c280000000000000005f0d109f <|
  consChunk 288 0x7ffffffffffffffa2f9e6ef0800000000000000af8c88c5b7ffffffffffffff595da7e9b <|
  consChunk 288 0x8000000000000006eea9fa9080000000000000041867181b7ffffffffffffff504581968 <|
  consChunk 288 0x80000000000000048511e7b77ffffffffffffffe0b2ad5c08000000000000006a62bb7d6 <|
  consChunk 288 0x7ffffffffffffffd900ea4707ffffffffffffffe70b5998d7ffffffffffffff98520a6cb <|
  consChunk 288 0x7ffffffffffffff9bdda5f967ffffffffffffffe748c2db47ffffffffffffffb967dbe9b <|
  consChunk 288 0x8000000002306856cbe9e04c80000000023717a3c18d5c647fffffffffffffff6bc93414 <|
  consChunk 288 0x8000000000413154f17541768000000000a740d695e0891080000000016784fb37bc5aed <|
  consChunk 288 0x800000000004591cf320ab38800000000012f3520048f45d8000000000181fa1005d5e48 <|
  consChunk 288 0x80000000002bc145de007cc3800000000030347cdcf9559e800000000024ec309d6a20ec <|
  consChunk 288 0x80000000001940a727034f6b800000000026be6dd9215c9980000000000b1df851931753 <|
  consChunk 288 0x800000000009e637bffb010d8000000000096cf325585051800000000011ba4ab7c52ce7 <|
  consChunk 288 0x800000000005c04644bd857a80000000000d717e8f2980bf800000000005705a83344e80 <|
  consChunk 288 0x8000000000023f942e6755808000000000116ceefed378c2800000000003f9ccf49bd806 <|
  consChunk 288 0x800000000000000014a74a778000000000025706fbd7ba88800000000019219339306fdc <|
  0x8000000000003adc78136bc38000000000003b7ab641575f800000000000000001632dd2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `155` pass. -/
theorem node0155_first : firstCheck 155 node0155 = true := by
  cega

/-- The fields `13` to `24` of the node `155` pass. -/
theorem node0155_second : fieldsCheck 13 12 155 node0155 = true := by
  cega

/-- The stored value of the node `156`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0156 : ℕ :=
  consChunk 288 0x80000000000000298e4437d480000000000000346cb7b1327fffffffffffffcb54f478a4 <|
  consChunk 288 0x80000000000000074c4fd1337fffffffffffffeef7fb9b3e7fffffffffffffe39cae22d4 <|
  consChunk 288 0x80000000000000074d70a63b7ffffffffffffffe293546cd8000000000000000b65b0fbd <|
  consChunk 288 0x7ffffffffffffffa25bbd6a7800000000000000b15bce1ec7ffffffffffffff55850cdc1 <|
  consChunk 288 0x8000000000000006c65398e48000000000000003f75f7f017ffffffffffffff50c86baed <|
  consChunk 288 0x8000000000000004547b52f47ffffffffffffffe434e43998000000000000006a6cb18fd <|
  consChunk 288 0x7ffffffffffffffdb9a76e6d7ffffffffffffffec053f5327ffffffffffffff974098143 <|
  consChunk 288 0x7ffffffffffffff99a73d9ac7ffffffffffffffeb0547fcf7ffffffffffffffb57dc1368 <|
  consChunk 288 0x8000000002338702fdb98a4080000000023bc0ef02eb58147fffffffffffffff344b8d16 <|
  consChunk 288 0x80000000003f793268a5c9088000000000a569896873d36480000000016747d90c75c183 <|
  consChunk 288 0x80000000000484151bd934668000000000137856750a8daf8000000000177acc3527426c <|
  consChunk 288 0x80000000002be85e25c1106d800000000031243ae4f50c9b8000000000262b230ccde313 <|
  consChunk 288 0x8000000000195d73983b30428000000000260bd50b0c415b80000000000b094549e95ed0 <|
  consChunk 288 0x8000000000099156a30f90fb80000000000966a598518f49800000000010e4e8dc9f6216 <|
  consChunk 288 0x800000000005b46a955d908780000000000db9d4034de72f8000000000052c17095f8bff <|
  consChunk 288 0x8000000000023f69ecdaec728000000000124212293bb28e800000000003fce3d558a2ad <|
  consChunk 288 0x800000000000000014d2366380000000000283a214734652800000000019b7524d3eacb1 <|
  0x8000000000003b34ccc82fb28000000000003bd383e17706800000000000000001653d37

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `156` pass. -/
theorem node0156_first : firstCheck 156 node0156 = true := by
  cega

/-- The fields `13` to `24` of the node `156` pass. -/
theorem node0156_second : fieldsCheck 13 12 156 node0156 = true := by
  cega

/-- The stored value of the node `157`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0157 : ℕ :=
  consChunk 288 0x8000000000000029abee32af8000000000000034bb1566d77fffffffffffffcaf4db89f2 <|
  consChunk 288 0x8000000000000006fba9fd957fffffffffffffef2efdfee47fffffffffffffe3ae570ad1 <|
  consChunk 288 0x80000000000000079faf66e67ffffffffffffffe090485d580000000000000010d79db16 <|
  consChunk 288 0x7ffffffffffffffa1d974f12800000000000000b3042f44a7ffffffffffffff51cc88218 <|
  consChunk 288 0x80000000000000069b69b2c18000000000000003d6462cbd7ffffffffffffff5178ec5e5 <|
  consChunk 288 0x800000000000000421f20b1d7ffffffffffffffe7c9a32948000000000000006a5e9416d <|
  consChunk 288 0x7ffffffffffffffde426c89e7fffffffffffffff10e6fbbb7ffffffffffffff963d1109a <|
  consChunk 288 0x7ffffffffffffff97943945c7ffffffffffffffeec3ba5157ffffffffffffffb1a3937d6 <|
  consChunk 288 0x800000000236a3935cf7c7d18000000002406fe8a2396d097ffffffffffffffefd939c0c <|
  consChunk 288 0x80000000003dc40feba828328000000000a38c70a17dcb21800000000167012f1b0eaf17 <|
  consChunk 288 0x800000000004afc9d0c4d73a800000000014061f32c33d5c800000000016e00dd1cf6982 <|
  consChunk 288 0x80000000002bffc83504561f800000000032079e821f1379800000000027694148a1b431 <|
  consChunk 288 0x8000000000197c614b83f0668000000000254bfada74907e80000000000aefbb877aa42b <|
  consChunk 288 0x800000000009435b5fb0a60b8000000000095d98f19109578000000000100f7998ecb39d <|
  consChunk 288 0x800000000005b8f499ddda9180000000000e011441a34153800000000004eee0861321c0 <|
  consChunk 288 0x80000000000245cd7524f8fb8000000000131b08c6d026f68000000000040375ee8ee81c <|
  consChunk 288 0x800000000000000014fcf3ad800000000002b3da3e5348f280000000001a42ab96399b3a <|
  0x8000000000003b8eef2c53148000000000003c2e1c6869a6800000000000000001674af8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `157` pass. -/
theorem node0157_first : firstCheck 157 node0157 = true := by
  cega

/-- The fields `13` to `24` of the node `157` pass. -/
theorem node0157_second : fieldsCheck 13 12 157 node0157 = true := by
  cega

/-- The stored value of the node `158`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0158 : ℕ :=
  consChunk 288 0x8000000000000029c8df04018000000000000035091ed6a27fffffffffffffca94c837b2 <|
  consChunk 288 0x8000000000000006aa87d05f7fffffffffffffef66dd36987fffffffffffffe3c0ed5ddf <|
  consChunk 288 0x8000000000000007f0cab3ab7ffffffffffffffde9063f8c8000000000000001646b7cad <|
  consChunk 288 0x7ffffffffffffffa172dd5fa800000000000000b485c825c7ffffffffffffff4e34304ba <|
  consChunk 288 0x80000000000000066dfddae58000000000000003b51e954a7ffffffffffffff52566d127 <|
  consChunk 288 0x8000000000000003ed8f28257ffffffffffffffeb6fb82698000000000000006a38da175 <|
  consChunk 288 0x7ffffffffffffffe0f755cdd7fffffffffffffff624919887ffffffffffffff95479c466 <|
  consChunk 288 0x7ffffffffffffff95a6221027fffffffffffffff282100e87ffffffffffffffaddb63f99 <|
  consChunk 288 0x800000000239bb775fdf17a580000000024522211e0a27b47ffffffffffffffec7c08761 <|
  consChunk 288 0x80000000003c11d6263d70bf8000000000a1a8c157b6596d800000000166af236cbff74a <|
  consChunk 288 0x800000000004dc3db13b2e698000000000149cc72306a7a98000000000164f9a022ecc81 <|
  consChunk 288 0x80000000002c07e367c92a2d800000000032dea862a826cd800000000028a676b15e251f <|
  consChunk 288 0x8000000000199d58651679a98000000000247fe0db87475b80000000000ad19a9786b18a <|
  consChunk 288 0x800000000008fcb36209bb0280000000000951fbd74afea080000000000f3b223bc5219c <|
  consChunk 288 0x800000000005cdd17b516c0280000000000e47344cd32555800000000004b9454615c5b8 <|
  consChunk 288 0x8000000000025285cc29d2a2800000000013f6a8a561e49e8000000000040d95b99b2437 <|
  consChunk 288 0x800000000000000015278142800000000002e735166a689480000000001ac2aa47e810b7 <|
  0x8000000000003bea69ad92608000000000003c8a0a3ed55880000000000000000169570c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `158` pass. -/
theorem node0158_first : firstCheck 158 node0158 = true := by
  cega

/-- The fields `13` to `24` of the node `158` pass. -/
theorem node0158_second : fieldsCheck 13 12 158 node0158 = true := by
  cega

/-- The stored value of the node `159`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0159 : ℕ :=
  consChunk 288 0x8000000000000029e4d728c9800000000000003556904ca27fffffffffffffca34fbef94 <|
  consChunk 288 0x800000000000000658c639fb7fffffffffffffef9fc4a9ba7fffffffffffffe3d4a597cd <|
  consChunk 288 0x800000000000000840d656297ffffffffffffffdc93205438000000000000001bb4981d0 <|
  consChunk 288 0x7ffffffffffffffa1273af57800000000000000b5e196ca77ffffffffffffff4abafdbb4 <|
  consChunk 288 0x80000000000000063e2c57d7800000000000000393ee537a7ffffffffffffff535f970fd <|
  consChunk 288 0x8000000000000003b77272577ffffffffffffffef2578a6a80000000000000069fc263f6 <|
  consChunk 288 0x7ffffffffffffffe3b7a13327fffffffffffffffb44d746a7ffffffffffffff946088066 <|
  consChunk 288 0x7ffffffffffffff93deb2cb37fffffffffffffff63e241217ffffffffffffffaa2799196 <|
  consChunk 288 0x80000000023ccab53891737e800000000249d3b9c67cd0747ffffffffffffffe92f255dd <|
  consChunk 288 0x80000000003a62b8e3d1a65480000000009fbd808a3314cf8000000001664f016f3dacfc <|
  consChunk 288 0x80000000000509918de706378000000000153d2686755ea0800000000015ca491e5f5000 <|
  consChunk 288 0x80000000002c0187d76559b0800000000033aa0e5aea07fb800000000029e382df6e3b02 <|
  consChunk 288 0x800000000019c03d846ec46c800000000023a8d497a1277280000000000aaf415f59dcd5 <|
  consChunk 288 0x800000000008bdcb2f7c74e580000000000943fc84dfff3b80000000000e691ccd12095e <|
  consChunk 288 0x800000000005f2bb37b53fd380000000000e8c29ee99aba58000000000048bb405a8ee6e <|
  consChunk 288 0x8000000000026546a7ea248e800000000014d3a5789527de8000000000041b445b623b08 <|
  consChunk 288 0x80000000000000001551de0d8000000000031d2d667b81e680000000001b36589ba40eb8 <|
  0x8000000000003c46752e4caf8000000000003ce68641e83c8000000000000000016b616e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `159` pass. -/
theorem node0159_first : firstCheck 159 node0159 = true := by
  cega

/-- The fields `13` to `24` of the node `159` pass. -/
theorem node0159_second : fieldsCheck 13 12 159 node0159 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0407
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3352` to `3359` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3352` to `3359`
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

* `node3352` to `node3359`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3352_first`, `_second` to `node3359_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3352`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3352 : ℕ :=
  consChunk 288 0x800000000000076e83112d7d80000000000013ed2ea979307fffffffffffed44bf20e2e5 <|
  consChunk 288 0x80000000000004ccf1b7ec297ffffffffffffacad5e2a5b07ffffffffffffdbb0b39c351 <|
  consChunk 288 0x7ffffffffffffe2d67b2bb4a80000000000000edd104d6607ffffffffffffee89aa9e519 <|
  consChunk 288 0x7fffffffffffffefe049cb247ffffffffffffef2e8e4ad28800000000000029bd9d440d6 <|
  consChunk 288 0x7ffffffffffffed3f58bd4387fffffffffffff7e405e02b9800000000000006d0d7b68f9 <|
  consChunk 288 0x7fffffffffffffa4fed0cd16800000000000012f6a1f7b737fffffffffffffe8ecc42e50 <|
  consChunk 288 0x7fffffffffffffd0ef1ffd3c7fffffffffffffea0d6bbc907fffffffffffffb5f808edf7 <|
  consChunk 288 0x7fffffffffffff3d81bb917f800000000000000608d89c007fffffffffffff744ecbab1d <|
  consChunk 288 0x80000002ef9de5e3173bdd1a80000003812f50dad5ba46e37fffffffffffffe299ce51cc <|
  consChunk 288 0x80000000521ddc7ec88dc9448000000079693daedcc6322f800000012f246f9da4f2786f <|
  consChunk 288 0x800000000326f48f1293e3d78000000020c7c5601f11095e8000000042aa05bddf1043b6 <|
  consChunk 288 0x8000000007897da8df8486a7800000000e8d2ef27387335b80000000128468d478fa53f3 <|
  consChunk 288 0x80000000026b70498f1853da8000000003700b30d5dc879a8000000001c566d3e18de10b <|
  consChunk 288 0x8000000002b9edb093847b4c800000000027cc88b6b0106f8000000002c485017ffdfc95 <|
  consChunk 288 0x8000000001163ec3f3667f838000000001b51cf03497e9ad80000000009a28de96630b40 <|
  consChunk 288 0x8000000000100a8d05bd9da88000000000ed197660316f6b80000000002349c044717dee <|
  consChunk 288 0x8000000000000024eb84f5d2800000000007d8b0db96e22b8000000000de6992e088262f <|
  0x80000000000acfa78c32d80a80000000000ae6b92019d0a9800000000000000032370403

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3352` pass. -/
theorem node3352_first : firstCheck 3352 node3352 = true := by
  cega

/-- The fields `13` to `24` of the node `3352` pass. -/
theorem node3352_second : fieldsCheck 13 12 3352 node3352 = true := by
  cega

/-- The stored value of the node `3353`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3353 : ℕ :=
  consChunk 288 0x80000000000007749459d5bf80000000000013d02bb1b9ed7fffffffffffed5568ee083c <|
  consChunk 288 0x80000000000004ce01ba8dc97ffffffffffffad56043e7837ffffffffffffdb598b2f100 <|
  consChunk 288 0x7ffffffffffffe3497a492a180000000000000ec9cb199ae7ffffffffffffee0f7eb9d92 <|
  consChunk 288 0x7ffffffffffffff28fa1d5d27ffffffffffffeeca65580288000000000000299e2edc4c0 <|
  consChunk 288 0x7ffffffffffffed9e9cf1d657fffffffffffff7d7628befa800000000000006a4a26a01c <|
  consChunk 288 0x7fffffffffffffa09c1b97ce8000000000000130b5b712e47fffffffffffffe8fb6c7997 <|
  consChunk 288 0x7fffffffffffffcfa1ac53877fffffffffffffecddfc181e7fffffffffffffb4ef8bc298 <|
  consChunk 288 0x7fffffffffffff3bff21030d80000000000000039f7d2e9d7fffffffffffff79d8c1bfb9 <|
  consChunk 288 0x80000002f2e1a92a71ccde618000000385a600101bf06f047fffffffffffffe13cdd7419 <|
  consChunk 288 0x800000005290e77054fab482800000007a689c44d5cbfaf68000000131c42d4a549f2c52 <|
  consChunk 288 0x80000000032d5ae9f32aace180000000211571e656e24a2780000000432ae444105836db <|
  consChunk 288 0x80000000079e195df250e36e800000000e9ffb03a89448608000000012a20b8ebda4c391 <|
  consChunk 288 0x800000000270ded1fbde68d4800000000376a31fe184078b8000000001ca0ff51a751555 <|
  consChunk 288 0x8000000002bdd463c643d7728000000000279387e43cb6018000000002c594cc10fddd9e <|
  consChunk 288 0x80000000011a749ecc9fcf978000000001b6fd9a31b1273980000000009bc664205ce408 <|
  consChunk 288 0x80000000000f85b18c6024c48000000000ee50aaf5622bbc8000000000242db1aeb04a61 <|
  consChunk 288 0x80000000000000241ff694c28000000000081816108fe1c08000000000dec3b4a627aa72 <|
  0x80000000000ad4d35a988caf80000000000aebaf34ff8292800000000000000031b02c65

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3353` pass. -/
theorem node3353_first : firstCheck 3353 node3353 = true := by
  cega

/-- The fields `13` to `24` of the node `3353` pass. -/
theorem node3353_second : fieldsCheck 13 12 3353 node3353 = true := by
  cega

/-- The stored value of the node `3354`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3354 : ℕ :=
  consChunk 288 0x800000000000077a947bf08280000000000013b35d8ae7a07fffffffffffed6604587a1d <|
  consChunk 288 0x80000000000004ceea8f93b07ffffffffffffadfc673b2957ffffffffffffdb01180a4ae <|
  consChunk 288 0x7ffffffffffffe3b961e895880000000000000eb7b2d50f17ffffffffffffed94b7b4c08 <|
  consChunk 288 0x7ffffffffffffff558e1b1fa7ffffffffffffee6750c2a4f8000000000000297bc49c546 <|
  consChunk 288 0x7ffffffffffffedfe3df39ea7fffffffffffff7cac492dcc8000000000000067be04a80a <|
  consChunk 288 0x7fffffffffffff9c5c38bd278000000000000131d7705fab7fffffffffffffe92547246e <|
  consChunk 288 0x7fffffffffffffce6ecbdc427fffffffffffffefe19db9957fffffffffffffb3e66eabcf <|
  consChunk 288 0x7fffffffffffff3ab9207c6d80000000000000012762cbe07fffffffffffff7f4a0dae39 <|
  consChunk 288 0x80000002f6318012d1c320dc800000038a229b8c8b284cae7fffffffffffffe00471c67b <|
  consChunk 288 0x800000005305984ab24ddbbd800000007b6b11d897ab7ef180000001346b136e7c7ec526 <|
  consChunk 288 0x800000000333e817b4710781800000002164190d6d167ff78000000043ac91fc98748160 <|
  consChunk 288 0x8000000007b2ec7186fca009800000000eb2a079b05a2b6f8000000012c06562e0e52b9a <|
  consChunk 288 0x800000000276598b79fa633a80000000037d7ca3c2abc8768000000001cec57a94456775 <|
  consChunk 288 0x8000000002c1a528ca01697e800000000027537aa52d4e3a8000000002c6b0bd6945ea7b <|
  consChunk 288 0x80000000011eb8c951c2ba918000000001b8de217b42cfb380000000009d71eebd122670 <|
  consChunk 288 0x80000000000f0164904e36c78000000000efaa69851d894280000000002514927916011a <|
  consChunk 288 0x8000000000000023594bfe9e8000000000085ba95d7f8c458000000000df0348f0cdb173 <|
  0x80000000000ad9fc589979b080000000000af0a2d829a21f8000000000000000312a16fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3354` pass. -/
theorem node3354_first : firstCheck 3354 node3354 = true := by
  cega

/-- The fields `13` to `24` of the node `3354` pass. -/
theorem node3354_second : fieldsCheck 13 12 3354 node3354 = true := by
  cega

/-- The stored value of the node `3355`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3355 : ℕ :=
  consChunk 288 0x800000000000078083219c658000000000001396c5e0b5e97fffffffffffed769126962d <|
  consChunk 288 0x80000000000004cfac6176867ffffffffffffaea087e931c7ffffffffffffdaa76f19649 <|
  consChunk 288 0x7ffffffffffffe426341bc8e80000000000000ea6c0703bf7ffffffffffffed1974c518a <|
  consChunk 288 0x7ffffffffffffff83a5873b97ffffffffffffee056f90caa800000000000029566e860d3 <|
  consChunk 288 0x7ffffffffffffee5e1d4b4687fffffffffffff7be2e6a107800000000000006568a0ce5f <|
  consChunk 288 0x7fffffffffffff9840d966a58000000000000132cf77824a7fffffffffffffe969a96263 <|
  consChunk 288 0x7fffffffffffffcd56c159ad7ffffffffffffff315a37cb67fffffffffffffb2dcc9cb49 <|
  consChunk 288 0x7fffffffffffff39af4565fa7ffffffffffffffea26138797fffffffffffff84a07e6ac3 <|
  consChunk 288 0x80000002f98d2c87148b1b4f800000038ea4eb840076fe6f7fffffffffffffdef10dd0cf <|
  consChunk 288 0x80000000537be6ec1e2595b6800000007c709983bdb2f1bd8000000137190c0d51268781 <|
  consChunk 288 0x80000000033a9b82958b756a8000000021b3b970eb6c5d9c80000000442f042b094b2c07 <|
  consChunk 288 0x8000000007c7f4a249271a41800000000ec51cd405332a7f8000000012df74573821a52c <|
  consChunk 288 0x80000000027be04f955c518f8000000003849664a02425a58000000001d387f63952ae5f <|
  consChunk 288 0x8000000002c55ec997e509448000000000270c65b531593b8000000002c7da9909eeb5e3 <|
  consChunk 288 0x8000000001230bb95922b3348000000001babe6d964f692180000000009f2a3cae07072e <|
  consChunk 288 0x80000000000e7e612c11a11e8000000000f12753ceb2c82a800000000025fdb7399ba371 <|
  consChunk 288 0x8000000000000022976374c3800000000008a29e217207758000000000df27a5820e24c9 <|
  0x80000000000adf2249e805bf80000000000af593cdfbc3dd800000000000000030a4c803

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3355` pass. -/
theorem node3355_first : firstCheck 3355 node3355 = true := by
  cega

/-- The fields `13` to `24` of the node `3355` pass. -/
theorem node3355_second : fieldsCheck 13 12 3355 node3355 = true := by
  cega

/-- The stored value of the node `3356`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3356 : ℕ :=
  consChunk 288 0x80000000000007865ff214fb800000000000137a662d402f7fffffffffffed870f2805ad <|
  consChunk 288 0x80000000000004d047609af97ffffffffffffaf4267b627d7ffffffffffffda4ca511142 <|
  consChunk 288 0x7ffffffffffffe48ff38101680000000000000e96ecab4fc7ffffffffffffec9dd44eb88 <|
  consChunk 288 0x7ffffffffffffffb3259dced7ffffffffffffeda4df73f4b8000000000000292e3d3259e <|
  consChunk 288 0x7ffffffffffffeebe1cd3b7c7fffffffffffff7b1a28bb36800000000000006349757e8a <|
  consChunk 288 0x7fffffffffffff944b8f420480000000000001339e09620b7fffffffffffffe9c7dd7dd2 <|
  consChunk 288 0x7fffffffffffffcc59bdc87d7ffffffffffffff67755f4227fffffffffffffb1d2b5a10f <|
  consChunk 288 0x7fffffffffffff38e0f8a87b7ffffffffffffffc12542ca87fffffffffffff89d9fd46c1 <|
  consChunk 288 0x80000002fcf47278f6c8882a80000003932cbb846cab7a647fffffffffffffde03138d2b <|
  consChunk 288 0x8000000053f3cb4dc826b1c2800000007d792e2ccc65edbe8000000139ce0193032425fb <|
  consChunk 288 0x8000000003417498f020077e8000000022045194a469c45e8000000044b2304861a08d71 <|
  consChunk 288 0x8000000007dd2f9ab21f8850800000000ed76dc2dd5d25858000000012ff366fe15363a5 <|
  consChunk 288 0x80000000028172f6aeba457e80000000038bef0dbc9c0bfc8000000001d857f55a9d9cdd <|
  consChunk 288 0x8000000002c9002372f61de8800000000026be59ebcb80fe8000000002c9141fedf54516 <|
  consChunk 288 0x8000000001276df23e61f4b98000000001bc9e65f62ea2b38000000000a0edf49c55d3a0 <|
  consChunk 288 0x80000000000dfd63c35f6eb28000000000f2c7f1c97c2750800000000026e8733b8b2e39 <|
  consChunk 288 0x8000000000000021da1c3a61800000000008ec2897e784c88000000000df303f8b0f6bde <|
  0x80000000000ae444f7df940f80000000000afa81e07061fe80000000000000003020437a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3356` pass. -/
theorem node3356_first : firstCheck 3356 node3356 = true := by
  cega

/-- The fields `13` to `24` of the node `3356` pass. -/
theorem node3356_second : fieldsCheck 13 12 3356 node3356 = true := by
  cega

/-- The stored value of the node `3357`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3357 : ℕ :=
  consChunk 288 0x800000000000078c2ad0ca50800000000000135e3ffc60f37fffffffffffed977df91370 <|
  consChunk 288 0x80000000000004d0bbf441057ffffffffffffafe205671ce7ffffffffffffd9f0cadf3dd <|
  consChunk 288 0x7ffffffffffffe4f6a0b817580000000000000e883116f697ffffffffffffec21f12756e <|
  consChunk 288 0x7ffffffffffffffe3f510be57ffffffffffffed45bb0512480000000000002903440adb6 <|
  consChunk 288 0x7ffffffffffffef1e1d7973a7fffffffffffff7a5237c95080000000000000616005c3cd <|
  consChunk 288 0x7fffffffffffff907dbcf3f68000000000000134437ed2727fffffffffffffea3f1a4d29 <|
  consChunk 288 0x7fffffffffffffcb77e8b4bc7ffffffffffffffa0403a8667fffffffffffffb0c84b674d <|
  consChunk 288 0x7fffffffffffff384d7daaad7ffffffffffffff97921de8c7fffffffffffff8ef486d9bf <|
  consChunk 288 0x8000000300671da86c8b44688000000397b9e00e5d1d7d9b7fffffffffffffdd3abe30e2 <|
  consChunk 288 0x80000000546d3ec71e97d647800000007e84cbc36449dcb4800000013c89e1a9aba9625d <|
  consChunk 288 0x80000000034872e12fc62921800000002255e070c7bce5358000000045360d30976d6a14 <|
  consChunk 288 0x8000000007f29b2b84c42035800000000ee9918e4cf66e5980000000131faa17c7484cbe <|
  consChunk 288 0x800000000287115739e5057e800000000393856924f9dd5a8000000001dd3608595d1230 <|
  consChunk 288 0x8000000002cc8836b1b4692580000000002669762f7ad0888000000002ca5f23b4a06a71 <|
  consChunk 288 0x80000000012be00a2ec16fa98000000001be7df1bdf002778000000000a2bbb1084c3a9f <|
  consChunk 288 0x80000000000d7f282e51a9d08000000000f48cb53411ad9a800000000027d417aa32dd3b <|
  consChunk 288 0x800000000000002121568c2680000000000937800b594c1a8000000000df1cb02320140b <|
  0x80000000000ae9643ccc9c2e80000000000aff6cea61b3e180000000000000002f9c8d23

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3357` pass. -/
theorem node3357_first : firstCheck 3357 node3357 = true := by
  cega

/-- The fields `13` to `24` of the node `3357` pass. -/
theorem node3357_second : fieldsCheck 13 12 3357 node3357 = true := by
  cega

/-- The stored value of the node `3358`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3358 : ℕ :=
  consChunk 288 0x8000000000000791e40aee988000000000001342551d7dbb7fffffffffffeda7dcd77e54 <|
  consChunk 288 0x80000000000004d10add77907ffffffffffffb07f5ab66457ffffffffffffd993eb16ef3 <|
  consChunk 288 0x7ffffffffffffe55a389369680000000000000e7a88cf4dd7ffffffffffffeba5e0a1775 <|
  consChunk 288 0x80000000000000015fcdc02d7ffffffffffffece818856b0800000000000028d59ade069 <|
  consChunk 288 0x7ffffffffffffef7dfe597317fffffffffffff798b3cd19a800000000000005fabef99af <|
  consChunk 288 0x7fffffffffffff8cd88b55378000000000000134c0545fb87fffffffffffffeace7d898a <|
  consChunk 288 0x7fffffffffffffcab166114d7ffffffffffffffdb90d363b7fffffffffffffafbda52855 <|
  consChunk 288 0x7fffffffffffff37f3f062e67ffffffffffffff6d8bf03247fffffffffffff93ee260644 <|
  consChunk 288 0x8000000303e505a7caec85f6800000039c4c3a3fd4fa3bdd7fffffffffffffdc981e145e <|
  consChunk 288 0x8000000054e83d04eeddd9c1800000007f937048169c0cb4800000013f4c9f5e9cd449c5 <|
  consChunk 288 0x80000000034f9608d9e4965a8000000022a865e3b6cfddb08000000045ba9406692180d1 <|
  consChunk 288 0x80000000080835789242f150800000000efb87645c33e4f9800000001340ce71a1940e07 <|
  consChunk 288 0x80000000028cbb454000305780000000039b5875aa32ad808000000001e222ca69dbd8bd <|
  consChunk 288 0x8000000002cff632403b91128000000000260de83569f9858000000002cbbd949cceb823 <|
  consChunk 288 0x80000000013062ae884656348000000001c05cf7c90d77068000000000a4920a1156303e <|
  consChunk 288 0x80000000000d04677ce3f1a48000000000f675fc9ca0f539800000000028bff302b0f02f <|
  consChunk 288 0x80000000000000206cf3983b80000000000983e0f1ded1ac8000000000deecb7a877662f <|
  0x80000000000aee800b46cb9980000000000b0454dee486bc80000000000000002f19a884

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3358` pass. -/
theorem node3358_first : firstCheck 3358 node3358 = true := by
  cega

/-- The fields `13` to `24` of the node `3358` pass. -/
theorem node3358_second : fieldsCheck 13 12 3358 node3358 = true := by
  cega

/-- The stored value of the node `3359`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3359 : ℕ :=
  consChunk 288 0x80000000000007978c6aad388000000000001326a7ba80007fffffffffffedb82a90fb70 <|
  consChunk 288 0x80000000000004d1354539077ffffffffffffb11a5b516d07ffffffffffffd93608d8a63 <|
  consChunk 288 0x7ffffffffffffe5bab35d57b80000000000000e6df0cd45e7ffffffffffffeb29b1bfea0 <|
  consChunk 288 0x80000000000000049289b68c7ffffffffffffec8c0962a35800000000000028a55e7c6a9 <|
  consChunk 288 0x7ffffffffffffefdd9c6df807fffffffffffff78c5614fce800000000000005e2cf3972f <|
  consChunk 288 0x7fffffffffffff895ce598da8000000000000135152d244b7fffffffffffffeb750a4446 <|
  consChunk 288 0x7fffffffffffffca06587d15800000000000000193eb3e677fffffffffffffaeb2dd8bb9 <|
  consChunk 288 0x7fffffffffffff37d3451ee37ffffffffffffff4332f32bf7fffffffffffff98c4f22e14 <|
  consChunk 288 0x80000003076e0f33cfd2af0f80000003a0e3b8ba12049a4d7fffffffffffffdc1b17a3b2 <|
  consChunk 288 0x800000005564c47cc196e4fe8000000080a51c62cc86f60a80000001421634188435c193 <|
  consChunk 288 0x800000000356ddeb3e9d03af8000000022fbe2eebde24fb080000000463fc099433eb460 <|
  consChunk 288 0x80000000081dfd0d584441ec800000000f0d4f7c4b951f9d800000001362a37efcd0fc7f <|
  consChunk 288 0x800000000292709243e478dc8000000003a3677282d71ecb8000000001e71ee7555772d2 <|
  consChunk 288 0x8000000002d349786ca54f27800000000025abebd4a26fe08000000002cd3186efde0627 <|
  consChunk 288 0x800000000134f6a59b0ac0898000000001c23b5ef99b35d38000000000a66f9bab78e622 <|
  consChunk 288 0x80000000000c8dd581f2cc008000000000f88415648aa13a800000000029ab513566e7b8 <|
  consChunk 288 0x800000000000001fbcd5767a800000000009d08ed03aae488000000000dea03f81957a25 <|
  0x80000000000af3986ffe8c5980000000000b0939cb1672e480000000000000002e9798e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3359` pass. -/
theorem node3359_first : firstCheck 3359 node3359 = true := by
  cega

/-- The fields `13` to `24` of the node `3359` pass. -/
theorem node3359_second : fieldsCheck 13 12 3359 node3359 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0546
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4464` to `4471` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4464` to `4471`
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

* `node4464` to `node4471`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4464_first`, `_second` to `node4471_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4464`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4464 : ℕ :=
  consChunk 288 0x800000000000034f34d9b937800000000000047cd61998c77ffffffffffffae09101df7a <|
  consChunk 288 0x80000000000001b115ada4957ffffffffffffe07f360ba847ffffffffffffda2b032d054 <|
  consChunk 288 0x7fffffffffffff1aa67cf3b080000000000000669cc7bd517ffffffffffffec6b9aea4e2 <|
  consChunk 288 0x800000000000004e677becac7fffffffffffff6ffc3757d480000000000000ac14e60e4b <|
  consChunk 288 0x7fffffffffffff9edaa524047fffffffffffffb79dd828f48000000000000078d2dbfadd <|
  consChunk 288 0x7fffffffffffffe95eaa4ad58000000000000050d1b306378000000000000009109a2972 <|
  consChunk 288 0x7ffffffffffffff00aebb011800000000000002f0ea5a8e57fffffffffffffc2dbc139f0 <|
  consChunk 288 0x7fffffffffffffd196becb26800000000000000139657f187fffffffffffffc51ecf854e <|
  consChunk 288 0x800000047a1ce436ce8320cf800000055fa8195836e907b97ffffffffffffffad97dd3e5 <|
  consChunk 288 0x80000000b2ecfe655b52abac80000001456702460efb4cf180000002aa14f08260208347 <|
  consChunk 288 0x800000000833a122203f46a38000000048c3e758fdf4e69e8000000075b84d26bdcb4c3e <|
  consChunk 288 0x800000000e5343a209c9600b800000001c7dd930485f4d9e8000000032ca59d9be28a368 <|
  consChunk 288 0x8000000005290b8afa9bf089800000000830ce9f8806af158000000003dd04f5d2b776e8 <|
  consChunk 288 0x8000000004dc6accdd4f94fe80000000002eef9843ddbe288000000006b4afe3f5eac3c7 <|
  consChunk 288 0x8000000002918ab7189320f980000000020fb31e6dfb3caf80000000014564149d37ca99 <|
  consChunk 288 0x8000000000419127298fb42b800000000335b41d74ece29680000000004c8c03aae4e55b <|
  consChunk 288 0x80000000000000009c1c18b180000000001e44bd671dd4f58000000001a3aae19b3747ec <|
  0x80000000000a26562a35492280000000000a262ea790a464800000000000000004e3abcb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4464` pass. -/
theorem node4464_first : firstCheck 4464 node4464 = true := by
  cega

/-- The fields `13` to `24` of the node `4464` pass. -/
theorem node4464_second : fieldsCheck 13 12 4464 node4464 = true := by
  cega

/-- The stored value of the node `4465`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4465 : ℕ :=
  consChunk 288 0x80000000000003449d16ae238000000000000471d3be14af7ffffffffffffae9b41c59ec <|
  consChunk 288 0x80000000000001ad4a73027a7ffffffffffffe0cb5dadc187ffffffffffffdaa0e0352fd <|
  consChunk 288 0x7fffffffffffff1de04dd11b80000000000000655b5d533e7ffffffffffffeca590313a9 <|
  consChunk 288 0x800000000000004ddb9ad6eb7fffffffffffff70f8fa93ef80000000000000aa1a2eea9a <|
  consChunk 288 0x7fffffffffffffa034932d227fffffffffffffb887bef7228000000000000077dd45c479 <|
  consChunk 288 0x7fffffffffffffea222014e4800000000000004fc4da85e1800000000000000934f43f2c <|
  consChunk 288 0x7ffffffffffffff083224b2e800000000000002e91d82af17fffffffffffffc35024b4f5 <|
  consChunk 288 0x7fffffffffffffd20a27e2fa8000000000000001be1cb0b57fffffffffffffc58baf1cce <|
  consChunk 288 0x8000000474998050db2d18d08000000559e247a052a077bb7ffffffffffffffac5a13d5e <|
  consChunk 288 0x80000000b206a437ca7cf6bf8000000143ca7182803b52be80000002a6978fe4e04e5924 <|
  consChunk 288 0x80000000082a40c00435f77d8000000048757eaec2eb9b7180000000752a8d1e8bc0791e <|
  consChunk 288 0x800000000e3dc2f30aaacf84800000001c543af9b92f08e080000000328f33ad7e4d8c5a <|
  consChunk 288 0x800000000521b348405c5a6a80000000082749602bf45ecd8000000003d7bbe94d77726c <|
  consChunk 288 0x8000000004d7a7ca6a957f3380000000002ed208ffd50de28000000006ada521855e0a6f <|
  consChunk 288 0x80000000028dd6844e336ecc80000000020e861b882b5839800000000144cae508d21852 <|
  consChunk 288 0x800000000041c5b3123da2858000000003316118c2bcc17280000000004d0303a25906b4 <|
  consChunk 288 0x80000000000000009edd840680000000001dad57a642f66b80000000019fc403d1bfecb6 <|
  0x80000000000a28b07514f92880000000000a28819e42b533800000000000000004f2118a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4465` pass. -/
theorem node4465_first : firstCheck 4465 node4465 = true := by
  cega

/-- The fields `13` to `24` of the node `4465` pass. -/
theorem node4465_second : fieldsCheck 13 12 4465 node4465 = true := by
  cega

/-- The stored value of the node `4466`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4466 : ℕ :=
  consChunk 288 0x8000000000000339d18793db800000000000046689fb7c3d7ffffffffffffaf321ff7ee6 <|
  consChunk 288 0x80000000000001a96a1477717ffffffffffffe118c3bbecc7ffffffffffffdb188c39ee5 <|
  consChunk 288 0x7fffffffffffff2126fd92f3800000000000006413796aea7ffffffffffffece0c439990 <|
  consChunk 288 0x800000000000004d4c31605e7fffffffffffff71fa24c98680000000000000a81a87c25a <|
  consChunk 288 0x7fffffffffffffa196e6632a7fffffffffffffb9755431238000000000000076deea4776 <|
  consChunk 288 0x7fffffffffffffeae5bc3a8e800000000000004eb46c1bdf80000000000000095b341a73 <|
  consChunk 288 0x7ffffffffffffff0ffbeaf18800000000000002e1700d6e97fffffffffffffc3c8315a71 <|
  consChunk 288 0x7fffffffffffffd28255ad9f8000000000000002428939e17fffffffffffffc5fb112b60 <|
  consChunk 288 0x800000046f1bbe22825fc48580000005541ccb0cb258529d7ffffffffffffffab6776f5b <|
  consChunk 288 0x80000000b122b06523f7f9fc800000014232f35eade1337f80000002a322970a8953a7f1 <|
  consChunk 288 0x800000000820f7466113f225800000004827e9b456c33f7880000000749e0c9de843e86a <|
  consChunk 288 0x800000000e2889171c12b106800000001c2b043c497c9a778000000032549ea7dff9769e <|
  consChunk 288 0x80000000051a6b5f3177523580000000081ddb42396b3dfa8000000003d2866f93fe3a79 <|
  consChunk 288 0x8000000004d2faace1e6271980000000002eb785d68da3008000000006a6c120d5435b1a <|
  consChunk 288 0x80000000028a1af940bc8b3c80000000020d5d7f07ca08268000000001442cbf9483bfec <|
  consChunk 288 0x800000000041f4438978e0f280000000032d13580a9dab0280000000004d7ca97e56d0d4 <|
  consChunk 288 0x8000000000000000a1acfe7680000000001d1097f8fba26080000000019be6cd58ad5125 <|
  0x80000000000a2af03e1d310280000000000a2ab9f9fe3f678000000000000000050091f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4466` pass. -/
theorem node4466_first : firstCheck 4466 node4466 = true := by
  cega

/-- The fields `13` to `24` of the node `4466` pass. -/
theorem node4466_second : fieldsCheck 13 12 4466 node4466 = true := by
  cega

/-- The stored value of the node `4467`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4467 : ℕ :=
  consChunk 288 0x800000000000032ed24f047e800000000000045af8b650297ffffffffffffafcdaef281e <|
  consChunk 288 0x80000000000001a57475da317ffffffffffffe16767aff587ffffffffffffdb92044f5a8 <|
  consChunk 288 0x7fffffffffffff247a6e72aa8000000000000062c51d668f7ffffffffffffed1d37b392b <|
  consChunk 288 0x800000000000004cb9232e4b7fffffffffffff72ffd141ca80000000000000a616037630 <|
  consChunk 288 0x7fffffffffffffa3019bbd177fffffffffffffba668e5a9b8000000000000075d79f7eec <|
  consChunk 288 0x7fffffffffffffeba953298f800000000000004da082390380000000000000098351fcd0 <|
  consChunk 288 0x7ffffffffffffff180ab9a6e800000000000002d9e2d09fa7fffffffffffffc443ee0405 <|
  consChunk 288 0x7fffffffffffffd2ff5cfaec8000000000000002c66ca70a7fffffffffffffc66d19e74a <|
  consChunk 288 0x8000000469a38996d7eb8fae800000054e57866602501d807ffffffffffffffaac243896 <|
  consChunk 288 0x80000000b041172dfec52be98000000140a077098b56380a800000029fb5f47d7d939b3e <|
  consChunk 288 0x800000000817c427c504805e8000000047db241930cbf815800000007412c44ddda8cc5a <|
  consChunk 288 0x800000000e139375069fe874800000001c0231b42dd2129d80000000321a95f725b879a8 <|
  consChunk 288 0x80000000051333ffcd9780bd8000000008148357254cb8708000000003cd63b331342028 <|
  consChunk 288 0x8000000004ce62aeb313d52d80000000002e9ffb481cc4678000000006a003ae039cf0e0 <|
  consChunk 288 0x8000000002865852cd45049480000000020c3951eb21f522800000000143887cf0e459e0 <|
  consChunk 288 0x8000000000421c7310cbef97800000000328cad0ddd0706780000000004df928753376ab <|
  consChunk 288 0x8000000000000000a48ac8ac80000000001c6ef130a6181c8000000001981362a98a66b6 <|
  0x80000000000a2d1570d361ba80000000000a2cd7a60527898000000000000000050f2d34

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4467` pass. -/
theorem node4467_first : firstCheck 4467 node4467 = true := by
  cega

/-- The fields `13` to `24` of the node `4467` pass. -/
theorem node4467_second : fieldsCheck 13 12 4467 node4467 = true := by
  cega

/-- The stored value of the node `4468`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4468 : ℕ :=
  consChunk 288 0x80000000000003239f64e75d800000000000044f1fa4a7797ffffffffffffb06df5bdd1e <|
  consChunk 288 0x80000000000001a1695f61287ffffffffffffe1b74b008f87ffffffffffffdc0d47cf949 <|
  consChunk 288 0x7fffffffffffff27da952bc3800000000000006170435a947ffffffffffffed5aeca862e <|
  consChunk 288 0x800000000000004c224c7a017fffffffffffff740a2857d180000000000000a40ca47c8f <|
  consChunk 288 0x7fffffffffffffa474b7078a7fffffffffffffbb5b6794468000000000000074c7325c0b <|
  consChunk 288 0x7fffffffffffffec6cbd5e4e800000000000004c8930cc188000000000000009ad45c2b5 <|
  consChunk 288 0x7ffffffffffffff205d228cd800000000000002d2761f2ee7fffffffffffffc4c365842d <|
  consChunk 288 0x7fffffffffffffd381561a3c800000000000000349878c307fffffffffffffc6e1f51089 <|
  consChunk 288 0x8000000464309f3111c701708000000548922f503651611a7ffffffffffffffaa6c9862f <|
  consChunk 288 0x80000000af61be7fbae6c60d800000013f12d4b307cc0f0c800000029c51706369faea28 <|
  consChunk 288 0x80000000080ea5f11a75d37580000000478f221a2bc85e87800000007388a295ef508931 <|
  consChunk 288 0x800000000dfedd83642cd8a5800000001bd9bc377dd4d69c8000000031e10ea3e741768c <|
  consChunk 288 0x80000000050c0d459f78d57180000000080b3fa5544eff988000000003c8524f151e9b00 <|
  consChunk 288 0x8000000004c9de743b9b018e80000000002e8b52350556668000000006996b8fbfd74f4b <|
  consChunk 288 0x8000000002828e5a1c90bc2280000000020b198c4a6084d4800000000142dc9620efcb39 <|
  consChunk 288 0x8000000000423df4fa3511b78000000003248719f29c151c80000000004e78c00d375593 <|
  consChunk 288 0x8000000000000000a777246f80000000001bc8ec3389b1b980000000019449cff90de01b <|
  0x80000000000a2f1ffa9ebc6580000000000a2eda8f7ae62d8000000000000000051de375

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4468` pass. -/
theorem node4468_first : firstCheck 4468 node4468 = true := by
  cega

/-- The fields `13` to `24` of the node `4468` pass. -/
theorem node4468_second : fieldsCheck 13 12 4468 node4468 = true := by
  cega

/-- The stored value of the node `4469`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4469 : ℕ :=
  consChunk 288 0x800000000000031838a589d88000000000000442fe5e094f7ffffffffffffb112fd3ed25 <|
  consChunk 288 0x800000000000019d488866c77ffffffffffffe20870655287ffffffffffffdc8a5788d74 <|
  consChunk 288 0x7fffffffffffff2b47709fb8800000000000006014e145507ffffffffffffed99e5e6a92 <|
  consChunk 288 0x800000000000004b878591867fffffffffffff751959c89d80000000000000a1fe640478 <|
  consChunk 288 0x7fffffffffffffa5f03ebe6c7fffffffffffffbc53dd32e08000000000000073ad6b9622 <|
  consChunk 288 0x7fffffffffffffed2fd4b118800000000000004b6e87dd4d8000000000000009d9058a2c <|
  consChunk 288 0x7ffffffffffffff28f1aec1e800000000000002cb29f58f87fffffffffffffc546a61d62 <|
  consChunk 288 0x7fffffffffffffd4085b76c28000000000000003cb9ad1257fffffffffffffc759d3e1cc <|
  consChunk 288 0x800000045ec2a1f2b3444dad8000000542cc648f681d69eb7ffffffffffffffaa6864e33 <|
  consChunk 288 0x80000000ae84838d096bc1a2800000013d89d68a2701a4178000000298f4bc94e65dd278 <|
  consChunk 288 0x8000000008059aad117dd195800000004743d3b613247c788000000072ff8fdfd282a012 <|
  consChunk 288 0x800000000dea61b0920b094d800000001bb19a756d98ea688000000031a7fa438286ac9a <|
  consChunk 288 0x800000000504f7367724038c8000000008020dabe10a6e698000000003c35091a45a9a76 <|
  consChunk 288 0x8000000004c56c3f93c4f49680000000002e79703d5e1daf800000000692f6f2d49a8924 <|
  consChunk 288 0x80000000027ebc9d91622720800000000209fe16529a8eb38000000001422754d0e6dcb1 <|
  consChunk 288 0x80000000004258897211dbe280000000032047909bc0154180000000004efbb295a5d19c <|
  consChunk 288 0x8000000000000000aa7254a680000000001b1f20a311d1248000000001908a15ad88031a <|
  0x80000000000a310fd9d3439a80000000000a30c2b46f82ad8000000000000000052cb4e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4469` pass. -/
theorem node4469_first : firstCheck 4469 node4469 = true := by
  cega

/-- The fields `13` to `24` of the node `4469` pass. -/
theorem node4469_second : fieldsCheck 13 12 4469 node4469 = true := by
  cega

/-- The stored value of the node `4470`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4470 : ℕ :=
  consChunk 288 0x800000000000030c9de73fd68000000000000436947274e87ffffffffffffb1bcceda402 <|
  consChunk 288 0x800000000000019911a5f5dc7ffffffffffffe25adad36d97ffffffffffffdd093495d3d <|
  consChunk 288 0x7fffffffffffff2ec0ff0939800000000000005eb2ed45ba7ffffffffffffedda263f486 <|
  consChunk 288 0x800000000000004ae8a71ff17fffffffffffff762d95a096800000000000009feb3b0009 <|
  consChunk 288 0x7fffffffffffffa77436e8067fffffffffffffbd4feea35c80000000000000728a158e51 <|
  consChunk 288 0x7fffffffffffffedf2714e7c800000000000004a50972a57800000000000000a06848a29 <|
  consChunk 288 0x7ffffffffffffff31c6eb996800000000000002c3fe319e07fffffffffffffc5cdc02d1d <|
  consChunk 288 0x7fffffffffffffd494875c7580000000000000044c68cacf7fffffffffffffc7d4ea15c2 <|
  consChunk 288 0x800000045959369591598d4b800000053d05c919e51b85547ffffffffffffffaab75a3c3 <|
  consChunk 288 0x80000000ada94237f0cd756a800000013c05449e167e9db180000002959f8951095b652a <|
  consChunk 288 0x8000000007fca062ec6c14558000000046f928c85f45207780000000727774207e6daf68 <|
  consChunk 288 0x800000000dd61a7ebf2cf79d800000001b89c3243eaad59f80000000316f4a6161a07dcc <|
  consChunk 288 0x8000000004fdf1c5ac86e2018000000007f8eb05b8d664818000000003be5ccfea1e52d6 <|
  consChunk 288 0x8000000004c10a3857a0ad5d80000000002e6a38b7b2344b80000000068ca3f4dc78e5c4 <|
  consChunk 288 0x80000000027ae2b7e2f07ec5800000000208e6cc9ed8dc4d800000000141670f266b2d41 <|
  consChunk 288 0x8000000000426beeded14c4380000000031c0b87f043d5f680000000004f82394cf5e13d <|
  consChunk 288 0x8000000000000000ad7c9d6480000000001a722cc1b5b25880000000018cd439497c2830 <|
  0x80000000000a32e4f92f9d9a80000000000a328fff5b8a878000000000000000053ba1a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4470` pass. -/
theorem node4470_first : firstCheck 4470 node4470 = true := by
  cega

/-- The fields `13` to `24` of the node `4470` pass. -/
theorem node4470_second : fieldsCheck 13 12 4470 node4470 = true := by
  cega

/-- The stored value of the node `4471`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4471 : ℕ :=
  consChunk 288 0x8000000000000300cf11b51c8000000000000429e18372ab7ffffffffffffb26b72f78ac <|
  consChunk 288 0x8000000000000194c479da237ffffffffffffe2ae8c6d4177ffffffffffffdd89df22929 <|
  consChunk 288 0x7fffffffffffff3247332efa800000000000005d4a61de327ffffffffffffee1bafbeac2 <|
  consChunk 288 0x800000000000004a458e46e27fffffffffffff7747055f00800000000000009dd32b0aa5 <|
  consChunk 288 0x7fffffffffffffa9009c1a1d7fffffffffffffbe4f9bda4b80000000000000715d01f547 <|
  consChunk 288 0x7fffffffffffffeeb467105f80000000000000492f71f1c1800000000000000a35b260a5 <|
  consChunk 288 0x7ffffffffffffff3adb6fa37800000000000002bcf2c918e7fffffffffffffc658c4546d <|
  consChunk 288 0x7fffffffffffffd525f15e3f8000000000000004cbb5e63c7fffffffffffffc8536aa787 <|
  consChunk 288 0x8000000453f41e22ef0fc11780000005373e1e08ac0003867ffffffffffffffab5ae25eb <|
  consChunk 288 0x80000000accfdcace869c0df800000013a84f1079d49348e8000000292519a045c861b35 <|
  consChunk 288 0x8000000007f3b594e9cde0d78000000046af1524144304228000000071f03c6ffffe5ee1 <|
  consChunk 288 0x800000000dc20395e6c1576d800000001b622f2364a473fe800000003136f3dfb53d4816 <|
  consChunk 288 0x8000000004f6fcdb2ecd479a8000000007efd6088d71e4de8000000003b975b6d190e74b <|
  consChunk 288 0x8000000004bcb6b7c351402180000000002e5d8e11459af8800000000686712fd35a5da8 <|
  consChunk 288 0x80000000027700955eb7750f800000000207d386f618fdff8000000001409a6209587f7c <|
  consChunk 288 0x80000000004277d40827de5b800000000317d27754fb19a98000000000500c78b72ad02e <|
  consChunk 288 0x8000000000000000b09643ea800000000019c2ae5341574780000000018928571f82286a <|
  0x80000000000a349f2b9e707b80000000000a344242e40ed08000000000000000054aa9f3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4471` pass. -/
theorem node4471_first : firstCheck 4471 node4471 = true := by
  cega

/-- The fields `13` to `24` of the node `4471` pass. -/
theorem node4471_second : fieldsCheck 13 12 4471 node4471 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

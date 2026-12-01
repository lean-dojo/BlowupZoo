/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0585
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4776` to `4783` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4776` to `4783`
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

* `node4776` to `node4783`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4776_first`, `_second` to `node4783_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4776`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4776 : ℕ :=
  consChunk 288 0x7fffffffffffb5cc4ce2ce3e7fffffffffff3b22a63c12c08000000000008cd0268d5ccb <|
  consChunk 288 0x7fffffffffffdc553aa867058000000000003e82168c0ba48000000000002e1e84115d68 <|
  consChunk 288 0x8000000000001f303c0568d97ffffffffffff066382f6ecf8000000000001570b7bf59d1 <|
  consChunk 288 0x7ffffffffffff8ac3abe169a8000000000000b108b29b90b7ffffffffffff1b4942442b9 <|
  consChunk 288 0x80000000000005e4fb5d1a0280000000000006a1ebe85da07ffffffffffff07389baf366 <|
  consChunk 288 0x8000000000000206bbdd25767ffffffffffff78126c246f57ffffffffffffcc8ef0cdaa1 <|
  consChunk 288 0x8000000000000046e15bf7787ffffffffffff7692ecbe1cd800000000000039e0921d2f7 <|
  consChunk 288 0x800000000000056ae87f63448000000000000458a97d971a800000000000041956faf138 <|
  consChunk 288 0x800000089e0f14d16564467280000004af48d84ff3f9c6da7fffffffffffffc72fa8da43 <|
  consChunk 288 0x800000012a9c4eca4cddfd3c8000000169e12dcdd6f41e9b8000000398457d6a21d81c2e <|
  consChunk 288 0x800000000d4f630def29e7d78000000058b20f2b519f46bb80000000ba759cf40a34f365 <|
  consChunk 288 0x8000000010e475cb227684c080000000284d5c136bc641dc800000004a22c440e4ae542d <|
  consChunk 288 0x8000000006a217443ef5a6dd800000001000f083fd4f617f800000000607a9d7bb9feb97 <|
  consChunk 288 0x8000000007277e08bdc765a68000000000340fb9cfd73db48000000008a0fb33b3a65747 <|
  consChunk 288 0x8000000004907e37c50bdffc8000000003ebe35050322b128000000000f057fdf01aa0af <|
  consChunk 288 0x8000000000662fd8ed975be08000000003264060ca07dea7800000000015616560931f44 <|
  consChunk 288 0x80000000000001974a5845c1800000000013c0e13e3a23fc8000000002488f429f19dbad <|
  0x8000000000174d2c776f4cff800000000017672dfbb0fc658000000000000000e7114621

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4776` pass. -/
theorem node4776_first : firstCheck 4776 node4776 = true := by
  cega

/-- The fields `13` to `24` of the node `4776` pass. -/
theorem node4776_second : fieldsCheck 13 12 4776 node4776 = true := by
  cega

/-- The stored value of the node `4777`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4777 : ℕ :=
  consChunk 288 0x7fffffffffffb2b6e4fe3f127fffffffffff34ad02c6ba6a800000000000912d7e32e5e0 <|
  consChunk 288 0x7fffffffffffdb1105f1a13880000000000040cd75fc9c5c8000000000003037652afc05 <|
  consChunk 288 0x8000000000002049e09fd78c7fffffffffffefd0cef648558000000000001691f3c944c0 <|
  consChunk 288 0x7ffffffffffff84761e584f48000000000000bb3e7bee1fb7ffffffffffff13edc57e164 <|
  consChunk 288 0x8000000000000610fdacbf6880000000000006ec21a267b47ffffffffffff003f476544d <|
  consChunk 288 0x800000000000024911442ab77ffffffffffff71e95d9dff87ffffffffffffcac52a554da <|
  consChunk 288 0x800000000000007166dcf7fa7ffffffffffff729cc06a91080000000000003c23f0d289e <|
  consChunk 288 0x80000000000005ab972a9437800000000000046cbdc84786800000000000043d2c3b7ee5 <|
  consChunk 288 0x80000008bc4fe91e11e99a7480000004bc97c2d501a63b297fffffffffffffe6a7945428 <|
  consChunk 288 0x800000012e16beb3a393fb7c800000016c5491853cf7f692800000039d8ec8a7d4751135 <|
  consChunk 288 0x800000000d8dfc6beee59f2a800000005956ce2278b2569780000000bb6e29fc21305503 <|
  consChunk 288 0x8000000011175cef530aa13280000000286802b3ce2b3909800000004af2a5f29a9906f6 <|
  consChunk 288 0x8000000006aed19fe511da74800000001028cf7eabd96af980000000061ce6f19983aa1f <|
  consChunk 288 0x80000000073e78db8a7df82b800000000035f9aa0b248fa680000000089f215928baa067 <|
  consChunk 288 0x80000000049cd039696ca8478000000003eff3229d4c969f8000000000f5a56c0636d922 <|
  consChunk 288 0x8000000000680da0dff6dd668000000003262f23a7e19f6f8000000000159f084128a6f6 <|
  consChunk 288 0x80000000000001a2c4b9674480000000001350ccb57ff6e880000000025476efa9707f6e <|
  0x8000000000177859d21c37c080000000001791a7960c922b8000000000000000eba3cfda

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4777` pass. -/
theorem node4777_first : firstCheck 4777 node4777 = true := by
  cega

/-- The fields `13` to `24` of the node `4777` pass. -/
theorem node4777_second : fieldsCheck 13 12 4777 node4777 = true := by
  cega

/-- The stored value of the node `4778`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4778 : ℕ :=
  consChunk 288 0x7fffffffffffaf8b28051da77fffffffffff2e0ca004f11a80000000000095ab1fe1a6b4 <|
  consChunk 288 0x7fffffffffffd9c46c393119800000000000432851990c49800000000000325fde4a6684 <|
  consChunk 288 0x8000000000002169bce55e637fffffffffffef37f7a5345380000000000017bd07c2bd0b <|
  consChunk 288 0x7ffffffffffff7e012f2a15a8000000000000c5d747fab427ffffffffffff0c5b10a605d <|
  consChunk 288 0x800000000000063ed1ee756580000000000007388ba7d5f97fffffffffffef93749c5afe <|
  consChunk 288 0x800000000000028dfcbed2c37ffffffffffff6b867fcb9247ffffffffffffc8fe7fa175f <|
  consChunk 288 0x800000000000009db86713227ffffffffffff6ead738bb6680000000000003e7b2de17e0 <|
  consChunk 288 0x80000000000005ee12004115800000000000047f63d959238000000000000462f63f91d8 <|
  consChunk 288 0x80000008db1622deccd8453880000004ca30753120fb2d658000000000000006ce0a7297 <|
  consChunk 288 0x8000000131a163b874cf832d800000016ed8ba43f97b933c80000003a2f42fa8b50a5301 <|
  consChunk 288 0x800000000dcdcdcc58a73643800000005a01dca7f539b6d480000000bc6a0d67ef03cc20 <|
  consChunk 288 0x80000000114cd13e46c42cd98000000028832c93f135b385800000004bc498227588c99e <|
  consChunk 288 0x8000000006bbd9a609266dd780000000104ffe53de9a8aed800000000632a923cb8d5d87 <|
  consChunk 288 0x80000000075672c7632c992a800000000037daf664f5926e80000000089d6f7719a23957 <|
  consChunk 288 0x8000000004a89322c548f9248000000003f40a8a8a3289ab8000000000fb664b5deb48b0 <|
  consChunk 288 0x800000000069b3cca8527ea78000000003265df901f4f3f18000000000160f5214b5ac39 <|
  consChunk 288 0x80000000000001ae9345282580000000001302370a21bace800000000260b7a5884c3f95 <|
  0x800000000017a4083b1f1910800000000017bc9857fab4e38000000000000000f043b329

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4778` pass. -/
theorem node4778_first : firstCheck 4778 node4778 = true := by
  cega

/-- The fields `13` to `24` of the node `4778` pass. -/
theorem node4778_second : fieldsCheck 13 12 4778 node4778 = true := by
  cega

/-- The stored value of the node `4779`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4779 : ℕ :=
  consChunk 288 0x7fffffffffffac490dd9fef57fffffffffff274164c4df398000000000009a49583164d8 <|
  consChunk 288 0x7fffffffffffd86f722ba2e28000000000004592af5b23838000000000003497fbfabb6f <|
  consChunk 288 0x800000000000228fc00d481e7fffffffffffee9bbb44774380000000000018f20e600aa1 <|
  consChunk 288 0x7ffffffffffff7765b27581a8000000000000d0d454591ed7ffffffffffff049076af5a3 <|
  consChunk 288 0x800000000000066e8ea2dcbb80000000000007872b0293097fffffffffffef2223aaec68 <|
  consChunk 288 0x80000000000002d57868b6117ffffffffffff64e93c2d5577ffffffffffffc73be50057f <|
  consChunk 288 0x80000000000000cbd0b039de7ffffffffffff6ac6d20bc31800000000000040e6819f8c3 <|
  consChunk 288 0x80000000000006324831a1e2800000000000049082321307800000000000048ad16f3187 <|
  consChunk 288 0x80000008fa5f0d3cf82156a280000004d812d13f9272966480000000000000278cca1a09 <|
  consChunk 288 0x80000001353be53686e4c59180000001716d7e7039834d9380000003a875330b3c1e2ec9 <|
  consChunk 288 0x800000000e0ecb8b66ede3f9800000005ab349b42fb696a580000000bd6923536aeb1a2a <|
  consChunk 288 0x800000001184de2a8025691380000000289edcc595fe1c72800000004c986e1265f43e66 <|
  consChunk 288 0x8000000006c92e479d561a0b8000000010766cce7e3d3569800000000648e9b9c336f861 <|
  consChunk 288 0x80000000076f6ea2bc91c531800000000039b1b224c17cee80000000089beadd16bcaee0 <|
  consChunk 288 0x8000000004b3be356c275f508000000003f8296b34ad990b8000000001019be2af00accd <|
  consChunk 288 0x80000000006b201af9ac8b59800000000326d1f333ce2ad2800000000016b435f6045367 <|
  consChunk 288 0x80000000000001bab81dc57a800000000012d54f3f9fbc1c80000000026d4beff96c396f <|
  0x800000000017d038b1b32fc4800000000017e800f1c3d2a08000000000000000f4f0a915

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4779` pass. -/
theorem node4779_first : firstCheck 4779 node4779 = true := by
  cega

/-- The fields `13` to `24` of the node `4779` pass. -/
theorem node4779_second : fieldsCheck 13 12 4779 node4779 = true := by
  cega

/-- The stored value of the node `4780`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4780 : ℕ :=
  consChunk 288 0x7fffffffffffa8f093e5efc87fffffffffff204b453ca6678000000000009f086d331bcb <|
  consChunk 288 0x7fffffffffffd7121d3f4320800000000000480c92260ac680000000000036dfc82457e7 <|
  consChunk 288 0x80000000000023bbd86dfba57fffffffffffedfc23e9adce8000000000001a3122217831 <|
  consChunk 288 0x7ffffffffffff70a4894bfc78000000000000dc36db101687fffffffffffefc8d31e9fbd <|
  consChunk 288 0x80000000000006a04c42b2dc80000000000007d7ffabcda77fffffffffffeeb01aaf6a82 <|
  consChunk 288 0x800000000000031f7d4879077ffffffffffff5e110a7992d7ffffffffffffc57e5fb569e <|
  consChunk 288 0x80000000000000fba84bd6607ffffffffffff66ea9d251c8800000000000043661d1bcbb <|
  consChunk 288 0x800000000000067826f8b4ed800000000000049fff10292380000000000004b4db1b3566 <|
  consChunk 288 0x800000091a2792da99ec664280000004e63e9a2d82e3e3848000000000000048cc59681b <|
  consChunk 288 0x8000000138e5e0d930a76c67800000017412aba66bc6059e80000003ae113f20580ce54d <|
  consChunk 288 0x800000000e50e91e7d1b5560800000005b6b224f7fc7a09880000000be6b461e2c695bb1 <|
  consChunk 288 0x8000000011bf8e662c7b18ca8000000028bb16c5ebd8b1e4800000004d6df986a81ed3eb <|
  consChunk 288 0x8000000006d6ce2e8e62560d80000000109c0b65338ee73b80000000065fa169728e2334 <|
  consChunk 288 0x8000000007896ec53b1aea3c80000000003b7be71f1d06ae80000000089a99139e1ab496 <|
  consChunk 288 0x8000000004be49636180a5048000000003fc4fa1fc07e80880000000010846f33263c25f <|
  consChunk 288 0x80000000006c5098b57f66bb80000000032790486a6590c38000000000178f6206b24e5d <|
  consChunk 288 0x80000000000001c7356d855b800000000012c9f0e90f69a580000000027a2db3d31aa710 <|
  0x800000000017fcec1631182680000000001813e1f313c9238000000000000000f9aa6c45

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4780` pass. -/
theorem node4780_first : firstCheck 4780 node4780 = true := by
  cega

/-- The fields `13` to `24` of the node `4780` pass. -/
theorem node4780_second : fieldsCheck 13 12 4780 node4780 = true := by
  cega

/-- The stored value of the node `4781`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4781 : ℕ :=
  consChunk 288 0x7fffffffffffa581be2dbeac7fffffffffff192a448faaa2800000000000a3e89d1967f1 <|
  consChunk 288 0x7fffffffffffd5ac74564ea98000000000004a95f8f2fd76800000000000393749360239 <|
  consChunk 288 0x80000000000024edf2fc19fa7fffffffffffed593cf7a9398000000000001b7a5cb77f2b <|
  consChunk 288 0x7ffffffffffff69bea5a30f58000000000000e8000bcdcb07fffffffffffef4506a5ecff <|
  consChunk 288 0x80000000000006d425039572800000000000082b087efb077fffffffffffee3d72789779 <|
  consChunk 288 0x800000000000036c03141f0b7ffffffffffff56fd7451f587ffffffffffffc3c703e7c8e <|
  consChunk 288 0x800000000000012d35b081f07ffffffffffff631a8bbb3d8800000000000045fa29b026b <|
  consChunk 288 0x80000000000006bf99856f7f80000000000004adc0a23a0380000000000004e13150ba25 <|
  consChunk 288 0x800000093a6c37d9a4e38d0480000004f4b370c6c02a9621800000000000006a73fd56f2 <|
  consChunk 288 0x800000013c9eea18cdaa6dc58000000176c806ef697b66eb80000003b3c7ac61bb17d8d4 <|
  consChunk 288 0x800000000e94190350ad03c4800000005c2971a6b764b83f80000000bf704e9481de330d <|
  consChunk 288 0x8000000011fcebd61276519c8000000028d7de8b29a95e03800000004e450aba65df6a24 <|
  consChunk 288 0x8000000006e4b7bc4f0be06e8000000010c0cb3c0a171541800000000676c8594fb2fdbb <|
  consChunk 288 0x8000000007a474fa3f5f0e4280000000003d379b010475c38000000008997fe130f88ad0 <|
  consChunk 288 0x8000000004c82d5a1ea853438000000004007d07b260936980000000010f67b6acc8219b <|
  consChunk 288 0x80000000006d43ab1ca956618000000003289e537a6bc7f3800000000018a235bb18ae25 <|
  consChunk 288 0x80000000000001d40d66817b800000000012dfa5a2beae4b80000000028756308db95e2b <|
  0x8000000000182a23287c6126800000000018403bc9640c478000000000000000fe8f29c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4781` pass. -/
theorem node4781_first : firstCheck 4781 node4781 = true := by
  cega

/-- The fields `13` to `24` of the node `4781` pass. -/
theorem node4781_second : fieldsCheck 13 12 4781 node4781 = true := by
  cega

/-- The stored value of the node `4782`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4782 : ℕ :=
  consChunk 288 0x7fffffffffffa1fc99339d257fffffffffff11de7724e987800000000000a8ea1c16a00c <|
  consChunk 288 0x7fffffffffffd43e810201e08000000000004d2edd533d488000000000003b9e8095ad18 <|
  consChunk 288 0x8000000000002625fa44a2ed7fffffffffffecb3138f7ae78000000000001ccdd5d675f2 <|
  consChunk 288 0x7ffffffffffff62b51203ba38000000000000f430ff2c2707fffffffffffeebd943a084e <|
  consChunk 288 0x800000000000070a3455ab068000000000000880432f66da7fffffffffffedca441880ac <|
  consChunk 288 0x80000000000003baffc21c6c7ffffffffffff4fae1b607487ffffffffffffc216f07de89 <|
  consChunk 288 0x80000000000001606d5b36587ffffffffffff5f584d96206800000000000048a2c8a9a25 <|
  consChunk 288 0x800000000000070888dffa1380000000000004b9ad594b68800000000000050ff290870c <|
  consChunk 288 0x800000095b290f564a6246e4800000050370cc7c5c71d4a5800000000000008c699c8d2a <|
  consChunk 288 0x800000014066888683c7e0a380000001798d4bca84756cc580000003b997bdf4e04ceba6 <|
  consChunk 288 0x800000000ed84c993db1e75e800000005cee40b3d018a0aa80000000c078136cb980173e <|
  consChunk 288 0x80000000123cff6084f765278000000028f53863284b1e8e800000004f1d6fe2d7d6e036 <|
  consChunk 288 0x8000000006f2e907b70d7ccc8000000010e49e0666fed55d80000000068e561925d00cef <|
  consChunk 288 0x8000000007c08269155f17b880000000003ee2d78d5ba6b7800000000898a54484440b9b <|
  consChunk 288 0x8000000004d1638266945953800000000404b17091832e75800000000116fdd86263004a <|
  consChunk 288 0x80000000006df81c0d663ed580000000032a0190b012b020800000000019edb9f021c1d4 <|
  consChunk 288 0x80000000000001e142426daa80000000001315a697039bc2800000000294be008aa87e68 <|
  0x80000000001857de866fb03a8000000000186d0ebe64a2a6800000000000000103a31cae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4782` pass. -/
theorem node4782_first : firstCheck 4782 node4782 = true := by
  cega

/-- The fields `13` to `24` of the node `4782` pass. -/
theorem node4782_second : fieldsCheck 13 12 4782 node4782 = true := by
  cega

/-- The stored value of the node `4783`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4783 : ℕ :=
  consChunk 288 0x7fffffffffff9e613c5a143e7fffffffffff0a68058594a9800000000000ae0d11bac4f5 <|
  consChunk 288 0x7fffffffffffd2c8512cc95e8000000000004fd73184df198000000000003e156899ef9b <|
  consChunk 288 0x8000000000002763d511f3de7fffffffffffec09b71f62758000000000001e2ba1ac8d9f <|
  consChunk 288 0x7ffffffffffff5b88fb92653800000000000100caa6191827fffffffffffee326ef69d53 <|
  consChunk 288 0x80000000000007429632b67b80000000000008d7ac3fa8cc7fffffffffffed56a9997530 <|
  consChunk 288 0x800000000000040c66f9fadb7ffffffffffff4822c0fe8b97ffffffffffffc06f499ffec <|
  consChunk 288 0x80000000000001954206282d7ffffffffffff5ba59071f1280000000000004b6012ff23d <|
  consChunk 288 0x8000000000000752dbc4f30880000000000004c3ac4cfcb180000000000005413d736804 <|
  consChunk 288 0x800000097c59ad907d432b76800000051275f1f71acc3d0080000000000000ae91950058 <|
  consChunk 288 0x80000001443c35231e6132f6800000017c622a22aef90e5980000003bf809e5d9b8d9d28 <|
  consChunk 288 0x800000000f1d73ebaa7782a4800000005db9957deb21422380000000c182683127af314e <|
  consChunk 288 0x80000000127fd09a877c46fd80000000291328a97d7613f4800000004ff6f45a906c277a <|
  consChunk 288 0x8000000007015fda14cac3a980000000110775d3a6e9a5ee8000000006a6418ec163759f <|
  consChunk 288 0x8000000007dd97746ee22c548000000000407bb4a0860f218000000008980f64cbb01a7b <|
  consChunk 288 0x8000000004d9e5f7fe093c62800000000408ecaade886aea80000000011f0868173305e9 <|
  consChunk 288 0x80000000006e6d26717de3c180000000032bbf96e82ed87580000000001b729b799b9e24 <|
  consChunk 288 0x80000000000001eed6425a868000000000136adddc2809a28000000002a25d187427d24d <|
  0x800000000018861eaa3cbb1e8000000000189a5af65945e6800000000000000108c5d9d8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4783` pass. -/
theorem node4783_first : firstCheck 4783 node4783 = true := by
  cega

/-- The fields `13` to `24` of the node `4783` pass. -/
theorem node4783_second : fieldsCheck 13 12 4783 node4783 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

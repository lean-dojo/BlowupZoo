/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0122
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1072` to `1079` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1072` to `1079`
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

* `node1072` to `node1079`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1072_first`, `_second` to `node1079_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1072`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1072 : ℕ :=
  consChunk 288 0x80000000000003884c9baa128000000000000da82083db677ffffffffffff110ea9907b8 <|
  consChunk 288 0x80000000000001a696b202697ffffffffffffc5f24dd88d47ffffffffffffc84ac90b24e <|
  consChunk 288 0x7fffffffffffff1749463baa80000000000000b3b1cabbd87ffffffffffffda1acab92b4 <|
  consChunk 288 0x8000000000000091ed9c277a7fffffffffffffcbb4e5058880000000000001a905f4e6b2 <|
  consChunk 288 0x7ffffffffffffffa35d982447fffffffffffff8093ca1001800000000000011767281972 <|
  consChunk 288 0x7fffffffffffff8583ef915680000000000000be07c9c1ed800000000000000da1d185f3 <|
  consChunk 288 0x80000000000000056b688d097ffffffffffffff98b5e4bf77fffffffffffffa796ba27ac <|
  consChunk 288 0x7ffffffffffffff374592fb67ffffffffffffff90845a0607fffffffffffff6a82bf4430 <|
  consChunk 288 0x80000000000a2e328d02b016800000000011587a442ec84f800000000000001c6aae6683 <|
  consChunk 288 0x80000000000266a7cf657126800000000002f45542b5d6a78000000000043891b971665b <|
  consChunk 288 0x8000000000023033da21106a800000000002af05b22195dd80000000000209a7f9783560 <|
  consChunk 288 0x8000000000014b3e4897525e8000000000013f0888052ea0800000000000e576bb1bb00c <|
  consChunk 288 0x80000000000007149a7243b7800000000002206aa94db3cb800000000000e5140f7b9a3f <|
  consChunk 288 0x800000000000388ad94ad4c58000000000004d8830c7654c800000000001a16ce55f30ef <|
  consChunk 288 0x8000000000012a55148245358000000000000b9b5caa814c80000000000145c1b99b3c7e <|
  consChunk 288 0x8000000000005cf0b52509668000000000007b4fdde1891a8000000000002aa1fb72403d <|
  consChunk 288 0x800000000000018b48f10dac800000000000c1de9a209d6880000000000062a36ce9c17e <|
  0x80000000000018103a5ac2668000000000008420866defc58000000000000000cda6275a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1072` pass. -/
theorem node1072_first : firstCheck 1072 node1072 = true := by
  cega

/-- The fields `13` to `24` of the node `1072` pass. -/
theorem node1072_second : fieldsCheck 13 12 1072 node1072 = true := by
  cega

/-- The stored value of the node `1073`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1073 : ℕ :=
  consChunk 288 0x800000000000036cef95b15b8000000000000d3eee29bc567ffffffffffff1838eb8aaf8 <|
  consChunk 288 0x8000000000000199df5594b57ffffffffffffc7b2be4676b7ffffffffffffc9f4f35ff87 <|
  consChunk 288 0x7fffffffffffff1e773029de80000000000000ae259069497ffffffffffffdb3c439bc36 <|
  consChunk 288 0x800000000000008e721e75457fffffffffffffce216ded0e800000000000019ca51f9ccc <|
  consChunk 288 0x7ffffffffffffffb430f0bb47fffffffffffff842f7c5e3f800000000000010f44f676a8 <|
  consChunk 288 0x7fffffffffffff890ab7197380000000000000b90d50ff61800000000000000cac78bc89 <|
  consChunk 288 0x8000000000000005f08a03af7ffffffffffffff8eb3939ab7fffffffffffffaa21d1b58f <|
  consChunk 288 0x7ffffffffffffff47fcb7aed7ffffffffffffff8e32dea5e7fffffffffffff6e4cc56808 <|
  consChunk 288 0x800000000009db41b9b24e8f800000000010d1d1a00f9bf6800000000000001bd3c4913e <|
  consChunk 288 0x80000000000252280b97b6dc800000000002dad3cbb3cd44800000000004143fda85bee9 <|
  consChunk 288 0x8000000000021f7585f4fd2f8000000000029a17019f04f7800000000001f918d5f46725 <|
  consChunk 288 0x800000000001455b98b02fc78000000000013703db1fb63d800000000000df035667b1e8 <|
  consChunk 288 0x80000000000006ccd51b51a9800000000002103fdacb32e2800000000000db0a35eff6c8 <|
  consChunk 288 0x800000000000387acdbce6f18000000000004991940682c780000000000199f27139e307 <|
  consChunk 288 0x80000000000125aeca8f555f8000000000000b5fd4dddf658000000000013bd45c017ee2 <|
  consChunk 288 0x80000000000057d71faf1fe980000000000079ffcf1ee8e1800000000000295a1539cf8b <|
  consChunk 288 0x800000000000017f63bd742f800000000000ba6caf32edfa80000000000061b5cdddd189 <|
  0x80000000000017a53bca18be80000000000081ccb7dc00268000000000000000ca0c0c74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1073` pass. -/
theorem node1073_first : firstCheck 1073 node1073 = true := by
  cega

/-- The fields `13` to `24` of the node `1073` pass. -/
theorem node1073_second : fieldsCheck 13 12 1073 node1073 = true := by
  cega

/-- The stored value of the node `1074`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1074 : ℕ :=
  consChunk 288 0x800000000000035281ba8cde8000000000000cd96be070657ffffffffffff1f23f3c361d <|
  consChunk 288 0x800000000000018d996236f87ffffffffffffc963ca922cf7ffffffffffffcb9055b7b22 <|
  consChunk 288 0x7fffffffffffff2563da247180000000000000a8ce0f860b7ffffffffffffdc540808565 <|
  consChunk 288 0x800000000000008b0cca4fb97fffffffffffffd06fa689e78000000000000190ab278b85 <|
  consChunk 288 0x7ffffffffffffffc3d005ec87fffffffffffff87acf3beb8800000000000010764967459 <|
  consChunk 288 0x7fffffffffffff8c77a9b6d380000000000000b43731bc1e800000000000000bc42a9237 <|
  consChunk 288 0x80000000000000066a3ffd137ffffffffffffff85a7f18b77fffffffffffffac97b7bcdc <|
  consChunk 288 0x7ffffffffffffff57a05af9c7ffffffffffffff8c0da01927fffffffffffff71fdc18e5a <|
  consChunk 288 0x8000000000098ad59fe1e7638000000000104f759de3f32d800000000000001b3ed013c0 <|
  consChunk 288 0x8000000000023e74ffaf35aa800000000002c2258a4b98ff800000000003f1538cb49338 <|
  consChunk 288 0x8000000000020f2f3e906c0380000000000285e0d7c619bc800000000001e907794a0adc <|
  consChunk 288 0x8000000000013f76ea76d76d8000000000012f35b2976a4f800000000000d8b4a820e613 <|
  consChunk 288 0x8000000000000688da3aeb76800000000002008fc018d783800000000000d17807961f49 <|
  consChunk 288 0x8000000000003861b4677a1080000000000045cf4a65d0668000000000019277851dbf83 <|
  consChunk 288 0x80000000000120f903161aed8000000000000b252b0efc94800000000001322b38b04833 <|
  consChunk 288 0x8000000000005301c6f0a9be80000000000078a3445006918000000000002828596daff4 <|
  consChunk 288 0x8000000000000173e9043dcd800000000000b34033c9cc7780000000000060ba31f3d43a <|
  0x800000000000173c4e2f1ba18000000000007f864f97d5678000000000000000c68719cd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1074` pass. -/
theorem node1074_first : firstCheck 1074 node1074 = true := by
  cega

/-- The fields `13` to `24` of the node `1074` pass. -/
theorem node1074_second : fieldsCheck 13 12 1074 node1074 = true := by
  cega

/-- The stored value of the node `1075`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1075 : ℕ :=
  consChunk 288 0x8000000000000338f9658ae18000000000000c77735c21217ffffffffffff25d2464f6ef <|
  consChunk 288 0x8000000000000181c01d34e47ffffffffffffcb06128b2e17ffffffffffffcd1d8b2f58e <|
  consChunk 288 0x7fffffffffffff2c121011ef80000000000000a3a8ea412f7ffffffffffffdd627bba95c <|
  consChunk 288 0x8000000000000087bcef2bf37fffffffffffffd2a132a5c8800000000000018513fe40ac <|
  consChunk 288 0x7ffffffffffffffd24f13a827fffffffffffff8b0d54724b80000000000000ffc38f8c79 <|
  consChunk 288 0x7fffffffffffff8fcb8fc47980000000000000af842ca257800000000000000ae85686b3 <|
  consChunk 288 0x8000000000000006d92096ac7ffffffffffffff7d8143a807fffffffffffffaef9319a69 <|
  consChunk 288 0x7ffffffffffffff6640892c67ffffffffffffff8a133e8227fffffffffffff759669762e <|
  consChunk 288 0x8000000000093cd55263e7bf80000000000fd1421ef66078800000000000001aabf20225 <|
  consChunk 288 0x8000000000022b86df2f620f800000000002aa40d8efc85e800000000003cfbf6cb56003 <|
  consChunk 288 0x800000000001ff5d3d14eb7b800000000002725d51b7cb28800000000001d96e0e41a55f <|
  consChunk 288 0x8000000000013990d5ccaa77800000000001279d5df7bf01800000000000d28907fa6686 <|
  consChunk 288 0x80000000000006486a4426a7800000000001f157ad4ede73800000000000c85780f8bc64 <|
  consChunk 288 0x800000000000383ffac12178800000000000423ec2a9f63e8000000000018afd9ab52837 <|
  consChunk 288 0x8000000000011c35a9a19d918000000000000aeb5384cf3c80000000000128c591486cbc <|
  consChunk 288 0x8000000000004e6d53708a04800000000000773b473177aa800000000000270b1e2d9212 <|
  consChunk 288 0x8000000000000168d48193c1800000000000ac56b3433cfc8000000000005fb1779b414c <|
  0x80000000000016d5706508ed8000000000007d4d02b483d68000000000000000c316b52c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1075` pass. -/
theorem node1075_first : firstCheck 1075 node1075 = true := by
  cega

/-- The fields `13` to `24` of the node `1075` pass. -/
theorem node1075_second : fieldsCheck 13 12 1075 node1075 = true := by
  cega

/-- The stored value of the node `1076`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1076 : ℕ :=
  consChunk 288 0x80000000000003204e3c1c0d8000000000000c18e0c4b6497ffffffffffff2c463c57de2 <|
  consChunk 288 0x80000000000001764fa1af387ffffffffffffcc9a23baa8b7ffffffffffffce9d1d30d3c <|
  consChunk 288 0x7fffffffffffff3283f267d3800000000000009eb413fb197ffffffffffffde67f53827e <|
  consChunk 288 0x800000000000008482212a967fffffffffffffd4b73b0c2a8000000000000179dc328fa6 <|
  consChunk 288 0x7ffffffffffffffdfbcb9f377fffffffffffff8e51b8f47980000000000000f85fcf1306 <|
  consChunk 288 0x7fffffffffffff9306f8a1f180000000000000aaf337d5e7800000000000000a184f317c <|
  consChunk 288 0x80000000000000073dd912567ffffffffffffff7631a38cf7fffffffffffffb146ff7517 <|
  consChunk 288 0x7ffffffffffffff73ebe59507ffffffffffffff8844285457fffffffffffff79174fe877 <|
  consChunk 288 0x800000000008f1350095ec9780000000000f5709279afea4800000000000001a1b355400 <|
  consChunk 288 0x800000000002195217134d9380000000000293220a3a47cd800000000003af7046ef1e66 <|
  consChunk 288 0x800000000001effceeec190f8000000000025f82ed738c41800000000001ca4ad44f6321 <|
  consChunk 288 0x80000000000133abd38f72048000000000012037ee1bcc8d800000000000cc80e9e36101 <|
  consChunk 288 0x800000000000060b4a8d4e74800000000001e29352ef3e2f800000000000bfa2d2fad07c <|
  consChunk 288 0x8000000000003815ba6b3c808000000000003edd80e307a2800000000001838787ef385d <|
  consChunk 288 0x80000000000117675bcc36ee8000000000000ab2474222d48000000000011fa1fa116271 <|
  consChunk 288 0x8000000000004a1699cf673580000000000075c89e8015788000000000002600a99e6fe8 <|
  consChunk 288 0x800000000000015e2223088e800000000000a5adf039413f8000000000005e9c93d6a04f <|
  0x800000000000167089324df78000000000007b206eab79458000000000000000bfba4999

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1076` pass. -/
theorem node1076_first : firstCheck 1076 node1076 = true := by
  cega

/-- The fields `13` to `24` of the node `1076` pass. -/
theorem node1076_second : fieldsCheck 13 12 1076 node1076 = true := by
  cega

/-- The stored value of the node `1077`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1077 : ℕ :=
  consChunk 288 0x800000000000030878f2972b8000000000000bbd9282c78b7ffffffffffff32820960002 <|
  consChunk 288 0x800000000000016b44ba76ee7ffffffffffffce207c34f487ffffffffffffd00f85e08eb <|
  consChunk 288 0x7fffffffffffff38bb18fa9b8000000000000099edc68a747ffffffffffffdf64bfd46b9 <|
  consChunk 288 0x80000000000000815c28edf27fffffffffffffd6b285fb64800000000000016f00d8c77a <|
  consChunk 288 0x7ffffffffffffffec22fbe297fffffffffffff917b32618880000000000000f137983442 <|
  consChunk 288 0x7fffffffffffff962a46dfa880000000000000a68374a3ce80000000000000095352e93b <|
  consChunk 288 0x80000000000000079926e9267ffffffffffffff6fae750f87fffffffffffffb381dc976e <|
  consChunk 288 0x7ffffffffffffff80afc6a6d7ffffffffffffff86a221de77fffffffffffff7c80ec6182 <|
  consChunk 288 0x800000000008a7f2626702fc80000000000ee09540f8386580000000000000198c91b8cc <|
  consChunk 288 0x80000000000207c857acc1838000000000027cc9e4973d6d800000000003904ea75a6948 <|
  consChunk 288 0x800000000001e10ca921c24e8000000000024d457b6f18c8800000000001bb9f2cdad1ec <|
  consChunk 288 0x8000000000012dcbd24917ed8000000000011900ba024ae1800000000000c69e65b8e72f <|
  consChunk 288 0x80000000000005d1457f0cbf800000000001d43d1e97aea3800000000000b754617ed6f2 <|
  consChunk 288 0x80000000000037e2c9458cd18000000000003ba91d07d9628000000000017c192d3a8f8f <|
  consChunk 288 0x80000000000112913e3124948000000000000a7a02d0338b80000000000116be798da060 <|
  consChunk 288 0x80000000000045fa988c8c63800000000000744bd9df09c4800000000000250736b5ea77 <|
  consChunk 288 0x8000000000000153ce0519728000000000009f43dce21e938000000000005d7c8d0a5ec1 <|
  0x800000000000160d8477692f80000000000079002e0e29638000000000000000bc714725

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1077` pass. -/
theorem node1077_first : firstCheck 1077 node1077 = true := by
  cega

/-- The fields `13` to `24` of the node `1077` pass. -/
theorem node1077_second : fieldsCheck 13 12 1077 node1077 = true := by
  cega

/-- The stored value of the node `1078`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1078 : ℕ :=
  consChunk 288 0x80000000000002f172efcfe48000000000000b6568ec5ad97ffffffffffff3887c275085 <|
  consChunk 288 0x80000000000001609ca28d577ffffffffffffcf998f2c7747ffffffffffffd175345812e <|
  consChunk 288 0x7fffffffffffff3eb8cb249d8000000000000095546e92e67ffffffffffffe0591f28965 <|
  consChunk 288 0x800000000000007e4aea25847fffffffffffffd8939f72ea80000000000001647f5fd150 <|
  consChunk 288 0x7fffffffffffffff788f8cc67fffffffffffff948ac82d6580000000000000ea4966ff1d <|
  consChunk 288 0x7fffffffffffff9935c47fd780000000000000a2341ee30180000000000000089899b538 <|
  consChunk 288 0x8000000000000007ebcc0b917ffffffffffffff69ef5eb877fffffffffffffb5aa7f116a <|
  consChunk 288 0x7ffffffffffffff8c986b7e77ffffffffffffff852f886507fffffffffffff7fd3a72e87 <|
  consChunk 288 0x800000000008610f887538cb80000000000e6dadc2b2d0468000000000000018fff22978 <|
  consChunk 288 0x800000000001f6da3b88f468800000000002673b55d45500800000000003724167f01261 <|
  consChunk 288 0x800000000001d28b33c444ac8000000000023b97a28f87c8800000000001ad6e122e9ed5 <|
  consChunk 288 0x80000000000127f579163d7280000000000111f23ad3697e800000000000c0e468e0e685 <|
  consChunk 288 0x800000000000059a2a875d8c800000000001c64eddb45beb800000000000af66c811177e <|
  consChunk 288 0x80000000000037a6d81d58b1800000000000389f437aebb480000000000174b6e5a733f0 <|
  consChunk 288 0x8000000000010db6af963beb8000000000000a4284ba59768000000000010e18c2cc64e5 <|
  consChunk 288 0x8000000000004216747b68dc80000000000072c567d4f4f8800000000000241d021435e2 <|
  consChunk 288 0x8000000000000149d470d35080000000000099168e94747c8000000000005c5270fc96ef <|
  0x80000000000015ac620a4c5a80000000000076ebf692cd348000000000000000b93b22b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1078` pass. -/
theorem node1078_first : firstCheck 1078 node1078 = true := by
  cega

/-- The fields `13` to `24` of the node `1078` pass. -/
theorem node1078_second : fieldsCheck 13 12 1078 node1078 = true := by
  cega

/-- The stored value of the node `1079`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1079 : ℕ :=
  consChunk 288 0x80000000000002db35e258318000000000000b1045deea6e7ffffffffffff3e596607933 <|
  consChunk 288 0x800000000000015654b971dc7ffffffffffffd105ca5ae927ffffffffffffd2ce91d53f7 <|
  consChunk 288 0x7fffffffffffff447e417ccf8000000000000090e692e7787ffffffffffffe145534a720 <|
  consChunk 288 0x800000000000007b4e463d7d7fffffffffffffda5b08e2ef800000000000015a555c1c34 <|
  consChunk 288 0x80000000000000001f5032357fffffffffffff9781775eea80000000000000e393cc882e <|
  consChunk 288 0x7fffffffffffff9c29bafb3c800000000000009e04797f818000000000000007e7657206 <|
  consChunk 288 0x80000000000000083680f9bc7ffffffffffffff64ecfba357fffffffffffffb7c196cd89 <|
  consChunk 288 0x7ffffffffffffff97b141c3f7ffffffffffffff83ee78f877fffffffffffff830fe769a2 <|
  consChunk 288 0x8000000000081c8d39474f1d80000000000dfe1c0345befc8000000000000018753dc3a9 <|
  consChunk 288 0x800000000001e6792def19488000000000025278e5cba72e8000000000035530a7f704b8 <|
  consChunk 288 0x800000000001c477481d2c948000000000022a6ca1e0caa28000000000019fba553d1e78 <|
  consChunk 288 0x800000000001222d463afe518000000000010b0710c6b482800000000000bb55c4ce26ce <|
  consChunk 288 0x8000000000000565cdb89fff800000000001b8c27f168b5c800000000000a7d4e394a8d2 <|
  consChunk 288 0x8000000000003761991ffdcd80000000000035bdb762cb748000000000016d64db075eb5 <|
  consChunk 288 0x80000000000108daec585b798000000000000a0bcbf65afe80000000000105ae7e16c9f3 <|
  consChunk 288 0x8000000000003e67748ee87c8000000000007135b0ec9c3380000000000023405bedcd25 <|
  consChunk 288 0x800000000000014031d998e980000000000093242ef9a1d68000000000005b1f482646e0 <|
  0x800000000000154d1daca91a80000000000074e3798adf798000000000000000b61755e0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1079` pass. -/
theorem node1079_first : firstCheck 1079 node1079 = true := by
  cega

/-- The fields `13` to `24` of the node `1079` pass. -/
theorem node1079_second : fieldsCheck 13 12 1079 node1079 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

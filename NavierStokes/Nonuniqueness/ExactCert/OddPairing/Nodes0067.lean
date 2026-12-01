/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0055
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `536` to `543` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `536` to `543`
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

* `node0536` to `node0543`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0536_first`, `_second` to `node0543_first`, `_second`: the two tests of a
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

/-- The stored value of the node `536`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0536 : ℕ :=
  consChunk 288 0x80000000000000c360cca2e68000000000000009dab3d9ec800000000000013045ebbe64 <|
  consChunk 288 0x7fffffffffffffe4a8df8cb0800000000000006ec49b2b887ffffffffffffff30f90b49d <|
  consChunk 288 0x7fffffffffffffddec8e0afc80000000000000218bccbd5b7fffffffffffffa90fd42779 <|
  consChunk 288 0x800000000000000afc756ed9800000000000002bbca5e6c97fffffffffffffc46a696b08 <|
  consChunk 288 0x7fffffffffffffcda84bfd09800000000000000acecaf5f1800000000000002764fd4f55 <|
  consChunk 288 0x8000000000000017fdc8261e7fffffffffffffff9f46ed398000000000000007adcea9b4 <|
  consChunk 288 0x7ffffffffffffffc3a3c6d507fffffffffffffd1f31aa52c800000000000000cf7c19846 <|
  consChunk 288 0x7fffffffffffffdac3b63eb5800000000000000e18e67bea7ffffffffffffff062844bfe <|
  consChunk 288 0x8000000000086e5721efb41d80000000043625ec67f76fb07fffffffffffffee0faf3bdb <|
  consChunk 288 0x800000000090c84463ce9200800000000005c3b6e7babe1b8000000001722ee3e9d3eb3b <|
  consChunk 288 0x80000000000b6d58d93079c580000000004ca13ab20a0ae780000000000e4d797dfcbf83 <|
  consChunk 288 0x8000000000162230c815f99880000000002c97e94f4d530e80000000000d551ccf04108b <|
  consChunk 288 0x80000000000702975ddbba41800000000011b79419623b6380000000000523c429076b79 <|
  consChunk 288 0x800000000004d4326683ea8280000000000c9ebb117107ff800000000019bba61e5b58d4 <|
  consChunk 288 0x8000000000188bab345fdd4d80000000000303fdea6fc34c80000000000b03a0d15e005e <|
  consChunk 288 0x800000000005b7e8b4907d6b80000000000486814bbec137800000000009b29541e06dd3 <|
  consChunk 288 0x8000000000000003076934118000000000070942fca17d468000000000145c14511e2e25 <|
  0x800000000001135f6a2157d38000000000008e50521f67dc80000000000000001654f972

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `536` pass. -/
theorem node0536_first : firstCheck 536 node0536 = true := by
  cega

/-- The fields `13` to `24` of the node `536` pass. -/
theorem node0536_second : fieldsCheck 13 12 536 node0536 = true := by
  cega

/-- The stored value of the node `537`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0537 : ℕ :=
  consChunk 288 0x80000000000000c582f38da6800000000000000b3d159121800000000000013319dc88c6 <|
  consChunk 288 0x7fffffffffffffe60a6d63c18000000000000070263f2e2b7ffffffffffffff45db09303 <|
  consChunk 288 0x7fffffffffffffdf397236a08000000000000021d237431e7fffffffffffffa771e08e2c <|
  consChunk 288 0x800000000000000c53402122800000000000002af3e4c4387fffffffffffffc2ee865cb6 <|
  consChunk 288 0x7fffffffffffffcdfde8b673800000000000000ad4a87a4f8000000000000028ce366b38 <|
  consChunk 288 0x80000000000000195b921a807ffffffffffffffe6b9c516980000000000000088e140dba <|
  consChunk 288 0x7ffffffffffffffd036c02557fffffffffffffd22b2caacd800000000000000d1a417a2b <|
  consChunk 288 0x7fffffffffffffdb0291cbba800000000000000ef0a6d9107fffffffffffffeea315d323 <|
  consChunk 288 0x8000000000080de8d5157679800000000434fb4b54e76c427fffffffffffffee676314e9 <|
  consChunk 288 0x8000000000915309ad2f2e2e800000000005afa437caf7828000000001724223e1fa94d5 <|
  consChunk 288 0x80000000000b5bec4052c30b80000000004dbbc13dba182280000000000d5384a02ab794 <|
  consChunk 288 0x800000000014fe7bf2c646ff80000000002daa15f7b4817080000000000c55927e3d74f5 <|
  consChunk 288 0x800000000006ee05bfd3547e8000000000128247f5158bab80000000000579103dccc73a <|
  consChunk 288 0x800000000004c16b9d5a726c80000000000cee3f16d215bc800000000018c6e27cb336be <|
  consChunk 288 0x800000000017bb7f932299188000000000030d29887cfaa380000000000bb150ed482d51 <|
  consChunk 288 0x800000000005fa026314e423800000000004f99658b48146800000000009b74d4f2d0b93 <|
  consChunk 288 0x800000000000000315d8c5fa800000000006f0a1d93750b1800000000013b67b6f7c7e0f <|
  0x800000000001137807fe1bb78000000000008e5d46b2c8d480000000000000001692564a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `537` pass. -/
theorem node0537_first : firstCheck 537 node0537 = true := by
  cega

/-- The fields `13` to `24` of the node `537` pass. -/
theorem node0537_second : fieldsCheck 13 12 537 node0537 = true := by
  cega

/-- The stored value of the node `538`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0538 : ℕ :=
  consChunk 288 0x80000000000000c7a584d058800000000000000ca5508f608000000000000135f2fde1ee <|
  consChunk 288 0x7fffffffffffffe7752b895280000000000000718746f58a7ffffffffffffff5b4c9d693 <|
  consChunk 288 0x7fffffffffffffe09376fd958000000000000022155999e57fffffffffffffa5d6f31eea <|
  consChunk 288 0x800000000000000db02b97a8800000000000002a1e30b71f7fffffffffffffc17660b577 <|
  consChunk 288 0x7fffffffffffffce63774aa2800000000000000ad8ef20cb800000000000002a31f23ea9 <|
  consChunk 288 0x800000000000001ab62816eb7ffffffffffffffd3353652e800000000000000975b586a5 <|
  consChunk 288 0x7ffffffffffffffdd3ca65a87fffffffffffffd2769215d9800000000000000d3caf45e0 <|
  consChunk 288 0x7fffffffffffffdb54156dab800000000000000fc1551c9a7fffffffffffffece10525ce <|
  consChunk 288 0x800000000007b32f8e3bd247800000000433d093b3c406ff7fffffffffffffeecd2469c1 <|
  consChunk 288 0x800000000091d1a3907ce402800000000005a712cac206998000000001724b93ff0fc24f <|
  consChunk 288 0x80000000000b4890c286b87280000000004ecad3e5e184c480000000000c669be9642ab0 <|
  consChunk 288 0x800000000013dcdbb3c85f8880000000002eb1e922d6846f80000000000b62f31ed240aa <|
  consChunk 288 0x800000000006d91ab34ea38580000000001348180bc181a0800000000005d5f5dd5f25f6 <|
  consChunk 288 0x800000000004b67f085ea41880000000000d41630a917a77800000000017cb75fbd89907 <|
  consChunk 288 0x800000000016df466eb6e57e80000000000316a90d6a971480000000000c5ebadcc4d23c <|
  consChunk 288 0x8000000000063ae0714db7a48000000000057873ce1a6fbf800000000009be4391e6bc14 <|
  consChunk 288 0x8000000000000003248dcc93800000000006d633b88d535e8000000000130679b4b11013 <|
  0x80000000000113909dab4f9e8000000000008e6a2101ad38800000000000000016d03cd5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `538` pass. -/
theorem node0538_first : firstCheck 538 node0538 = true := by
  cega

/-- The fields `13` to `24` of the node `538` pass. -/
theorem node0538_second : fieldsCheck 13 12 538 node0538 = true := by
  cega

/-- The stored value of the node `539`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0539 : ℕ :=
  consChunk 288 0x80000000000000c9c893a463800000000000000e139d6f948000000000000138d13915c6 <|
  consChunk 288 0x7fffffffffffffe8e93755528000000000000072e77afbf37ffffffffffffff714d23f2c <|
  consChunk 288 0x7fffffffffffffe1fa96b2838000000000000022551fd6f77fffffffffffffa43f3cbc1b <|
  consChunk 288 0x800000000000000f130ae2b980000000000000293b73ac1b7fffffffffffffc002678bc3 <|
  consChunk 288 0x7fffffffffffffced91a74fa800000000000000adb904af5800000000000002b8faf45ac <|
  consChunk 288 0x800000000000001c0ce211797ffffffffffffffbf6c52f2f800000000000000a6496ae83 <|
  consChunk 288 0x7ffffffffffffffeab0bce2d7fffffffffffffd2d5942482800000000000000d5f07b27e <|
  consChunk 288 0x7fffffffffffffdbb875218780000000000000108a47a39a7fffffffffffffeb1d0b396e <|
  consChunk 288 0x8000000000075e419d1c8b23800000000432a93148bf5d997fffffffffffffef40f5de4d <|
  consChunk 288 0x80000000009245198f4e43d9800000000005aa0998fecf20800000000172491b608d418a <|
  consChunk 288 0x80000000000b333750176e0280000000004fcd69cd72218080000000000b87363ed08094 <|
  consChunk 288 0x800000000012be541c0f1aa680000000002faf1e8f8ef6b080000000000a7d86db9d4fac <|
  consChunk 288 0x800000000006c3d9f67e77ca8000000000140806e8f28cbd8000000000063a4a083f26d5 <|
  consChunk 288 0x800000000004b33c47c2841080000000000d9829dcbc5291800000000016ca305966cc2a <|
  consChunk 288 0x800000000015f8472b1a9e978000000000032078a1d241dc80000000000d0b101662a809 <|
  consChunk 288 0x80000000000679fe6e3096bd80000000000602249461f897800000000009c78e635a818d <|
  consChunk 288 0x80000000000000033389a289800000000006ba6eaa60272c8000000000124d1c63546a49 <|
  0x80000000000113a969c0ac828000000000008e77246d74c28000000000000000170ea349

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `539` pass. -/
theorem node0539_first : firstCheck 539 node0539 = true := by
  cega

/-- The fields `13` to `24` of the node `539` pass. -/
theorem node0539_second : fieldsCheck 13 12 539 node0539 = true := by
  cega

/-- The stored value of the node `540`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0540 : ℕ :=
  consChunk 288 0x80000000000000cbec8c10cf800000000000000f889177cf800000000000013bb4201e6f <|
  consChunk 288 0x7fffffffffffffea66ef16a78000000000000074465c7bd67ffffffffffffff87d711433 <|
  consChunk 288 0x7fffffffffffffe36e959c358000000000000022918a0cbf7fffffffffffffa2aab61c3f <|
  consChunk 288 0x80000000000000107bc4fc5f80000000000000284b76e4367fffffffffffffbe9338550b <|
  consChunk 288 0x7fffffffffffffcf5ed64d07800000000000000adc7c29ca800000000000002ce7097c66 <|
  consChunk 288 0x800000000000001d5f03b0437ffffffffffffffab65d9b76800000000000000b5a8e315e <|
  consChunk 288 0x7fffffffffffffff88e741087fffffffffffffd34886ae15800000000000000d814553db <|
  consChunk 288 0x7fffffffffffffdc2fd4948f80000000000000114ade21a27fffffffffffffe957da52a3 <|
  consChunk 288 0x8000000000070f1f258e4799800000000431879a61493c977fffffffffffffefc2ca2bbf <|
  consChunk 288 0x800000000092ae2b1c3726e3800000000005b89a774f699680000000017239335d82aa2b <|
  consChunk 288 0x80000000000b1bd7f4914da4800000000050c2a95df53efa80000000000ab5aa50d756cc <|
  consChunk 288 0x800000000011a3d162d85821800000000030a15fac7d5d68800000000009a5a768db385f <|
  consChunk 288 0x800000000006ae47ec738fc3800000000014c12792beeabd800000000006a5db10a047ee <|
  consChunk 288 0x800000000004b76c55b7539e80000000000df291c9d3f8aa800000000015c3f6057d34dc <|
  consChunk 288 0x80000000001507ceb65752b98000000000032a946de822ba80000000000db58066c0e04a <|
  consChunk 288 0x800000000006b6df9851441380000000000695a290dec947800000000009d33c0c3a6b96 <|
  consChunk 288 0x800000000000000342cdaa1b8000000000069dcd2b8e0aca8000000000118b828c8b5d31 <|
  0x80000000000113c28eb5ee4f8000000000008e847624cdee8000000000000000174d845e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `540` pass. -/
theorem node0540_first : firstCheck 540 node0540 = true := by
  cega

/-- The fields `13` to `24` of the node `540` pass. -/
theorem node0540_second : fieldsCheck 13 12 540 node0540 = true := by
  cega

/-- The stored value of the node `541`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0541 : ℕ :=
  consChunk 288 0x80000000000000ce121a772a80000000000000110504651d800000000000013e9b059b9d <|
  consChunk 288 0x7fffffffffffffebeee0fef78000000000000075a3382f9e7ffffffffffffff9ee147c33 <|
  consChunk 288 0x7fffffffffffffe4ef0edbf78000000000000022caa751957fffffffffffffa1192e3e26 <|
  consChunk 288 0x8000000000000011ea4f947280000000000000274deb9ab37fffffffffffffbd2993c621 <|
  consChunk 288 0x7fffffffffffffcff4966bca800000000000000adba2c07a800000000000002e37b3462b <|
  consChunk 288 0x800000000000001eabc087777ffffffffffffff97297354d800000000000000c57677f3f <|
  consChunk 288 0x80000000000000006d1555a97fffffffffffffd3cfc37c06800000000000000da361cd05 <|
  consChunk 288 0x7fffffffffffffdcba492a528000000000000012028083307fffffffffffffe79220f777 <|
  consChunk 288 0x800000000006c5b2ef84b7dd8000000004306cc8343d783b7ffffffffffffff052853752 <|
  consChunk 288 0x8000000000930d210beddb3c800000000005d2db05042dba8000000001721b3dda1503b4 <|
  consChunk 288 0x80000000000b02759edb3b09800000000051aa04ceecad10800000000009f229e514d882 <|
  consChunk 288 0x8000000000108e212c39ee7980000000003188315d652a0f800000000008dbc3998400a6 <|
  consChunk 288 0x80000000000698698ac1a4b480000000001572a7ab74f7f880000000000718731268c651 <|
  consChunk 288 0x800000000004c2d10226a54a80000000000e5093f36dd67c800000000014b9c3a3fb0adf <|
  consChunk 288 0x8000000000140f2a77b46aac80000000000334f8adfc334480000000000e5d3645cce550 <|
  consChunk 288 0x800000000006f11187d54d3b80000000000731da3b420d82800000000009e15259a0e46b <|
  consChunk 288 0x8000000000000003525b4d5080000000000680cdab9f1fd4800000000010c2db7035f093 <|
  0x80000000000113dc126de6fc8000000000008e921c9869158000000000000000178cdf9f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `541` pass. -/
theorem node0541_first : firstCheck 541 node0541 = true := by
  cega

/-- The fields `13` to `24` of the node `541` pass. -/
theorem node0541_second : fieldsCheck 13 12 541 node0541 = true := by
  cega

/-- The stored value of the node `542`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0542 : ℕ :=
  consChunk 288 0x80000000000000d03a0524db800000000000001289e7dfda800000000000014185228424 <|
  consChunk 288 0x7fffffffffffffed81af7c9d8000000000000076fd44612b7ffffffffffffffb661336e0 <|
  consChunk 288 0x7fffffffffffffe67b89db148000000000000023008d835c7fffffffffffff9f8a62174f <|
  consChunk 288 0x80000000000000135ea61f6f8000000000000026427992567fffffffffffffbbc64b382b <|
  consChunk 288 0x7fffffffffffffd09a386268800000000000000ad8f4fd54800000000000002f81694172 <|
  consChunk 288 0x800000000000001ff2437c9c7ffffffffffffff82bf455d5800000000000000d5ae6465a <|
  consChunk 288 0x8000000000000001574d79447fffffffffffffd46ba2a991800000000000000dc5572e65 <|
  consChunk 288 0x7fffffffffffffdd57dd10278000000000000012b09c45c97fffffffffffffe5cc8ea3e1 <|
  consChunk 288 0x80000000000681d8d7e4d20180000000042f580440bfde197ffffffffffffff0effe715b <|
  consChunk 288 0x80000000009361ba29ae1bed800000000005f8dbf6853d8a800000000171efa848d739e4 <|
  consChunk 288 0x80000000000ae71fa293cc52800000000052834706ef04ac8000000000093cc58a112395 <|
  consChunk 288 0x80000000000f7df25c55d05f80000000003262eb980eb1fd800000000008205c1c11458f <|
  consChunk 288 0x8000000000068244318d40928000000000161bd569edb15480000000000791da312352d0 <|
  consChunk 288 0x800000000004d52438abad8a80000000000eb224029f5224800000000013acacb92d4634 <|
  consChunk 288 0x8000000000130fa669eb64c28000000000033fa1bfd48dec80000000000f0154fb150b93 <|
  consChunk 288 0x800000000007282e26661e9d800000000007d5adf7124d48800000000009f1cea4d7047f <|
  consChunk 288 0x80000000000000036233fe1f80000000000663f1595e0f8d80000000000ff464106fdde5 <|
  0x80000000000113f5da172a148000000000008e9ffafb60c2800000000000000017ccba6e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `542` pass. -/
theorem node0542_first : firstCheck 542 node0542 = true := by
  cega

/-- The fields `13` to `24` of the node `542` pass. -/
theorem node0542_second : fieldsCheck 13 12 542 node0542 = true := by
  cega

/-- The stored value of the node `543`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0543 : ℕ :=
  consChunk 288 0x80000000000000d265002a77800000000000001418195093800000000000014471c17924 <|
  consChunk 288 0x7fffffffffffffef1ff0efe9800000000000007853c3d5db7ffffffffffffffce4d37b4f <|
  consChunk 288 0x7fffffffffffffe81393a6dc8000000000000023334f8c097fffffffffffff9dfe186835 <|
  consChunk 288 0x8000000000000014d8bf1262800000000000002528d070687fffffffffffffba6a2a8a04 <|
  consChunk 288 0x7fffffffffffffd14f983e28800000000000000ad465abec8000000000000030c3e3aa4a <|
  consChunk 288 0x800000000000002131b7c84f7ffffffffffffff6e2f73992800000000000000e64caf80c <|
  consChunk 288 0x8000000000000002474248f27fffffffffffffd51c719e05800000000000000de721327a <|
  consChunk 288 0x7fffffffffffffde0892a60f800000000000001354a0eb1b7fffffffffffffe407d92c48 <|
  consChunk 288 0x8000000000064367db4aaa9f80000000042e4715475079d07ffffffffffffff19b03f4e5 <|
  consChunk 288 0x800000000093ab371974ea088000000000062aa1608d2663800000000171b7d3e65463c8 <|
  consChunk 288 0x80000000000ac9f0a31a12778000000000534e8dcd594bdb800000000008957706276dfe <|
  consChunk 288 0x80000000000e73daf86c97ad80000000003330bcfa0a790f80000000000773faad438523 <|
  consChunk 288 0x8000000000066bdd76b1d6b1800000000016bc200806090480000000000811d7ea5c6519 <|
  consChunk 288 0x800000000004ee176fbbb4cc80000000000f172ff6c769688000000000129dd5be37d89a <|
  consChunk 288 0x8000000000120a8e4005ee878000000000034a8c2633a55380000000000fa0f966f6a723 <|
  consChunk 288 0x8000000000075bdcac8107908000000000087ff8b7ad8f9a80000000000a04a6313fc07f <|
  consChunk 288 0x8000000000000003725936a680000000000647ba3c9e1a9480000000000f21641173826a <|
  0x800000000001140fb254474c8000000000008eadd9fe93738000000000000000180d1ed2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `543` pass. -/
theorem node0543_first : firstCheck 543 node0543 = true := by
  cega

/-- The fields `13` to `24` of the node `543` pass. -/
theorem node0543_second : fieldsCheck 13 12 543 node0543 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

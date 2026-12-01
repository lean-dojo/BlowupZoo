/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0625
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5096` to `5103` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5096` to `5103`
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

* `node5096` to `node5103`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5096_first`, `_second` to `node5103_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5096`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5096 : ℕ :=
  consChunk 288 0x80000000000002a1fdba62ec8000000000000aad00f0e86c7ffffffffffff3d5138adcd1 <|
  consChunk 288 0x800000000000014e3f26d1287ffffffffffffd3db008ab3a7ffffffffffffd43a5555d37 <|
  consChunk 288 0x7fffffffffffff4763c039ba80000000000000927aceae027ffffffffffffe36834d6d21 <|
  consChunk 288 0x8000000000000073663a92d47fffffffffffffd3d41785d38000000000000142110b4b94 <|
  consChunk 288 0x7ffffffffffffff965fa036e7fffffffffffff9d3be682fa80000000000000d228e21f3f <|
  consChunk 288 0x7fffffffffffffa51342e39b8000000000000093baa41381800000000000000747b37a4b <|
  consChunk 288 0x80000000000000076fb78cda7ffffffffffffffb01031aac7fffffffffffffbba5b53ef4 <|
  consChunk 288 0x7ffffffffffffff749715c5b7ffffffffffffff7933463367fffffffffffff8bd9982fb4 <|
  consChunk 288 0x800000000037331a21a676dd8000000004fa17cf960fb1ef800000000000001661d5c13d <|
  consChunk 288 0x800000000007ed1734f9ed5080000000000434ecf80b7061800000000011032d298e8033 <|
  consChunk 288 0x8000000000026c8620fe2522800000000006c1bbb3f51f52800000000001b987544e49ac <|
  consChunk 288 0x8000000000013ca2a85a4eaa800000000003203f19f3b2e7800000000000adc8ac54ef0b <|
  consChunk 288 0x8000000000002708451a06e0800000000002fbed89ce12b2800000000000d6591a5bdcc8 <|
  consChunk 288 0x800000000000b43e9edf63088000000000003305be1d0c5e800000000001b5f898aaa1db <|
  consChunk 288 0x8000000000013874049b08788000000000001da5f538d2848000000000015ff912c8509e <|
  consChunk 288 0x8000000000003acc2d333df8800000000000d6cf70e95d5580000000000029a42ed16ec8 <|
  consChunk 288 0x8000000000000136e2db08738000000000009658aa5c3d0f800000000000677428fbba8a <|
  0x80000000000116ca3ecb3adc800000000000f89bc27124048000000000000000b9438a23

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5096` pass. -/
theorem node5096_first : firstCheck 5096 node5096 = true := by
  cega

/-- The fields `13` to `24` of the node `5096` pass. -/
theorem node5096_second : fieldsCheck 13 12 5096 node5096 = true := by
  cega

/-- The stored value of the node `5097`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5097 : ℕ :=
  consChunk 288 0x800000000000028e53fc5d078000000000000a5c4ca58e257ffffffffffff4272230c43a <|
  consChunk 288 0x80000000000001445fcf8eb17ffffffffffffd5245d2e1f97ffffffffffffd582f4c6912 <|
  consChunk 288 0x7fffffffffffff4cf8fa90b4800000000000008e4b59b91b7ffffffffffffe43ce98099a <|
  consChunk 288 0x8000000000000070a03c84317fffffffffffffd5b1d1ad668000000000000138eec462a3 <|
  consChunk 288 0x7ffffffffffffffa252eabf97fffffffffffff9ff9fc49fa80000000000000cc2b1840b9 <|
  consChunk 288 0x7fffffffffffffa7ab522e21800000000000008fe16d4c768000000000000006b4e5a3f0 <|
  consChunk 288 0x8000000000000007a62414867ffffffffffffffaa6fc66917fffffffffffffbd95892b0a <|
  consChunk 288 0x7ffffffffffffff7f3d72cc87ffffffffffffff794deaacd7fffffffffffff8ecfd63814 <|
  consChunk 288 0x800000000036df7ede37805c8000000004f2ae88dc1892fe8000000000000015e21f162c <|
  consChunk 288 0x800000000007a3863c684cd680000000000427c92852fba080000000001061b22110589b <|
  consChunk 288 0x8000000000025a93081b5f8e80000000000686b05bcedae5800000000001b04115e37f3a <|
  consChunk 288 0x80000000000133a9fd47701b800000000003057a98df1870800000000000a9fee77effbd <|
  consChunk 288 0x800000000000261241b8a658800000000002e1cc4f4b5ecc800000000000ce9f76c3a4a5 <|
  consChunk 288 0x800000000000b084d665c089800000000000306fd0d1acbf800000000001aa77f3aa2ef8 <|
  consChunk 288 0x8000000000013149196aa8d28000000000001cf2d2b7cd3a80000000000153b570817f49 <|
  consChunk 288 0x8000000000003782f41f6ee2800000000000d219d6b5016680000000000028d8a52e8a91 <|
  consChunk 288 0x800000000000012de436feb7800000000000908cd746208f800000000000659a47c5fcf6 <|
  0x8000000000011636de89fc61800000000000f65c65c22d908000000000000000b7d2ab31

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5097` pass. -/
theorem node5097_first : firstCheck 5097 node5097 = true := by
  cega

/-- The fields `13` to `24` of the node `5097` pass. -/
theorem node5097_second : fieldsCheck 13 12 5097 node5097 = true := by
  cega

/-- The stored value of the node `5098`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5098 : ℕ :=
  consChunk 288 0x800000000000027b5732756d8000000000000a0e5f060cac7ffffffffffff47697c26905 <|
  consChunk 288 0x800000000000013adb9f59d37ffffffffffffd6627b315ad7ffffffffffffd6c01b5a0e6 <|
  consChunk 288 0x7fffffffffffff5258775014800000000000008a434f440d7ffffffffffffe50a70b1ce7 <|
  consChunk 288 0x800000000000006deea3a6d87fffffffffffffd776b44678800000000000013019b81db5 <|
  consChunk 288 0x7ffffffffffffffad5711b1a7fffffffffffffa2a1a1f31180000000000000c65eecd3db <|
  consChunk 288 0x7fffffffffffffaa2ed9c2eb800000000000008c258b8687800000000000000628fa668c <|
  consChunk 288 0x8000000000000007d6efab927ffffffffffffffa57955c767fffffffffffffbf75ac735b <|
  consChunk 288 0x7ffffffffffffff89328d1957ffffffffffffff7989db67e7fffffffffffff91b1326e53 <|
  consChunk 288 0x8000000000368aaba833690e8000000004eb4b4e5dcd7810800000000000001564212fee <|
  consChunk 288 0x8000000000075c6eddf00d508000000000041ade8ffc173980000000000fc5e7e6010eec <|
  consChunk 288 0x8000000000024940bfc824dc8000000000064d89af7b9e8e800000000001a756c34f27f5 <|
  consChunk 288 0x8000000000012b032ef5cd28800000000002eb751090d062800000000000a661918d0990 <|
  consChunk 288 0x8000000000002521bbe215d6800000000002c8804483207f800000000000c7252a0c2d14 <|
  consChunk 288 0x800000000000accdc91b3c2d8000000000002dfcd5d6e02b8000000000019f47803f96cb <|
  consChunk 288 0x8000000000012a3ce4907f2b8000000000001c4402faa28080000000000147d558fbfc2b <|
  consChunk 288 0x80000000000034680a5380d3800000000000cd6d1514dd9c8000000000002813789e4730 <|
  consChunk 288 0x800000000000012532d3b5f08000000000008af9b8af189680000000000063be9148eaf2 <|
  0x80000000000115a3a6e0614e800000000000f426a1b7ed008000000000000000b66590ea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5098` pass. -/
theorem node5098_first : firstCheck 5098 node5098 = true := by
  cega

/-- The fields `13` to `24` of the node `5098` pass. -/
theorem node5098_second : fieldsCheck 13 12 5098 node5098 = true := by
  cega

/-- The stored value of the node `5099`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5099 : ℕ :=
  consChunk 288 0x8000000000000268ffd814ad80000000000009c31bf3f5cd7ffffffffffff4c38dc7d78d <|
  consChunk 288 0x8000000000000131ae6f8ab77ffffffffffffd795d3449ee7ffffffffffffd7f243f9d28 <|
  consChunk 288 0x7fffffffffffff5784e2acfa800000000000008660e7acd97ffffffffffffe5d11737c0c <|
  consChunk 288 0x800000000000006b5080e7027fffffffffffffd924469da180000000000001278eb198a8 <|
  consChunk 288 0x7ffffffffffffffb77d1817f7fffffffffffffa533acc19380000000000000c0c26266fb <|
  consChunk 288 0x7fffffffffffffac9ea82ede800000000000008885d8aa628000000000000005a3c8cedb <|
  consChunk 288 0x8000000000000008024e948b7ffffffffffffffa1202df4c7fffffffffffffc146af901f <|
  consChunk 288 0x7ffffffffffffff9280645f37ffffffffffffff79e4231f27fffffffffffff947e6a87b0 <|
  consChunk 288 0x80000000003634a7b5e120f78000000004e3ee3bc1a2ebd58000000000000014e7f618a7 <|
  consChunk 288 0x80000000000717b8d90c02e58000000000040e232d091ac480000000000f2f93fedc5b93 <|
  consChunk 288 0x8000000000023887980e7d2b8000000000061636b0435e7b8000000000019ebf0ea8f714 <|
  consChunk 288 0x80000000000122a9e581e391800000000002d2294f159932800000000000a2ec351cdabd <|
  consChunk 288 0x8000000000002436a43d8dd1800000000002b00280822d3d800000000000bfe79b8b9d4e <|
  consChunk 288 0x800000000000a91a629155258000000000002baad02dca6e800000000001946436e15dff <|
  consChunk 288 0x800000000001234f17a1c7db8000000000001b99671fa69a8000000000013c56029f4422 <|
  consChunk 288 0x8000000000003179060f8d40800000000000c8ca131d70f78000000000002753f74b6c44 <|
  consChunk 288 0x800000000000011ccbb9fec9800000000000859d485c892c80000000000061e19f6f1d9f <|
  0x8000000000011510864f5b8e800000000000f1fa2515c8d98000000000000000b4fc415d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5099` pass. -/
theorem node5099_first : firstCheck 5099 node5099 = true := by
  cega

/-- The fields `13` to `24` of the node `5099` pass. -/
theorem node5099_second : fieldsCheck 13 12 5099 node5099 = true := by
  cega

/-- The stored value of the node `5100`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5100 : ℕ :=
  consChunk 288 0x8000000000000257461c222e800000000000097a67eb8c8b7ffffffffffff50e1d4dba2a <|
  consChunk 288 0x8000000000000128d3cd6cbb7ffffffffffffd8bee1531517ffffffffffffd919ecece5e <|
  consChunk 288 0x7fffffffffffff5c8131e2ac8000000000000082a2464b857ffffffffffffe6912d96e42 <|
  consChunk 288 0x8000000000000068c4c2ccb87fffffffffffffdabc49dd5b800000000000011f4a430387 <|
  consChunk 288 0x7ffffffffffffffc0d8952037fffffffffffffa7b0e5afb780000000000000bb535113e0 <|
  consChunk 288 0x7fffffffffffffaefbacf6ca8000000000000085011bf387800000000000000525421f78 <|
  consChunk 288 0x8000000000000008285c47ad7ffffffffffffff9d560083f7fffffffffffffc30919b499 <|
  consChunk 288 0x7ffffffffffffff9b30ea9eb7ffffffffffffff7a58871d77fffffffffffff97384b3133 <|
  consChunk 288 0x800000000035dd8f1300a5158000000004dc9708184dab3c80000000000000146dc6e3da <|
  consChunk 288 0x800000000006d55ff1335047800000000004019012f7f05280000000000e9ea0510cef26 <|
  consChunk 288 0x800000000002285e98626d21800000000005e0b5380030f6800000000001967008d1bacb <|
  consChunk 288 0x8000000000011a961df6b64c800000000002b99ab015d73f8000000000009f991bc52854 <|
  consChunk 288 0x8000000000002350dd0343c180000000000298510ac7c8a1800000000000b8e5c2c0ed66 <|
  consChunk 288 0x800000000000a56cc32cfb158000000000002977f66f41ae80000000000189c85cff045a <|
  consChunk 288 0x8000000000011c7df325a94e8000000000001af2d7ebdac680000000000131365ee1d60a <|
  consChunk 288 0x8000000000002eb39c9ebbb8800000000000c4326ed549798000000000002699ca6012a0 <|
  consChunk 288 0x8000000000000114ac1391f7800000000000807556f54d528000000000006003cf47fbbd <|
  0x800000000001147d5e42514e800000000000efd68d666a458000000000000000b396d102

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5100` pass. -/
theorem node5100_first : firstCheck 5100 node5100 = true := by
  cega

/-- The fields `13` to `24` of the node `5100` pass. -/
theorem node5100_second : fieldsCheck 13 12 5100 node5100 = true := by
  cega

/-- The stored value of the node `5101`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5101 : ℕ :=
  consChunk 288 0x80000000000002462233cca480000000000009342837a3117ffffffffffff5565e989320 <|
  consChunk 288 0x80000000000001204735f32d7ffffffffffffd9de20780837ffffffffffffda379409b10 <|
  consChunk 288 0x7fffffffffffff61506dc88b800000000000007f058b0d8b7ffffffffffffe74b04d335b <|
  consChunk 288 0x80000000000000664a4de6827fffffffffffffdc40925520800000000000011748ee8bca <|
  consChunk 288 0x7ffffffffffffffc97e0bdf17fffffffffffffaa1a0af25080000000000000b60f82ae2f <|
  consChunk 288 0x7fffffffffffffb146e47e118000000000000081961980d68000000000000004ad63b178 <|
  consChunk 288 0x80000000000000084927d91a7ffffffffffffff9a0be02f17fffffffffffffc4bd6a01b6 <|
  consChunk 288 0x7ffffffffffffffa34ddd8d87ffffffffffffff7ae24156a7fffffffffffff99dfa46b1d <|
  consChunk 288 0x80000000003585902c9fada48000000004d545233f94bec68000000000000013f5c47015 <|
  consChunk 288 0x800000000006956d8258768d800000000003f5226827c31280000000000e130fefda40de <|
  consChunk 288 0x80000000000218bc390bea6a800000000005ad0d05decf438000000000018e6087ee913d <|
  consChunk 288 0x80000000000112bdaec3d4b0800000000002a1d24178b9888000000000009c6244efc96e <|
  consChunk 288 0x80000000000022703c82219f800000000002816d2ca5ac42800000000000b21fc0c0afb4 <|
  consChunk 288 0x800000000000a1c7d875dfd08000000000002762adb384238000000000017f6c9ae83cf3 <|
  consChunk 288 0x80000000000115c6d2ce53f88000000000001a50289158e080000000000126767fbfddb8 <|
  consChunk 288 0x8000000000002c159c3edebf800000000000bfa8399aa7b580000000000025e4ddab48ba <|
  consChunk 288 0x800000000000010cd12978df8000000000007b7f9ff22cc98000000000005e255525fb14 <|
  0x80000000000113ea4343d26d800000000000edbbb6e176368000000000000000b23526d6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5101` pass. -/
theorem node5101_first : firstCheck 5101 node5101 = true := by
  cega

/-- The fields `13` to `24` of the node `5101` pass. -/
theorem node5101_second : fieldsCheck 13 12 5101 node5101 = true := by
  cega

/-- The stored value of the node `5102`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5102 : ℕ :=
  consChunk 288 0x80000000000002358cb9803d80000000000008f0433846047ffffffffffff59c68cde89b <|
  consChunk 288 0x8000000000000118045c2d327ffffffffffffdaf406382b07ffffffffffffdb4bb207c98 <|
  consChunk 288 0x7fffffffffffff65f57536ac800000000000007b88e87a2f7ffffffffffffe7feea8fdd7 <|
  consChunk 288 0x8000000000000063e0185b8f7fffffffffffffddb2da6f43800000000000010f87585792 <|
  consChunk 288 0x7ffffffffffffffd180f1e157fffffffffffffac6fd1df3e80000000000000b0f4d520b7 <|
  consChunk 288 0x7fffffffffffffb38140a595800000000000007e43a4506780000000000000043c2723d2 <|
  consChunk 288 0x800000000000000864c206447ffffffffffffff97337dc257fffffffffffffc664193341 <|
  consChunk 288 0x7ffffffffffffffaae08fde67ffffffffffffff7b7cd2d2f7fffffffffffff9c753c5999 <|
  consChunk 288 0x8000000000352ce50f6743d38000000004cdf7e205db48d18000000000000013801e1cbe <|
  consChunk 288 0x80000000000657efcf87d38a800000000003e8db6dcca1b280000000000d8cefcbf92926 <|
  consChunk 288 0x80000000000209974391a1428000000000057b4923687d2d8000000000018689571f3bf8 <|
  consChunk 288 0x8000000000010b16347a84de8000000000028adae32c79bd8000000000009942626c2029 <|
  consChunk 288 0x8000000000002194921312838000000000026b5938122e1e800000000000ab9642c0d1e0 <|
  consChunk 288 0x8000000000009e2eca2018a180000000000025697f675cab80000000000175495f4fade1 <|
  consChunk 288 0x8000000000010f26e22c4ecc80000000000019b12ad188858000000000011c16cc33bbee <|
  consChunk 288 0x800000000000299ce7fde108800000000000bb2d9b3103b780000000000025353cbe7932 <|
  consChunk 288 0x800000000000010538628c0a80000000000076b9e4dfc4f48000000000005c4657212c8b <|
  0x80000000000113573a320dba800000000000eba9760b5d1d8000000000000000b0d730e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5102` pass. -/
theorem node5102_first : firstCheck 5102 node5102 = true := by
  cega

/-- The fields `13` to `24` of the node `5102` pass. -/
theorem node5102_second : fieldsCheck 13 12 5102 node5102 = true := by
  cega

/-- The stored value of the node `5103`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5103 : ℕ :=
  consChunk 288 0x80000000000002257f03136680000000000008aea0a9c4327ffffffffffff5e051a85a9f <|
  consChunk 288 0x8000000000000110076afc8e7ffffffffffffdc00fe10da27ffffffffffffdc56b6005b5 <|
  consChunk 288 0x7fffffffffffff6a72c49e8c80000000000000782ab92ce47ffffffffffffe8ad2562ac6 <|
  consChunk 288 0x80000000000000618542b2ae7fffffffffffffdf14991ded8000000000000108027684f6 <|
  consChunk 288 0x7ffffffffffffffd8f1d32b27fffffffffffffaeb2e8e45a80000000000000ac015b6dcc <|
  consChunk 288 0x7fffffffffffffb5ab9327ed800000000000007b08aeb6f98000000000000003d17433a1 <|
  consChunk 288 0x80000000000000087b49f2927ffffffffffffff94c05dea67fffffffffffffc7fd9b7766 <|
  consChunk 288 0x7ffffffffffffffb1f1afc907ffffffffffffff7c24c1fe17fffffffffffff9ef9c36356 <|
  consChunk 288 0x800000000034d3c9cd0c4ac98000000004c6aeaf7f96ca0a80000000000000130cf87ed7 <|
  consChunk 288 0x8000000000061cf0f8667afb800000000003dcbf8f9a47ab80000000000d0c46a2748545 <|
  consChunk 288 0x800000000001fae7a855af5a8000000000054b71197d250e8000000000017ee5ed475527 <|
  consChunk 288 0x8000000000010396fa57fa1680000000000274bd41fe7e318000000000009635a4ca9b91 <|
  consChunk 288 0x80000000000020bdac478a8d800000000002561643433ec1800000000000a549d20039aa <|
  consChunk 288 0x8000000000009aa45ceadd61800000000000238b0c7b8b398000000000016b5842535403 <|
  consChunk 288 0x800000000001089bd240a05e8000000000001915b36e1bca800000000001121731ba8964 <|
  consChunk 288 0x8000000000002747767c7f96800000000000b6c470485a62800000000000248aed688d01 <|
  consChunk 288 0x80000000000000fddf420600800000000000722209d8d0ca8000000000005a6707e5199d <|
  0x80000000000112c439c0d677800000000000e99f89778a248000000000000000af7ceef3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5103` pass. -/
theorem node5103_first : firstCheck 5103 node5103 = true := by
  cega

/-- The fields `13` to `24` of the node `5103` pass. -/
theorem node5103_second : fieldsCheck 13 12 5103 node5103 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

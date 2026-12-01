/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0183
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1560` to `1567` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1560` to `1567`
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

* `node1560` to `node1567`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1560_first`, `_second` to `node1567_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1560`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1560 : ℕ :=
  consChunk 288 0x80000000000000001a45a4168000000000000000922187ab7fffffffffffffff7ddce02c <|
  consChunk 288 0x8000000000000000156b20417fffffffffffffffe2abdb0e7fffffffffffffffd77d3407 <|
  consChunk 288 0x7ffffffffffffffff3b4f73280000000000000000ba020ef7fffffffffffffffef347280 <|
  consChunk 288 0x800000000000000005deb6f37ffffffffffffffff9cbe59e80000000000000000bc9af0d <|
  consChunk 288 0x7ffffffffffffffffb3e5fa97ffffffffffffffffb5b4811800000000000000005c73d75 <|
  consChunk 288 0x7ffffffffffffffffea46e348000000000000000056619568000000000000000000acac5 <|
  consChunk 288 0x7fffffffffffffffff41aaf0800000000000000003326ed77ffffffffffffffffd2af236 <|
  consChunk 288 0x7ffffffffffffffffd977f127fffffffffffffffff3842d67ffffffffffffffffc945bd0 <|
  consChunk 288 0x800000000000000076f2182680000000000000006d8976517ffffffffffffffffff305a9 <|
  consChunk 288 0x80000000000000003f091d0780000000000000004f79ceb480000000000000006b80dae1 <|
  consChunk 288 0x800000000000000004823088800000000000000025ec2370800000000000000033c76e5f <|
  consChunk 288 0x80000000000000000dae35e6800000000000000015dcf15b80000000000000001de91220 <|
  consChunk 288 0x80000000000000000052e2418000000000000000098f76ff800000000000000005166e1f <|
  consChunk 288 0x8000000000000000032e356c800000000000000000cf6cee8000000000000000073897b6 <|
  consChunk 288 0x800000000000000003825183800000000000000000717dd080000000000000000324bf39 <|
  consChunk 288 0x800000000000000000a80d1b800000000000000001eb5db980000000000000000092aa19 <|
  consChunk 288 0x80000000000000000f28ed47800000000000000000691f36800000000000000000fb54d4 <|
  0x80000000000000020a04dfc1800000000000012bfa47be96800000000000000001ef426b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1560` pass. -/
theorem node1560_first : firstCheck 1560 node1560 = true := by
  cega

/-- The fields `13` to `24` of the node `1560` pass. -/
theorem node1560_second : fieldsCheck 13 12 1560 node1560 = true := by
  cega

/-- The stored value of the node `1561`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1561 : ℕ :=
  consChunk 288 0x800000000000000019a6a67b80000000000000008f97ffa57fffffffffffffff80213dfe <|
  consChunk 288 0x800000000000000014eabb937fffffffffffffffe34ed9347fffffffffffffffd85154db <|
  consChunk 288 0x7ffffffffffffffff409412180000000000000000b63c17e7fffffffffffffffef9d53ec <|
  consChunk 288 0x800000000000000005b799587ffffffffffffffff9fd7ed480000000000000000b7b6d63 <|
  consChunk 288 0x7ffffffffffffffffb6383867ffffffffffffffffb6d6e1c8000000000000000059ad7cd <|
  consChunk 288 0x7ffffffffffffffffeb75e578000000000000000054655a480000000000000000012b0db <|
  consChunk 288 0x7fffffffffffffffff3d91a5800000000000000003193d5b7ffffffffffffffffd35d698 <|
  consChunk 288 0x7ffffffffffffffffda477e37fffffffffffffffff3441277ffffffffffffffffca8e897 <|
  consChunk 288 0x80000000000000009a96513680000000000000008c6ae1127ffffffffffffffffff92783 <|
  consChunk 288 0x800000000000000056ef294680000000000000006b42352680000000000000008db97f0f <|
  consChunk 288 0x8000000000000000069e8ae2800000000000000036c39c1980000000000000004935ca5b <|
  consChunk 288 0x8000000000000000153402db8000000000000000216d2fd580000000000000002cc2afc3 <|
  consChunk 288 0x80000000000000000054c0da80000000000000000f12d8298000000000000000080c876e <|
  consChunk 288 0x800000000000000004636f0d800000000000000001a69ac580000000000000000b3a5d21 <|
  consChunk 288 0x80000000000000000563ab2580000000000000000072b5488000000000000000056f0697 <|
  consChunk 288 0x80000000000000000151b4d780000000000000000278790480000000000000000139f7d1 <|
  consChunk 288 0x80000000000000000eeb0e5d800000000000000000db78aa8000000000000000011c0119 <|
  0x800000000000000231729efb80000000000001298e4e54b6800000000000000001eb4d3a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1561` pass. -/
theorem node1561_first : firstCheck 1561 node1561 = true := by
  cega

/-- The fields `13` to `24` of the node `1561` pass. -/
theorem node1561_second : fieldsCheck 13 12 1561 node1561 = true := by
  cega

/-- The stored value of the node `1562`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1562 : ℕ :=
  consChunk 288 0x8000000000000000192a749e80000000000000008d3916a97fffffffffffffff823e1eb1 <|
  consChunk 288 0x80000000000000001485f1c67fffffffffffffffe3d448a57fffffffffffffffd9051c26 <|
  consChunk 288 0x7ffffffffffffffff446daa780000000000000000b3055127fffffffffffffffefedd8ce <|
  consChunk 288 0x8000000000000000059aa4367ffffffffffffffffa1f132c80000000000000000b413b33 <|
  consChunk 288 0x7ffffffffffffffffb7cf48f7ffffffffffffffffb7fd61e8000000000000000057c29b9 <|
  consChunk 288 0x7ffffffffffffffffec196f28000000000000000052d25338000000000000000001556d9 <|
  consChunk 288 0x7fffffffffffffffff3e1092800000000000000003080b3a7ffffffffffffffffd410325 <|
  consChunk 288 0x7ffffffffffffffffdaf4df87fffffffffffffffff34dcf37ffffffffffffffffcb908ba <|
  consChunk 288 0x800000000000000088090aca800000000000000079fc75c17ffffffffffffffffffb75d9 <|
  consChunk 288 0x8000000000000000513213a5800000000000000061f9edb180000000000000007e82ac8a <|
  consChunk 288 0x8000000000000000067e46d980000000000000003588e236800000000000000045f1abbc <|
  consChunk 288 0x800000000000000015d733f0800000000000000021f164d280000000000000002c96fe4c <|
  consChunk 288 0x8000000000000000003678f280000000000000000fb6a5648000000000000000085fa215 <|
  consChunk 288 0x800000000000000004181a87800000000000000001fce3d280000000000000000b95a8b9 <|
  consChunk 288 0x8000000000000000058963a880000000000000000047fed5800000000000000005ff42d6 <|
  consChunk 288 0x80000000000000000198503a800000000000000002272345800000000000000001828850 <|
  consChunk 288 0x80000000000000000eae19a38000000000000000010a9283800000000000000000d4bb75 <|
  0x800000000000000262e8f4568000000000000127203208d3800000000000000001e75ef7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1562` pass. -/
theorem node1562_first : firstCheck 1562 node1562 = true := by
  cega

/-- The fields `13` to `24` of the node `1562` pass. -/
theorem node1562_second : fieldsCheck 13 12 1562 node1562 = true := by
  cega

/-- The stored value of the node `1563`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1563 : ℕ :=
  consChunk 288 0x800000000000000018d4329180000000000000008b07fd617fffffffffffffff84309f8d <|
  consChunk 288 0x8000000000000000143f406e7fffffffffffffffe43988e87fffffffffffffffd995aee8 <|
  consChunk 288 0x7ffffffffffffffff46bb4c180000000000000000b06a5717ffffffffffffffff023ca96 <|
  consChunk 288 0x80000000000000000588bf097ffffffffffffffffa2f2a5a80000000000000000b1cee61 <|
  consChunk 288 0x7ffffffffffffffffb899f727ffffffffffffffffb928c6a8000000000000000056c7873 <|
  consChunk 288 0x7ffffffffffffffffec248888000000000000000051b1ee88000000000000000001242d2 <|
  consChunk 288 0x7fffffffffffffffff4393cf800000000000000002ff96737ffffffffffffffffd4c8168 <|
  consChunk 288 0x7ffffffffffffffffdb7cecf7fffffffffffffffff3a84bd7ffffffffffffffffcc45558 <|
  consChunk 288 0x80000000000000004e9aee61800000000000000045733aa97ffffffffffffffffff99565 <|
  consChunk 288 0x800000000000000032a1344080000000000000003b53e44080000000000000004a6fe724 <|
  consChunk 288 0x8000000000000000043bcdab8000000000000000235609fd80000000000000002cc02184 <|
  consChunk 288 0x80000000000000000f19728a8000000000000000170544c680000000000000001d8f0d7b <|
  consChunk 288 0x80000000000000000010ccc580000000000000000af9a2d8800000000000000005cd4575 <|
  consChunk 288 0x8000000000000000028b16208000000000000000018ba9b9800000000000000008035a8c <|
  consChunk 288 0x800000000000000003d6ecc5800000000000000000145d0480000000000000000460543a <|
  consChunk 288 0x800000000000000001424bd38000000000000000013a825680000000000000000130df8e <|
  consChunk 288 0x80000000000000000e720bc1800000000000000000cfc43a800000000000000000604b3e <|
  0x80000000000000022371da628000000000000124c3d7eae9800000000000000001e37795

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1563` pass. -/
theorem node1563_first : firstCheck 1563 node1563 = true := by
  cega

/-- The fields `13` to `24` of the node `1563` pass. -/
theorem node1563_second : fieldsCheck 13 12 1563 node1563 = true := by
  cega

/-- The stored value of the node `1564`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1564 : ℕ :=
  consChunk 288 0x8000000000000000189f18e8800000000000000088ffcf547fffffffffffffff85fd67ed <|
  consChunk 288 0x80000000000000001412de907fffffffffffffffe4829a457fffffffffffffffda075655 <|
  consChunk 288 0x7ffffffffffffffff47afafb80000000000000000ae584207ffffffffffffffff042845e <|
  consChunk 288 0x800000000000000005807c487ffffffffffffffffa30064980000000000000000b0bbf62 <|
  consChunk 288 0x7ffffffffffffffffb8b29197ffffffffffffffffba57cec80000000000000000569d8e8 <|
  consChunk 288 0x7ffffffffffffffffebab2228000000000000000050f5c368000000000000000000a3a13 <|
  consChunk 288 0x7fffffffffffffffff4d6d71800000000000000002fec06c7ffffffffffffffffd583fca <|
  consChunk 288 0x7ffffffffffffffffdbe42077fffffffffffffffff448b2c7ffffffffffffffffccb693c <|
  consChunk 288 0x80000000000000001dbd67ee80000000000000001a34a8467ffffffffffffffffff413cd <|
  consChunk 288 0x800000000000000014999e568000000000000000174af53980000000000000001c8c1219 <|
  consChunk 288 0x800000000000000001b3f89080000000000000000f578bdc8000000000000000128e36f4 <|
  consChunk 288 0x800000000000000006992180800000000000000009baf8b980000000000000000c1a4a03 <|
  consChunk 288 0x800000000000000000029277800000000000000004cee037800000000000000002782cb2 <|
  consChunk 288 0x800000000000000001055ddc800000000000000000b133fb8000000000000000037d21fd <|
  consChunk 288 0x800000000000000001b7437f800000000000000000022939800000000000000001eb9ea1 <|
  consChunk 288 0x80000000000000000097d18f80000000000000000076152480000000000000000088ecfc <|
  consChunk 288 0x80000000000000000e36e16a8000000000000000005bca598000000000000000001ee27c <|
  0x80000000000000020dab6bbd800000000000012287767ab2800000000000000001df9707

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1564` pass. -/
theorem node1564_first : firstCheck 1564 node1564 = true := by
  cega

/-- The fields `13` to `24` of the node `1564` pass. -/
theorem node1564_second : fieldsCheck 13 12 1564 node1564 = true := by
  cega

/-- The stored value of the node `1565`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1565 : ℕ :=
  consChunk 288 0x8000000000000000187f9c0980000000000000008714bb937fffffffffffffff87af8f44 <|
  consChunk 288 0x800000000000000013f7a6817fffffffffffffffe4b926de7fffffffffffffffda647798 <|
  consChunk 288 0x7ffffffffffffffff47c4f6180000000000000000aca13367ffffffffffffffff0522372 <|
  consChunk 288 0x8000000000000000057e718c7ffffffffffffffffa27175c80000000000000000b06f533 <|
  consChunk 288 0x7ffffffffffffffffb8588e37ffffffffffffffffbb878398000000000000000056fa68a <|
  consChunk 288 0x7ffffffffffffffffeadd41080000000000000000507b0ba7fffffffffffffffffff116f <|
  consChunk 288 0x7fffffffffffffffff59ffa480000000000000000302d3507ffffffffffffffffd6415ee <|
  consChunk 288 0x7ffffffffffffffffdc3580d7fffffffffffffffff5151107ffffffffffffffffccfbb80 <|
  consChunk 288 0x80000000000000001dfb5bf680000000000000001c245e847fffffffffffffffffec4558 <|
  consChunk 288 0x8000000000000000101ff1e3800000000000000013ce4d1780000000000000001aee8c76 <|
  consChunk 288 0x800000000000000000fda77a80000000000000000a46367b80000000000000000d30d7e7 <|
  consChunk 288 0x8000000000000000036da54a8000000000000000051fc352800000000000000006afe552 <|
  consChunk 288 0x8000000000000000001770748000000000000000025abe5f800000000000000001253601 <|
  consChunk 288 0x800000000000000000cb118d80000000000000000022aee2800000000000000001c89da5 <|
  consChunk 288 0x800000000000000000f10788800000000000000000205d56800000000000000000abb1b3 <|
  consChunk 288 0x80000000000000000026f3188000000000000000007ce2ed80000000000000000015d351 <|
  consChunk 288 0x80000000000000000dfc97608000000000000000000e7e71800000000000000000470f28 <|
  0x800000000000000212bc5a278000000000000120489d9edd800000000000000001dbbd43

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1565` pass. -/
theorem node1565_first : firstCheck 1565 node1565 = true := by
  cega

/-- The fields `13` to `24` of the node `1565` pass. -/
theorem node1565_second : fieldsCheck 13 12 1565 node1565 = true := by
  cega

/-- The stored value of the node `1566`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1566 : ℕ :=
  consChunk 288 0x80000000000000001866061180000000000000008536a8cd7fffffffffffffff89562277 <|
  consChunk 288 0x800000000000000013e125777fffffffffffffffe4ea559a7fffffffffffffffdabb3cf5 <|
  consChunk 288 0x7ffffffffffffffff47a121580000000000000000ab06a867ffffffffffffffff05db331 <|
  consChunk 288 0x8000000000000000057dfc9b7ffffffffffffffffa1bc27980000000000000000b056941 <|
  consChunk 288 0x7ffffffffffffffffb7e23ad7ffffffffffffffffbcb3e7a800000000000000005778f4f <|
  consChunk 288 0x7ffffffffffffffffe9fc2968000000000000000050127927ffffffffffffffffff3437d <|
  consChunk 288 0x7fffffffffffffffff671a11800000000000000003081e837ffffffffffffffffd6fcdf1 <|
  consChunk 288 0x7ffffffffffffffffdc8026c7fffffffffffffffff5ea3157ffffffffffffffffcd34b06 <|
  consChunk 288 0x80000000000000004f8b560080000000000000004a0ca0707fffffffffffffffffe3f822 <|
  consChunk 288 0x80000000000000002937b2d68000000000000000340f247b800000000000000047510a70 <|
  consChunk 288 0x800000000000000002b0fced80000000000000001893bd498000000000000000215c9c3a <|
  consChunk 288 0x8000000000000000084afcac80000000000000000d1bb8c5800000000000000011dffea1 <|
  consChunk 288 0x8000000000000000003e53d2800000000000000005b303d5800000000000000002f21493 <|
  consChunk 288 0x8000000000000000020fee36800000000000000000568f4d8000000000000000045962e8 <|
  consChunk 288 0x8000000000000000022e7fc7800000000000000000564e89800000000000000001aca8b3 <|
  consChunk 288 0x8000000000000000004e30678000000000000000014b0e718000000000000000003708da <|
  consChunk 288 0x80000000000000000dc32a7380000000000000000027c216800000000000000000b8c0c0 <|
  0x80000000000000021224604e800000000000011dff064a30800000000000000001d7ea3c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1566` pass. -/
theorem node1566_first : firstCheck 1566 node1566 = true := by
  cega

/-- The fields `13` to `24` of the node `1566` pass. -/
theorem node1566_second : fieldsCheck 13 12 1566 node1566 = true := by
  cega

/-- The stored value of the node `1567`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1567 : ℕ :=
  consChunk 288 0x80000000000000001841ed3980000000000000008354bc5b7fffffffffffffff8b00d797 <|
  consChunk 288 0x800000000000000013c259dc7fffffffffffffffe523e4697fffffffffffffffdb1a7743 <|
  consChunk 288 0x7ffffffffffffffff47f17b980000000000000000a9473d17ffffffffffffffff070bdd6 <|
  consChunk 288 0x8000000000000000057a48d97ffffffffffffffffa15bf9780000000000000000afd8be1 <|
  consChunk 288 0x7ffffffffffffffffb7a9b507ffffffffffffffffbdd8db28000000000000000057af88c <|
  consChunk 288 0x7ffffffffffffffffe94bf89800000000000000004f8aa267fffffffffffffffffe96498 <|
  consChunk 288 0x7fffffffffffffffff7275818000000000000000030ac6f87ffffffffffffffffd7b3066 <|
  consChunk 288 0x7ffffffffffffffffdcd3e8b7fffffffffffffffff6a361d7ffffffffffffffffcd82de0 <|
  consChunk 288 0x800000000000000089fe3fad80000000000000007e7bb0a87fffffffffffffffffdd0e28 <|
  consChunk 288 0x80000000000000004b7c274b80000000000000005dc53d2480000000000000007d81e851 <|
  consChunk 288 0x80000000000000000569333f80000000000000002eaef09680000000000000003eb06970 <|
  consChunk 288 0x80000000000000001141778680000000000000001b31c7f580000000000000002489014f <|
  consChunk 288 0x800000000000000000576eb080000000000000000c22d5ae8000000000000000066825f1 <|
  consChunk 288 0x800000000000000003cb8cb480000000000000000122bdb58000000000000000091bb077 <|
  consChunk 288 0x8000000000000000046f85d380000000000000000077e2f28000000000000000041e1db8 <|
  consChunk 288 0x800000000000000000ee45cf800000000000000002386c7b800000000000000000d18dbc <|
  consChunk 288 0x80000000000000000d8a978180000000000000000092d1ab8000000000000000011757ce <|
  0x80000000000000021c82169f800000000000011ba9558959800000000000000001d41de5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1567` pass. -/
theorem node1567_first : firstCheck 1567 node1567 = true := by
  cega

/-- The fields `13` to `24` of the node `1567` pass. -/
theorem node1567_second : fieldsCheck 13 12 1567 node1567 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

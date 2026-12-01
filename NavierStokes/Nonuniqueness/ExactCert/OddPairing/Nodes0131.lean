/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0119
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1048` to `1055` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1048` to `1055`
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

* `node1048` to `node1055`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1048_first`, `_second` to `node1055_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1048`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1048 : ℕ :=
  consChunk 288 0x80000000000007c2f203b1ff8000000000001e0194dfda377fffffffffffdf62d617d963 <|
  consChunk 288 0x80000000000003a4f26180017ffffffffffff809ab80909f7ffffffffffff861b9d8bc5d <|
  consChunk 288 0x7ffffffffffffdf1ae7ebe58800000000000019a273fbd957ffffffffffffaddb2100372 <|
  consChunk 288 0x800000000000010ad4d38a467fffffffffffff5242fb60be8000000000000385c5fdab0a <|
  consChunk 288 0x7fffffffffffffb5097ff55f7ffffffffffffef62f7452c3800000000000024b3b1a2040 <|
  consChunk 288 0x7fffffffffffff073417a6ae800000000000017283c9410b800000000000003aea97193f <|
  consChunk 288 0x7fffffffffffffe33812149a800000000000002ca5bdc5827fffffffffffff46d33ad5a9 <|
  consChunk 288 0x7fffffffffffffb692ea6e598000000000000001f28044fb7ffffffffffffee85769bc07 <|
  consChunk 288 0x800000000016be07a75ba0e1800000000024e0a2da0a79d1800000000000002aeee84390 <|
  consChunk 288 0x8000000000059a19a91338b1800000000007065b225b1348800000000009e28a7f0fbc86 <|
  consChunk 288 0x800000000004889feb5beefc800000000005b7679a9f330280000000000492940bdaf4ac <|
  consChunk 288 0x800000000001d55511108e188000000000023a2f618d6b01800000000001c9df9c8c5028 <|
  consChunk 288 0x800000000000162762d539dd8000000000044aba69a09956800000000002bf937cfdcf9e <|
  consChunk 288 0x8000000000002afbb5ff7f77800000000001108de19c4a6380000000000244088fda936b <|
  consChunk 288 0x8000000000017158fdb263bf80000000000013776aabbf51800000000002880b6b5fe05f <|
  consChunk 288 0x8000000000015969513dd9e98000000000007e5d5d50c10f8000000000008093caacda02 <|
  consChunk 288 0x80000000000003632c19fa82800000000001eb2b66b0bad98000000000005ed6d7d7bb3b <|
  0x8000000000005b5d7552a4db800000000000d0bd1b09714d80000000000000018e599da0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1048` pass. -/
theorem node1048_first : firstCheck 1048 node1048 = true := by
  cega

/-- The fields `13` to `24` of the node `1048` pass. -/
theorem node1048_second : fieldsCheck 13 12 1048 node1048 = true := by
  cega

/-- The stored value of the node `1049`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1049 : ℕ :=
  consChunk 288 0x800000000000077eafadebb38000000000001cf8e12350cc7fffffffffffe07fb8bac47d <|
  consChunk 288 0x80000000000003847a05c36d7ffffffffffff84fa12d32617ffffffffffff8a4a6655f6d <|
  consChunk 288 0x7ffffffffffffe049d2b9cd5800000000000018b202c2ced7ffffffffffffb09f4881f93 <|
  consChunk 288 0x8000000000000103e7e04b697fffffffffffff5b0b9ffe6180000000000003685273258c <|
  consChunk 288 0x7fffffffffffffbaa02a48487ffffffffffffefeb973385180000000000002387fe60518 <|
  consChunk 288 0x7fffffffffffff0e84d1927e8000000000000167d5e800ed8000000000000037cbd42b4d <|
  consChunk 288 0x7fffffffffffffe5f236bd5480000000000000283fa535c27fffffffffffff4cbd841647 <|
  consChunk 288 0x7fffffffffffffbb46f9897780000000000000014930d9ff7ffffffffffffeefaabdca15 <|
  consChunk 288 0x800000000015f5785e53bf26800000000023b22e898f3403800000000000002a6346a348 <|
  consChunk 288 0x80000000000565f088a256bd800000000006c2fab05e0ef8800000000009864cadcb592c <|
  consChunk 288 0x80000000000465a5acd17b9a80000000000588da93c95e2680000000000469ed87624b77 <|
  consChunk 288 0x800000000001d03e2bbf52678000000000022d3becb9d909800000000001bcb2ce86c048 <|
  consChunk 288 0x80000000000014ff6e89f7658000000000042bf4ab430a818000000000029e041494eb0d <|
  consChunk 288 0x8000000000002c22a2a8412f80000000000102a43adb49b28000000000023f13d4388bf1 <|
  consChunk 288 0x8000000000017120288600ab80000000000012f8e24bc2b1800000000002772621bba7b0 <|
  consChunk 288 0x800000000001475c4c7c730b8000000000007fd4f975b4ca800000000000792a5c2e17e0 <|
  consChunk 288 0x800000000000034561d77235800000000001d86c80ee292c8000000000006062dd9c24b8 <|
  0x8000000000005b7bceb0b4f1800000000000cc86b469a35a80000000000000018e53c6da

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1049` pass. -/
theorem node1049_first : firstCheck 1049 node1049 = true := by
  cega

/-- The fields `13` to `24` of the node `1049` pass. -/
theorem node1049_second : fieldsCheck 13 12 1049 node1049 = true := by
  cega

/-- The stored value of the node `1050`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1050 : ℕ :=
  consChunk 288 0x800000000000073d255a69bb8000000000001bfad38429a77fffffffffffe19145725631 <|
  consChunk 288 0x80000000000003655318d9d27ffffffffffff892ccde7dea7ffffffffffff8e4e4fd9560 <|
  consChunk 288 0x7ffffffffffffe16c0ef9181800000000000017cbf56d9b67ffffffffffffb347e15be43 <|
  consChunk 288 0x80000000000000fd2fa968387fffffffffffff635e716665800000000000034bfa7dc70d <|
  consChunk 288 0x7fffffffffffffbfdead73c77fffffffffffff06f0aef997800000000000022670d7ea7b <|
  consChunk 288 0x7fffffffffffff159d460197800000000000015d833cb31f8000000000000034d36cc9fd <|
  consChunk 288 0x7fffffffffffffe8817ba366800000000000002424bb37f67fffffffffffff52705e7eb9 <|
  consChunk 288 0x7fffffffffffffbfb46ec76a8000000000000000a8374a187ffffffffffffef6ca8f9f60 <|
  consChunk 288 0x8000000000153481217c9b558000000000228eef40bd68278000000000000029d4663b58 <|
  consChunk 288 0x80000000000534059e12993d800000000006825c229492248000000000092e0179ab0f9d <|
  consChunk 288 0x80000000000443bfbabccb738000000000055bff4e7ed74580000000000442caa3db9548 <|
  consChunk 288 0x800000000001cb0175bb51e2800000000002208f1aa2c3e5800000000001afe1079235b4 <|
  consChunk 288 0x80000000000013e955130e538000000000040e00971bfe888000000000027e312feb58fd <|
  consChunk 288 0x8000000000002d401fef2b0c800000000000f5728dc7bdf280000000000239d15c8c8ac4 <|
  consChunk 288 0x800000000001708a4e42c1628000000000001280c30a53c98000000000026695270d02a5 <|
  consChunk 288 0x800000000001363ea668e978800000000000811f06d9b1b9800000000000724bf9ba0b09 <|
  consChunk 288 0x8000000000000328c9708485800000000001c66b76f2fd5c80000000000061c7dd4a8d2e <|
  0x8000000000005b9972b67e48800000000000c86ca7482c4d80000000000000018e4e7b14

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1050` pass. -/
theorem node1050_first : firstCheck 1050 node1050 = true := by
  cega

/-- The fields `13` to `24` of the node `1050` pass. -/
theorem node1050_second : fieldsCheck 13 12 1050 node1050 = true := by
  cega

/-- The stored value of the node `1051`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1051 : ℕ :=
  consChunk 288 0x80000000000006fe357e1f608000000000001b06f04aeb4e7fffffffffffe297fe3bffee <|
  consChunk 288 0x80000000000003476f8b75b17ffffffffffff8d34d7d69567ffffffffffff92293742954 <|
  consChunk 288 0x7ffffffffffffe28220a185a800000000000016efd2493837ffffffffffffb5d61262d89 <|
  consChunk 288 0x80000000000000f6ab027c087fffffffffffff6b40e0f77e8000000000000330b2d87c75 <|
  consChunk 288 0x7fffffffffffffc4c98c2f377fffffffffffff0ed8cca0548000000000000215078c1a78 <|
  consChunk 288 0x7fffffffffffff1c7eb80a8b800000000000015388982d868000000000000031ff1f113d <|
  consChunk 288 0x7fffffffffffffeae8ad0fdd800000000000002050c8142e7fffffffffffff57ee183803 <|
  consChunk 288 0x7fffffffffffffc3df506cb980000000000000000f8649f57ffffffffffffefdb8073188 <|
  consChunk 288 0x8000000000147af36920ff1f8000000000217643f42def3c80000000000000294292a5ed <|
  consChunk 288 0x800000000005042f1de8a6ff8000000000064470576a7d3b800000000008d9626fa24197 <|
  consChunk 288 0x80000000000422e7a8118f6b80000000000530b7c8ea06448000000000041d268a672d86 <|
  consChunk 288 0x800000000001c5a6bd97522e8000000000021421662b066c800000000001a36dbf690d26 <|
  consChunk 288 0x80000000000012e3f02b1685800000000003f0d44862b40d8000000000026001c3b29307 <|
  consChunk 288 0x8000000000002e52a693ddb0800000000000e8eee0c8fca4800000000002344a63a68b09 <|
  consChunk 288 0x8000000000016f9df32e65ee800000000000120e801c0cf18000000000025656660dbf73 <|
  consChunk 288 0x800000000001260364ebc95f800000000000823c7b8f7f468000000000006bede0da84ce <|
  consChunk 288 0x800000000000030d54deed2b800000000001b520292410158000000000006306ea161e95 <|
  0x8000000000005bb67244d574800000000000c46e16674f0880000000000000018e499afa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1051` pass. -/
theorem node1051_first : firstCheck 1051 node1051 = true := by
  cega

/-- The fields `13` to `24` of the node `1051` pass. -/
theorem node1051_second : fieldsCheck 13 12 1051 node1051 = true := by
  cega

/-- The stored value of the node `1052`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1052 : ℕ :=
  consChunk 288 0x80000000000006c1c40214378000000000001a1cc234e1747fffffffffffe3945e9e0a00 <|
  consChunk 288 0x800000000000032ac205b4ff7ffffffffffff911405be0c27ffffffffffff95dce090379 <|
  consChunk 288 0x7ffffffffffffe38c852c12b8000000000000161d268080d7ffffffffffffb84af2e64c5 <|
  consChunk 288 0x80000000000000f058c03ec27fffffffffffff72b80e05dd800000000000031670d6cbaf <|
  consChunk 288 0x7fffffffffffffc964fd2d927fffffffffffff167545b76980000000000002043df19284 <|
  consChunk 288 0x7fffffffffffff232a665e548000000000000149e2ecf049800000000000002f4ccae4ce <|
  consChunk 288 0x7fffffffffffffed2a6db012800000000000001cbfe13beb7fffffffffffff5d38e71dd5 <|
  consChunk 288 0x7fffffffffffffc7cb63fd5a7fffffffffffffff7f0a72887fffffffffffff047449fc0a <|
  consChunk 288 0x800000000013c8a41083fa0280000000002067900fa8e29c8000000000000028ae0732e2 <|
  consChunk 288 0x800000000004d644c64867fd8000000000060929d49eb142800000000008882b86ad3585 <|
  consChunk 288 0x800000000004031777f8023580000000000506e6b49588fd800000000003f8fd6b8634da <|
  consChunk 288 0x800000000001c035fc641f7d80000000000207eb09d59d0e800000000001975cad7113b8 <|
  consChunk 288 0x80000000000011ee2f7e6c67800000000003d465c8e679a7800000000002435e386fd461 <|
  consChunk 288 0x8000000000002f58bd7bdc0c800000000000dd0fc5dbb7cf8000000000022e8815cf3c45 <|
  consChunk 288 0x8000000000016e619a63791e80000000000011a19bcc9f6f80000000000246678e69c0cc <|
  consChunk 288 0x800000000001169e504f332d800000000000832e4e554fc480000000000066060b0ee651 <|
  consChunk 288 0x80000000000002f2f6d31f35800000000001a482d162a9eb800000000000642132de1427 <|
  0x8000000000005bd2c665ed12800000000000c08a160b25b980000000000000018e453576

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1052` pass. -/
theorem node1052_first : firstCheck 1052 node1052 = true := by
  cega

/-- The fields `13` to `24` of the node `1052` pass. -/
theorem node1052_second : fieldsCheck 13 12 1052 node1052 = true := by
  cega

/-- The stored value of the node `1053`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1053 : ℕ :=
  consChunk 288 0x8000000000000687b5b3dd73800000000000193bd9c3ca3c7fffffffffffe486dc82bceb <|
  consChunk 288 0x800000000000030f3d8978497ffffffffffff94cc1ac14647ffffffffffff996afd563ed <|
  consChunk 288 0x7ffffffffffffe48bb89e4cd8000000000000155383f94787ffffffffffffbaa79030701 <|
  consChunk 288 0x80000000000000ea379688237fffffffffffff79c9024fc280000000000002fd2a228234 <|
  consChunk 288 0x7fffffffffffffcdb51698b47fffffffffffff1dc969157380000000000001f40e1f38f2 <|
  consChunk 288 0x7fffffffffffff29a1a541a780000000000001408f374153800000000000002cba8449ae <|
  consChunk 288 0x7fffffffffffffef492718c180000000000000196e4d0cc77fffffffffffff6252e87549 <|
  consChunk 288 0x7fffffffffffffcb7c35e0f27ffffffffffffffef69bfe1f7fffffffffffff0b008b4ede <|
  consChunk 288 0x8000000000131d61d56a927380000000001f62436a2113fd800000000000002816fa12db <|
  consChunk 288 0x800000000004aa22f60d8bcb800000000005d078605a8e328000000000083a1ff30c3194 <|
  consChunk 288 0x800000000003e448cf9cf9bb800000000004de72479b4e40800000000003d64995750592 <|
  consChunk 288 0x800000000001bab6187ecf09800000000001fbe593ba21108000000000018bb052bf73a4 <|
  consChunk 288 0x800000000000110716a8efb6800000000003b8ac3859d5af800000000002283053675520 <|
  consChunk 288 0x800000000000305123618da4800000000000d1cc552c03488000000000022892acc677b5 <|
  consChunk 288 0x8000000000016cdb532906488000000000001139a3c54ffb80000000000236c6845bd2b2 <|
  consChunk 288 0x8000000000010803e9c1840a80000000000083f58fedfceb800000000000608b36c34ac4 <|
  consChunk 288 0x80000000000002d9a2aa852e800000000001948bfbfc2d018000000000006517f1a059a8 <|
  0x8000000000005bee552dfb14800000000000bcbfca871cfa80000000000000018e414b2f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1053` pass. -/
theorem node1053_first : firstCheck 1053 node1053 = true := by
  cega

/-- The fields `13` to `24` of the node `1053` pass. -/
theorem node1053_second : fieldsCheck 13 12 1053 node1053 = true := by
  cega

/-- The stored value of the node `1054`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1054 : ℕ :=
  consChunk 288 0x800000000000064fefdce43b8000000000001863cc9ffaa87fffffffffffe56fe8e205b7 <|
  consChunk 288 0x80000000000002f4d52c40027ffffffffffff985ecdc48ad7ffffffffffff9cd5323480b <|
  consChunk 288 0x7ffffffffffffe580392b020800000000000014927f9a7707ffffffffffffbcecf1dca09 <|
  consChunk 288 0x80000000000000e446014b957fffffffffffff8078de6b8280000000000002e4d486c4ee <|
  consChunk 288 0x7fffffffffffffd1bdef7d547fffffffffffff24d85b89b780000000000001e47231f4b0 <|
  consChunk 288 0x7fffffffffffff2fe5f0fef380000000000001378a6bf81a800000000000002a469f8231 <|
  consChunk 288 0x7ffffffffffffff146ff41688000000000000016586b6c047fffffffffffff673e207712 <|
  consChunk 288 0x7fffffffffffffcef52078e47ffffffffffffffe75f582277fffffffffffff115e176120 <|
  consChunk 288 0x80000000001278ee85c564e380000000001e65e08e78578980000000000000277da6441d <|
  consChunk 288 0x8000000000047facf2ecd4f08000000000059a45c7feabaf800000000007ef0dbc5c773d <|
  consChunk 288 0x800000000003c6745b3932ef800000000004b7465d601a7d800000000003b50142a384e2 <|
  consChunk 288 0x800000000001b52bea3721b3800000000001f00d2430b5128000000000018068dd7fae52 <|
  consChunk 288 0x800000000000102dbaf4f25e8000000000039da0b5e3aacc8000000000020e6329225dd2 <|
  consChunk 288 0x800000000000313af3544a24800000000000c71c2aa5401b8000000000022270b9410bda <|
  consChunk 288 0x8000000000016b105a5cee5980000000000010d62dde46c78000000000022771be2eccee <|
  consChunk 288 0x800000000000fa2960ec794c8000000000008493813ff0348000000000005b74f033c2a5 <|
  consChunk 288 0x80000000000002c14c66393180000000000185347f2cdb1e80000000000065ec5bde9fc4 <|
  0x8000000000005c092004e716800000000000b90e6490171c80000000000000018e3dd43b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1054` pass. -/
theorem node1054_first : firstCheck 1054 node1054 = true := by
  cega

/-- The fields `13` to `24` of the node `1054` pass. -/
theorem node1054_second : fieldsCheck 13 12 1054 node1054 = true := by
  cega

/-- The stored value of the node `1055`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1055 : ℕ :=
  consChunk 288 0x800000000000061a5810d53c8000000000001794351d21b17fffffffffffe64ff02a1d82 <|
  consChunk 288 0x80000000000002db7bf4b4837ffffffffffff9bcdcc9196b7ffffffffffffa01d1a20288 <|
  consChunk 288 0x7ffffffffffffe66a88c49b7800000000000013d9b0434dd7ffffffffffffbf1c1c4a09f <|
  consChunk 288 0x80000000000000de823d055f7fffffffffffff86ccee6dcc80000000000002cd65d1fae4 <|
  consChunk 288 0x7fffffffffffffd583b15d017fffffffffffff2ba518c06f80000000000001d56439f366 <|
  consChunk 288 0x7fffffffffffff35f8f5091f800000000000012ed1710ff68000000000000027efb44811 <|
  consChunk 288 0x7ffffffffffffff325d571ec80000000000000137aa723cc7fffffffffffff6bfc7a0ace <|
  consChunk 288 0x7fffffffffffffd23951ea127ffffffffffffffdfcb18ee27fffffffffffff178e56f870 <|
  consChunk 288 0x800000000011dafc1dcda0d380000000001d71fffc4256c78000000000000026e2526228 <|
  consChunk 288 0x80000000000456cde542510780000000000566746c989814800000000007a6cf56be5cf8 <|
  consChunk 288 0x800000000003a9918442e3418000000000049155758ba32d80000000000395158a562afb <|
  consChunk 288 0x800000000001af99b5625f1c800000000001e461146b63d780000000000175839c79f7dc <|
  consChunk 288 0x8000000000000f61410fb028800000000003833edb493115800000000001f5e3153b7f4e <|
  consChunk 288 0x8000000000003215bb083b2f800000000000bcf764a189398000000000021c26c09d186f <|
  consChunk 288 0x8000000000016904e4255f2a8000000000001076d5e15ce280000000000218687c844a6f <|
  consChunk 288 0x800000000000ed048909c58a8000000000008509a066535280000000000056bb94ae38d5 <|
  consChunk 288 0x80000000000002a9e8a2331d8000000000017675738ef27d800000000000669f96c2189f <|
  0x8000000000005c232498d3b8800000000000b57517cc68d280000000000000018e3ad32a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1055` pass. -/
theorem node1055_first : firstCheck 1055 node1055 = true := by
  cega

/-- The fields `13` to `24` of the node `1055` pass. -/
theorem node1055_second : fieldsCheck 13 12 1055 node1055 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

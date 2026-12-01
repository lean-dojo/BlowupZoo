/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0542
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4432` to `4439` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4432` to `4439`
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

* `node4432` to `node4439`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4432_first`, `_second` to `node4439_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4432`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4432 : ℕ :=
  consChunk 288 0x800000000000043275b8a3c0800000000000054a7ed9a4537ffffffffffffa5237d33741 <|
  consChunk 288 0x80000000000001ff075e97727ffffffffffffd9c0b03a7cb7ffffffffffffcf90040d572 <|
  consChunk 288 0x7ffffffffffffed1fd70f4e08000000000000080d5da814f7ffffffffffffe7c63921261 <|
  consChunk 288 0x8000000000000059ccda333f7fffffffffffff59630af35a80000000000000dd5a8aff55 <|
  consChunk 288 0x7fffffffffffff850e04f6bc7fffffffffffffa2c819faa680000000000000881f224ff5 <|
  consChunk 288 0x7fffffffffffffd579e2df618000000000000068b3e6778f8000000000000008e8823660 <|
  consChunk 288 0x7fffffffffffffea26ab1af8800000000000003f8c4a29917fffffffffffffbb19cc1b3d <|
  consChunk 288 0x7fffffffffffffcaa79a95147ffffffffffffff43ab72c497fffffffffffffbb1675f10a <|
  consChunk 288 0x80000005310484e487fc6c1d80000006148c98223d3ccad88000000000000003195560a5 <|
  consChunk 288 0x80000000d420ec20d440879b8000000182415810edb4fffe8000000327a50cc70506fe25 <|
  consChunk 288 0x80000000097ce4a262a524728000000053b03fce622b1c08800000008972bb9bef05c310 <|
  consChunk 288 0x800000001183e74b1fc0eb1180000000224321cb23576177800000003aed81c566042b62 <|
  consChunk 288 0x8000000006325f690f61dfcc800000000988a12cdd0060ad8000000004aea068419eaf53 <|
  consChunk 288 0x8000000005a04e7e148186df80000000003829ac6e6a14d78000000007c7204b2fb3e743 <|
  consChunk 288 0x8000000002ee0874187e47a280000000023e253c8330ff9f80000000015928b1aebb34f2 <|
  consChunk 288 0x8000000000384e44c4f385748000000003b9696287e8781480000000003f64b8d17a284a <|
  consChunk 288 0x80000000000000005bd08a2f8000000000261aad43b28bbd8000000002321798026f7c8a <|
  0x800000000009a68fc9a4cd44800000000009a72490e075f98000000000000000034a4792

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4432` pass. -/
theorem node4432_first : firstCheck 4432 node4432 = true := by
  cega

/-- The fields `13` to `24` of the node `4432` pass. -/
theorem node4432_second : fieldsCheck 13 12 4432 node4432 = true := by
  cega

/-- The stored value of the node `4433`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4433 : ℕ :=
  consChunk 288 0x800000000000042eab3722bf80000000000005484005a2307ffffffffffffa52788ae3d6 <|
  consChunk 288 0x80000000000001fdd21b4d107ffffffffffffd9e12095e4f7ffffffffffffcfc444f35ea <|
  consChunk 288 0x7ffffffffffffed34e5dcd7380000000000000806c08abb37ffffffffffffe7d87ce6d64 <|
  consChunk 288 0x8000000000000059977667d47fffffffffffff59d435f03f80000000000000dc4fa92661 <|
  consChunk 288 0x7fffffffffffff8562ea8fec7fffffffffffffa32b393f108000000000000088024cb821 <|
  consChunk 288 0x7fffffffffffffd5e0f543dc8000000000000068466f7d048000000000000008cabb5cb8 <|
  consChunk 288 0x7fffffffffffffea18babb44800000000000003f19eedd667fffffffffffffbb2bc9476f <|
  consChunk 288 0x7fffffffffffffcab987d2b77ffffffffffffff472c1916c7fffffffffffffbb50b21a1b <|
  consChunk 288 0x800000052b31379c25f2099c800000060f129ee20452c68b8000000000000002ca981606 <|
  consChunk 288 0x80000000d2f55b9e93e7b379800000018016638c3891e3c580000003235d052769a797ec <|
  consChunk 288 0x800000000971f28c647cd5ac800000005351fb8dbdc41dbe8000000088c6235b0310f257 <|
  consChunk 288 0x800000001166a02062dec1bd8000000022116977dff30aef800000003aa7f90527a89013 <|
  consChunk 288 0x8000000006294b250e203a8480000000097c52aa3de49e3a8000000004a6b1573c7ef7fc <|
  consChunk 288 0x800000000598eaa376c04eab800000000037c7b5c932a6618000000007bd8cd9e1960f0e <|
  consChunk 288 0x8000000002ebb60fe8f0ce2380000000023c6d1f38123803800000000158380abbb4e44b <|
  consChunk 288 0x800000000038991c7e6c8c748000000003b5f8ef8b48789f80000000003fe0d6eb725c1e <|
  consChunk 288 0x80000000000000005d3ee8898000000000260deca2d243bc80000000022d2d64fc08adfb <|
  0x800000000009ac08b2280caf800000000009ac98ce525efd80000000000000000355a952

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4433` pass. -/
theorem node4433_first : firstCheck 4433 node4433 = true := by
  cega

/-- The fields `13` to `24` of the node `4433` pass. -/
theorem node4433_second : fieldsCheck 13 12 4433 node4433 = true := by
  cega

/-- The stored value of the node `4434`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4434 : ℕ :=
  consChunk 288 0x800000000000042aa944ca4d8000000000000545bda4f4737ffffffffffffa52fbd06f0a <|
  consChunk 288 0x80000000000001fc88cb0b2e7ffffffffffffda030713a487ffffffffffffcffabe48164 <|
  consChunk 288 0x7ffffffffffffed4aff6925d800000000000007ffb85b9b47ffffffffffffe7ebf2874e2 <|
  consChunk 288 0x80000000000000595fc47b787fffffffffffff5a4a42819e80000000000000db3afd61f3 <|
  consChunk 288 0x7fffffffffffff85bef2314b7fffffffffffffa393019f338000000000000087e0711ab5 <|
  consChunk 288 0x7fffffffffffffd64ca6bd848000000000000067d35ad2248000000000000008ae9d8780 <|
  consChunk 288 0x7fffffffffffffea0de27a63800000000000003ea4c8f5317fffffffffffffbb404406cf <|
  consChunk 288 0x7fffffffffffffcaccfe48567ffffffffffffff4ae8c11117fffffffffffffbb8ca13214 <|
  consChunk 288 0x80000005255d75d05b430033800000060993cd4dd4cbc6a280000000000000027aeb74fe <|
  consChunk 288 0x80000000d1cbb4ccc2259aa5800000017def2d9b7deb6020800000031f193b3509c85b1f <|
  consChunk 288 0x80000000096703a4ef0b41b78000000052f3eca63a567f1e80000000881a453ad36d5f91 <|
  consChunk 288 0x8000000011498743980afb768000000021dfc7ef23eac762800000003a6284ff1a12dbf6 <|
  consChunk 288 0x800000000620418fb2b7a82880000000097020fd6356c89080000000049ed7ca92c42637 <|
  consChunk 288 0x80000000059196ff1879d275800000000037662c0a67b6e98000000007b4010dc413d312 <|
  consChunk 288 0x8000000002e95e97d85e8bab80000000023ab9328828bba88000000001574cdb6769015f <|
  consChunk 288 0x800000000038e2f7c74573f78000000003b273fb7ee406c58000000000405aaba2b05642 <|
  consChunk 288 0x80000000000000005eb52834800000000026010febf56fdf80000000022846abcf8f0123 <|
  0x800000000009b16a1cd41584800000000009b1f57bdcf89e800000000000000003612101

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4434` pass. -/
theorem node4434_first : firstCheck 4434 node4434 = true := by
  cega

/-- The fields `13` to `24` of the node `4434` pass. -/
theorem node4434_second : fieldsCheck 13 12 4434 node4434 = true := by
  cega

/-- The stored value of the node `4435`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4435 : ℕ :=
  consChunk 288 0x8000000000000426701f6eb28000000000000542f7bf57937ffffffffffffa53c1bba6fd <|
  consChunk 288 0x80000000000001fb2b8f7e127ffffffffffffda265f3fdcc7ffffffffffffd0336a8a4f9 <|
  consChunk 288 0x7ffffffffffffed6220e0349800000000000007f845aaa5d7ffffffffffffe80098d27cb <|
  consChunk 288 0x800000000000005925d2fffc7fffffffffffff5ac508bc2480000000000000da1cc7f5e3 <|
  consChunk 288 0x7fffffffffffff86222391b47fffffffffffffa3ff6acf018000000000000087b98c057d <|
  consChunk 288 0x7fffffffffffffd6bcde6b2f80000000000000675ab428f680000000000000089431686a <|
  consChunk 288 0x7fffffffffffffea0642d8d9800000000000003e2d0b1e7e7fffffffffffffbb57432bc5 <|
  consChunk 288 0x7fffffffffffffcae208e9b57ffffffffffffff4ee18d68d7fffffffffffffbbca2b8b9e <|
  consChunk 288 0x800000051f89df3defe3bc0a800000060410ba165bce987280000000000000022a727635 <|
  consChunk 288 0x80000000d0a41a93f4808b3a800000017bcbf4734665637d800000031ada27dacd3e3f8a <|
  consChunk 288 0x80000000095c1a695933b2ab800000005296273a51c7776880000000876f3aab56c4e172 <|
  consChunk 288 0x80000000112ca36647de53e18000000021ae49a1ceca2008800000003a1d377b1818d7ba <|
  consChunk 288 0x80000000061742e2f607628c8000000009640e4a2125203d80000000049715720b0ba851 <|
  consChunk 288 0x80000000058a550a51d2812280000000003705127b2c2e0e8000000007aa7f56236713c8 <|
  consChunk 288 0x8000000002e7025b3aa7e44e8000000002390980c23d40508000000001566826fe72ca58 <|
  consChunk 288 0x8000000000392bf66f9ddaf48000000003aedbf94447407d800000000040d2218f473e68 <|
  consChunk 288 0x800000000000000060336ecf800000000025f3b580e8594b80000000022364826eb6afda <|
  0x800000000009b6b3ed39ec02800000000009b73a7ce17d4e8000000000000000036caebe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4435` pass. -/
theorem node4435_first : firstCheck 4435 node4435 = true := by
  cega

/-- The fields `13` to `24` of the node `4435` pass. -/
theorem node4435_second : fieldsCheck 13 12 4435 node4435 = true := by
  cega

/-- The stored value of the node `4436`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4436 : ℕ :=
  consChunk 288 0x80000000000004220027c6bc800000000000053fee81e76d7ffffffffffffa54ca40b155 <|
  consChunk 288 0x80000000000001f9ba9e9c217ffffffffffffda4b232ab9a7ffffffffffffd06e426d430 <|
  consChunk 288 0x7ffffffffffffed7a467b7d1800000000000007f0696624d7ffffffffffffe8166d8963e <|
  consChunk 288 0x8000000000000058e9b4c6a47fffffffffffff5b4458ea7680000000000000d8f554ee71 <|
  consChunk 288 0x7fffffffffffff868c7ff28c7fffffffffffffa4706975d580000000000000878d9fed7b <|
  consChunk 288 0x7fffffffffffffd7317efe928000000000000066dc8d607d80000000000000087b7f0be6 <|
  consChunk 288 0x7fffffffffffffea01fb410d800000000000003db2ed1b227fffffffffffffbb70ca5533 <|
  consChunk 288 0x7fffffffffffffcaf8b00fc47ffffffffffffff53168064e7fffffffffffffbc0935e0e8 <|
  consChunk 288 0x8000000519b727c4a12d028f80000005fe8a0db12116daa88000000000000001d9517a4b <|
  consChunk 288 0x80000000cf7eb7a05c10bd438000000179ad0238269490398000000316a0562430f80b15 <|
  consChunk 288 0x80000000095139be529fc253800000005238c2d45fe8073a8000000086c5224e729f1028 <|
  consChunk 288 0x80000000110ffc1aa9a36cba80000000217cfcd12c60fc758000000039d824f487008bdf <|
  consChunk 288 0x80000000060e4f6f40b4a1138000000009581d28921011c080000000048f6c4064ff9c18 <|
  consChunk 288 0x8000000005832688833973e6800000000036a467e5d20ec28000000007a10a92f4b8b1c0 <|
  consChunk 288 0x8000000002e4a1eb4be9ce1d8000000002375e2623cdf73b8000000001558b05a5c90d7b <|
  consChunk 288 0x8000000000397430c605b73a8000000003ab3297398c33258000000000414727dfaefd67 <|
  consChunk 288 0x800000000000000061b9e2a2800000000025e57071f1c6d680000000021e8804199c9163 <|
  0x800000000009bbe608d0ad6d800000000009bc67b6a6c1de8000000000000000037852ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4436` pass. -/
theorem node4436_first : firstCheck 4436 node4436 = true := by
  cega

/-- The fields `13` to `24` of the node `4436` pass. -/
theorem node4436_second : fieldsCheck 13 12 4436 node4436 = true := by
  cega

/-- The stored value of the node `4437`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4437 : ℕ :=
  consChunk 288 0x800000000000041d59c81463800000000000053ca2243c557ffffffffffffa561549ab5e <|
  consChunk 288 0x80000000000001f836319cf07ffffffffffffda714c98b357ffffffffffffd0ab3e32f26 <|
  consChunk 288 0x7ffffffffffffed936c4d021800000000000007e8248b9567ffffffffffffe82d6e4263a <|
  consChunk 288 0x8000000000000058ab7bda117fffffffffffff5bc803dd8480000000000000d7c4f16f47 <|
  consChunk 288 0x7fffffffffffff86fe0815307fffffffffffffa4e5f07eca80000000000000875cae5c45 <|
  consChunk 288 0x7fffffffffffffd7aa6a6432800000000000006658fa42908000000000000008648f365e <|
  consChunk 288 0x7fffffffffffffea01290532800000000000003d36a780177fffffffffffffbb8cdb78bc <|
  consChunk 288 0x7fffffffffffffcb10fbec6c7ffffffffffffff578768bbf7fffffffffffffbc49a4cc6d <|
  consChunk 288 0x8000000513e5f79a0d62b6f880000005f9006351518a435e800000000000000187af2e2b <|
  consChunk 288 0x80000000ce5bb4f0bf8dd9f68000000177929dfcdb30ce9f80000003126c4a24fd3d699b <|
  consChunk 288 0x800000000946645fa28788128000000051dbd5bb0d4270c580000000861c194d4dc575a2 <|
  consChunk 288 0x8000000010f39853e6cc9b6f80000000214beecccb82bdf680000000399360a53e9e30d4 <|
  consChunk 288 0x8000000006056795ff19571480000000094c4fd96acade96800000000487ddf7084a2af1 <|
  consChunk 288 0x80000000057c0d35f61a6627800000000036442f4d445478800000000797a57b3453bee1 <|
  consChunk 288 0x8000000002e23dc9de9c1b13800000000235b7499d25411c800000000154b66dd7ebbf85 <|
  consChunk 288 0x800000000039bbc129ac7b338000000003a7798232787259800000000041b9b69102dad3 <|
  consChunk 288 0x80000000000000006348aa9a800000000025d5d2e5cd38ac800000000219b23804611597 <|
  0x800000000009c100579c470c800000000009c17d10ffeaee800000000000000003840cee

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4437` pass. -/
theorem node4437_first : firstCheck 4437 node4437 = true := by
  cega

/-- The fields `13` to `24` of the node `4437` pass. -/
theorem node4437_second : fieldsCheck 13 12 4437 node4437 = true := by
  cega

/-- The stored value of the node `4438`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4438 : ℕ :=
  consChunk 288 0x80000000000004187d5952bf800000000000053912cbcc707ffffffffffffa57a2d20581 <|
  consChunk 288 0x80000000000001f69e7363137ffffffffffffda98d63f7237ffffffffffffd0ea5718195 <|
  consChunk 288 0x7ffffffffffffedad8f0c9a3800000000000007df77d719c7ffffffffffffe84599528f3 <|
  consChunk 288 0x80000000000000586b348bf77fffffffffffff5c4fe32d4080000000000000d68be0ff28 <|
  consChunk 288 0x7fffffffffffff8776c223b77fffffffffffffa55ff2c128800000000000008726b136df <|
  consChunk 288 0x7fffffffffffffd8278531cc8000000000000065d00c131780000000000000084f6c71b5 <|
  consChunk 288 0x7fffffffffffffea03e6b3b9800000000000003cb86f78a67fffffffffffffbbab78cdd3 <|
  consChunk 288 0x7fffffffffffffcb2af747ab7ffffffffffffff5c33d33907fffffffffffffbc8b607b4a <|
  consChunk 288 0x800000050e16ce43bcccd4bb80000005f3742cfe124e7c6f800000000000000135b5314e <|
  consChunk 288 0x80000000cd3b30de21c68ce780000001757cfd8d2410d421800000030e3e69953e9a938d <|
  consChunk 288 0x80000000093b9c59d0b8121280000000517f7095ded8116e8000000085743512a88bd6fb <|
  consChunk 288 0x8000000010d77d0c6ce76fa280000000211b296b1cba765580000000394ef8dba9f0e525 <|
  consChunk 288 0x8000000005fc8bc056f2ae53800000000940a79123f5b3cb8000000004806bbdaed7cda8 <|
  consChunk 288 0x8000000005750a782aa0294a800000000035e477480532be80000000078e5210b5b8f607 <|
  consChunk 288 0x8000000002dfd61c0ce41e5780000000023415136d8f392c800000000153eb01f8540006 <|
  consChunk 288 0x80000000003a02ccc7e68f8d8000000003a3b22bac42ff8280000000004229d238148012 <|
  consChunk 288 0x800000000000000064dfee4b800000000025c4779c552000800000000214e3f96cd57826 <|
  0x800000000009c602c58e6878800000000009c67a77ad5da98000000000000000038fdda5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4438` pass. -/
theorem node4438_first : firstCheck 4438 node4438 = true := by
  cega

/-- The fields `13` to `24` of the node `4438` pass. -/
theorem node4438_second : fieldsCheck 13 12 4438 node4438 = true := by
  cega

/-- The stored value of the node `4439`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4439 : ℕ :=
  consChunk 288 0x80000000000004136b0cd39680000000000005354073e0ef7ffffffffffffa5972fd9232 <|
  consChunk 288 0x80000000000001f4f3723bac7ffffffffffffdac1bcc964a7ffffffffffffd12b8881667 <|
  consChunk 288 0x7ffffffffffffedc8acba0d2800000000000007d663835a07ffffffffffffe85eee88654 <|
  consChunk 288 0x800000000000005828e1af197fffffffffffff5cdbdf973780000000000000d54a552d5f <|
  consChunk 288 0x7fffffffffffff87f6be3a9d7fffffffffffffa5de64a49d8000000000000086eb959d37 <|
  consChunk 288 0x7fffffffffffffd8a8b91787800000000000006541cdecb380000000000000083c238c4c <|
  consChunk 288 0x7fffffffffffffea0a4be656800000000000003c38737a037fffffffffffffbbcca6ae3a <|
  consChunk 288 0x7fffffffffffffcb46b1e9d37ffffffffffffff611b045387fffffffffffffbcce57cc13 <|
  consChunk 288 0x800000050849eea47d67f41a80000005ede5a0d719bdede78000000000000000e39053e4 <|
  consChunk 288 0x80000000cc1d388c6b6905a580000001736c3b178df372cf800000030a16eb321dd22b70 <|
  consChunk 288 0x800000000930e2aaed512e1d8000000051239b5445cf89aa8000000084cd7ec6258f1f62 <|
  consChunk 288 0x8000000010bbac5cb75d5aa28000000020eab148fe5c60f680000000390af467e8e42762 <|
  consChunk 288 0x8000000005f3bc540ede78628000000009352400d9f887e880000000047915dc63c8a0bb <|
  consChunk 288 0x80000000056e1f20c1a1d466800000000035855e719864bd800000000785113f775a9fc1 <|
  consChunk 288 0x8000000002dd6a723d36dabd80000000023277a3a3cb686980000000015328ed0e979d37 <|
  consChunk 288 0x80000000003a4989630ea8d680000000039fdd9fb3ab73d7800000000042978e7614d086 <|
  consChunk 288 0x8000000000000000667fd5ed800000000025b1089043023a8000000002101de64e40f0b0 <|
  0x800000000009caed3f6c3cb4800000000009cb5fd74277198000000000000000039bc4f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4439` pass. -/
theorem node4439_first : firstCheck 4439 node4439 = true := by
  cega

/-- The fields `13` to `24` of the node `4439` pass. -/
theorem node4439_second : fieldsCheck 13 12 4439 node4439 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

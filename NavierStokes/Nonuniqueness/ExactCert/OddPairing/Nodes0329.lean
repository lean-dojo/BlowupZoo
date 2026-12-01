/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0317
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2632` to `2639` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2632` to `2639`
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

* `node2632` to `node2639`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2632_first`, `_second` to `node2639_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2632`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2632 : ℕ :=
  consChunk 288 0x7fffffffffffffdbc7e4aa127fffffffffffffbcc9d1e2898000000000000016513bff18 <|
  consChunk 288 0x7fffffffffffffec31cce68b8000000000000014cfd801f1800000000000001eadf07450 <|
  consChunk 288 0x800000000000000bdb301b247ffffffffffffff92caf53ef800000000000000c0a167b9f <|
  consChunk 288 0x7ffffffffffffffce7384583800000000000000728dcbe887ffffffffffffff842a45b95 <|
  consChunk 288 0x8000000000000004ee05a5748000000000000003648ea4e77ffffffffffffffbdc51d94a <|
  consChunk 288 0x80000000000000013b6664f27ffffffffffffffc88c6ecfe7fffffffffffffff76a60a19 <|
  consChunk 288 0x8000000000000000bea40dfa7ffffffffffffffd13edab50800000000000000272f7f188 <|
  consChunk 288 0x80000000000000022184e0f180000000000000005a44b73880000000000000026c4e166d <|
  consChunk 288 0x800000000076e8d942c141508000000000c4ca599e4ada9d7ffffffffffffffff951bd47 <|
  consChunk 288 0x80000000000b60e06e3c1b6e800000000016f30b86288bd7800000000020c31d183c0d90 <|
  consChunk 288 0x80000000000131ebeaead445800000000003dd78284319f1800000000009577f3bc75098 <|
  consChunk 288 0x8000000000013427d6f125eb80000000000197420dacb1f38000000000035cd16734d5b5 <|
  consChunk 288 0x80000000000049e68de3a3768000000000007c233acd55598000000000003c2a33d3e823 <|
  consChunk 288 0x80000000000050b9f627e3da80000000000002252f9e684b8000000000008e32188d98b2 <|
  consChunk 288 0x8000000000003199c87d516880000000000026fe9ae2a10c8000000000000c9161357dfa <|
  consChunk 288 0x80000000000000ddcd2af5eb800000000000289fbf173d948000000000000329ae98509b <|
  consChunk 288 0x8000000000000000dbfdbedc8000000000000019de3621b38000000000001b20609bd06f <|
  0x800000000000ab1cc73b412580000000000035d5c710c9ed8000000000000000233a94f8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2632` pass. -/
theorem node2632_first : firstCheck 2632 node2632 = true := by
  cega

/-- The fields `13` to `24` of the node `2632` pass. -/
theorem node2632_second : fieldsCheck 13 12 2632 node2632 = true := by
  cega

/-- The stored value of the node `2633`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2633 : ℕ :=
  consChunk 288 0x7fffffffffffffdb4f3a90c77fffffffffffffbbe42d148f80000000000000169db2480f <|
  consChunk 288 0x7fffffffffffffebee80714f800000000000001514e884bd800000000000001f16383add <|
  consChunk 288 0x800000000000000c032b4ce97ffffffffffffff9147c61b2800000000000000c31685501 <|
  consChunk 288 0x7ffffffffffffffcdc78329d800000000000000740fc6ab57ffffffffffffff829342b24 <|
  consChunk 288 0x8000000000000004fef076238000000000000003701668da7ffffffffffffffbcf3a4a48 <|
  consChunk 288 0x80000000000000013ef5d3057ffffffffffffffc7d4a14cb7fffffffffffffff74e1520d <|
  consChunk 288 0x8000000000000000c16a6e117ffffffffffffffd09ccd24d80000000000000027b2afc94 <|
  consChunk 288 0x800000000000000228e0c33a80000000000000005b9480f880000000000000027431551d <|
  consChunk 288 0x8000000000786b09f0a687c38000000000c62ae320ebdcaf7ffffffffffffffff9463202 <|
  consChunk 288 0x80000000000b85a1f2387bf18000000000173dd8535cc9e58000000000212d2a023e989b <|
  consChunk 288 0x80000000000135d7ff6fba08800000000003e9d4dc2104b080000000000975d4f81a3a4f <|
  consChunk 288 0x8000000000013802a4d541c98000000000019c509bd1f5cf80000000000367a0f99c49e6 <|
  consChunk 288 0x8000000000004adaeff5c64e8000000000007daaa31dce9d8000000000003cedd63b60a2 <|
  consChunk 288 0x80000000000051bd5a9aba01800000000000022d84b05d4b8000000000008ffd52d0b527 <|
  consChunk 288 0x800000000000323ab9472695800000000000277ee45c1ffa8000000000000cb8350689ec <|
  consChunk 288 0x80000000000000e1316c68a98000000000002922446e2542800000000000033567878f3e <|
  consChunk 288 0x8000000000000000df55acd2800000000000001a94bd19958000000000001b798b600238 <|
  0x800000000000ab7cc4f726678000000000003610771fb14480000000000000002359501d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2633` pass. -/
theorem node2633_first : firstCheck 2633 node2633 = true := by
  cega

/-- The fields `13` to `24` of the node `2633` pass. -/
theorem node2633_second : fieldsCheck 13 12 2633 node2633 = true := by
  cega

/-- The stored value of the node `2634`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2634 : ℕ :=
  consChunk 288 0x7fffffffffffffdad49caa847fffffffffffffbafb16212c8000000000000016eb8edd07 <|
  consChunk 288 0x7fffffffffffffeba9f94c9f80000000000000155b349488800000000000001f804162b7 <|
  consChunk 288 0x800000000000000c2bf61cae7ffffffffffffff8fbd75a96800000000000000c5984f0ae <|
  consChunk 288 0x7ffffffffffffffcd170b376800000000000000759a1b9c37ffffffffffffff80f30eaa5 <|
  consChunk 288 0x8000000000000005103c662080000000000000037bc2348b7ffffffffffffffbc1ce14e6 <|
  consChunk 288 0x800000000000000142abd8ac7ffffffffffffffc7193150f7fffffffffffffff7329bd1e <|
  consChunk 288 0x8000000000000000c42ae74e7ffffffffffffffcff6dc00680000000000000028376c0f2 <|
  consChunk 288 0x8000000000000002305cbc5380000000000000005cd8d1b680000000000000027c3b5d27 <|
  consChunk 288 0x800000000079f380954715b18000000000c78ecae470df0f7ffffffffffffffff9486d71 <|
  consChunk 288 0x80000000000bab39a3cf8d518000000000178a28af557064800000000021994a0b155605 <|
  consChunk 288 0x80000000000139d9de1ae5fa800000000003f6891156415180000000000994df75cf8595 <|
  consChunk 288 0x8000000000013bfbb8863626800000000001a188db5518d680000000000372bd2314c118 <|
  consChunk 288 0x8000000000004bd2049bb3318000000000007f40ca1c42798000000000003db8e626bc43 <|
  consChunk 288 0x80000000000052c7a319faeb8000000000000235779f2dd080000000000091d7338d6b45 <|
  consChunk 288 0x80000000000032e1493239738000000000002800901586b28000000000000ce1916eeda9 <|
  consChunk 288 0x80000000000000e45780007480000000000029a82c0b9f508000000000000340c41c0977 <|
  consChunk 288 0x8000000000000000e2bb064e800000000000001b457c69208000000000001bd484bcf0cf <|
  0x800000000000abdd1092f84c800000000000364b762fb1518000000000000000237827e6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2634` pass. -/
theorem node2634_first : firstCheck 2634 node2634 = true := by
  cega

/-- The fields `13` to `24` of the node `2634` pass. -/
theorem node2634_second : fieldsCheck 13 12 2634 node2634 = true := by
  cega

/-- The stored value of the node `2635`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2635 : ℕ :=
  consChunk 288 0x7fffffffffffffda57f30ff77fffffffffffffba0e6f086f80000000000000173ae6cf21 <|
  consChunk 288 0x7fffffffffffffeb642517b88000000000000015a2cf2416800000000000001fec2202e3 <|
  consChunk 288 0x800000000000000c559f30ab7ffffffffffffff8e2ba2caf800000000000000c827b8701 <|
  consChunk 288 0x7ffffffffffffffcc61b8d24800000000000000772d708bc7ffffffffffffff7f48e3180 <|
  consChunk 288 0x800000000000000521f10687800000000000000387921a6f7ffffffffffffffbb404dd24 <|
  consChunk 288 0x8000000000000001468dab8d7ffffffffffffffc659dcf887fffffffffffffff71826025 <|
  consChunk 288 0x8000000000000000c6e2d20d7ffffffffffffffcf4cb581380000000000000028bdb32ea <|
  consChunk 288 0x800000000000000237fa36db80000000000000005e0eee8e8000000000000002846ef3d3 <|
  consChunk 288 0x80000000007b8294d52f08ff8000000000c8f64420fc43187ffffffffffffffff95ace73 <|
  consChunk 288 0x80000000000bd1bc1ce96a0c800000000017d81c576cd6a080000000002207a839854971 <|
  consChunk 288 0x8000000000013df36bb4db57800000000004039eaf585bc7800000000009b4b005ba767d <|
  consChunk 288 0x8000000000014016ab1cacef800000000001a6eff8b4965f8000000000037e2e60b93917 <|
  consChunk 288 0x8000000000004ccbc661dbac80000000000080e7ab85d81a8000000000003e8c55531d40 <|
  consChunk 288 0x80000000000053d990b099b2800000000000023cef3c879780000000000093c17b93a2de <|
  consChunk 288 0x800000000000338e2a5a54a080000000000028839a3896348000000000000d0ddd391629 <|
  consChunk 288 0x80000000000000e73157fbee8000000000002a31d3f0cf8e800000000000034babaf9ae1 <|
  consChunk 288 0x8000000000000000e62e04d6800000000000001bee29d7d38000000000001c3171004347 <|
  0x800000000000ac3db8f151828000000000003686cf9787db80000000000000002397158c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2635` pass. -/
theorem node2635_first : firstCheck 2635 node2635 = true := by
  cega

/-- The fields `13` to `24` of the node `2635` pass. -/
theorem node2635_second : fieldsCheck 13 12 2635 node2635 = true := by
  cega

/-- The stored value of the node `2636`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2636 : ℕ :=
  consChunk 288 0x7fffffffffffffd9d942142e7fffffffffffffb91e36aa8980000000000000178bb450f4 <|
  consChunk 288 0x7fffffffffffffeb1d07ea128000000000000015ebb38248800000000000002059d6a45b <|
  consChunk 288 0x800000000000000c802270b27ffffffffffffff8c925bf8c800000000000000cac476b52 <|
  consChunk 288 0x7ffffffffffffffcba7ad47980000000000000078c9952a27ffffffffffffff7d9500ec7 <|
  consChunk 288 0x8000000000000005340c26ac80000000000000039386a6097ffffffffffffffba5e1abfd <|
  consChunk 288 0x80000000000000014a9924197ffffffffffffffc596b74bd7fffffffffffffff6fe9dbbd <|
  consChunk 288 0x8000000000000000c99377477ffffffffffffffce9e72a6380000000000000029458aa43 <|
  consChunk 288 0x80000000000000023fb8e88b80000000000000005f3817e880000000000000028ccb47fb <|
  consChunk 288 0x80000000007d183d03d726268000000000ca61584a9b39a67ffffffffffffffff97c6de7 <|
  consChunk 288 0x80000000000bf924d0993c4780000000001827aca1d583f4800000000022783c934021a8 <|
  consChunk 288 0x80000000000142244b22b18880000000000411133c77350b800000000009d542774a0bc8 <|
  consChunk 288 0x800000000001445281efee87800000000001ac8495fff93a80000000000389f26ed95a42 <|
  consChunk 288 0x8000000000004dc842e44b5f800000000000829ec11481428000000000003f67da53d832 <|
  consChunk 288 0x80000000000054f2f37abd458000000000000243f367e40b80000000000095bbacd5e1f8 <|
  consChunk 288 0x80000000000034412885ad1780000000000029080a3980db8000000000000d3cfce93fc6 <|
  consChunk 288 0x80000000000000e9c3e9fb518000000000002abf262874b58000000000000356274a0224 <|
  consChunk 288 0x8000000000000000e9aee302800000000000001c8f879e648000000000001c904777954a <|
  0x800000000000ac9eb2e87b3780000000000036c27ddb75de800000000000000023b61d40

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2636` pass. -/
theorem node2636_first : firstCheck 2636 node2636 = true := by
  cega

/-- The fields `13` to `24` of the node `2636` pass. -/
theorem node2636_second : fieldsCheck 13 12 2636 node2636 = true := by
  cega

/-- The stored value of the node `2637`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2637 : ℕ :=
  consChunk 288 0x7fffffffffffffd958a8a6257fffffffffffffb82a872f3f8000000000000017ddd84f65 <|
  consChunk 288 0x7fffffffffffffead4bb129e800000000000001635c6a99c8000000000000020c943aef2 <|
  consChunk 288 0x800000000000000cab6a0dfa7ffffffffffffff8af219239800000000000000cd6d1208d <|
  consChunk 288 0x7ffffffffffffffcae9875ad8000000000000007a6d8e7627ffffffffffffff7bd8a253b <|
  consChunk 288 0x800000000000000546825b2580000000000000039fa0da697ffffffffffffffb97725461 <|
  consChunk 288 0x80000000000000014ec520d27ffffffffffffffc4d0239767fffffffffffffff6e5a9899 <|
  consChunk 288 0x8000000000000000cc41dd997ffffffffffffffcdec9158980000000000000029cefe27c <|
  consChunk 288 0x80000000000000024796f0498000000000000000605954448000000000000002954c2381 <|
  consChunk 288 0x80000000007eb4125a56667b8000000000cbcfe6012bb59d7ffffffffffffffff9a9480e <|
  consChunk 288 0x80000000000c21570abebede80000000001878ae1cec44ed800000000022eace1dc645fb <|
  consChunk 288 0x8000000000014669f42c41398000000000041ed85c3072c3800000000009f67e018110d4 <|
  consChunk 288 0x80000000000148a9dee35a3c800000000001b23f0d5fa1a980000000000395fcbce56ec0 <|
  consChunk 288 0x8000000000004ec79a3026b780000000000084631b18a6218000000000004049fe98d65c <|
  consChunk 288 0x8000000000005612b47dbdde800000000000024aabbf706280000000000097c322c37f9e <|
  consChunk 288 0x80000000000034f9332f1dd3800000000000298df284aefe8000000000000d6e575b93a9 <|
  consChunk 288 0x80000000000000ec2647aa0a8000000000002b4f9d73d81c80000000000003606016a59f <|
  consChunk 288 0x8000000000000000ed3ddc86800000000000001d2d3b77aa8000000000001cf0d4bc2166 <|
  0x800000000000acffea0f8be580000000000036fe72c93e86800000000000000023d550f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2637` pass. -/
theorem node2637_first : firstCheck 2637 node2637 = true := by
  cega

/-- The fields `13` to `24` of the node `2637` pass. -/
theorem node2637_second : fieldsCheck 13 12 2637 node2637 = true := by
  cega

/-- The stored value of the node `2638`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2638 : ℕ :=
  consChunk 288 0x7fffffffffffffd8d658d77e7fffffffffffffb7338e6896800000000000001831219941 <|
  consChunk 288 0x7fffffffffffffea8b672c59800000000000001680dd784c80000000000000213a3c25ce <|
  consChunk 288 0x800000000000000cd7536fab7ffffffffffffff894b9e5ab800000000000000d01f38fd7 <|
  consChunk 288 0x7ffffffffffffffca28402d88000000000000007c17ceb697ffffffffffffff7a15b5b69 <|
  consChunk 288 0x800000000000000559418c2b8000000000000003abe216ed7ffffffffffffffb88cc79dd <|
  consChunk 288 0x8000000000000001530371807ffffffffffffffc406bf2057fffffffffffffff6ccbf0e3 <|
  consChunk 288 0x8000000000000000cef5c4437ffffffffffffffcd37d862f8000000000000002a5a1e570 <|
  consChunk 288 0x80000000000000024f914e048000000000000000617a670280000000000000029deadb9c <|
  consChunk 288 0x80000000008055698e4e8e598000000000cd41a954429fde7ffffffffffffffff9db14cc <|
  consChunk 288 0x80000000000c4a242fc55a56800000000018cada320de5168000000000235eff8cee18eb <|
  consChunk 288 0x8000000000014ac04319436f8000000000042cd6e0c23d9680000000000a183aa60fb3e7 <|
  consChunk 288 0x8000000000014d1423bd0b46800000000001b8130ef85460800000000003a2391cd291e6 <|
  consChunk 288 0x8000000000004fc9fa181504800000000000862ffe0923e480000000000041306d349d9d <|
  consChunk 288 0x8000000000005737118e38d780000000000002515709773c80000000000099d3a1994795 <|
  consChunk 288 0x80000000000035b4970a7d5e8000000000002a156dbd2a238000000000000da0f4fd2166 <|
  consChunk 288 0x80000000000000ee7c7e95428000000000002be2620b4199800000000000036a968fb9e0 <|
  consChunk 288 0x8000000000000000f0db2e36800000000000001dccd87d308000000000001d52c63f4ef9 <|
  0x800000000000ad61573bc0b4800000000000373aaa5d97fd800000000000000023f4ac8d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2638` pass. -/
theorem node2638_first : firstCheck 2638 node2638 = true := by
  cega

/-- The fields `13` to `24` of the node `2638` pass. -/
theorem node2638_second : fieldsCheck 13 12 2638 node2638 = true := by
  cega

/-- The stored value of the node `2639`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2639 : ℕ :=
  consChunk 288 0x7fffffffffffffd8528c174f7fffffffffffffb63981c69c800000000000001885581771 <|
  consChunk 288 0x7fffffffffffffea413ac3dc8000000000000016ccc685488000000000000021ac8c4c3f <|
  consChunk 288 0x800000000000000d03b6fd917ffffffffffffff879fcd58e800000000000000d2d844b45 <|
  consChunk 288 0x7ffffffffffffffc964f3e3f8000000000000007dc68e5617ffffffffffffff784e705ce <|
  consChunk 288 0x80000000000000056c3503038000000000000003b84be7cf7ffffffffffffffb7a08d772 <|
  consChunk 288 0x80000000000000015743e4017ffffffffffffffc33b3ddb77fffffffffffffff6b3408ad <|
  consChunk 288 0x8000000000000000d1b802837ffffffffffffffcc812b1048000000000000002ae6fe4d0 <|
  consChunk 288 0x800000000000000257a49b3d800000000000000062a42a7b8000000000000002a69fcdf7 <|
  consChunk 288 0x800000000081fb7ab120b70b8000000000ceb64baa5a9e507ffffffffffffffffa0aa1c6 <|
  consChunk 288 0x80000000000c7355f506256c8000000000191dded018df92800000000023d46401319aa2 <|
  consChunk 288 0x8000000000014f2263db95438000000000043af3d1374d4980000000000a3a49f4f795c5 <|
  consChunk 288 0x80000000000151874e645389800000000001bdf247b3f4ad800000000003ae90235c9253 <|
  consChunk 288 0x80000000000050cf9668c9c980000000000087ffe62331c5800000000000421872f5dace <|
  consChunk 288 0x800000000000585dff0fcee480000000000002583d7b7ad88000000000009be84027229f <|
  consChunk 288 0x80000000000036715ba4d6648000000000002a9e9a0e8f2f8000000000000dd3b401ca79 <|
  consChunk 288 0x80000000000000f0ef99fc0c8000000000002c76788426f48000000000000375147f5024 <|
  consChunk 288 0x8000000000000000f487160f800000000000001e7480d4f88000000000001db5bca00664 <|
  0x800000000000adc30058c9838000000000003777283b5c05800000000000000024142ddc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2639` pass. -/
theorem node2639_first : firstCheck 2639 node2639 = true := by
  cega

/-- The fields `13` to `24` of the node `2639` pass. -/
theorem node2639_second : fieldsCheck 13 12 2639 node2639 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

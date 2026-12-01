/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `64` to `71` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `64` to `71`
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

* `node0064` to `node0071`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0064_first`, `_second` to `node0071_first`, `_second`: the two tests of a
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

/-- The stored value of the node `64`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0064 : ℕ :=
  consChunk 288 0x800000000000000de24843db800000000000000ea3db494e7ffffffffffffff27482aba7 <|
  consChunk 288 0x800000000000000a7c5aa4cf7ffffffffffffff4ae2a14347ffffffffffffff393136f36 <|
  consChunk 288 0x7ffffffffffffff78f23fd23800000000000000305751b827ffffffffffffff6c0e9e070 <|
  consChunk 288 0x80000000000000044ed7ee707ffffffffffffffa7500f2078000000000000007643553da <|
  consChunk 288 0x7ffffffffffffffcbb97a55f8000000000000006c1dfb242800000000000000444c04778 <|
  consChunk 288 0x7ffffffffffffffb9126719f7fffffffffffffff0d5ce6d17ffffffffffffffbcd76a984 <|
  consChunk 288 0x8000000000000003be18083680000000000000018e41c06d8000000000000002764fdcc8 <|
  consChunk 288 0x80000000000000008fbfad558000000000000002556e440180000000000000007c8d461f <|
  consChunk 288 0x8000000000a604b25feef2d380000000008e41c85b1529927ffffffffffffffe71f88a4d <|
  consChunk 288 0x80000000006524849a776fe4800000000079a827df498f8f8000000000987b73c0510ef7 <|
  consChunk 288 0x8000000000073b5d1ed088d9800000000043d5a13bb2d4e4800000000056fbcd93ac74aa <|
  consChunk 288 0x80000000001992b5ca7d1e8480000000002c2f5e2aed03e1800000000038f334a021d5b1 <|
  consChunk 288 0x800000000024e7fc5865a00580000000001076810a2b583380000000000f3fdd77b7ced1 <|
  consChunk 288 0x8000000000031ab40f7c4bbe80000000000e30d24d86913080000000000aff8afc0f9408 <|
  consChunk 288 0x800000000006892e7a820a4680000000000500943f62994080000000001184d023d3f41a <|
  consChunk 288 0x800000000006197c2d1f6cc780000000000490e0a824b38480000000000bb63c24f774ce <|
  consChunk 288 0x8000000000000000051050de800000000003e161cf0cbd2080000000000458a856c5bc07 <|
  0x8000000000001b4082a782378000000000001b99c412c990800000000000000000978092

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `64` pass. -/
theorem node0064_first : firstCheck 64 node0064 = true := by
  cega

/-- The fields `13` to `24` of the node `64` pass. -/
theorem node0064_second : fieldsCheck 13 12 64 node0064 = true := by
  cega

/-- The stored value of the node `65`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0065 : ℕ :=
  consChunk 288 0x800000000000000e403e57ac800000000000000f0af5d93f7ffffffffffffff21336e41d <|
  consChunk 288 0x800000000000000ab471b18a7ffffffffffffff46b043dc57ffffffffffffff34395951b <|
  consChunk 288 0x7ffffffffffffff770471f138000000000000003120736e27ffffffffffffff69609438e <|
  consChunk 288 0x8000000000000004540b11ec7ffffffffffffffa6f65dbf8800000000000000776e392e0 <|
  consChunk 288 0x7ffffffffffffffcc91392468000000000000006e026b27480000000000000043d15fd71 <|
  consChunk 288 0x7ffffffffffffffb9f74f3ea7ffffffffffffffef7da3ce77ffffffffffffffbcf30dc8a <|
  consChunk 288 0x8000000000000003aeb2f56e80000000000000016f7841b4800000000000000275c7d12a <|
  consChunk 288 0x8000000000000000a608933b8000000000000002372a7d0a80000000000000009682fff1 <|
  consChunk 288 0x8000000000aa7ea3aac74bc5800000000092402bd26e6aca7ffffffffffffffe93431099 <|
  consChunk 288 0x800000000066fcbcebd39fa280000000007c51897c949d5d80000000009c43c5e62c4031 <|
  consChunk 288 0x80000000000744796ebf0bae8000000000446764a810936b8000000000582dfee0730e1b <|
  consChunk 288 0x8000000000192fbd3de0b87480000000002be864653305d680000000003906b70084fca0 <|
  consChunk 288 0x8000000000253706b0fef2ea80000000001004e1a0ba9a4280000000000f05e57a45a678 <|
  consChunk 288 0x80000000000361702961b51080000000000dc74b2c736e5280000000000aaea22ef5a9d3 <|
  consChunk 288 0x8000000000067eb303940aec800000000004e02c01712a98800000000010d5c2e111fc79 <|
  consChunk 288 0x800000000005a918997da116800000000004e6cda1ce716180000000000b183e9834268d <|
  consChunk 288 0x80000000000000000534ecaa8000000000039fc67144b8bd800000000004a237237ba2bf <|
  0x8000000000001bb08c0abaf78000000000001c0b181a411e80000000000000000099d5d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `65` pass. -/
theorem node0065_first : firstCheck 65 node0065 = true := by
  cega

/-- The fields `13` to `24` of the node `65` pass. -/
theorem node0065_second : fieldsCheck 13 12 65 node0065 = true := by
  cega

/-- The stored value of the node `66`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0066 : ℕ :=
  consChunk 288 0x800000000000000e9eda79dd800000000000000f7307e9f27ffffffffffffff1b0e231da <|
  consChunk 288 0x800000000000000aec056de57ffffffffffffff427fdb3b07ffffffffffffff2f3d5ade8 <|
  consChunk 288 0x7ffffffffffffff752b289d980000000000000031e3a34e47ffffffffffffff66c0613f2 <|
  consChunk 288 0x8000000000000004580b22ae7ffffffffffffffa6b6d86f8800000000000000787fb6832 <|
  consChunk 288 0x7ffffffffffffffcd84a5df18000000000000006fdbff32980000000000000043392e500 <|
  consChunk 288 0x7ffffffffffffffbafcf43747ffffffffffffffee1a869547ffffffffffffffbd2664eb3 <|
  consChunk 288 0x80000000000000039d8443d880000000000000014eea65138000000000000002745b7440 <|
  consChunk 288 0x8000000000000000bcbbd28e800000000000000217043b8e8000000000000000b13979ba <|
  consChunk 288 0x8000000000af00f64c90352a800000000096489fb3f9856e7ffffffffffffffeb630f825 <|
  consChunk 288 0x800000000068cb664388d3f480000000007ef65b3feddf878000000000a00df07c824074 <|
  consChunk 288 0x8000000000074bb92d823acf800000000044ea3a1d618f6c8000000000595283f28154f5 <|
  consChunk 288 0x800000000018c46e5ed8027880000000002b9325bf20ac7d8000000000390a12d520a5ea <|
  consChunk 288 0x8000000000257f697208269c80000000000f8ff39232bb5880000000000ec705cbb16a4a <|
  consChunk 288 0x800000000003abef91fe658180000000000d596172481d7880000000000a5decea0759b9 <|
  consChunk 288 0x8000000000067c11775c82de800000000004be3d8575afa2800000000010250767722127 <|
  consChunk 288 0x8000000000053f1bebb176c4800000000005415bb5a8660180000000000a79fa6953218e <|
  consChunk 288 0x80000000000000000559e31680000000000365e11c67d905800000000004ee46151feca5 <|
  0x8000000000001c22431795c88000000000001c7e1891b60f8000000000000000009c2ac7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `66` pass. -/
theorem node0066_first : firstCheck 66 node0066 = true := by
  cega

/-- The fields `13` to `24` of the node `66` pass. -/
theorem node0066_second : fieldsCheck 13 12 66 node0066 = true := by
  cega

/-- The stored value of the node `67`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0067 : ℕ :=
  consChunk 288 0x800000000000000efdeb4ec9800000000000000fdbdfc9a17ffffffffffffff14db33d5d <|
  consChunk 288 0x800000000000000b22ed59d57ffffffffffffff3e540b6b37ffffffffffffff2a4009587 <|
  consChunk 288 0x7ffffffffffffff73688618580000000000000032a0147ff7ffffffffffffff64304ae27 <|
  consChunk 288 0x80000000000000045ac9d6897ffffffffffffffa692e99bb8000000000000007975f2472 <|
  consChunk 288 0x7ffffffffffffffce947a83780000000000000071aa64080800000000000000428262a2c <|
  consChunk 288 0x7ffffffffffffffbc23ae16b7ffffffffffffffecac4e8157ffffffffffffffbd71d719d <|
  consChunk 288 0x80000000000000038a8de02f80000000000000012c99e401800000000000000272099735 <|
  consChunk 288 0x8000000000000000d3cde43e8000000000000001f50418c08000000000000000cca98cec <|
  consChunk 288 0x8000000000b3895593b2acf980000000009a5925d1e496097ffffffffffffffedab50440 <|
  consChunk 288 0x80000000006a8f28bf842adb80000000008194dfe76e745e8000000000a3d7b9e6213f71 <|
  consChunk 288 0x800000000007511878f23f938000000000455db1d562514c80000000005a686baabb9281 <|
  consChunk 288 0x80000000001851a0c5237fde80000000002b303b9ff312cf800000000038fd6308180f84 <|
  consChunk 288 0x800000000025c126d9f0a99580000000000f18e8398b2c6980000000000e83a504ee0b96 <|
  consChunk 288 0x800000000003fa9102042d3380000000000ce78df9d9566380000000000a0e8f77231290 <|
  consChunk 288 0x800000000006824e22117ba18000000000049aed5cacd25980000000000f73d2ebb1fb62 <|
  consChunk 288 0x800000000004dc63b0179b98800000000005a0abcc73ae91800000000009dc4110a8cb42 <|
  consChunk 288 0x8000000000000000057f32618000000000033446b9a7450a8000000000053cad5ee17302 <|
  0x8000000000001c93504604748000000000001cf06deb917b8000000000000000009e7f76

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `67` pass. -/
theorem node0067_first : firstCheck 67 node0067 = true := by
  cega

/-- The fields `13` to `24` of the node `67` pass. -/
theorem node0067_second : fieldsCheck 13 12 67 node0067 = true := by
  cega

/-- The stored value of the node `68`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0068 : ℕ :=
  consChunk 288 0x800000000000000f5d3d39de800000000000001045492a7f7ffffffffffffff0e9db5423 <|
  consChunk 288 0x800000000000000b590033e67ffffffffffffff3a2f8b4c97ffffffffffffff25444ce36 <|
  consChunk 288 0x7ffffffffffffff71beabb3a8000000000000003354f91217ffffffffffffff61b29c28c <|
  consChunk 288 0x80000000000000045c396b617ffffffffffffffa68bf223e8000000000000007a4f17fd7 <|
  consChunk 288 0x7ffffffffffffffcfc16313f800000000000000736d51cb080000000000000041abfd766 <|
  consChunk 288 0x7ffffffffffffffbd6bbeb7c7ffffffffffffffeb32d686f7ffffffffffffffbdd5ba617 <|
  consChunk 288 0x800000000000000375d3368580000000000000010889a67e80000000000000026ed1e4bf <|
  consChunk 288 0x8000000000000000eb3301f48000000000000001d13458008000000000000000e8cba1fb <|
  consChunk 288 0x8000000000b8155afe5686a880000000009e6faa7142b24e7fffffffffffffff00c068bc <|
  consChunk 288 0x80000000006c46c30a34a3f98000000000842b6336d4d7618000000000a79ee1e18ce68a <|
  consChunk 288 0x8000000000075499bf88388c800000000045c18826014d9e80000000005b6ee93e5ed9e7 <|
  consChunk 288 0x800000000017d8599b3d4d1f80000000002ac07954eb83c3800000000038e0fa2ee7f3e8 <|
  consChunk 288 0x800000000025fc457c1740b580000000000ea1197878500080000000000e3c3f01e150fd <|
  consChunk 288 0x8000000000044dba8887343780000000000c725488c67f68800000000009c1ccfc565cf7 <|
  consChunk 288 0x80000000000692771a6c0ca7800000000004766151406feb80000000000ec36fbdc7ce4f <|
  consChunk 288 0x80000000000481c90d35014780000000000604de41e8c1428000000000093fe8020d3123 <|
  consChunk 288 0x800000000000000005a4d8c78000000000030b8218d474a98000000000058d4183c36118 <|
  0x8000000000001d019299a7ba8000000000001d5ff725ec51800000000000000000a0d3db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `68` pass. -/
theorem node0068_first : firstCheck 68 node0068 = true := by
  cega

/-- The fields `13` to `24` of the node `68` pass. -/
theorem node0068_second : fieldsCheck 13 12 68 node0068 = true := by
  cega

/-- The stored value of the node `69`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0069 : ℕ :=
  consChunk 288 0x800000000000000fbca3fdc38000000000000010af173a2f7ffffffffffffff08584ac80 <|
  consChunk 288 0x800000000000000b8e1a9c0a7ffffffffffffff3614af1727ffffffffffffff204ca3cda <|
  consChunk 288 0x7ffffffffffffff702f691f58000000000000003401a15ee7ffffffffffffff5f494b65c <|
  consChunk 288 0x80000000000000045c4eb5637ffffffffffffffa6a313dfe8000000000000007b099e209 <|
  consChunk 288 0x7ffffffffffffffd10bd6c43800000000000000752485a6a80000000000000040b539e6a <|
  consChunk 288 0x7ffffffffffffffbed5390ae7ffffffffffffffe9ae172577ffffffffffffffbe5248e52 <|
  consChunk 288 0x80000000000000035f59afa88000000000000000e2bf6cab80000000000000026ab464c3 <|
  consChunk 288 0x800000000000000102de4b198000000000000001aba171fd800000000000000105966f47 <|
  consChunk 288 0x8000000000bca311963dab808000000000a28a7aa2b60ae77fffffffffffffff28425d0b <|
  consChunk 288 0x80000000006df1436609bb29800000000086b88c097b0c878000000000ab6195cc5d01e8 <|
  consChunk 288 0x8000000000075645eb0ecd6280000000004615b354b0f3ee80000000005c6577b06acc4b <|
  consChunk 288 0x80000000001759b10d2285f080000000002a44d79368fc9c800000000038b55cbc8dd28b <|
  consChunk 288 0x80000000002630cfdf54c15280000000000e29e5e3ca516480000000000df15a127bdc00 <|
  consChunk 288 0x800000000004a5c3546994d180000000000bfa3fc4c79e8e80000000000978e327d92909 <|
  consChunk 288 0x800000000006ad7fd876da4980000000000450c00b7cbba880000000000e15256d9e9bd4 <|
  consChunk 288 0x8000000000043012415b5a5f8000000000066e00087b37f0800000000008a5c0970cca7f <|
  consChunk 288 0x800000000000000005cad485800000000002ec07aa1ab179800000000005dfcb30aced54 <|
  0x8000000000001d6b5f8994968000000000001dcb09b27944800000000000000000a327f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `69` pass. -/
theorem node0069_first : firstCheck 69 node0069 = true := by
  cega

/-- The fields `13` to `24` of the node `69` pass. -/
theorem node0069_second : fieldsCheck 13 12 69 node0069 = true := by
  cega

/-- The stored value of the node `70`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0070 : ℕ :=
  consChunk 288 0x80000000000000101c0314998000000000000011192d6f2a7ffffffffffffff020c9e0ec <|
  consChunk 288 0x800000000000000bc224ad807ffffffffffffff3205043ed7ffffffffffffff1b5ab0dfb <|
  consChunk 288 0x7ffffffffffffff6ebbf9ada80000000000000034a5962b07ffffffffffffff5cf5af143 <|
  consChunk 288 0x80000000000000045b02c74f7ffffffffffffffa6d90628a8000000000000007ba47e329 <|
  consChunk 288 0x7ffffffffffffffd273f87c180000000000000076cfbaec48000000000000003f9db16b4 <|
  consChunk 288 0x7ffffffffffffffc05fee1557ffffffffffffffe81e3cd307ffffffffffffffbee799929 <|
  consChunk 288 0x80000000000000034728fb5f8000000000000000bb452777800000000000000265b0f817 <|
  consChunk 288 0x80000000000000011ac0fcbc8000000000000001845a6c8f800000000000000122fde176 <|
  consChunk 288 0x8000000000c13184935281918000000000a6a8c68ba4c29c7fffffffffffffff5127d92f <|
  consChunk 288 0x80000000006f8e424c2e26c68000000000893bb2940ce5508000000000af1eed90164af4 <|
  consChunk 288 0x800000000007562c75c24e488000000000465a7000f01d8780000000005d4bfd21f17994 <|
  consChunk 288 0x800000000016d6b715d3b402800000000029be5e42a5d63c8000000000387b395f75011c <|
  consChunk 288 0x8000000000265ed413de259f80000000000db48d60a15a4f80000000000da37b5e38061e <|
  consChunk 288 0x80000000000502dff358dec580000000000b7fdc2a49ea7280000000000934e72d0548a7 <|
  consChunk 288 0x800000000006d41f67561b818000000000042a30de55821780000000000d6a20c8750a0c <|
  consChunk 288 0x800000000003e7e4e4067bb4800000000006dbfa13116bd38000000000080e8fb409d748 <|
  consChunk 288 0x800000000000000005f123da800000000002d62a445f6d8580000000000634005b9c02be <|
  0x8000000000001dd00c098a728000000000001e30fa7fd6ec800000000000000000a57bc5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `70` pass. -/
theorem node0070_first : firstCheck 70 node0070 = true := by
  cega

/-- The fields `13` to `24` of the node `70` pass. -/
theorem node0070_second : fieldsCheck 13 12 70 node0070 = true := by
  cega

/-- The stored value of the node `71`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0071 : ℕ :=
  consChunk 288 0x80000000000000107b52d2cd8000000000000011838503f17fffffffffffffefbbb099e6 <|
  consChunk 288 0x800000000000000bf515439e7ffffffffffffff2e0115e117ffffffffffffff166ef6807 <|
  consChunk 288 0x7ffffffffffffff6d64df0bc8000000000000003540a77237ffffffffffffff5ab852e50 <|
  consChunk 288 0x80000000000000045853d20c7ffffffffffffffa72dfe8038000000000000007c1f535b5 <|
  consChunk 288 0x7ffffffffffffffd3f986096800000000000000786ea53b68000000000000003e656ebd5 <|
  consChunk 288 0x7ffffffffffffffc20b642157ffffffffffffffe683b54897ffffffffffffffbf959e269 <|
  consChunk 288 0x80000000000000032d4b146880000000000000009229aee980000000000000025fc6ea5a <|
  consChunk 288 0x800000000000000132c9ec8880000000000000015b70e830800000000000000140f26f82 <|
  consChunk 288 0x8000000000c5c113e45df3a68000000000aacaf05cd4a0f77fffffffffffffff7b5b8f5e <|
  consChunk 288 0x8000000000711dfc41be9b3d80000000008bb50d4c2875a78000000000b2d732aaebad76 <|
  consChunk 288 0x8000000000075461c860de15800000000046903c340428ac80000000005e22d4380263b1 <|
  consChunk 288 0x8000000000165058d31610978000000000292e0983a8d32c80000000003833566182c9bd <|
  consChunk 288 0x80000000002686634126513e80000000000d4212ac0b0f1780000000000d531b26de88c1 <|
  consChunk 288 0x80000000000565149314667280000000000b03b2aec5947a800000000008f6a967c78d9a <|
  consChunk 288 0x80000000000706b7af97af0c80000000000402dba766fd4b80000000000cc35fbfa9c2c7 <|
  consChunk 288 0x800000000003a9bba93cf0568000000000074e865f927cd88000000000077b06a2552a62 <|
  consChunk 288 0x80000000000000000617c508800000000002ca1352ab0b418000000000068980264a4119 <|
  0x8000000000001e2ffdbe0c0c8000000000001e922f2db587800000000000000000a7cf49

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `71` pass. -/
theorem node0071_first : firstCheck 71 node0071 = true := by
  cega

/-- The fields `13` to `24` of the node `71` pass. -/
theorem node0071_second : fieldsCheck 13 12 71 node0071 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

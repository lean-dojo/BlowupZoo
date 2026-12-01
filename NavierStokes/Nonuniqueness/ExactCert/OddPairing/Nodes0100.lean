/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0088
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `800` to `807` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `800` to `807`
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

* `node0800` to `node0807`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0800_first`, `_second` to `node0807_first`, `_second`: the two tests of a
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

/-- The stored value of the node `800`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0800 : ℕ :=
  consChunk 288 0x8000000000000830ac56c118800000000000332442d327c07fffffffffffdfd2b40de29c <|
  consChunk 288 0x80000000000005332a8423d97ffffffffffff34c51faf8677ffffffffffff64633e9e990 <|
  consChunk 288 0x7ffffffffffffac9cc460d2480000000000004e4925179177ffffffffffffb6a23cacae9 <|
  consChunk 288 0x80000000000001e3b35d6a357ffffffffffffd8d03077be58000000000000266acd6123d <|
  consChunk 288 0x7fffffffffffffc093999bf37ffffffffffffe9cb3623ea280000000000002a2a714bd38 <|
  consChunk 288 0x7fffffffffffff5b297d8a848000000000000280b3386307800000000000000bee9cdb6c <|
  consChunk 288 0x7fffffffffffffdc152dd0bd8000000000000122d8f5db8a7fffffffffffff6061faadb5 <|
  consChunk 288 0x7ffffffffffffe6480df10347fffffffffffff451334d2e17fffffffffffff66ae4e0f35 <|
  consChunk 288 0x80000000026958b37a3bede28000000004d37dd4c347ed9b7fffffffffffffaaf196262a <|
  consChunk 288 0x80000000010c58d531eaf70a80000000006d50dff70989fa800000000026ecda5f7a05d8 <|
  consChunk 288 0x80000000000f046e03ed7e1180000000001949af60832bbc800000000097c51f63eab591 <|
  consChunk 288 0x800000000011a631a812f8be800000000046bc3d151453b380000000001e6c1a971652b5 <|
  consChunk 288 0x800000000002c8a99b9b566680000000001301022ed8b72b80000000003113be74440cfe <|
  consChunk 288 0x800000000006031a684d5e73800000000005c403643eaf0980000000001885bcc3536674 <|
  consChunk 288 0x8000000000070799b480a17980000000000eab388fe6df9d80000000002595af6dc6eb6d <|
  consChunk 288 0x800000000013a981d867187580000000000851bb3ea2c73a80000000000cc14c36914f0f <|
  consChunk 288 0x80000000000004bdd307c65a80000000000f040756dfdcd2800000000011fff5ab23a9aa <|
  0x800000000001542aebd79a238000000000014e778c29c5388000000000000001c05bfa74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `800` pass. -/
theorem node0800_first : firstCheck 800 node0800 = true := by
  cega

/-- The fields `13` to `24` of the node `800` pass. -/
theorem node0800_second : fieldsCheck 13 12 800 node0800 = true := by
  cega

/-- The stored value of the node `801`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0801 : ℕ :=
  consChunk 288 0x800000000000086e2d57a5ea800000000000343862f72b757fffffffffffde8ebe6c757c <|
  consChunk 288 0x800000000000056eeb3ddd5c7ffffffffffff324529dc58f7ffffffffffff5e0450bbe30 <|
  consChunk 288 0x7ffffffffffffabb0a4e2d2480000000000005048a162f127ffffffffffffb47874fa058 <|
  consChunk 288 0x80000000000001e0e93ef2ac7ffffffffffffd7e19baf6f4800000000000028b46647c7f <|
  consChunk 288 0x7fffffffffffffb1bc0220357ffffffffffffe967ad359ea80000000000002b094aae040 <|
  consChunk 288 0x7fffffffffffff6132dedc3f80000000000002944a8135d7800000000000000a999204eb <|
  consChunk 288 0x7fffffffffffffde8d7cda9280000000000001261b554ad17fffffffffffff62e16dfcf8 <|
  consChunk 288 0x7ffffffffffffe67847958f47fffffffffffff3e244c6e2f7fffffffffffff5441980570 <|
  consChunk 288 0x80000000026fe5e4fc9243048000000004d88a05ffc9691a7fffffffffffffa99fc74d2f <|
  consChunk 288 0x80000000010be5d9b0fe2b2580000000006a4e1a6718b7b8800000000028e7247d49fa95 <|
  consChunk 288 0x80000000000f988beca7254280000000001acc0548259f5280000000009beb03dd95d99d <|
  consChunk 288 0x8000000000131b75610ae6f88000000000463b4c7577419480000000001c6fe4b5c204c8 <|
  consChunk 288 0x800000000002c7eb1ac98df88000000000141cc4903028258000000000302ebf5c58ddcf <|
  consChunk 288 0x8000000000065720199f4805800000000005c508d124265f800000000017f8d2eb54e22b <|
  consChunk 288 0x800000000007d5fff0288c1180000000000eb7db3f54d7cb80000000002539aaf79d5a2c <|
  consChunk 288 0x80000000001451908ade4c2b800000000007438f13173c4e80000000000ca238a0e662a5 <|
  consChunk 288 0x80000000000004ddd16f15f580000000000f3f735befc6db8000000000115f37463146b8 <|
  0x8000000000015487c285af7980000000000153438c91fbef8000000000000001c792a190

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `801` pass. -/
theorem node0801_first : firstCheck 801 node0801 = true := by
  cega

/-- The fields `13` to `24` of the node `801` pass. -/
theorem node0801_second : fieldsCheck 13 12 801 node0801 = true := by
  cega

/-- The stored value of the node `802`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0802 : ℕ :=
  consChunk 288 0x80000000000008ae2ac0a65e8000000000003550e73b07ac7fffffffffffdd411270c471 <|
  consChunk 288 0x80000000000005ad783194f17ffffffffffff2fc338190707ffffffffffff57815ca58b4 <|
  consChunk 288 0x7ffffffffffffaab4901bf748000000000000524d09267c87ffffffffffffb2548c1e7e5 <|
  consChunk 288 0x80000000000001de00e8e6d67ffffffffffffd6fec9e080a80000000000002b125e0f2b4 <|
  consChunk 288 0x7fffffffffffffa28073d8027ffffffffffffe90329d7c5380000000000002bfe2c8592c <|
  consChunk 288 0x7fffffffffffff67a6d0503480000000000002a794092fb08000000000000009ce0ba2be <|
  consChunk 288 0x7fffffffffffffe111735d09800000000000012a8e216d7b7fffffffffffff657649f874 <|
  consChunk 288 0x7ffffffffffffe6ad15fdb987fffffffffffff366efdfd5f7fffffffffffff41e55adc51 <|
  consChunk 288 0x80000000027675f434ff130a8000000004dd89f0ebcffabf7fffffffffffffa7e895c469 <|
  consChunk 288 0x80000000010b5136880e6a668000000000674c856d34966e80000000002af2c5551d29a9 <|
  consChunk 288 0x8000000000103024959a003480000000001c70ed2c1eccb58000000000a009dfcf2bf741 <|
  consChunk 288 0x8000000000149b8cdb38deab80000000004598760dd1f11180000000001a829b03fe9af0 <|
  consChunk 288 0x800000000002c6637b0ef18a8000000000155126746560ff80000000002f37023e7de068 <|
  consChunk 288 0x800000000006b504198bdd5d800000000005ceca6850ab6a8000000000175e71dc9c55a1 <|
  consChunk 288 0x800000000008bb86925f7c5980000000000ec3c0cf06ebc4800000000024c16cae2d517d <|
  consChunk 288 0x800000000014f76cd70d0f3880000000000641cbc91bdf0d80000000000c7bfb915d23e3 <|
  consChunk 288 0x80000000000004fe895f9f1980000000000f7ec2f8fcdde0800000000010adbe469a5c85 <|
  0x80000000000151ba3b7993098000000000015813a0a7937b8000000000000001cecd6ea0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `802` pass. -/
theorem node0802_first : firstCheck 802 node0802 = true := by
  cega

/-- The fields `13` to `24` of the node `802` pass. -/
theorem node0802_second : fieldsCheck 13 12 802 node0802 = true := by
  cega

/-- The stored value of the node `803`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0803 : ℕ :=
  consChunk 288 0x80000000000008f0b46159f0800000000000366dcb48e45f7fffffffffffdbe97c67df84 <|
  consChunk 288 0x80000000000005eee030cc287ffffffffffff2d3f87845887ffffffffffff50daae04011 <|
  consChunk 288 0x7ffffffffffffa9a7574be4d8000000000000545614423af7ffffffffffffb037d8aa892 <|
  consChunk 288 0x80000000000001db0444db2a7ffffffffffffd6286d2e18a80000000000002d83ff78aaf <|
  consChunk 288 0x7fffffffffffff92f39fe8127ffffffffffffe89d8b638b580000000000002d0a0b31e84 <|
  consChunk 288 0x7fffffffffffff6e7827880680000000000002ba8a3fce46800000000000000998238f4f <|
  consChunk 288 0x7fffffffffffffe393b23bca80000000000001303d19d9167fffffffffffff681e77460f <|
  consChunk 288 0x7ffffffffffffe6e557a1ebc7fffffffffffff2def51e47d7fffffffffffff2faea4e697 <|
  consChunk 288 0x80000000027d06a9456480f78000000004e27dba321653337fffffffffffffa5bc839987 <|
  consChunk 288 0x80000000010a99e76af8ec9c8000000000644d32c85ef87980000000002d0ff5264dcb84 <|
  consChunk 288 0x800000000010cb094ebe448e80000000001e383670c216a68000000000a420637959f555 <|
  consChunk 288 0x80000000001624708fe4a2ba800000000044d44fff7fe65c800000000018a63c3c2b8f60 <|
  consChunk 288 0x800000000002c40e89d7d0948000000000169d4712c6cdb680000000002e2d30edc659d1 <|
  consChunk 288 0x8000000000071bd50e70dd59800000000005e162fbfc54c8800000000016b83c97aaf302 <|
  consChunk 288 0x800000000009b63485eafcd680000000000ecee0cd7cfb7f8000000000242d45451a7b75 <|
  consChunk 288 0x8000000000159989fe601e5a8000000000054eaee0b6618980000000000c4f1f675fd020 <|
  consChunk 288 0x800000000000051ffde0c59180000000000fc2b3a57587cf80000000000fed2b91fd8bf6 <|
  0x8000000000014dbe0e9276638000000000015ce7136bf1bf8000000000000001d60b67a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `803` pass. -/
theorem node0803_first : firstCheck 803 node0803 = true := by
  cega

/-- The fields `13` to `24` of the node `803` pass. -/
theorem node0803_second : fieldsCheck 13 12 803 node0803 = true := by
  cega

/-- The stored value of the node `804`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0804 : ℕ :=
  consChunk 288 0x8000000000000935d81c6737800000000000378f084b41f47fffffffffffda87ca05d53a <|
  consChunk 288 0x800000000000063330076b8d7ffffffffffff2aba6e15e057ffffffffffff4a10bcd93dc <|
  consChunk 288 0x7ffffffffffffa887d5848f480000000000005663709abae7ffffffffffffae23d4d33ed <|
  consChunk 288 0x80000000000001d7fd7ccb067ffffffffffffd55f3fe0314800000000000030086927025 <|
  consChunk 288 0x7fffffffffffff832a4d0b957ffffffffffffe836aceb30380000000000002e2dc5f1c34 <|
  consChunk 288 0x7fffffffffffff7598c5baee80000000000002cd27d7ab3f800000000000000a04487e43 <|
  consChunk 288 0x7fffffffffffffe6058fe28f8000000000000137323029607fffffffffffff6ad7a42304 <|
  consChunk 288 0x7ffffffffffffe71fd8d8bbb7fffffffffffff24a24e245f7fffffffffffff1db319ee73 <|
  consChunk 288 0x80000000028395b3323741a08000000004e7659d93c9907f7fffffffffffffa30c349fb4 <|
  consChunk 288 0x800000000109bee705d2854580000000006151372a141bcb80000000002f3ef58917bc71 <|
  consChunk 288 0x800000000011690737231b738000000000202190a2e982b48000000000a82d419123dda6 <|
  consChunk 288 0x800000000017b4008ec8b4cb800000000043ef9a535988bf800000000016dcca2e929f30 <|
  consChunk 288 0x800000000002c0e8ea74e9dc800000000018001776aecb6b80000000002d120e3ea1b861 <|
  consChunk 288 0x8000000000078a92cc85e86d800000000005fcdb91f0234180000000001607f74900074d <|
  consChunk 288 0x80000000000ac3d5aaab1f1c80000000000ed9334e4483508000000000237dc17ceda8f6 <|
  consChunk 288 0x800000000016365032723d208000000000046c54e203480b80000000000c1c4361fe3aae <|
  consChunk 288 0x8000000000000542320cd88c8000000000100bf40e8d13c980000000000f1f50fe80c3ba <|
  0x80000000000149d87525749c80000000000161bd13a5bcda8000000000000001dd4b8c1d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `804` pass. -/
theorem node0804_first : firstCheck 804 node0804 = true := by
  cega

/-- The fields `13` to `24` of the node `804` pass. -/
theorem node0804_second : fieldsCheck 13 12 804 node0804 = true := by
  cega

/-- The stored value of the node `805`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0805 : ℕ :=
  consChunk 288 0x800000000000097da3f195bd80000000000038b496cbb3c07fffffffffffd91bc846449f <|
  consChunk 288 0x800000000000067a73f39f0c7ffffffffffff28343f8c1ef7ffffffffffff43241347684 <|
  consChunk 288 0x7ffffffffffffa754db41a5f80000000000005874caef76d7ffffffffffffac1a08f71d0 <|
  consChunk 288 0x80000000000001d4f79b51de7ffffffffffffd4a3f4b9c838000000000000329e9e4bee3 <|
  consChunk 288 0x7fffffffffffff733aae6ea27ffffffffffffe7ce655328c80000000000002f6a312c2c7 <|
  consChunk 288 0x7fffffffffffff7cf91587c880000000000002df6837fa99800000000000000b1edc952c <|
  consChunk 288 0x7fffffffffffffe85762349f800000000000013f75d123577fffffffffffff6d9f47034a <|
  consChunk 288 0x7ffffffffffffe75b53064c17fffffffffffff1a865822ad7fffffffffffff0c08939741 <|
  consChunk 288 0x80000000028a20ee10dcbf1d8000000004ec4188827351197fffffffffffff9fc85ee8e3 <|
  consChunk 288 0x800000000108bf5743dda93d80000000005e5992a849f69f80000000003180009e3ccf9b <|
  consChunk 288 0x80000000001209eacc3024be8000000000222c8fe3851ac08000000000ac2f1327bfdbb8 <|
  consChunk 288 0x800000000019480d5da308fe800000000042eb31e73bdf11800000000015284f5021f815 <|
  consChunk 288 0x800000000002bcf0147320cc8000000000197858072228a780000000002be67987d7224b <|
  consChunk 288 0x80000000000800312e93302a800000000006212a89ffb82a8000000000154f80332fb291 <|
  consChunk 288 0x80000000000be1fd662dcb7280000000000ee2b0eceb2a15800000000022b3aea7bfcca8 <|
  consChunk 288 0x800000000016cc21bf26833b8000000000039cb2bcdf147080000000000be4199703b085 <|
  consChunk 288 0x80000000000005652913b8078000000000105b204a07b3a380000000000e462d5fb9f98c <|
  0x80000000000146094a6ba2a08000000000016694b6886efc8000000000000001e48cd324

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `805` pass. -/
theorem node0805_first : firstCheck 805 node0805 = true := by
  cega

/-- The fields `13` to `24` of the node `805` pass. -/
theorem node0805_second : fieldsCheck 13 12 805 node0805 = true := by
  cega

/-- The stored value of the node `806`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0806 : ℕ :=
  consChunk 288 0x80000000000009c82833704080000000000039de70c9422c7fffffffffffd7a541224bf4 <|
  consChunk 288 0x80000000000006c4b940bf427ffffffffffff25ad2fe8f067ffffffffffff3c153091fe9 <|
  consChunk 288 0x7ffffffffffffa60d1830c2f80000000000005a89d819b237ffffffffffffaa1bf3dee0a <|
  consChunk 288 0x80000000000001d1ff37ad677ffffffffffffd3f725e498980000000000003545990f2fd <|
  consChunk 288 0x7fffffffffffff633ba7b8227ffffffffffffe7648774390800000000000030c021c092b <|
  consChunk 288 0x7fffffffffffff848780045680000000000002f147f5ee5a800000000000000cf3cbb08a <|
  consChunk 288 0x7fffffffffffffea78d1beb780000000000001490f38e94d7fffffffffffff7072a0d8b4 <|
  consChunk 288 0x7ffffffffffffe7966bca0d57fffffffffffff0f9b9a4ef57ffffffffffffefac4ba0126 <|
  consChunk 288 0x800000000290a69cbba6a0438000000004f110c2da5989ee7fffffffffffff9be1b637a5 <|
  consChunk 288 0x8000000001079aa311a2e01380000000005b671f832f2cc5800000000033d33781853f0c <|
  consChunk 288 0x800000000012ad835c8fd57380000000002458b26f828a028000000000b0243ed38b75af <|
  consChunk 288 0x80000000001ade6121ee2808800000000041c8064981a0808000000000138ae0b4993fa9 <|
  consChunk 288 0x800000000002b822576ffd5d80000000001b0495d877608c80000000002aab70ebbbf637 <|
  consChunk 288 0x8000000000087b9b75c117ca8000000000064e330ca63d6a80000000001490c98000d507 <|
  consChunk 288 0x80000000000d0e09acbe84e680000000000eeb52bacca834800000000021d01d9f7c8a49 <|
  consChunk 288 0x800000000017596077a3956c800000000002e1900170103180000000000ba764e1065287 <|
  consChunk 288 0x8000000000000588e63dbee7800000000010b0be20c4c67f80000000000d63e7904f7be7 <|
  0x80000000000142506e0f0ed68000000000016b6d0143dd528000000000000001ebce2c74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `806` pass. -/
theorem node0806_first : firstCheck 806 node0806 = true := by
  cega

/-- The fields `13` to `24` of the node `806` pass. -/
theorem node0806_second : fieldsCheck 13 12 806 node0806 = true := by
  cega

/-- The stored value of the node `807`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0807 : ℕ :=
  consChunk 288 0x8000000000000a15796ce10d8000000000003b0c9399d27a7fffffffffffd623f999aed4 <|
  consChunk 288 0x80000000000007120fa921e37ffffffffffff232539b9c527ffffffffffff34e46fa7e24 <|
  consChunk 288 0x7ffffffffffffa4af080759080000000000005ca25cb64af7ffffffffffffa82af5bd431 <|
  consChunk 288 0x80000000000001cf2308ba377ffffffffffffd35945e0b86800000000000037fc5a887c4 <|
  consChunk 288 0x7fffffffffffff534425c7b57ffffffffffffe6f8e234df980000000000003230768c807 <|
  consChunk 288 0x7fffffffffffff8c2ff71b188000000000000302c53f2e5a800000000000000f8e2ce28a <|
  consChunk 288 0x7fffffffffffffec5925c9a3800000000000015404b818717fffffffffffff734ebdfcc4 <|
  consChunk 288 0x7ffffffffffffe7cfb499c447fffffffffffff03e45c79a67ffffffffffffee9fca43120 <|
  consChunk 288 0x8000000002972589324cebfc8000000004f5d1b8c89a5e217fffffffffffff9748dd6244 <|
  consChunk 288 0x8000000001065092600487f38000000000587a8ac901a19980000000003638940ed9e930 <|
  consChunk 288 0x80000000001353a599c2abdd800000000026a5659bf866c68000000000b40ae904e5e3e4 <|
  consChunk 288 0x80000000001c74c77a43729d8000000000408714de90d7f3800000000012069bbb1615ea <|
  consChunk 288 0x800000000002b27ee6879cdd80000000001ca328baf302ca8000000000296211c70ca452 <|
  consChunk 288 0x800000000008fbb7d74dda2b80000000000683c4c33d610c800000000013cdd49f81e156 <|
  consChunk 288 0x80000000000e45271fbc7bb680000000000ef3121e3d177e800000000020d46369578b2b <|
  consChunk 288 0x800000000017dc732742d6928000000000023c8207cc1b5980000000000b66f6e47a8c1d <|
  consChunk 288 0x80000000000005ad6ceef5498000000000110d3983ac3a4880000000000c7ac8710a9955 <|
  0x8000000000013eadb9def8808000000000017044f58ff9248000000000000001f30e8135

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `807` pass. -/
theorem node0807_first : firstCheck 807 node0807 = true := by
  cega

/-- The fields `13` to `24` of the node `807` pass. -/
theorem node0807_second : fieldsCheck 13 12 807 node0807 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

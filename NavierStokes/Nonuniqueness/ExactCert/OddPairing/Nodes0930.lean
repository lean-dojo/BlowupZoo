/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0918
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7440` to `7447` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7440` to `7447`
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

* `node7440` to `node7447`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7440_first`, `_second` to `node7447_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7440`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7440 : ℕ :=
  consChunk 288 0x7ffffffffffff563ccfc4f827ffffffffffff190666ab6968000000000000f32452426b4 <|
  consChunk 288 0x7ffffffffffffb6c20ccd8388000000000000492a5885754800000000000065195987105 <|
  consChunk 288 0x80000000000002584fddaca47ffffffffffffec4fbc5fd9680000000000003b81d7ff844 <|
  consChunk 288 0x7fffffffffffff0efd51782880000000000001b974999c307ffffffffffffe52e699ecf8 <|
  consChunk 288 0x80000000000000caa61f9e9f80000000000000ecde73d5fa7ffffffffffffeac8b4ee246 <|
  consChunk 288 0x8000000000000053cd7012dd7fffffffffffff6b5facfca37fffffffffffffde92346a3f <|
  consChunk 288 0x80000000000000191f1e9a567fffffffffffff30cc4d491580000000000000c01cd1e5d8 <|
  consChunk 288 0x8000000000000023e227a7978000000000000010a99a78e080000000000000befe0acc11 <|
  consChunk 288 0x8000000389caae6f22c7096f8000000415d1b8992e8430e37ffffffffffffff1e69c9295 <|
  consChunk 288 0x80000000752b78b02913aff080000000d158d70d5f18cd4e8000000205540384e7c6b051 <|
  consChunk 288 0x8000000005f3dbc227c833b9800000003aeeace266245ac28000000061bb43fcf054607c <|
  consChunk 288 0x800000000c52d829ec3e62db800000001215c3377a122efe800000001e1d040dcca2eb29 <|
  consChunk 288 0x8000000003b3adefe2ac871680000000069e2d9334b1c69a8000000003b8ed59937ad0ba <|
  consChunk 288 0x800000000330c21af3c0a5f280000000001d495b51e6664b80000000040620dc997432e4 <|
  consChunk 288 0x80000000026f6bcbbb9a6b2a8000000001e25db28cd637048000000000afd8ff72325df2 <|
  consChunk 288 0x8000000000141d22793954e98000000002316417361f27b380000000002cbbdf58d4c1d8 <|
  consChunk 288 0x80000000000000089cf4a53e80000000000cec1792a2d9d28000000000bbe5328a3217a3 <|
  0x800000000009fd8a6999e6ef800000000009fa3e0b3d67b280000000000000001703ab55

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7440` pass. -/
theorem node7440_first : firstCheck 7440 node7440 = true := by
  cega

/-- The fields `13` to `24` of the node `7440` pass. -/
theorem node7440_second : fieldsCheck 13 12 7440 node7440 = true := by
  cega

/-- The stored value of the node `7441`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7441 : ℕ :=
  consChunk 288 0x7ffffffffffff57143ad9fb67ffffffffffff1aca9db68c58000000000000f0bac9b62ac <|
  consChunk 288 0x7ffffffffffffb74a1f26ef8800000000000048d028bfc0b800000000000064ce19d23ff <|
  consChunk 288 0x8000000000000257d76c2e937ffffffffffffec5e8b8c70a80000000000003b3d0931c4b <|
  consChunk 288 0x7fffffffffffff1046f9d49680000000000001b4fda9cc6c7ffffffffffffe560a15b951 <|
  consChunk 288 0x80000000000000cbd4b29e3380000000000000eb66f09e977ffffffffffffeacda0cbbc8 <|
  consChunk 288 0x8000000000000051d6e69adc7fffffffffffff6c752ebecb7fffffffffffffde8e928a90 <|
  consChunk 288 0x8000000000000018d8e5b89a7fffffffffffff33a7546ecd80000000000000be3c1150d5 <|
  consChunk 288 0x8000000000000024bd18f5b0800000000000000fc32330e780000000000000c040518553 <|
  consChunk 288 0x800000038c624fe6d20a4d99800000041a7fc57ba6d2729d7ffffffffffffff226fbb4ee <|
  consChunk 288 0x80000000758d05faa16a7eff80000000d27cb73a0020151b80000002078e8ca895d6e6d4 <|
  consChunk 288 0x8000000005fd41e0c193e840800000003b4190d98450936f8000000061e953184f0ba819 <|
  consChunk 288 0x800000000c5526842b80fdc8800000001216424d6fc8d1ef800000001e524761c6e91ee3 <|
  consChunk 288 0x8000000003b7c3fca4cc61958000000006aec611e52526c28000000003be07802b2ef018 <|
  consChunk 288 0x80000000032eab3ed684bad380000000001d617d2fa663af80000000040f5d1f30ea4e77 <|
  consChunk 288 0x80000000026f83877b5d1ee08000000001e2e8b713ec7bb18000000000ae13deed931fc8 <|
  consChunk 288 0x800000000013f01fdec49c0f80000000023a5b2a4cc0695c80000000002c9f8ad2555b6d <|
  consChunk 288 0x8000000000000008735dfb3d80000000000cefe23bd6c5048000000000bc171678b884df <|
  0x800000000009fb40446d7810800000000009f7ff9de819dd800000000000000016c77c7e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7441` pass. -/
theorem node7441_first : firstCheck 7441 node7441 = true := by
  cega

/-- The fields `13` to `24` of the node `7441` pass. -/
theorem node7441_second : fieldsCheck 13 12 7441 node7441 = true := by
  cega

/-- The stored value of the node `7442`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7442 : ℕ :=
  consChunk 288 0x7ffffffffffff57ef1e320ba7ffffffffffff1c8fd884f2a8000000000000ee537e2f26e <|
  consChunk 288 0x7ffffffffffffb7d2d5c109880000000000004874ae7263e8000000000000647fe36d333 <|
  consChunk 288 0x80000000000002574a1956577ffffffffffffec6e1451b0d80000000000003af68038436 <|
  consChunk 288 0x7fffffffffffff119e4cbb3180000000000001b083f8ca9d7ffffffffffffe59272c4cfd <|
  consChunk 288 0x80000000000000ccfc30bb8880000000000000e9ec4364377ffffffffffffead400a4dc9 <|
  consChunk 288 0x800000000000004fee7e7b1b7fffffffffffff6d80c670707fffffffffffffde947c77c0 <|
  consChunk 288 0x80000000000000189b8b93267fffffffffffff368c6ed85f80000000000000bc5c7a0c09 <|
  consChunk 288 0x8000000000000025a6fc384a800000000000000edee7981680000000000000c167d9d8a2 <|
  consChunk 288 0x800000038f09aa0be96ce3ed800000041f341084445da2d17ffffffffffffff271c53200 <|
  consChunk 288 0x8000000075f1ab7328f3974180000000d3a54ccf1e29af328000000209d1a6f2793b2934 <|
  consChunk 288 0x800000000606c5904e6d2b04800000003b94d5f2fc293b75800000006218743450370f77 <|
  consChunk 288 0x800000000c573ebef7886b9b8000000012177f3b8534587d800000001e88b19d82a9d410 <|
  consChunk 288 0x8000000003bbe87a230a7ce98000000006bf6f7be39455738000000003c3034ff791f634 <|
  consChunk 288 0x80000000032cca1ddd344ccd80000000001d75f0e4fce4b6800000000418ef5d3fbb60f9 <|
  consChunk 288 0x80000000026f5518837b871f8000000001e371d0dab361b68000000000ac61b260b19245 <|
  consChunk 288 0x800000000013c46a77e2ebe880000000024369e57656275b80000000002c886d8b2fede3 <|
  consChunk 288 0x80000000000000084a9b68bb80000000000cf0c260a0e30b8000000000bc6c0f4a14e3b9 <|
  0x800000000009f8ec1eb3e51f800000000009f5b6f6c853898000000000000000168bcfa3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7442` pass. -/
theorem node7442_first : firstCheck 7442 node7442 = true := by
  cega

/-- The fields `13` to `24` of the node `7442` pass. -/
theorem node7442_second : fieldsCheck 13 12 7442 node7442 = true := by
  cega

/-- The stored value of the node `7443`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7443 : ℕ :=
  consChunk 288 0x7ffffffffffff58cd6e505f57ffffffffffff1e56158d6528000000000000ebee688a037 <|
  consChunk 288 0x7ffffffffffffb85c2e955a180000000000004817eba1a178000000000000642ebde05c5 <|
  consChunk 288 0x8000000000000256a7e1047d7ffffffffffffec7e548ab2b80000000000003aae4389002 <|
  consChunk 288 0x7fffffffffffff1302eb2cec80000000000001ac07dd577c7ffffffffffffe5c3e1c6e10 <|
  consChunk 288 0x80000000000000ce1c23077e80000000000000e86e86ce197ffffffffffffeadbd17ba9c <|
  consChunk 288 0x800000000000004e1448da0c7fffffffffffff6e82b86c877fffffffffffffdea395bd14 <|
  consChunk 288 0x800000000000001866f01e3b7fffffffffffff397abba90380000000000000ba7e147c8e <|
  consChunk 288 0x80000000000000269eebd318800000000000000dfd73e73380000000000000c2749c49d5 <|
  consChunk 288 0x8000000391c07727b38571e98000000423ee58952014a2467ffffffffffffff2c69645c3 <|
  consChunk 288 0x80000000765966a87942932680000000d4d296463dc69d9d800000020c1d423a55797abf <|
  consChunk 288 0x800000000610662584d14efd800000003be87707fb6dff35800000006248a668eecf36c5 <|
  consChunk 288 0x800000000c592303d42cfe848000000012197c2374597494800000001ec040e8142d70e2 <|
  consChunk 288 0x8000000003c01b801a6a81e68000000006d0265f8088e4308000000003c7dfeff2c38278 <|
  consChunk 288 0x80000000032b1fa86936cd1b80000000001d86960b2137f2800000000422d71575634069 <|
  consChunk 288 0x80000000026ee191e9f71a618000000001e3f8f076b9ef138000000000aac387b52bbc44 <|
  consChunk 288 0x8000000000139a82f5dc7d9980000000024c8d4b2d38046d80000000002c768194e226ee <|
  consChunk 288 0x800000000000000822a8463180000000000cee7dea00c7448000000000bce44d4c07f075 <|
  0x800000000009f68d99f3f070800000000009f363b8de87ed80000000000000001650a40f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7443` pass. -/
theorem node7443_first : firstCheck 7443 node7443 = true := by
  cega

/-- The fields `13` to `24` of the node `7443` pass. -/
theorem node7443_second : fieldsCheck 13 12 7443 node7443 = true := by
  cega

/-- The stored value of the node `7444`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7444 : ℕ :=
  consChunk 288 0x7ffffffffffff59af1c64b017ffffffffffff201d4f9c9018000000000000e98b855320c <|
  consChunk 288 0x7ffffffffffffb8e624ae32e800000000000047b9e553d58800000000000063dab3b8f2a <|
  consChunk 288 0x8000000000000255f0e89da37ffffffffffffec8f491897980000000000003a645c1ea2a <|
  consChunk 288 0x7fffffffffffff147464d33f80000000000001a789c9e9447ffffffffffffe5f4f001936 <|
  consChunk 288 0x80000000000000cf342b176980000000000000e6edd1c0827ffffffffffffeae50e8e191 <|
  consChunk 288 0x800000000000004c4863af3b7fffffffffffff6f7b3fa48c7fffffffffffffdebb8eb5db <|
  consChunk 288 0x80000000000000183ae4af737fffffffffffff3c714e8e1a80000000000000b8a0e6068a <|
  consChunk 288 0x8000000000000027a403aac2800000000000000d1f44b10180000000000000c3669ed04f <|
  consChunk 288 0x8000000394868ae5a88a92d28000000428ae749d945a024c7ffffffffffffff32511ad0e <|
  consChunk 288 0x8000000076c43c007fed6a2c80000000d6049bfd84a77e0f800000020e71608d2ece869e <|
  consChunk 288 0x80000000061a2362793dacff800000003c3c72f842454178800000006279eed8835a7875 <|
  consChunk 288 0x800000000c5ad6c01381b3d380000000121c3cb128786347800000001ef8f5aafffd7f5b <|
  consChunk 288 0x8000000003c45d3099c9d2e98000000006e0e7f9aa635bbb8000000003cc9cfb6f55884a <|
  consChunk 288 0x800000000329acfefba0bf0e80000000001d934bbc6da70780000000042d141dccbb040e <|
  consChunk 288 0x80000000026e2a7f75604b408000000001e47e10cacd2e6b8000000000a93a763961feb9 <|
  consChunk 288 0x80000000001372e4c233ca12800000000255c26e9850df0180000000002c69bc698726bc <|
  consChunk 288 0x8000000000000007fb80097680000000000ce8df5fa3d5438000000000bd80128382c52c <|
  0x800000000009f42488460b27800000000009f105b7b2cdfa80000000000000001615f907

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7444` pass. -/
theorem node7444_first : firstCheck 7444 node7444 = true := by
  cega

/-- The fields `13` to `24` of the node `7444` pass. -/
theorem node7444_second : fieldsCheck 13 12 7444 node7444 = true := by
  cega

/-- The stored value of the node `7445`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7445 : ℕ :=
  consChunk 288 0x7ffffffffffff5a9416f34bf7ffffffffffff21e57e7b9cc8000000000000e72ad42b295 <|
  consChunk 288 0x7ffffffffffffb970b0adf728000000000000475aa302c2a80000000000006383d1f5345 <|
  consChunk 288 0x80000000000002552577b25c7ffffffffffffeca0ee0b2ca80000000000003a18d501827 <|
  consChunk 288 0x7fffffffffffff15f23b488f80000000000001a30a4766557ffffffffffffe6259d2ba5c <|
  consChunk 288 0x80000000000000d043ff296d80000000000000e56a37b7f27ffffffffffffeaefb19c350 <|
  consChunk 288 0x800000000000004a8af6e8ec7fffffffffffff706a8f92867fffffffffffffdedc22b9c8 <|
  consChunk 288 0x8000000000000018172ddbdc7fffffffffffff3f6f32676a80000000000000b6c4f16e95 <|
  consChunk 288 0x8000000000000028b560f131800000000000000c44c885ed80000000000000c43df35e7c <|
  consChunk 288 0x80000003975bcd969df0fe17800000042d745011ca527c7f7ffffffffffffff38cde8683 <|
  consChunk 288 0x80000000773234febdaa8ed380000000d73b6db19c510bfb8000000210ce12736efa11a2 <|
  consChunk 288 0x800000000623fd5cc169c128800000003c90cbf03042b7b28000000062ac5785b25cf752 <|
  consChunk 288 0x800000000c5c5e6b70cb8fe780000000121fc5a57fc6aee0800000001f32d1eca5759939 <|
  consChunk 288 0x8000000003c8adb67a36f94c8000000006f1b21825a246758000000003d13a754cb903e9 <|
  consChunk 288 0x80000000032873607e5fcde780000000001d9bf029eed764800000000437a684f4badc90 <|
  consChunk 288 0x80000000026d31d9ab7034468000000001e50135922f2aa88000000000a7c7925fb776a5 <|
  consChunk 288 0x8000000000134e08577abb4680000000025f066dfa2b14db80000000002c621183f3cfdb <|
  consChunk 288 0x8000000000000007d51e44ec80000000000cdfb762ad942a8000000000be3fadffda9da6 <|
  0x800000000009f1b0f936439b800000000009ee9d04371463800000000000000015dbcdd0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7445` pass. -/
theorem node7445_first : firstCheck 7445 node7445 = true := by
  cega

/-- The fields `13` to `24` of the node `7445` pass. -/
theorem node7445_second : fieldsCheck 13 12 7445 node7445 = true := by
  cega

/-- The stored value of the node `7446`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7446 : ℕ :=
  consChunk 288 0x7ffffffffffff5b7c4b04b2c7ffffffffffff23ae98189b38000000000000e4cc56a6288 <|
  consChunk 288 0x7ffffffffffffb9fbc9d21a9800000000000046fa2d905d18000000000000632a26f1094 <|
  consChunk 288 0x800000000000025445e9c2657ffffffffffffecb33ef3b78800000000000039cbba5ffa1 <|
  consChunk 288 0x7fffffffffffff177be8a8f0800000000000019e89eabc3b7ffffffffffffe655e7dac6e <|
  consChunk 288 0x80000000000000d14b6297a880000000000000e3e3c9d69d7ffffffffffffeafbb3774cb <|
  consChunk 288 0x8000000000000048dc2e614d7fffffffffffff7150d7ec2a7fffffffffffffdf05140ba1 <|
  consChunk 288 0x8000000000000017fb8766037fffffffffffff42736e779480000000000000b4ea37db2e <|
  consChunk 288 0x8000000000000029d221b631800000000000000b6e63906780000000000000c4fab56ae4 <|
  consChunk 288 0x800000039a4032ddd5bac2bf80000004323fe2e39ed1372e7ffffffffffffff3fda593e6 <|
  consChunk 288 0x8000000077a35d66a3c41f6b80000000d8771e4a222ceabe8000000213336fe7527e684b <|
  consChunk 288 0x80000000062df45167eb638f800000003ce585f439a324f28000000062dfed13bb313bcf <|
  consChunk 288 0x800000000c5dbf1829e2821b8000000012241c1e4b5cacf4800000001f6dd84bc438c8b6 <|
  consChunk 288 0x8000000003cd0d41d016471880000000070282dafbee0d698000000003d5b8a721d4dc9a <|
  consChunk 288 0x800000000327740ec4c3580880000000001da0619fca65c48000000004428e64e46d7812 <|
  consChunk 288 0x80000000026bf9ebe615fe078000000001e58268244eff5f8000000000a66bddbd8bf365 <|
  consChunk 288 0x8000000000132c6547f88357800000000268566660a6e6b780000000002c5f74e093b216 <|
  consChunk 288 0x8000000000000007af7ea6c380000000000cd2dec52179778000000000bf23752876c312 <|
  0x800000000009ef333075691c800000000009ec29e378864c800000000000000015a221ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7446` pass. -/
theorem node7446_first : firstCheck 7446 node7446 = true := by
  cega

/-- The fields `13` to `24` of the node `7446` pass. -/
theorem node7446_second : fieldsCheck 13 12 7446 node7446 = true := by
  cega

/-- The stored value of the node `7447`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7447 : ℕ :=
  consChunk 288 0x7ffffffffffff5c67a5929a27ffffffffffff257891e91048000000000000e2700eeaf6f <|
  consChunk 288 0x7ffffffffffffba876733610800000000000046988dff92b800000000000062cdc1162f4 <|
  consChunk 288 0x8000000000000253529c849a7ffffffffffffecc6374e3c98000000000000397d186e292 <|
  consChunk 288 0x7fffffffffffff1910e7d4f1800000000000019a0947d1da7ffffffffffffe685ce80111 <|
  consChunk 288 0x80000000000000d24a1c690c80000000000000e25a9869c47ffffffffffffeb090cb8255 <|
  consChunk 288 0x80000000000000473c32191e7fffffffffffff722e492d8a7fffffffffffffdf362681a0 <|
  consChunk 288 0x8000000000000017e7a959d87fffffffffffff457d0ce5de80000000000000b310ba3ccc <|
  consChunk 288 0x800000000000002af9646bc1800000000000000a9c744b9a80000000000000c59d070edd <|
  consChunk 288 0x800000039d33adc98edc4dd080000004371126b6de56a58b7ffffffffffffff4770d8d91 <|
  consChunk 288 0x800000007817bfd75d5c329480000000d9b7bedd84facb518000000215a18f7bfe6bb5af <|
  consChunk 288 0x800000000638086fe94b5cea800000003d3aa500a972a4c8800000006314bbecf1113c3c <|
  consChunk 288 0x800000000c5efde4b060054b80000000122944c3bd21c4bf800000001faa0ad2fa07c753 <|
  consChunk 288 0x8000000003d17c0315f9ce22800000000713586234469ff48000000003da17f35d0ec6cd <|
  consChunk 288 0x800000000326b02f4aeabdbb80000000001da080cae63aa580000000044dcbafd9236198 <|
  consChunk 288 0x80000000026a8531cd112ec28000000001e601b32263419a8000000000a52837046592b9 <|
  consChunk 288 0x8000000000130e732cb5f169800000000271af63714411c180000000002c61dcf67b3738 <|
  consChunk 288 0x80000000000000078a9cf82e80000000000cc238deaf37378000000000c02bbc76de3e2a <|
  0x800000000009ecab960cfb5a800000000009e9acbed3b7d080000000000000001568f3da

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7447` pass. -/
theorem node7447_first : firstCheck 7447 node7447 = true := by
  cega

/-- The fields `13` to `24` of the node `7447` pass. -/
theorem node7447_second : fieldsCheck 13 12 7447 node7447 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

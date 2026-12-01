/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0968
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7840` to `7847` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7840` to `7847`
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

* `node7840` to `node7847`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7840_first`, `_second` to `node7847_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7840`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7840 : ℕ :=
  consChunk 288 0x7fffffffffffff6ed20ebf847fffffffffffff6934abda3e8000000000000093a56f2698 <|
  consChunk 288 0x7fffffffffffffbc1bba0537800000000000005b08791fa68000000000000074553c67ae <|
  consChunk 288 0x800000000000001de0630e227ffffffffffffff1e5a4068a800000000000002c735c38ea <|
  consChunk 288 0x7ffffffffffffff85423db16800000000000000eaaf8c41b7fffffffffffffec372b535f <|
  consChunk 288 0x800000000000000d0104823d800000000000000910a5f7f67ffffffffffffff2b90fda3b <|
  consChunk 288 0x8000000000000007053106db7ffffffffffffff3197acf668000000000000000f858f11d <|
  consChunk 288 0x80000000000000010312cdf97ffffffffffffff4de9693d580000000000000069a70d3ce <|
  consChunk 288 0x80000000000000060f9049ca8000000000000000527f1fdb8000000000000009ebb36413 <|
  consChunk 288 0x80000001eaa7eaad677b491180000001cdd54b812456858f7ffffffffffffffe78a9f4d6 <|
  consChunk 288 0x80000000d6d959beac9643528000000129a9e325eef43b9c80000001adab81d4f381b7ba <|
  consChunk 288 0x800000000aec7d7e861b2f36800000005fea60ebde97fe0b800000009c2ba7d08c980978 <|
  consChunk 288 0x80000000119af1355de782d18000000023f7d2f6d9462a18800000003f15334126bff51d <|
  consChunk 288 0x8000000001ef41811e032f9a80000000091ca395f488f01680000000058540055d403942 <|
  consChunk 288 0x8000000004df08fbc1f31468800000000024ee2ca9e1372f80000000068fbcae345e88b3 <|
  consChunk 288 0x800000000273c495863ebd07800000000291d56ee572c732800000000110d948cb12e124 <|
  consChunk 288 0x80000000003e5d3d141eb7008000000003597a9a67997b9f800000000060cfe40f885932 <|
  consChunk 288 0x80000000000000001a455e42800000000030c9d9e7a4b332800000000254c4e97b7b3930 <|
  0x800000000004e15e136d94c0800000000004e0bc5a028546800000000000000001f5a25a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7840` pass. -/
theorem node7840_first : firstCheck 7840 node7840 = true := by
  cega

/-- The fields `13` to `24` of the node `7840` pass. -/
theorem node7840_second : fieldsCheck 13 12 7840 node7840 = true := by
  cega

/-- The stored value of the node `7841`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7841 : ℕ :=
  consChunk 288 0x7fffffffffffff6e2c907f767fffffffffffff68abcdcce680000000000000940f407819 <|
  consChunk 288 0x7fffffffffffffbb254355d0800000000000005befab450c80000000000000751ce6a904 <|
  consChunk 288 0x800000000000001e9388a96e7ffffffffffffff197171882800000000000002d4e4b0ff8 <|
  consChunk 288 0x7ffffffffffffff83e3e6e32800000000000000ee9b7f47c7fffffffffffffebc0a7d213 <|
  consChunk 288 0x800000000000000d0c0e0add80000000000000093c09281d7ffffffffffffff2a0c6ff68 <|
  consChunk 288 0x800000000000000703594ab17ffffffffffffff304d051488000000000000000ebc3c5bd <|
  consChunk 288 0x80000000000000010495fe607ffffffffffffff4c6b108578000000000000006aaf5738e <|
  consChunk 288 0x80000000000000063bb107a380000000000000004493aa52800000000000000a162459c6 <|
  consChunk 288 0x80000001e3b103bbb8164f3380000001c71e8f80d8bd02447ffffffffffffffe89815047 <|
  consChunk 288 0x80000000d4632e78d83a4dd88000000125e97a2fe4bca52a80000001a7da25c04638158b <|
  consChunk 288 0x800000000ad73bd38f86a2ac800000005f1c8def19910278800000009a9930a1202eb76a <|
  consChunk 288 0x80000000118a8bf77d7923918000000023cd7dd35d11845a800000003ead608fbe47d1c2 <|
  consChunk 288 0x8000000001e76a1af40e36558000000009144d3f78d32d76800000000581056c41f82785 <|
  consChunk 288 0x8000000004cee55e6e6e8a8c800000000024c5d4a5fc902080000000068489e7d1882566 <|
  consChunk 288 0x80000000026cb66275ace1aa800000000284ea9be507345b800000000110b619538796ab <|
  consChunk 288 0x80000000003dd5e1ea47305180000000034b3df8a6755c8f80000000005f53b1d62aca5d <|
  consChunk 288 0x80000000000000001a2334d480000000003083580097796980000000024b4d985380de8d <|
  0x800000000004d6b82acf9a6f800000000004d61679e8234f800000000000000001f3353a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7841` pass. -/
theorem node7841_first : firstCheck 7841 node7841 = true := by
  cega

/-- The fields `13` to `24` of the node `7841` pass. -/
theorem node7841_second : fieldsCheck 13 12 7841 node7841 = true := by
  cega

/-- The stored value of the node `7842`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7842 : ℕ :=
  consChunk 288 0x7fffffffffffff6d91f8f91a7fffffffffffff682de4f22080000000000000946ecf55e8 <|
  consChunk 288 0x7fffffffffffffba34ddd50c800000000000005cceeceb168000000000000075db19efc4 <|
  consChunk 288 0x800000000000001f452035037ffffffffffffff1499efbf6800000000000002e259a6271 <|
  consChunk 288 0x7ffffffffffffff827eb0b82800000000000000f28dfe4e57fffffffffffffeb4a34b426 <|
  consChunk 288 0x800000000000000d16be078d80000000000000096694433c7ffffffffffffff28841a7da <|
  consChunk 288 0x800000000000000700e0cdbe7ffffffffffffff2f137bf1e8000000000000000df6e9cee <|
  consChunk 288 0x8000000000000001062e11fc7ffffffffffffff4b05729df8000000000000006ba9a349f <|
  consChunk 288 0x800000000000000666ed01b4800000000000000036cef282800000000000000a3eeafd2c <|
  consChunk 288 0x80000001dcc168e249d6969080000001c0701a0fe28a06fe7ffffffffffffffe9a875922 <|
  consChunk 288 0x80000000d1ebc942a0fa7cab800000012229c1f6f733da1d80000001a20cdfa48925c4fe <|
  consChunk 288 0x800000000ac1b244d292370b800000005e4c8e411d546c098000000099047e1900c0bbb9 <|
  consChunk 288 0x800000001179d9c4a8016f698000000023a23076553f6503800000003e43c7e6c4396b7e <|
  consChunk 288 0x8000000001dfa53be3037f8280000000090bfccf2203ede180000000057cbd3101509000 <|
  consChunk 288 0x8000000004beec36f5133fc5800000000024a4be79384f74800000000679742996ec49b9 <|
  consChunk 288 0x800000000265c40c641c88e38000000002781a13fbda5f668000000001109704472ea762 <|
  consChunk 288 0x80000000003d4bbac503d46f80000000033d1bde5c65d56b80000000005dd191530140d9 <|
  consChunk 288 0x80000000000000001a00c1108000000000303bba6387c4d1800000000241c6e28bb02ed2 <|
  0x800000000004cc10c66b9486800000000004cb6f20028a6a800000000000000001f0c5d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7842` pass. -/
theorem node7842_first : firstCheck 7842 node7842 = true := by
  cega

/-- The fields `13` to `24` of the node `7842` pass. -/
theorem node7842_second : fieldsCheck 13 12 7842 node7842 = true := by
  cega

/-- The stored value of the node `7843`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7843 : ℕ :=
  consChunk 288 0x7fffffffffffff6d022a615d7fffffffffffff67bacd262f8000000000000094c4412bc8 <|
  consChunk 288 0x7fffffffffffffb94a8e195a800000000000005da643c40580000000000000768fe7a554 <|
  consChunk 288 0x800000000000001ff51e97d77ffffffffffffff0fd400c99800000000000002ef93f9d73 <|
  consChunk 288 0x7ffffffffffffff811246e19800000000000000f6873947c7fffffffffffffead3d7234e <|
  consChunk 288 0x800000000000000d212516ee80000000000000099047173b7ffffffffffffff26f736c94 <|
  consChunk 288 0x8000000000000006fdd50df17ffffffffffffff2dea4abe28000000000000000d35fdc6b <|
  consChunk 288 0x800000000000000107d8b52e7ffffffffffffff49b7e60e38000000000000006c961984e <|
  consChunk 288 0x8000000000000006913a7b2380000000000000002932d513800000000000000a6606d052 <|
  consChunk 288 0x80000001d5d9394131c44c5780000001b9ca03c3d024a7177ffffffffffffffeabb76982 <|
  consChunk 288 0x80000000cf733e3eb478119c800000011e6ad52f6b117468800000019c43d0ddc572365e <|
  consChunk 288 0x800000000aabe119645fab86800000005d7a66ad2979fd7a80000000976d9d4fdf15fa0f <|
  consChunk 288 0x800000001168d75aa8715c0a800000002375e670634b769b800000003dd867ab43ddfd51 <|
  consChunk 288 0x8000000001d7f2d809eb5603800000000903b10c976502468000000005786666ff268937 <|
  consChunk 288 0x8000000004af1d40d9df7bff8000000000248b5fd7d3e06080000000066e7b6900222bcc <|
  consChunk 288 0x80000000025eed5a157c4a5980000000026b649516c30ae78000000001107c9fbb7e9629 <|
  consChunk 288 0x80000000003cbe94b5eab19180000000032f15e740ed358880000000005c49c871fd03c8 <|
  consChunk 288 0x800000000000000019de036880000000002ff2ed912a62c38000000002383398eb81c359 <|
  0x800000000004c1680db7cfa8800000000004c0c673cb2bbb800000000000000001ee542f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7843` pass. -/
theorem node7843_first : firstCheck 7843 node7843 = true := by
  cega

/-- The fields `13` to `24` of the node `7843` pass. -/
theorem node7843_second : fieldsCheck 13 12 7843 node7843 = true := by
  cega

/-- The stored value of the node `7844`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7844 : ℕ :=
  consChunk 288 0x7fffffffffffff6c7d3f54f77fffffffffffff67529da55980000000000000950f822a3a <|
  consChunk 288 0x7fffffffffffffb8667f6d95800000000000005e758aba7680000000000000773b30ea59 <|
  consChunk 288 0x8000000000000020a35adef77ffffffffffffff0b20a2a4d800000000000002fc90f3d69 <|
  consChunk 288 0x7ffffffffffffff7f9f1bda8800000000000000fa861d6e67fffffffffffffea5dade8d4 <|
  consChunk 288 0x800000000000000d2b4556638000000000000009b91f069a7ffffffffffffff25660b827 <|
  consChunk 288 0x8000000000000006fa3aa57f7ffffffffffffff2cd145b4a8000000000000000c799f448 <|
  consChunk 288 0x800000000000000109962e527ffffffffffffff488256d808000000000000006d74b42c4 <|
  consChunk 288 0x8000000000000006ba8ada2e80000000000000001bc41cd2800000000000000a8b706e25 <|
  consChunk 288 0x80000001cef8c2f8b0103dcf80000001b32c90ae0b71b8937ffffffffffffffebd0a60f8 <|
  consChunk 288 0x80000000ccf9b949a8787a60800000011aaced25c922c30880000001967f44bafaa98050 <|
  consChunk 288 0x800000000a95ca18a0e520ca800000005ca628a0caf1fa8b8000000095d4ae30b4ae681e <|
  consChunk 288 0x80000000115783cc97d06a63800000002348a078937eac88800000003d6b4730bde2432c <|
  consChunk 288 0x8000000001d0531f6cd1dad38000000008fb69ad350723a580000000057400b6130adcaf <|
  consChunk 288 0x80000000049f78f565245a9880000000002479f394e8e0d2800000000663a035c7f07b2c <|
  consChunk 288 0x8000000002583252cc796d2f80000000025ecb1d10fc79d4800000000110674746ccb156 <|
  consChunk 288 0x80000000003c2e28c08d732e8000000003212e17a0ad072480000000005abc782e63105a <|
  consChunk 288 0x800000000000000019bafc5680000000002fa8da2845760c80000000022e96d404af67c5 <|
  0x800000000004b6be330b25a3800000000004b61ca79bf884800000000000000001ebe058

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7844` pass. -/
theorem node7844_first : firstCheck 7844 node7844 = true := by
  cega

/-- The fields `13` to `24` of the node `7844` pass. -/
theorem node7844_second : fieldsCheck 13 12 7844 node7844 = true := by
  cega

/-- The stored value of the node `7845`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7845 : ℕ :=
  consChunk 288 0x7fffffffffffff6c0382c1027fffffffffffff66f5a0a1058000000000000095504d4da1 <|
  consChunk 288 0x7fffffffffffffb788fdfd72800000000000005f3c7849fa8000000000000077dcada313 <|
  consChunk 288 0x80000000000000214f92ce807ffffffffffffff06816f88b800000000000003094c1d0f2 <|
  consChunk 288 0x7ffffffffffffff7e264a695800000000000000fe8886a487fffffffffffffe9e7ed825c <|
  consChunk 288 0x800000000000000d35149a9e8000000000000009e1173f157ffffffffffffff23d1c324f <|
  consChunk 288 0x8000000000000006f60eca3a7ffffffffffffff2bc8c59c28000000000000000bc1c1f8b <|
  consChunk 288 0x80000000000000010b68c2027ffffffffffffff47652e1958000000000000006e4543f41 <|
  consChunk 288 0x8000000000000006e2cb5acf80000000000000000e89d95d800000000000000aaf1a9997 <|
  consChunk 288 0x80000001c8207ccd1875d3c880000001ac982a90e404bdc37ffffffffffffffece77313f <|
  consChunk 288 0x80000000ca7f7aa88d58c7248000000116f05d725f11eefc8000000190bfaab002e534dc <|
  consChunk 288 0x800000000a7f70586235b58e800000005bcff07af946c6a2800000009439e0e54d56676a <|
  consChunk 288 0x800000001145e0234fb0133c80000000231a63b5e0c657d2800000003cfc758bd215799d <|
  consChunk 288 0x8000000001c8c679be32dd9f8000000008f32717dcf611cc80000000056f8c37ddb26fe9 <|
  consChunk 288 0x800000000490006aba1c8e8f8000000000247079b7a459be800000000658e3842d62b5b4 <|
  consChunk 288 0x800000000251931ab3ddb8fe8000000002524ee537a438df8000000001105704f842d08f <|
  consChunk 288 0x80000000003b9a15f99b0e3880000000031366c3225c70768000000000592998ea198f07 <|
  consChunk 288 0x80000000000000001997ac5f80000000002f5d5fa34641ea800000000224f3e628a86409 <|
  0x800000000004ac136c768ece800000000004ab71f188f354800000000000000001e96a58

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7845` pass. -/
theorem node7845_first : firstCheck 7845 node7845 = true := by
  cega

/-- The fields `13` to `24` of the node `7845` pass. -/
theorem node7845_second : fieldsCheck 13 12 7845 node7845 = true := by
  cega

/-- The stored value of the node `7846`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7846 : ℕ :=
  consChunk 288 0x7fffffffffffff6b955d11ba7fffffffffffff66a43f8be88000000000000095863f469b <|
  consChunk 288 0x7fffffffffffffb6b269b39d800000000000005ffaacf5d6800000000000007873fcb19b <|
  consChunk 288 0x8000000000000021f974f15d7ffffffffffffff01f85f8db80000000000000315bff23dc <|
  consChunk 288 0x7ffffffffffffff7ca953c10800000000000001028baa9767fffffffffffffe972d7928f <|
  consChunk 288 0x800000000000000d3e8147b3800000000000000a082970257ffffffffffffff223c12be3 <|
  consChunk 288 0x8000000000000006f14a70477ffffffffffffff2ad17413c8000000000000000b0e3d18a <|
  consChunk 288 0x80000000000000010d539bee7ffffffffffffff46611c91e8000000000000006f077dddc <|
  consChunk 288 0x800000000000000709e6c7958000000000000000018c24b9800000000000000ad0f4bb25 <|
  consChunk 288 0x80000001c150f6d91f36225e80000001a60d52c682e8395b7ffffffffffffffedff3e1a6 <|
  consChunk 288 0x80000000c804cf49e6c8dd3780000001133589ef8d63449b800000018b058899cd2b5b82 <|
  consChunk 288 0x800000000a68d7c3cc3a8a46800000005af7e183dd887cc080000000929d6fc17d3cde74 <|
  consChunk 288 0x800000001133ee8e700b42138000000022eb38144f748c9c800000003c8c06bdde0e715e <|
  consChunk 288 0x8000000001c14d7597e55ddc8000000008eae9fe65d1e15880000000056b093aa8b2dd81 <|
  consChunk 288 0x800000000480b5103523a1608000000000246ec4359f369780000000064e4660391e8fcc <|
  consChunk 288 0x80000000024b0fc9d74db02d800000000245f14efe8015a28000000001104b8ef5469977 <|
  consChunk 288 0x80000000003b01e1bd78c247800000000305c25be2afffd48000000000579101aa50bafd <|
  consChunk 288 0x80000000000000001974141380000000002f104fa9e5315380000000021b4e3d0b90946f <|
  0x800000000004a167f219c856800000000004a0c689b4d5fb800000000000000001e6f239

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7846` pass. -/
theorem node7846_first : firstCheck 7846 node7846 = true := by
  cega

/-- The fields `13` to `24` of the node `7846` pass. -/
theorem node7846_second : fieldsCheck 13 12 7846 node7846 = true := by
  cega

/-- The stored value of the node `7847`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7847 : ℕ :=
  consChunk 288 0x7fffffffffffff6b333ad6fe7fffffffffffff665ee87f6b8000000000000095b0f00ed3 <|
  consChunk 288 0x7fffffffffffffb5e324b4888000000000000060afc6a6c8800000000000007900b9c1ff <|
  consChunk 288 0x8000000000000022a0adec2d7fffffffffffffefd8775dbc80000000000000321e6d178d <|
  consChunk 288 0x7ffffffffffffff7b29c8ed7800000000000001068ca5d457fffffffffffffe8feaf9446 <|
  consChunk 288 0x800000000000000d4778b394800000000000000a2e4ed8ed7ffffffffffffff20a6c497d <|
  consChunk 288 0x8000000000000006ebe65bf77ffffffffffffff29ec063ea8000000000000000a5ee7e0d <|
  consChunk 288 0x80000000000000010f597b087ffffffffffffff4576d40b08000000000000006fbb0f979 <|
  consChunk 288 0x80000000000000072fc7d7c37ffffffffffffffff4d29dd7800000000000000af0ee3ec7 <|
  consChunk 288 0x80000001ba8ac5a8bbe7f63e800000019f8c8eefda93f7b07ffffffffffffffef176cfe6 <|
  consChunk 288 0x80000000c58a064bd39e1626800000010f7cd926cdccb3278000000185516817ef5d0277 <|
  consChunk 288 0x800000000a520474e00cfeef800000005a1e206d2027d7da8000000090ff97021d6a0ff0 <|
  consChunk 288 0x800000001121b150993bc0118000000022bb25ff6b73fd90800000003c1a0fd4b5e023fd <|
  consChunk 288 0x8000000001b9e8aecf3a6f9a8000000008e2b2e12bcf9e8080000000056677f61317961e <|
  consChunk 288 0x8000000004719856cf3200d4800000000024748d60b8fb6a800000000643c999be604910 <|
  consChunk 288 0x800000000244a847ba4d4e4d800000000239b3c60ba4892b800000000110445a6e64ffe7 <|
  consChunk 288 0x80000000003a64feeab67b2b8000000002f843352800af3d800000000055f2792ca3123b <|
  consChunk 288 0x80000000000000001950340580000000002ec16bc211cf99800000000211a9397e6848af <|
  0x80000000000496bbfcd17781800000000004961aa8ff34a6800000000000000001e47804

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7847` pass. -/
theorem node7847_first : firstCheck 7847 node7847 = true := by
  cega

/-- The fields `13` to `24` of the node `7847` pass. -/
theorem node7847_second : fieldsCheck 13 12 7847 node7847 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

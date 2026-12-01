/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0425
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3496` to `3503` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3496` to `3503`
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

* `node3496` to `node3503`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3496_first`, `_second` to `node3503_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3496`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3496 : ℕ :=
  consChunk 288 0x800000000000085f8f2bdb8b8000000000000b3bc0d4f0807ffffffffffff4435a93cd39 <|
  consChunk 288 0x80000000000003546e83ad107ffffffffffffc5c3f0bed637ffffffffffffada53af547f <|
  consChunk 288 0x7ffffffffffffdce85680f5e800000000000010392e05c2f7ffffffffffffd24fd36f03f <|
  consChunk 288 0x800000000000008b5d8cb0347ffffffffffffef60a9ff6a98000000000000161657973c7 <|
  consChunk 288 0x7fffffffffffff1a51ce50ee7fffffffffffff5a883543d5800000000000010419406d22 <|
  consChunk 288 0x7fffffffffffffc32f70c5c780000000000000b18e3f4e557ffffffffffffffa6b2efe87 <|
  consChunk 288 0x7fffffffffffffd042538d6b800000000000005a3a668ecd7fffffffffffff7fb2e64c4e <|
  consChunk 288 0x7fffffffffffff95ffa24ea57ffffffffffffffb096da9897fffffffffffff8397585627 <|
  consChunk 288 0x800000057afc34df559a81d7800000060370c8d38d18e8887ffffffffffffff0157b9972 <|
  consChunk 288 0x80000000c256199fa5090dce80000001752ab214c8dbeaf28000000352df550a91ee38b5 <|
  consChunk 288 0x800000000a6ead6ce139f74c800000005f31607f2bee20cc800000008ae52889056e87e5 <|
  consChunk 288 0x800000000f1f2a11595348f5800000001d97a0d4f5a3cd28800000003d03b4dc60826166 <|
  consChunk 288 0x8000000006641759467e1e06800000000b19c11507a730b180000000049ce58432147dec <|
  consChunk 288 0x80000000058dba2b26894c5880000000002733b0123a9f0e8000000009979b0127e01b55 <|
  consChunk 288 0x80000000022d9e4b3f99ee8480000000026fc03cf8eadcdc8000000001426b6ef92c1977 <|
  consChunk 288 0x8000000000353e772facf51e8000000003b7b27b6c6c178a80000000006dfd974bbe2aa2 <|
  consChunk 288 0x8000000000000002416d627d80000000000ee27b1c888df4800000000239b695390d91ae <|
  0x80000000000ccc71c8c45b9780000000000cd20a3fafef7d80000000000000000a667606

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3496` pass. -/
theorem node3496_first : firstCheck 3496 node3496 = true := by
  cega

/-- The fields `13` to `24` of the node `3496` pass. -/
theorem node3496_second : fieldsCheck 13 12 3496 node3496 = true := by
  cega

/-- The stored value of the node `3497`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3497 : ℕ :=
  consChunk 288 0x800000000000085b3c26cc168000000000000b30832217307ffffffffffff44fd0998351 <|
  consChunk 288 0x8000000000000351683e7fb47ffffffffffffc5c921414eb7ffffffffffffad9de546c83 <|
  consChunk 288 0x7ffffffffffffdce1a9230148000000000000102c8808dc47ffffffffffffd2750980f5e <|
  consChunk 288 0x800000000000008a79027ca47ffffffffffffef7129e7299800000000000016243c36f57 <|
  consChunk 288 0x7fffffffffffff1a8012f32c7fffffffffffff5a9483d1ca8000000000000102464f3767 <|
  consChunk 288 0x7fffffffffffffc1e69b6b1b80000000000000b1e0a1522c7ffffffffffffffa277e6c77 <|
  consChunk 288 0x7fffffffffffffcfca45be0b800000000000005a5e8700997fffffffffffff803c1e9b51 <|
  consChunk 288 0x7fffffffffffff9668152b0c7ffffffffffffff9e41d3c7b7fffffffffffff84900020a4 <|
  consChunk 288 0x800000057ec052f4bbdfa6e0800000060656da0e65b9e8b57ffffffffffffff05275f93e <|
  consChunk 288 0x80000000c35c5bc36819b15d80000001776c4756d8a94e0b8000000356c8b3741e2d3869 <|
  consChunk 288 0x800000000a7a657dff7ff72c800000005f7d45b17c9246e5800000008b47518ec75b31be <|
  consChunk 288 0x800000000f29e2b76c5a8a31800000001dcf74d5540b7df3800000003d6aba9f237a45da <|
  consChunk 288 0x80000000066c78b1230fd963800000000b183cb7fddff98980000000049d741d50e0d9e7 <|
  consChunk 288 0x80000000059b2e7080383ac680000000002805acc03a30608000000009a549c796ff0852 <|
  consChunk 288 0x8000000002309cae727663678000000002703e63178988078000000001476fdcf9b6fb50 <|
  consChunk 288 0x80000000003614822d376a7b8000000003b46b43f53b662280000000006ef9bc6daca2e4 <|
  consChunk 288 0x800000000000000236e4d89380000000000f4be051cc34a080000000023dccaced43e5ed <|
  0x80000000000ccd7e40569ecd80000000000cd30776e9b35580000000000000000a4a1c4d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3497` pass. -/
theorem node3497_first : firstCheck 3497 node3497 = true := by
  cega

/-- The fields `13` to `24` of the node `3497` pass. -/
theorem node3497_second : fieldsCheck 13 12 3497 node3497 = true := by
  cega

/-- The stored value of the node `3498`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3498 : ℕ :=
  consChunk 288 0x8000000000000856d2987e9f8000000000000b253cbfd9007ffffffffffff45c519d7911 <|
  consChunk 288 0x800000000000034e644b77d37ffffffffffffc5ceaf662577ffffffffffffad97ed74e43 <|
  consChunk 288 0x7ffffffffffffdcdc0825a8d8000000000000101fa28993f7ffffffffffffd29ad85d968 <|
  consChunk 288 0x8000000000000089991d98f47ffffffffffffef810eeb6ce800000000000016320f68144 <|
  consChunk 288 0x7fffffffffffff1abc5732f27fffffffffffff5aa21c284880000000000001007105c5a3 <|
  consChunk 288 0x7fffffffffffffc0a17384ce80000000000000b22d57ad657ffffffffffffff9eb2963fa <|
  consChunk 288 0x7fffffffffffffcf5d150b7f800000000000005a8e0250267fffffffffffff80c71ecf6f <|
  consChunk 288 0x7fffffffffffff96d9ad38db7ffffffffffffff8bff5a0a57fffffffffffff8583b4d2c6 <|
  consChunk 288 0x80000005827d144b5f0f51e38000000609346edd46f21f907ffffffffffffff09aeca2cd <|
  consChunk 288 0x80000000c46386463293e6708000000179ae97c7e10bee67800000035aaeec4d5be09147 <|
  consChunk 288 0x800000000a85f877aa7c3140800000005fc7f4c5baef2cd8800000008ba9527847ce2de4 <|
  consChunk 288 0x800000000f34f93545d98f8a800000001e07d91839bca21a800000003dd16b67670ed30b <|
  consChunk 288 0x800000000674dfdd9f89ba19800000000b166c20d19bb88f80000000049e0f3d67033076 <|
  consChunk 288 0x8000000005a8ab86d688e43c800000000028d9e0bf89ebfd8000000009b28f545ea7bd2d <|
  consChunk 288 0x800000000233d2784ebfa2b1800000000270ba93c562641180000000014c8d00c383b882 <|
  consChunk 288 0x800000000036f25cbc07ea688000000003b125852df219fd80000000006feacd04f6974d <|
  consChunk 288 0x80000000000000022c8db65c80000000000fb37ae018c8e9800000000241aae008f914c8 <|
  0x80000000000cce810659ebb480000000000cd3fb1decfa2680000000000000000a2e0097

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3498` pass. -/
theorem node3498_first : firstCheck 3498 node3498 = true := by
  cega

/-- The fields `13` to `24` of the node `3498` pass. -/
theorem node3498_second : fieldsCheck 13 12 3498 node3498 = true := by
  cega

/-- The stored value of the node `3499`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3499 : ℕ :=
  consChunk 288 0x8000000000000852530c762e8000000000000b19ee0afad87ffffffffffff468dd2e6a22 <|
  consChunk 288 0x800000000000034b62f5272c7ffffffffffffc5d497fb6877ffffffffffffad934c844cb <|
  consChunk 288 0x7ffffffffffffdcd76f03359800000000000010128045f5c7ffffffffffffd2c1379bbc1 <|
  consChunk 288 0x8000000000000088be1232217ffffffffffffef9058a83ad8000000000000163fcea6c93 <|
  consChunk 288 0x7fffffffffffff1b063722617fffffffffffff5ab104fe0380000000000000fe99f5c0e7 <|
  consChunk 288 0x7fffffffffffffbf605d3e3680000000000000b27448c6847ffffffffffffff9b62188d5 <|
  consChunk 288 0x7fffffffffffffcefacb9e4e800000000000005ac8791f917fffffffffffff8153d11d68 <|
  consChunk 288 0x7fffffffffffff9753f750cb7ffffffffffffff79d8cb74a7fffffffffffff86720fb35d <|
  consChunk 288 0x80000005863242813fb2526d800000060c09576c6da1d3dc7ffffffffffffff0ee7c261f <|
  consChunk 288 0x80000000c56b90edf123ba6b800000017bf18dfabe895e0c800000035e91d351ecbb37f0 <|
  consChunk 288 0x800000000a916521f751513c80000000601167737986d883800000008c0b27206902c1e0 <|
  consChunk 288 0x800000000f406dc430172ee6800000001e40c9fb1f804554800000003e37bb865ea27461 <|
  consChunk 288 0x80000000067d4cc72c828e7d800000000b145188c2ed3a1780000000049eb7a8f9ebf6a4 <|
  consChunk 288 0x8000000005b62f01b11d4dd8800000000029affeda0407928000000009bf6881d597bef5 <|
  consChunk 288 0x8000000002373fa76e0dbc9480000000027134ec4c871a34800000000151c1fa87ffd339 <|
  consChunk 288 0x800000000037d82a37537a8a8000000003ade411c8c0c283800000000070cff9d5d5c3fa <|
  consChunk 288 0x800000000000000222671312800000000010196867e080a680000000024550ac4367413b <|
  0x80000000000ccf79d339a7d380000000000cd4e4ecd52b5980000000000000000a12224e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3499` pass. -/
theorem node3499_first : firstCheck 3499 node3499 = true := by
  cega

/-- The fields `13` to `24` of the node `3499` pass. -/
theorem node3499_second : fieldsCheck 13 12 3499 node3499 = true := by
  cega

/-- The stored value of the node `3500`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3500 : ℕ :=
  consChunk 288 0x800000000000084dbdbb1d528000000000000b0e970b0e477ffffffffffff475732c3419 <|
  consChunk 288 0x8000000000000348644890aa7ffffffffffffc5dadbe73df7ffffffffffffad900006636 <|
  consChunk 288 0x7ffffffffffffdcd3dc1acc58000000000000100522d18077ffffffffffffd2e82229ae3 <|
  consChunk 288 0x8000000000000087e7fd97f97ffffffffffffef9f08ed08f8000000000000164d74e8440 <|
  consChunk 288 0x7fffffffffffff1b5d6418977fffffffffffff5ac146b15d80000000000000fcc192abaa <|
  consChunk 288 0x7fffffffffffffbe23c9adf180000000000000b2b54f4a617ffffffffffffff9885ecbdc <|
  consChunk 288 0x7fffffffffffffcea367a829800000000000005b0d782a797fffffffffffff81e221f32a <|
  consChunk 288 0x7fffffffffffff97d683cd387ffffffffffffff67d6d53ce7fffffffffffff875abad461 <|
  consChunk 288 0x8000000589df97230ced98d7800000060ed5541a4e6f276b7ffffffffffffff14cc2941b <|
  consChunk 288 0x80000000c6746efba05f379a800000017e350d8648d549b580000003627130327ad85cc4 <|
  consChunk 288 0x800000000a9ca9f1461b5b2080000000605994c13b077d63800000008c6cc7ae5b78cb6b <|
  consChunk 288 0x800000000f4c3fe18ab149bf800000001e7a427cc2206833800000003e9d9d219894855d <|
  consChunk 288 0x800000000685bf56cfd97b22800000000b11eeb31590ec9380000000049f6de54d5db846 <|
  consChunk 288 0x8000000005c3b63bca78b2b180000000002a87b94210d4768000000009cbd1e1d529ed0a <|
  consChunk 288 0x80000000023ae4162f69ccd1800000000271ad8cab1de9238000000001570db04472ef8f <|
  consChunk 288 0x800000000038c602464884608000000003aaa996177c40da800000000071a884aaacf9e9 <|
  consChunk 288 0x800000000000000218700a9e8000000000107dd475a63aea800000000248bdb2a1709cbb <|
  0x80000000000cd06864f6b92580000000000cd5c4a1540ea5800000000000000009f680e1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3500` pass. -/
theorem node3500_first : firstCheck 3500 node3500 = true := by
  cega

/-- The fields `13` to `24` of the node `3500` pass. -/
theorem node3500_second : fieldsCheck 13 12 3500 node3500 = true := by
  cega

/-- The stored value of the node `3501`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3501 : ℕ :=
  consChunk 288 0x800000000000084912826cff8000000000000b03376a50cc7ffffffffffff48213cf32e7 <|
  consChunk 288 0x80000000000003456810d0c27ffffffffffffc5e180799747ffffffffffffad8e0a7aa91 <|
  consChunk 288 0x7ffffffffffffdcd150df40d80000000000000ff78a824ce7ffffffffffffd30f96849a4 <|
  consChunk 288 0x800000000000008716e552067ffffffffffffefad23d6d678000000000000165afa773fe <|
  consChunk 288 0x7fffffffffffff1bc1a617807fffffffffffff5ad2ebf83a80000000000000fae8307d32 <|
  consChunk 288 0x7fffffffffffffbcec3731cb80000000000000b2f03906707ffffffffffffff961df55d5 <|
  consChunk 288 0x7fffffffffffffce56dbbbc0800000000000005b5c77aeba7fffffffffffff827200c869 <|
  consChunk 288 0x7fffffffffffff9860e7d00c7ffffffffffffff5601724757fffffffffffff883d722e1f <|
  consChunk 288 0x800000058d84c8b6f76899c580000006119822d0dca7dbb97ffffffffffffff1b55fb46d <|
  consChunk 288 0x80000000c77e1218b9154274800000018078f798fff0601d80000003664cc7880dafd0e8 <|
  consChunk 288 0x800000000aa7c5445a1a12338000000060a0730380d9f6fa800000008cce2b26dc8e57d1 <|
  consChunk 288 0x800000000f586ec88a85618e800000001eb43d0c5d4f9dcf800000003f0301acdff0183a <|
  consChunk 288 0x80000000068e377348040289800000000b0f4551492fbfac8000000004a0325f2b52f897 <|
  consChunk 288 0x8000000005d13e7677397a3180000000002b60c5d47315388000000009d7c80c724609f3 <|
  consChunk 288 0x80000000023ebf8f4e3c8b6d8000000002722495fc00985d80000000015c6ee0393c86b6 <|
  consChunk 288 0x800000000039bbede7f8244d8000000003a778a752fd037480000000007273b9589c325c <|
  consChunk 288 0x80000000000000020ea7bd71800000000010e0fa0d53272880000000024bf1bdc0009b6e <|
  0x80000000000cd14c76e8ce1c80000000000cd699f6732790800000000000000009db1bbc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3501` pass. -/
theorem node3501_first : firstCheck 3501 node3501 = true := by
  cega

/-- The fields `13` to `24` of the node `3501` pass. -/
theorem node3501_second : fieldsCheck 13 12 3501 node3501 = true := by
  cega

/-- The stored value of the node `3502`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3502 : ℕ :=
  consChunk 288 0x800000000000084450f248f98000000000000af7ce8224f57ffffffffffff48ebf9c306c <|
  consChunk 288 0x80000000000003426de0f0eb7ffffffffffffc5e88ec68c87ffffffffffffad8d729ce02 <|
  consChunk 288 0x7ffffffffffffdccfd15510c80000000000000fe9b6a31937ffffffffffffd337962d148 <|
  consChunk 288 0x80000000000000864abada867ffffffffffffefbaaf72526800000000000016685569714 <|
  consChunk 288 0x7fffffffffffff1c32d7b8577fffffffffffff5ae6020be280000000000000f90e089618 <|
  consChunk 288 0x7fffffffffffffbbba2e176a80000000000000b324c93ab77ffffffffffffff942a597dd <|
  consChunk 288 0x7fffffffffffffce1510a5a7800000000000005bb4dea0917fffffffffffff83036046e5 <|
  consChunk 288 0x7fffffffffffff98f2bcdd397ffffffffffffff44600387e7fffffffffffff891a0222fb <|
  consChunk 288 0x80000005912198a8fdf2bb0d8000000614518d1bcd2032237ffffffffffffff227f3eba5 <|
  consChunk 288 0x80000000c8886da9571e3b988000000182bd30278696a1f3800000036a24649ecc70ba05 <|
  consChunk 288 0x800000000ab2b5a9196fe7f68000000060e5fa11d8d17f95800000008d2f4a4640f22e33 <|
  consChunk 288 0x800000000f64f9f915251608800000001eeeb476b5bb142e800000003f67db917f16c3d8 <|
  consChunk 288 0x800000000696b4fe00b96835800000000b0c576fcfbcd4e08000000004a105962764fd1b <|
  consChunk 288 0x8000000005dec4fd87e8872180000000002c3ae1eb31b13d8000000009e347f802574459 <|
  consChunk 288 0x800000000242d1e58802f5e18000000002729a28c72930c3800000000161e4378434606e <|
  consChunk 288 0x80000000003ab9e376c2e5e98000000003a453d439cb539c80000000007330e5e0cb7565 <|
  consChunk 288 0x8000000000000002050d50728000000000114324d441fac380000000024eecc8c6c6839e <|
  0x80000000000cd225c92658f780000000000cd764abfba917800000000000000009bff251

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3502` pass. -/
theorem node3502_first : firstCheck 3502 node3502 = true := by
  cega

/-- The fields `13` to `24` of the node `3502` pass. -/
theorem node3502_second : fieldsCheck 13 12 3502 node3502 = true := by
  cega

/-- The stored value of the node `3503`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3503 : ℕ :=
  consChunk 288 0x800000000000083f7869d5d88000000000000aec5b7961a67ffffffffffff49b77479158 <|
  consChunk 288 0x800000000000033f7529b8c17ffffffffffffc5f0122e1bb7ffffffffffffad8e41c74b8 <|
  consChunk 288 0x7ffffffffffffdccf62fc8f680000000000000fdba5df0ab7ffffffffffffd3602477b00 <|
  consChunk 288 0x800000000000008583632c017ffffffffffffefc7b2faa70800000000000016757a93db3 <|
  consChunk 288 0x7fffffffffffff1cb0dd90127fffffffffffff5afa98456580000000000000f73343ee93 <|
  consChunk 288 0x7fffffffffffffba8e3a4aec80000000000000b352bddf987ffffffffffffff92ab4f382 <|
  consChunk 288 0x7fffffffffffffcddde86195800000000000005c160904337fffffffffffff839635c0d5 <|
  consChunk 288 0x7fffffffffffff998b9ef35e7ffffffffffffff32f97c00e7fffffffffffff89f043c1ff <|
  consChunk 288 0x8000000594b5df032605d60280000006170173dd08e442027ffffffffffffff2a41e2317 <|
  consChunk 288 0x80000000c99379c708dad297800000018501a2901f8c5075800000036df7e1ecc3be9dba <|
  consChunk 288 0x800000000abd7a18be73a5ae80000000612a2534af334795800000008d902201cbd743d9 <|
  consChunk 288 0x800000000f71e1adff40a27b800000001f29a4bc5bee6714800000003fcc1fa54c5fa539 <|
  consChunk 288 0x80000000069f37d0833c05ae800000000b0927d2cc7717418000000004a1e842c963281c <|
  consChunk 288 0x8000000005ec4747e50c1b1780000000002d15d4f257350f8000000009ee4f47139a4874 <|
  consChunk 288 0x8000000002471b0905e0d27b8000000002730e63999d8c538000000001676c67c2649b33 <|
  consChunk 288 0x80000000003bbfc26304ade88000000003a13db32442d820800000000073df53b62faa3e <|
  consChunk 288 0x8000000000000001fb9fecdc800000000011a4b17017c2f3800000000251af05608f1d76 <|
  0x80000000000cd2f44177fcc080000000000cd824a769e339800000000000000009a50412

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3503` pass. -/
theorem node3503_first : firstCheck 3503 node3503 = true := by
  cega

/-- The fields `13` to `24` of the node `3503` pass. -/
theorem node3503_second : fieldsCheck 13 12 3503 node3503 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

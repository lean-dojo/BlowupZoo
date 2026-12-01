/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0641
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5224` to `5231` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5224` to `5231`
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

* `node5224` to `node5231`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5224_first`, `_second` to `node5231_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5224`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5224 : ℕ :=
  consChunk 288 0x800000000000001d0d778392800000000000008ad997a69d7fffffffffffff2a196fa625 <|
  consChunk 288 0x8000000000000015133b764d7fffffffffffffe0ce3016537fffffffffffffd861268b28 <|
  consChunk 288 0x7ffffffffffffff3f70aff9a800000000000000d276b83887fffffffffffffee92db83f3 <|
  consChunk 288 0x800000000000000632d677597ffffffffffffffa0d47a7fe800000000000000c9d0907b2 <|
  consChunk 288 0x7ffffffffffffffb6c40da6e7ffffffffffffffb4aa7c15080000000000000064888689b <|
  consChunk 288 0x7ffffffffffffffe60a7bfbe8000000000000005baa5d8bd7ffffffffffffffff7edc981 <|
  consChunk 288 0x7fffffffffffffff59899c1d8000000000000003159d95af7ffffffffffffffd2f87ae78 <|
  consChunk 288 0x7ffffffffffffffdba3231397fffffffffffffff451fb4a77ffffffffffffffc4e4bac0b <|
  consChunk 288 0x800000000012ae746df3489980000000022b623e722da0df7ffffffffffffffff6ccde67 <|
  consChunk 288 0x80000000000010232c19ffcc800000000000dee434a35d9a8000000000004df081379829 <|
  consChunk 288 0x80000000000022adf6a9de8b8000000000000f0bd560642a8000000000003b2c8b650b06 <|
  consChunk 288 0x8000000000000788cbbb158080000000000002b4dfa5cbb380000000000019f738f41544 <|
  consChunk 288 0x800000000000010372ddb1c88000000000000160f9f080ef800000000000006964a5799b <|
  consChunk 288 0x80000000000000e51eee2fa580000000000000040e1478d8800000000000025d06e92389 <|
  consChunk 288 0x80000000000000a74a37629a800000000000010646bf02e180000000000000435b7aa8ae <|
  consChunk 288 0x8000000000000010b3ea9163800000000000009237f2e7f7800000000000001d739cd3fd <|
  consChunk 288 0x800000000000000fd5c3013480000000000000149e343461800000000000008cd3ed59fa <|
  0x800000000000d38994971bc180000000000069bc2ef5fde98000000000000000528e5aa3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5224` pass. -/
theorem node5224_first : firstCheck 5224 node5224 = true := by
  cega

/-- The fields `13` to `24` of the node `5224` pass. -/
theorem node5224_second : fieldsCheck 13 12 5224 node5224 = true := by
  cega

/-- The stored value of the node `5225`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5225 : ℕ :=
  consChunk 288 0x800000000000001c7e8030d580000000000000882fdfcbce7fffffffffffff2d95933b00 <|
  consChunk 288 0x8000000000000014b23fa4dc7fffffffffffffe1699497b97fffffffffffffd91d261bef <|
  consChunk 288 0x7ffffffffffffff42e3f751b800000000000000cf35424167fffffffffffffeeef9ee925 <|
  consChunk 288 0x800000000000000614c840cf7ffffffffffffffa240b2c38800000000000000c5a98fca6 <|
  consChunk 288 0x7ffffffffffffffb79e6f8c57ffffffffffffffb62288b5280000000000000062287b6dd <|
  consChunk 288 0x7ffffffffffffffe6deb234680000000000000059a8d37c47ffffffffffffffff8c59ac2 <|
  consChunk 288 0x7fffffffffffffff588f9e0380000000000000030e58a9c87ffffffffffffffd3ec9a069 <|
  consChunk 288 0x7ffffffffffffffdc08c83567fffffffffffffff491b3b5e7ffffffffffffffc658b1556 <|
  consChunk 288 0x8000000000127fe5f186ee1c8000000002279238bdb124997ffffffffffffffff38a17d4 <|
  consChunk 288 0x8000000000000fbcafe1af66800000000000dbcabfa05ca48000000000004d2ae0fe3232 <|
  consChunk 288 0x80000000000022743c313dd78000000000000ea2552627188000000000003a3c26920dae <|
  consChunk 288 0x800000000000076b34ad6a0c8000000000000298f027e09a80000000000019966e23fdd7 <|
  consChunk 288 0x80000000000000fd79d84081800000000000014b2ecbf31680000000000000662cbd2213 <|
  consChunk 288 0x80000000000000dad231313b800000000000000402621b36800000000000024bbed95382 <|
  consChunk 288 0x800000000000009cbc84da9d8000000000000100e47eb837800000000000003bfd8da9d9 <|
  consChunk 288 0x80000000000000107f1fa696800000000000008852636b1a800000000000001b095c029f <|
  consChunk 288 0x800000000000000f8938903c8000000000000011e99c3fb78000000000000088315cf7cd <|
  0x800000000000d319aeb37c84800000000000692df2b0f8b08000000000000000522490c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5225` pass. -/
theorem node5225_first : firstCheck 5225 node5225 = true := by
  cega

/-- The fields `13` to `24` of the node `5225` pass. -/
theorem node5225_second : fieldsCheck 13 12 5225 node5225 = true := by
  cega

/-- The stored value of the node `5226`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5226 : ℕ :=
  consChunk 288 0x800000000000001bf1e6336f8000000000000085922c72197fffffffffffff31010b8a07 <|
  consChunk 288 0x80000000000000145192a6df7fffffffffffffe2023e63c77fffffffffffffd9d71ba663 <|
  consChunk 288 0x7ffffffffffffff465a4313f800000000000000cbf2148cd7fffffffffffffef4a998b86 <|
  consChunk 288 0x8000000000000005f6ffad5d7ffffffffffffffa3bad459e800000000000000c1953a7f3 <|
  consChunk 288 0x7ffffffffffffffb889c2d7f7ffffffffffffffb790ea1208000000000000005fd80103e <|
  consChunk 288 0x7ffffffffffffffe7ac332c180000000000000057b4db0bb7ffffffffffffffff9c0f4cc <|
  consChunk 288 0x7fffffffffffffff57c8ac0480000000000000030627969f7ffffffffffffffd4d8da933 <|
  consChunk 288 0x7ffffffffffffffdc74cdb067fffffffffffffff4cc0b9b57ffffffffffffffc7bf6b3bf <|
  consChunk 288 0x800000000012520e11ccbb66800000000223c7dee55d7ec97ffffffffffffffff0d153e7 <|
  consChunk 288 0x8000000000000f5f0cba297f800000000000d8ca97a17d3d8000000000004c72cdc0b6a0 <|
  consChunk 288 0x800000000000223ce3254c5a8000000000000e4206c7ea6680000000000039564d30fac0 <|
  consChunk 288 0x800000000000074fd315e316800000000000028060495a06800000000000193ab35bc4e9 <|
  consChunk 288 0x80000000000000f7aae3856380000000000001386900837c800000000000006358582111 <|
  consChunk 288 0x80000000000000d1ace5fa148000000000000003f47eb072800000000000023ca2816530 <|
  consChunk 288 0x8000000000000093ce4b3acb80000000000000fbb7ff43348000000000000035cbaaa230 <|
  consChunk 288 0x8000000000000010442547df800000000000007fb171f67280000000000000190653675e <|
  consChunk 288 0x800000000000000f3e4bbcbc800000000000000f926db5bb80000000000000841de1b036 <|
  0x800000000000d2aa154fbbf680000000000068a0fab62608800000000000000051bb7edf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5226` pass. -/
theorem node5226_first : firstCheck 5226 node5226 = true := by
  cega

/-- The fields `13` to `24` of the node `5226` pass. -/
theorem node5226_second : fieldsCheck 13 12 5226 node5226 = true := by
  cega

/-- The stored value of the node `5227`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5227 : ℕ :=
  consChunk 288 0x800000000000001b680a3b83800000000000008300ad97807fffffffffffff345bd19731 <|
  consChunk 288 0x8000000000000013f190e33f7fffffffffffffe297e13a637fffffffffffffda8ea9e5b6 <|
  consChunk 288 0x7ffffffffffffff49ce842eb800000000000000c8af05c977fffffffffffffefa3893a14 <|
  consChunk 288 0x8000000000000005d99a676a7ffffffffffffffa53ed47ca800000000000000bd970c391 <|
  consChunk 288 0x7ffffffffffffffb982ff8997ffffffffffffffb8f6073ba8000000000000005d997fbc6 <|
  consChunk 288 0x7ffffffffffffffe8714175580000000000000055cf66d637ffffffffffffffffacd9bfc <|
  consChunk 288 0x7fffffffffffffff57437d6a8000000000000002fd2b024a7ffffffffffffffd5bd87e2c <|
  consChunk 288 0x7ffffffffffffffdce6aac1d7fffffffffffffff5023b2437ffffffffffffffc9184e00d <|
  consChunk 288 0x80000000001224dca908e4aa8000000002200379076f29d07fffffffffffffffee938018 <|
  consChunk 288 0x8000000000000f09559ce901800000000000d5e07e6141c78000000000004bc74ff63aea <|
  consChunk 288 0x8000000000002207f5fcff6e8000000000000de9c7f0fa0e80000000000038799116c710 <|
  consChunk 288 0x80000000000007365bb15bc2800000000000026ac78d580680000000000018e34bdba12d <|
  consChunk 288 0x80000000000000f204537123800000000000012853cd4bcd8000000000000060d91506c9 <|
  consChunk 288 0x80000000000000c98e2c70a78000000000000003e50f7c05800000000000022f7a9191f0 <|
  consChunk 288 0x800000000000008c5d5ae2d580000000000000f6be9523c08000000000000030a746517b <|
  consChunk 288 0x800000000000001004ef8dfb8000000000000078359bec5a8000000000000017602748e3 <|
  consChunk 288 0x800000000000000ef4f2bcfc800000000000000d94fc77e780000000000000808c9f5862 <|
  0x800000000000d23afe96315480000000000068156e70acd3800000000000000051530129

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5227` pass. -/
theorem node5227_first : firstCheck 5227 node5227 = true := by
  cega

/-- The fields `13` to `24` of the node `5227` pass. -/
theorem node5227_second : fieldsCheck 13 12 5227 node5227 = true := by
  cega

/-- The stored value of the node `5228`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5228 : ℕ :=
  consChunk 288 0x800000000000001ae17d53f680000000000000807bc9beda7fffffffffffff37a5af192e <|
  consChunk 288 0x800000000000001392be0adf7fffffffffffffe32a07d98b7fffffffffffffdb4345f58e <|
  consChunk 288 0x7ffffffffffffff4d39a8373800000000000000c56ec76477fffffffffffffeffa09aea0 <|
  consChunk 288 0x8000000000000005bcc438347ffffffffffffffa6c731f6c800000000000000b9b44691a <|
  consChunk 288 0x7ffffffffffffffba8603bd27ffffffffffffffba525367c8000000000000005b709196c <|
  consChunk 288 0x7ffffffffffffffe92b614dc80000000000000053f9f81847ffffffffffffffffbd1f826 <|
  consChunk 288 0x7fffffffffffffff5714e9bd8000000000000002f390034a7ffffffffffffffd69afb86e <|
  consChunk 288 0x7ffffffffffffffdd5d9f77c7fffffffffffffff535e3fda7ffffffffffffffca626298d <|
  consChunk 288 0x800000000011f8370a3cab6e80000000021c457e3c1b00707fffffffffffffffecbb7dad <|
  consChunk 288 0x8000000000000eb9ea96faff800000000000d3069bb0ef6f8000000000004b267914b179 <|
  consChunk 288 0x80000000000021d599bdf23c8000000000000d97d757897380000000000037a33964806d <|
  consChunk 288 0x800000000000071e3c97aa91800000000000025782c15ee4800000000000188eca751816 <|
  consChunk 288 0x80000000000000ec8586b0d7800000000000011a7efcd861800000000000005e93e38669 <|
  consChunk 288 0x80000000000000c24ab32cd58000000000000003d5426db88000000000000223ef4ac939 <|
  consChunk 288 0x80000000000000863a88657a80000000000000f1f6665d0d800000000000002c6b00f6cf <|
  consChunk 288 0x800000000000000fc4e6eb958000000000000071b9acab7380000000000000160c24d3bd <|
  consChunk 288 0x800000000000000ead24095f800000000000000bed901df7800000000000007d6dc97df5 <|
  0x800000000000d1ce77f61a80800000000000678b52699242800000000000000050eb0f24

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5228` pass. -/
theorem node5228_first : firstCheck 5228 node5228 = true := by
  cega

/-- The fields `13` to `24` of the node `5228` pass. -/
theorem node5228_second : fieldsCheck 13 12 5228 node5228 = true := by
  cega

/-- The stored value of the node `5229`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5229 : ℕ :=
  consChunk 288 0x800000000000001a5eda88dc800000000000007e03f8d0be7fffffffffffff3ade63ae7d <|
  consChunk 288 0x800000000000001335a7d1187fffffffffffffe3b8340a5a7fffffffffffffdbf4587215 <|
  consChunk 288 0x7ffffffffffffff5094248bf800000000000000c2345b45a7ffffffffffffff04daf8b5f <|
  consChunk 288 0x8000000000000005a0ac12f07ffffffffffffffa84e0d55b800000000000000b5f28f2c9 <|
  consChunk 288 0x7ffffffffffffffbb8e58b3a7ffffffffffffffbba64412a800000000000000596108147 <|
  consChunk 288 0x7ffffffffffffffe9d7fc61680000000000000052362731b7ffffffffffffffffcb30d6c <|
  consChunk 288 0x7fffffffffffffff57524feb8000000000000002e98805417ffffffffffffffd77195dcb <|
  consChunk 288 0x7ffffffffffffffddd8cefef7fffffffffffffff568bc9fb7ffffffffffffffcb9cab3f1 <|
  consChunk 288 0x800000000011cbfe084d13028000000002188e7a318cb4907fffffffffffffffeb321cc9 <|
  consChunk 288 0x8000000000000e6ec7546881800000000000d035d0f2713f8000000000004a8dc1ecff72 <|
  consChunk 288 0x80000000000021a5f8a00d238000000000000d4a2262439580000000000036cfde82ece4 <|
  consChunk 288 0x8000000000000706b94336758000000000000245cd4ec386800000000000183b6189251f <|
  consChunk 288 0x80000000000000e72ea1a010800000000000010e6ac256d9800000000000005c65ee6668 <|
  consChunk 288 0x80000000000000bbb22513618000000000000003c60a53e38000000000000219925460a8 <|
  consChunk 288 0x80000000000000812be59e8980000000000000ed5e3b2e208000000000000028ecfb185d <|
  consChunk 288 0x800000000000000f87b80180800000000000006c159815ee8000000000000014ff117e13 <|
  consChunk 288 0x800000000000000e66d65a6c800000000000000a971dae02800000000000007aaf7b92c4 <|
  0x800000000000d1626b360ef18000000000006702b24b3824800000000000000050839ad3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5229` pass. -/
theorem node5229_first : firstCheck 5229 node5229 = true := by
  cega

/-- The fields `13` to `24` of the node `5229` pass. -/
theorem node5229_second : fieldsCheck 13 12 5229 node5229 = true := by
  cega

/-- The stored value of the node `5230`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5230 : ℕ :=
  consChunk 288 0x8000000000000019e09ed96b800000000000007b999c6edd7fffffffffffff3e05cb8412 <|
  consChunk 288 0x8000000000000012dac713467fffffffffffffe4420036fe7fffffffffffffdca1609563 <|
  consChunk 288 0x7ffffffffffffff53d794256800000000000000bf027ed6e7ffffffffffffff09e24a93a <|
  consChunk 288 0x80000000000000058578ad387ffffffffffffffa9ce4f2c3800000000000000b2567b652 <|
  consChunk 288 0x7ffffffffffffffbc98035097ffffffffffffffbcf246ad5800000000000000576de5f3e <|
  consChunk 288 0x7ffffffffffffffea750c28180000000000000050852745c7ffffffffffffffffd5aa8ae <|
  consChunk 288 0x7fffffffffffffff580bd53e8000000000000002df401d677ffffffffffffffd841b6043 <|
  consChunk 288 0x7ffffffffffffffde575d2de7fffffffffffffff59c380077ffffffffffffffccc67c3eb <|
  consChunk 288 0x800000000011a014dff1a335800000000214deeea5576ad07fffffffffffffffe9e25678 <|
  consChunk 288 0x8000000000000e25eaa60e92800000000000cd6752f4093280000000000049fa8ae5da63 <|
  consChunk 288 0x80000000000021792c8db5f88000000000000cfea7b15d7880000000000035fc2f7437c5 <|
  consChunk 288 0x80000000000006ef12cba8298000000000000234e50d005680000000000017e74bcb2013 <|
  consChunk 288 0x80000000000000e2001d29568000000000000103989a3302800000000000005a2c4690ee <|
  consChunk 288 0x80000000000000b595ddf9288000000000000003b7ddfbc3800000000000020fef9ad795 <|
  consChunk 288 0x800000000000007cf27e2b2a80000000000000e8f51ed022800000000000002602f2e41f <|
  consChunk 288 0x800000000000000f50768aec800000000000006721fae0a180000000000000142d71ad5b <|
  consChunk 288 0x800000000000000e2200a6e780000000000000098aa243c780000000000000783f167f2f <|
  0x800000000000d0f82bf6008f800000000000667b9f72222d8000000000000000501c91d2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5230` pass. -/
theorem node5230_first : firstCheck 5230 node5230 = true := by
  cega

/-- The fields `13` to `24` of the node `5230` pass. -/
theorem node5230_second : fieldsCheck 13 12 5230 node5230 = true := by
  cega

/-- The stored value of the node `5231`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5231 : ℕ :=
  consChunk 288 0x800000000000001967080d2780000000000000793cde4c777fffffffffffff411bff2ba1 <|
  consChunk 288 0x8000000000000012826617857fffffffffffffe4c73b54257fffffffffffffdd4a11bd8b <|
  consChunk 288 0x7ffffffffffffff57000ee17800000000000000bbdb2bea17ffffffffffffff0eb3fa53c <|
  consChunk 288 0x80000000000000056b3f19797ffffffffffffffab449cc9e800000000000000aee259851 <|
  consChunk 288 0x7ffffffffffffffbda032b357ffffffffffffffbe36b81e7800000000000000559884c3d <|
  consChunk 288 0x7ffffffffffffffeb01a68748000000000000004ee75f8027ffffffffffffffffdbc6ba0 <|
  consChunk 288 0x7fffffffffffffff5947b5d48000000000000002d4d9b41c7ffffffffffffffd90bb3130 <|
  consChunk 288 0x7ffffffffffffffded888a177fffffffffffffff5d13cb247ffffffffffffffcddfc4dd7 <|
  consChunk 288 0x800000000011746776f2634b80000000021137374ca5f4e87fffffffffffffffe8bcd84d <|
  consChunk 288 0x8000000000000dddbafc4956800000000000ca9628a64746800000000000496a979cbd3c <|
  consChunk 288 0x800000000000214f2daa5c728000000000000cb3d696a3d88000000000003525b072409b <|
  consChunk 288 0x80000000000006d6b24b152880000000000002242f81f999800000000000179134447898 <|
  consChunk 288 0x80000000000000dcfa36f7b180000000000000f99d496d318000000000000057cc4726e0 <|
  consChunk 288 0x80000000000000afcf3d8ba58000000000000003ab055db28000000000000206a0d5bd92 <|
  consChunk 288 0x800000000000007951ff5b5580000000000000e4b9d651fa8000000000000023874d0830 <|
  consChunk 288 0x800000000000000f2140701e8000000000000062bb66adbc80000000000000138c467910 <|
  consChunk 288 0x800000000000000dde9a22058000000000000008bf3a776380000000000000760ab97169 <|
  0x800000000000d08ec21057d380000000000065f6328216b380000000000000004fb5dc25

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5231` pass. -/
theorem node5231_first : firstCheck 5231 node5231 = true := by
  cega

/-- The fields `13` to `24` of the node `5231` pass. -/
theorem node5231_second : fieldsCheck 13 12 5231 node5231 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

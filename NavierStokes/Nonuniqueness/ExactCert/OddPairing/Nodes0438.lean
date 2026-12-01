/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0426
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3504` to `3511` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3504` to `3511`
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

* `node3504` to `node3511`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3504_first`, `_second` to `node3511_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3504`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3504 : ℕ :=
  consChunk 288 0x800000000000083a883f658a8000000000000ae0dd6ddcfe7ffffffffffff4a83b8e0500 <|
  consChunk 288 0x800000000000033c7d56bc1e7ffffffffffffc5f816634bc7ffffffffffffad9081c32d9 <|
  consChunk 288 0x7ffffffffffffdcd00b6500c80000000000000fcd56cf9997ffffffffffffd38944fbe25 <|
  consChunk 288 0x8000000000000084c0c07cab7ffffffffffffefd435dece8800000000000016825ec8dda <|
  consChunk 288 0x7fffffffffffff1d3b9af5687fffffffffffff5b10bf3e6380000000000000f5580840fb <|
  consChunk 288 0x7fffffffffffffb968e367d380000000000000b379d6b8e97ffffffffffffff91a0db993 <|
  consChunk 288 0x7fffffffffffffcdb1418b86800000000000005c7f5019ff7fffffffffffff842a7812f4 <|
  consChunk 288 0x7fffffffffffff9a2b299fab7ffffffffffffff21d4960707fffffffffffff8ac01799df <|
  consChunk 288 0x80000005984191519e9d65188000000619a7d60059c97a547ffffffffffffff329793a02 <|
  consChunk 288 0x80000000ca9f3539294d96de80000001874644a7eece381a8000000371c72e4df35ab587 <|
  consChunk 288 0x800000000ac8121e041085c980000000616cf45d57dc5ad8800000008df0b52126d701ba <|
  consChunk 288 0x800000000f7f27285e1f44c0800000001f650ba0b083588c80000000402fc61d3ffbf322 <|
  consChunk 288 0x8000000006a7bfbaf3f7d3f9800000000b05ba2de9731ccd8000000004a2db6f24c675d8 <|
  consChunk 288 0x8000000005f9c30dbea32dd280000000002df1713413e4dc8000000009f8dc7b03ff1b65 <|
  consChunk 288 0x80000000024b9b1597a5b944800000000273816235d4bdac80000000016d0636a8fc5c5b <|
  consChunk 288 0x80000000003ccd4f9167de6d80000000039e38ea425c68718000000000747e43f5fee17d <|
  consChunk 288 0x8000000000000001f25ec02b800000000012060cdd88542880000000025438df4146ee0b <|
  0x80000000000cd3b7e393f6db80000000000cd8d9ec28b3bc8000000000000000098a5071

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3504` pass. -/
theorem node3504_first : firstCheck 3504 node3504 = true := by
  cega

/-- The fields `13` to `24` of the node `3504` pass. -/
theorem node3504_second : fieldsCheck 13 12 3504 node3504 = true := by
  cega

/-- The stored value of the node `3505`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3505 : ℕ :=
  consChunk 288 0x80000000000008357fea53b48000000000000ad553a0310a7ffffffffffff4b50d0b3c4a <|
  consChunk 288 0x800000000000033985ec5b0d7ffffffffffffc600a5601b77ffffffffffffad943a80c72 <|
  consChunk 288 0x7ffffffffffffdcd1ceb7db180000000000000fbec88dd997ffffffffffffd3b2f9f82af <|
  consChunk 288 0x800000000000008402bc0cf67ffffffffffffefe03ec37bf8000000000000168ef81b312 <|
  consChunk 288 0x7fffffffffffff1dd2e69ffe7fffffffffffff5b2887a5bd80000000000000f37c8551f8 <|
  consChunk 288 0x7fffffffffffffb84aa4dfab80000000000000b399dcad327ffffffffffffff910a96121 <|
  consChunk 288 0x7fffffffffffffcd8efa93c6800000000000005cf012a7ec7fffffffffffff84c01e306c <|
  consChunk 288 0x7fffffffffffff9ad0f4c2327ffffffffffffff10f80598c7fffffffffffff8b89603c47 <|
  consChunk 288 0x800000059bc4c31e8dd37acf800000061c44d0a5243c7cd87ffffffffffffff3b7999fe4 <|
  consChunk 288 0x80000000cbaba5f6dfd2e32a80000001898b177d4b4744a08000000375924dd0b67e2ef9 <|
  consChunk 288 0x800000000ad27ddc9956a9298000000061ae6c6126c5db44800000008e510c9303e78409 <|
  consChunk 288 0x800000000f8cccbedb8cdb02800000001fa0e8d03921b88b800000004092cac3a3a6652c <|
  consChunk 288 0x8000000006b04c83f5bd19cb800000000b02132a7b5340508000000004a3e07c5c1f1998 <|
  consChunk 288 0x800000000607364f5e8ef04880000000002ecd92b926037b800000000a02eeffcf2deacc <|
  consChunk 288 0x80000000025052563f50dd4b800000000273f33d8c69fd6f800000000172b083be04ba53 <|
  consChunk 288 0x80000000003de2333d09cf3980000000039b483005802b7a8000000000750cefbbd81ad2 <|
  consChunk 288 0x8000000000000001e948fc0680000000001267b2beae754f8000000002568afc410bc1b7 <|
  0x80000000000cd470dd6c0aa980000000000cd984a7df5fb58000000000000000096fd6e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3505` pass. -/
theorem node3505_first : firstCheck 3505 node3505 = true := by
  cega

/-- The fields `13` to `24` of the node `3505` pass. -/
theorem node3505_second : fieldsCheck 13 12 3505 node3505 = true := by
  cega

/-- The stored value of the node `3506`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3506 : ℕ :=
  consChunk 288 0x80000000000008305f25c7388000000000000ac9bd9844297ffffffffffff4c1ec179340 <|
  consChunk 288 0x80000000000003368ea03b137ffffffffffffc609c5b75ff7ffffffffffffad997034f41 <|
  consChunk 288 0x7ffffffffffffdcd4ae8cb4e80000000000000faffb27c227ffffffffffffd3dd4304603 <|
  consChunk 288 0x8000000000000083494dedd97ffffffffffffefebd2b81698000000000000169b3ee0531 <|
  consChunk 288 0x7fffffffffffff1e76819d267fffffffffffff5b420108b080000000000000f1a0ff75c0 <|
  consChunk 288 0x7fffffffffffffb733e7e2dd80000000000000b3b2a7ca7e7ffffffffffffff90e77ca37 <|
  consChunk 288 0x7fffffffffffffcd76f40c6f800000000000005d67bba6857fffffffffffff85571daa4c <|
  consChunk 288 0x7fffffffffffff9b7c91c8e17ffffffffffffff006a9c6297fffffffffffff8c4bfda0be <|
  consChunk 288 0x800000059f3f9fd92d2a9294800000061ed898a46adb5f437ffffffffffffff44e0bad9e <|
  consChunk 288 0x80000000ccb8d81081ebb62c800000018bd0259a78a4a27d80000003795955d63468ce9f <|
  consChunk 288 0x800000000adcbdf7e4b194458000000061ee9627f36d0bfb800000008eb1366719081b5f <|
  consChunk 288 0x800000000f9ad5ad0dc1cfca800000001fdd3d9392a3e9a28000000040f52c631edcf79f <|
  consChunk 288 0x8000000006b8dde9fcc667c9800000000afe383a26abbf568000000004a4f913bf210b14 <|
  consChunk 288 0x8000000006149f4b0824dbe280000000002faa1c8bc5f5b2800000000a0c870e347ba89e <|
  consChunk 288 0x800000000255413ccb01d69c800000000274640c808ef57a8000000001786a42800c9a22 <|
  consChunk 288 0x80000000003efdf8f68095d28000000003986e43756589c18000000000758a8ccd16bafa <|
  consChunk 288 0x8000000000000001e05dd628800000000012ca2adc458a8c800000000258a638cb3ade8b <|
  0x80000000000cd51f639fa52e80000000000cda250ee3b63f8000000000000000095596e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3506` pass. -/
theorem node3506_first : firstCheck 3506 node3506 = true := by
  cega

/-- The fields `13` to `24` of the node `3506` pass. -/
theorem node3506_second : fieldsCheck 13 12 3506 node3506 = true := by
  cega

/-- The stored value of the node `3507`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3507 : ℕ :=
  consChunk 288 0x800000000000082b2604ddd98000000000000abe1b3ab6107ffffffffffff4ced8b412a5 <|
  consChunk 288 0x80000000000003339766f93a7ffffffffffffc61379a101f7ffffffffffffada0224423d <|
  consChunk 288 0x7ffffffffffffdcd8a94658880000000000000fa0efe047a7ffffffffffffd4081c59c18 <|
  consChunk 288 0x80000000000000829481167c7ffffffffffffeff6f4c9f64800000000000016a72e3b27e <|
  consChunk 288 0x7fffffffffffff1f2612925b7fffffffffffff5b5d38d43180000000000000efc5d50eab <|
  consChunk 288 0x7fffffffffffffb62500546880000000000000b3c422ac6d7ffffffffffffff9135e2427 <|
  consChunk 288 0x7fffffffffffffcd69119aaa800000000000005de5c5f32c7fffffffffffff85ef6985b4 <|
  consChunk 288 0x7fffffffffffff9c2d8a0d6b7fffffffffffffef033574627fffffffffffff8d07ca64c7 <|
  consChunk 288 0x80000005a2b25f7100e4581a8000000621636ed1d523afa67ffffffffffffff4ec532862 <|
  consChunk 288 0x80000000cdc6db385b6c4e33800000018e157f21cda195fe800000037d1c65539a129a7b <|
  consChunk 288 0x800000000ae6d35e5b0e859a80000000622d7cf9d465037a800000008f1143a42b611d0a <|
  consChunk 288 0x800000000fa945ace142930e80000000201a0c1dd0f2da7c800000004156eb84f3845fd7 <|
  consChunk 288 0x8000000006c173a5ca3c454f800000000afa2f3f9922f4c38000000004a62706ac660b9e <|
  consChunk 288 0x800000000621fc64136c06e380000000003086f50bb42f5f800000000a15a56a94e4d979 <|
  consChunk 288 0x80000000025a684ecedd675d800000000274d3e54e1d6f0780000000017e3269e9c1753b <|
  consChunk 288 0x8000000000402011e4766713800000000395adddf96c4364800000000075f655d605e10b <|
  consChunk 288 0x8000000000000001d79c884a8000000000132e063ffc762f80000000025a8ba12777939d <|
  0x80000000000cd5c3bc884b1a80000000000cdabb67467b8c8000000000000000093b8fe7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3507` pass. -/
theorem node3507_first : firstCheck 3507 node3507 = true := by
  cega

/-- The fields `13` to `24` of the node `3507` pass. -/
theorem node3507_second : fieldsCheck 13 12 3507 node3507 = true := by
  cega

/-- The stored value of the node `3508`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3508 : ℕ :=
  consChunk 288 0x8000000000000825d4f3f2eb8000000000000ab26cca9b357ffffffffffff4dbd289116d <|
  consChunk 288 0x8000000000000330a0742cd27ffffffffffffc61dbef47c47ffffffffffffada84b35c27 <|
  consChunk 288 0x7ffffffffffffdcddba1b96b80000000000000f91a92cb067ffffffffffffd4337ed7d38 <|
  consChunk 288 0x8000000000000081e472ef007fffffffffffff001a60c88a800000000000016b2c411b4b <|
  consChunk 288 0x7fffffffffffff1fe12655747fffffffffffff5b7a39c65580000000000000edeb7dd9fa <|
  consChunk 288 0x7fffffffffffffb51e2d680f80000000000000b3ce4a88ec7ffffffffffffff91f37b390 <|
  consChunk 288 0x7fffffffffffffcd653962b4800000000000005e69bc4f447fffffffffffff8688f1a344 <|
  consChunk 288 0x7fffffffffffff9ce35ec2fd7fffffffffffffee0595232c7fffffffffffff8dbc9b7e51 <|
  consChunk 288 0x80000005a61d381e0c6f8e848000000623e59184e43858d77ffffffffffffff591ec1879 <|
  consChunk 288 0x80000000ced5bf720162807c80000001905b349866b848e38000000380db9adfeb3477c9 <|
  consChunk 288 0x800000000af0bf04d2cd237180000000626b2c4a2956cba1800000008f714571fc5f1e8e <|
  consChunk 288 0x800000000fb820701bf4180f800000002057569bd12503eb8000000041b808c7bda89f8a <|
  consChunk 288 0x8000000006ca0d6d86501552800000000af5fe202af853048000000004a76c242c9cda19 <|
  consChunk 288 0x80000000062f4c00cbeda62680000000003164023acb327f800000000a1e4b0ed27d8fd7 <|
  consChunk 288 0x80000000025fc80bac2dac4480000000027542df42d7d16f80000000018407dcbebb8e02 <|
  consChunk 288 0x80000000004147d8e3e4a53380000000039309a19522bbac8000000000764f949afd566e <|
  consChunk 288 0x8000000000000001cf04500e80000000001393dc5d72ba9380000000025c3c68cd4378d0 <|
  0x80000000000cd65e336b229180000000000cdb47fc04dd4b80000000000000000921c168

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3508` pass. -/
theorem node3508_first : firstCheck 3508 node3508 = true := by
  cega

/-- The fields `13` to `24` of the node `3508` pass. -/
theorem node3508_second : fieldsCheck 13 12 3508 node3508 = true := by
  cega

/-- The stored value of the node `3509`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3509 : ℕ :=
  consChunk 288 0x80000000000008206ca6c9a98000000000000aa6b2d7348f7ffffffffffff4e8d8f7b595 <|
  consChunk 288 0x800000000000032daa2cc9b87ffffffffffffc6289011e287ffffffffffffadb1e1b1dda <|
  consChunk 288 0x7ffffffffffffdce3d9c93fc80000000000000f822a700257ffffffffffffd45f60c4241 <|
  consChunk 288 0x8000000000000081394e71fa7fffffffffffff00be613b11800000000000016be00710df <|
  consChunk 288 0x7fffffffffffff20a735bab07fffffffffffff5b990bef7180000000000000ec12843770 <|
  consChunk 288 0x7fffffffffffffb41f9dbf7b80000000000000b3d12be26e7ffffffffffffff931d84ca1 <|
  consChunk 288 0x7fffffffffffffcd6b521a0d800000000000005ef335c0f37fffffffffffff8723a2daca <|
  consChunk 288 0x7fffffffffffff9d9d8a89ee7fffffffffffffed0e3a4b7b7fffffffffffff8e6a426d39 <|
  consChunk 288 0x80000005a9805075dc63443980000006265f2e983fa106407ffffffffffffff63e4cd417 <|
  consChunk 288 0x80000000cfe591a1aa9d5f3b8000000192a151833caff4138000000384970abd3c8ac4ef <|
  consChunk 288 0x800000000afa81a0e7fca5d68000000062a7ad7bfc3e58d2800000008fd14a3632ca8dc9 <|
  consChunk 288 0x800000000fc7691747b7f2688000000020951e38d54a2399800000004218832c39bbe77f <|
  consChunk 288 0x8000000006d2aaf7ca579a36800000000af1aa565e790c908000000004a8ca0d89276aff <|
  consChunk 288 0x80000000063c8c66c8c294158000000000324126ed81bb6c800000000a2678d249d2bb60 <|
  consChunk 288 0x80000000026560d0f2cc125a800000000275b114698edcbf800000000189e94fdf4f8d04 <|
  consChunk 288 0x8000000000427497aee2caa580000000039084076616442d80000000007695ac026f06a2 <|
  consChunk 288 0x8000000000000001c6946eeb800000000013fc48b01dd6fe80000000025db9e15ae56cef <|
  0x80000000000cd6eefeb7dc4e80000000000cdbcb03476400800000000000000009082ae3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3509` pass. -/
theorem node3509_first : firstCheck 3509 node3509 = true := by
  cega

/-- The fields `13` to `24` of the node `3509` pass. -/
theorem node3509_second : fieldsCheck 13 12 3509 node3509 = true := by
  cega

/-- The stored value of the node `3510`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3510 : ℕ :=
  consChunk 288 0x800000000000081aedf7840a8000000000000a9aee19a41f7ffffffffffff4f5eb3a80ca <|
  consChunk 288 0x800000000000032ab50ee1027ffffffffffffc633e5864457ffffffffffffadbcda515e2 <|
  consChunk 288 0x7ffffffffffffdceaffc639780000000000000f7277839e57ffffffffffffd48bb71acc5 <|
  consChunk 288 0x80000000000000809343f97e7fffffffffffff015b3c51dd800000000000016c8e481fe2 <|
  consChunk 288 0x7fffffffffffff2177af59667fffffffffffff5bb9b5431580000000000000ea3b79e435 <|
  consChunk 288 0x7fffffffffffffb329761b1c80000000000000b3ccdc97707ffffffffffffff94b0ff897 <|
  consChunk 288 0x7fffffffffffffcd7b403598800000000000005f81cf31607fffffffffffff87bf67c6f4 <|
  consChunk 288 0x7fffffffffffff9e5b8463d07fffffffffffffec1d92ec157fffffffffffff8f10916de6 <|
  consChunk 288 0x80000005acdbb4e4a97030cb8000000628d058fb062fb6fa7ffffffffffffff6f0e8dca8 <|
  consChunk 288 0x80000000d0f658befd0e273e8000000194e7d80981cde3bb80000003884eb714c82702b9 <|
  consChunk 288 0x800000000b041b71e7ff3c338000000062e3061e8a480d628000000090315b47dfdd6590 <|
  consChunk 288 0x800000000fd721c443e77d668000000020d3625040b753b080000000427856b95a4cc701 <|
  consChunk 288 0x8000000006db4bfdedf6fbe9800000000aed389d11f3a6538000000004aa42136aceeb42 <|
  consChunk 288 0x800000000649bb9df2fea8cb8000000000331e4198e8ca57800000000a2e2f2398d5f96d <|
  consChunk 288 0x80000000026b32c2ed173b5e8000000002761ea2c8a4072580000000018fd534916aad59 <|
  consChunk 288 0x800000000043a58be94c340180000000038e1f522cd17079800000000076c81fda85d7ef <|
  consChunk 288 0x8000000000000001be4c2a1380000000001467e90b51ca2c80000000025f0572d65823d2 <|
  0x80000000000cd7763c53d93d80000000000cdc449aad0a11800000000000000008eecbd4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3510` pass. -/
theorem node3510_first : firstCheck 3510 node3510 = true := by
  cega

/-- The fields `13` to `24` of the node `3510` pass. -/
theorem node3510_second : fieldsCheck 13 12 3510 node3510 = true := by
  cega

/-- The stored value of the node `3511`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3511 : ℕ :=
  consChunk 288 0x800000000000081559bd93818000000000000a8f1f4a108f7ffffffffffff503088dd8ab <|
  consChunk 288 0x8000000000000327c19406d67ffffffffffffc63fb8100607ffffffffffffadc929dbf13 <|
  consChunk 288 0x7ffffffffffffdcf323b6c9380000000000000f629426fb47ffffffffffffd4b8772681d <|
  consChunk 288 0x800000000000007ff27f82b27fffffffffffff01f0e52b44800000000000016d37148b29 <|
  consChunk 288 0x7fffffffffffff2252032f377fffffffffffff5bdc3a996680000000000000e866ea9a93 <|
  consChunk 288 0x7fffffffffffffb23bd9276280000000000000b3c17497bb7ffffffffffffff96aaefe94 <|
  consChunk 288 0x7fffffffffffffcd94e2d95780000000000000601523bb4b7fffffffffffff885c2a15e5 <|
  consChunk 288 0x7fffffffffffff9f1cc375e37fffffffffffffeb3406052c7fffffffffffff8faf60bfe6 <|
  consChunk 288 0x80000005b02f52e97f112b9e800000062b39042d4af0af177ffffffffffffff7a9340069 <|
  consChunk 288 0x80000000d208144d6084bc6580000001972ebe99f6eb89e5800000038c028c27bb2c25a6 <|
  consChunk 288 0x800000000b0d8c24ad72064480000000631d37076c4649c78000000090917bbd93c1bc89 <|
  consChunk 288 0x800000000fe74b6109b6e79a8000000021121ffb6aa1abbb8000000042d77bc7178f97ac <|
  consChunk 288 0x8000000006e3f03d123c969e800000000ae8acc5d7cc064d8000000004abd52340dfe3f0 <|
  consChunk 288 0x800000000656d7611a5f53db800000000033fb2d1a7cec2f800000000a356de41dabe0cb <|
  consChunk 288 0x8000000002713dbe65c691f78000000002768bacecee5115800000000195c9ac07741ee6 <|
  consChunk 288 0x800000000044d9eaef25513d80000000038bdd87d2370d93800000000076e698b76d0fe2 <|
  consChunk 288 0x8000000000000001b62aca60800000000014d75ca253ae6d80000000026020968ef0c316 <|
  0x80000000000cd7f3f18fed6e80000000000cdcb4c740feb1800000000000000008d5a3ba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3511` pass. -/
theorem node3511_first : firstCheck 3511 node3511 = true := by
  cega

/-- The fields `13` to `24` of the node `3511` pass. -/
theorem node3511_second : fieldsCheck 13 12 3511 node3511 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

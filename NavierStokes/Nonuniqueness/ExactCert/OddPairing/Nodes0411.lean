/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0399
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3288` to `3295` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3288` to `3295`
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

* `node3288` to `node3295`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3288_first`, `_second` to `node3295_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3288`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3288 : ℕ :=
  consChunk 288 0x800000000000034433d6f12f80000000000015828df871c17fffffffffffec4812da720c <|
  consChunk 288 0x800000000000021d3d23e2cf7ffffffffffff9af00ef83ad7fffffffffffff627814db2b <|
  consChunk 288 0x7ffffffffffffcb38c2468ec800000000000014919964a578000000000000034eaefb92b <|
  consChunk 288 0x800000000000006e4d1e85628000000000000009a49336cf80000000000000bb60db46b3 <|
  consChunk 288 0x7ffffffffffffefcd9a505117fffffffffffffafa94c59c0800000000000017111fda007 <|
  consChunk 288 0x8000000000000043e22abd2c7fffffffffffffd81cc9259280000000000000a087bfffdf <|
  consChunk 288 0x8000000000000009c17c1e6380000000000000dd18f8925c7fffffffffffffd7a47d12ee <|
  consChunk 288 0x800000000000006388b86b0a7fffffffffffffc4f8061bc87fffffffffffff50b3fec408 <|
  consChunk 288 0x800000028f1da4afeb13e47a80000002a83e79139b8c77048000000000000040942d2d15 <|
  consChunk 288 0x8000000043667dd700b0311c8000000053f50a161466539c80000000cad7ac66fb7a9934 <|
  consChunk 288 0x8000000002d94b5cd67631f38000000014b3cad03a4e5aaa800000002daf409b790cff0c <|
  consChunk 288 0x80000000042259160436040e800000000ab7745077fc03198000000010082f5f24ed781e <|
  consChunk 288 0x80000000018eed3003cbc4738000000003b5a54bf4c60c1a8000000000ebc786518d03d2 <|
  consChunk 288 0x8000000001c9b74be16f2b11800000000036057bdda6b258800000000239e88ea30e02c5 <|
  consChunk 288 0x8000000000d76c8a4e854a1680000000015f942ad7cb405780000000005d36437b742cb5 <|
  consChunk 288 0x80000000002f3a510e8a41cb8000000000cfd615f648f28080000000001a7e698ba54683 <|
  consChunk 288 0x80000000000000aac458134d80000000002c40053380e86d8000000000987093bae66a95 <|
  0x800000000009529ed8c56a0c800000000009782243b845a3800000000000000075517a35

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3288` pass. -/
theorem node3288_first : firstCheck 3288 node3288 = true := by
  cega

/-- The fields `13` to `24` of the node `3288` pass. -/
theorem node3288_second : fieldsCheck 13 12 3288 node3288 = true := by
  cega

/-- The stored value of the node `3289`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3289 : ℕ :=
  consChunk 288 0x800000000000036b6aab640780000000000015c6eadce3bf7fffffffffffec2437be7aa8 <|
  consChunk 288 0x80000000000002355f2b5e367ffffffffffff99a6dab1a9c7fffffffffffff528637122f <|
  consChunk 288 0x7ffffffffffffcabd5a4c953800000000000014c97f77fae800000000000002facb40f7e <|
  consChunk 288 0x800000000000006a5761fb4380000000000000086c242d1380000000000000cbc420c19f <|
  consChunk 288 0x7ffffffffffffef3fc5597967fffffffffffffae37cfbca28000000000000175424c2a2f <|
  consChunk 288 0x8000000000000047a1ce22e97fffffffffffffdf3d7a974a800000000000009ece843f16 <|
  consChunk 288 0x800000000000000c3120770380000000000000da07d5e54e7fffffffffffffd85239db29 <|
  consChunk 288 0x8000000000000062aec93d177fffffffffffffc5239fd7aa7fffffffffffff47c79ba7be <|
  consChunk 288 0x800000028edafd29a5ed538480000002aa42ef541e86d85e800000000000004214eb5ebb <|
  consChunk 288 0x80000000436b056c86520b0280000000540eb7494601405980000000cb11b79effba97ae <|
  consChunk 288 0x8000000002d5e6f1e71110238000000014c5f867a75c74c5800000002dba2f1d6fb7a863 <|
  consChunk 288 0x8000000004295103be0a44bd800000000ab5a411d5dd10348000000010054619b6702f2e <|
  consChunk 288 0x80000000018fda506a8b67a88000000003b15c534b8c15468000000000ecef90a4d2d717 <|
  consChunk 288 0x8000000001cb5927b662940480000000003544785cf3de4080000000023a9b3a79568bf2 <|
  consChunk 288 0x8000000000d4ddc497d909c780000000015f7f839ca5fcdf80000000005f3d5ee9be8ec1 <|
  consChunk 288 0x80000000002e3fb85de853b28000000000d0e150b854f4e380000000001a48d4f491916c <|
  consChunk 288 0x80000000000000a65948af8c80000000002b7022c11bd45a800000000098e8797dabacad <|
  0x8000000000095a726c56a3528000000000097fc77fd74ab28000000000000000734f6ac9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3289` pass. -/
theorem node3289_first : firstCheck 3289 node3289 = true := by
  cega

/-- The fields `13` to `24` of the node `3289` pass. -/
theorem node3289_second : fieldsCheck 13 12 3289 node3289 = true := by
  cega

/-- The stored value of the node `3290`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3290 : ℕ :=
  consChunk 288 0x80000000000003919eeeeeab8000000000001606a1026a107fffffffffffec02ea2d3d0a <|
  consChunk 288 0x800000000000024d1aac55537ffffffffffff9877668d9e37fffffffffffff43329ff05e <|
  consChunk 288 0x7ffffffffffffca505717ecd800000000000014faf2c7869800000000000002aa9f9f598 <|
  consChunk 288 0x800000000000006639e1ce968000000000000007404c4e5580000000000000dc10b83724 <|
  consChunk 288 0x7ffffffffffffeeb3f52c3bb7fffffffffffffacd5f6bf2c8000000000000178e04d2f9f <|
  consChunk 288 0x800000000000004b3eaae9fd7fffffffffffffe65780024a800000000000009cd681d3ca <|
  consChunk 288 0x800000000000000e930e01b080000000000000d69360544f7fffffffffffffd8ea5c9925 <|
  consChunk 288 0x800000000000006196ab590c7fffffffffffffc59666d4e17fffffffffffff3f198bf5b8 <|
  consChunk 288 0x800000028ea7717057ae10e880000002ac554e39f60cce85800000000000004398423fa4 <|
  consChunk 288 0x800000004371719268597df880000000542e1eb9e4466ccd80000000cb5c6df5521b820f <|
  consChunk 288 0x8000000002d2a1505c2aaf128000000014d961ada0cc9c92800000002dc9245a162994e0 <|
  consChunk 288 0x8000000004308fc9b4daa33a800000000ab4f9daf59b8867800000001002a17fc7d4d9e9 <|
  consChunk 288 0x800000000190e4ed9dde8fc88000000003ad072683f025a68000000000ee330c192ae8f7 <|
  consChunk 288 0x8000000001cd17fcbcfba7298000000000348022beb8e7c480000000023b8dece0e2d80f <|
  consChunk 288 0x8000000000d24db40855524880000000015f81d3dd8291448000000000614465ca512739 <|
  consChunk 288 0x80000000002d3f1cdc7f4f3a8000000000d1f8e7e66ac9f780000000001a19af2c879738 <|
  consChunk 288 0x80000000000000a20e6c9f5280000000002aa7a893cdd7028000000000996fe3b8ba360d <|
  0x800000000009622c1c39ba5b80000000000987524bd714c98000000000000000716a6c4e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3290` pass. -/
theorem node3290_first : firstCheck 3290 node3290 = true := by
  cega

/-- The fields `13` to `24` of the node `3290` pass. -/
theorem node3290_second : fieldsCheck 13 12 3290 node3290 = true := by
  cega

/-- The stored value of the node `3291`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3291 : ℕ :=
  consChunk 288 0x80000000000003b6cacd030b8000000000001641cafb58a87fffffffffffebe418f8e83f <|
  consChunk 288 0x800000000000026468f0f6607ffffffffffff976129a96707fffffffffffff347d149a9c <|
  consChunk 288 0x7ffffffffffffc9f18278eef800000000000015262267a288000000000000025df2f5c39 <|
  consChunk 288 0x8000000000000061f822b00080000000000000061c57226480000000000000ec3fe3fb8f <|
  consChunk 288 0x7ffffffffffffee2a7a6879c7fffffffffffffab837c1d05800000000000017becde77ce <|
  consChunk 288 0x800000000000004eb44e8c097fffffffffffffed6b927746800000000000009aa2a535c7 <|
  consChunk 288 0x8000000000000010e354973680000000000000d2bee6e42a7fffffffffffffd96e2517b7 <|
  consChunk 288 0x80000000000000603f4ad71c7fffffffffffffc64db7f3917fffffffffffff36ad935e23 <|
  consChunk 288 0x800000028e82aa4e5b67fe9780000002ae755f00a0a14d76800000000000004519271afc <|
  consChunk 288 0x800000004379b0791568e0c28000000054530b9e8cee456f80000000cbb72e2b8e39b87e <|
  consChunk 288 0x8000000002cf7a131670c5388000000014edfd957ae039ef800000002ddbf5217b64c3e1 <|
  consChunk 288 0x8000000004381304af300ace800000000ab56a87868f90588000000010003cc969782810 <|
  consChunk 288 0x8000000001920c226d0028258000000003a8a495121f40258000000000ef91de64e83a8f <|
  consChunk 288 0x8000000001cef2c6b43deb6a800000000033b98c6f3f42c380000000023cbd7d8d60e408 <|
  consChunk 288 0x8000000000cfbed7da8dcff780000000015f9a3557cab03a8000000000634973b7e1b0ae <|
  consChunk 288 0x80000000002c39fb1d5325308000000000d31b5deab22538800000000019f027cc32ecdb <|
  consChunk 288 0x800000000000009de2ce8d84800000000029e5bcf769a3a980000000009a05704dca7d69 <|
  0x80000000000969c3257028f28000000000098eb938eb737480000000000000006f8a0b5e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3291` pass. -/
theorem node3291_first : firstCheck 3291 node3291 = true := by
  cega

/-- The fields `13` to `24` of the node `3291` pass. -/
theorem node3291_second : fieldsCheck 13 12 3291 node3291 = true := by
  cega

/-- The stored value of the node `3292`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3292 : ℕ :=
  consChunk 288 0x80000000000003daeb9700518000000000001678865d65697fffffffffffebc7b0e80ea1 <|
  consChunk 288 0x800000000000027b45580ab27ffffffffffff96637ca43137fffffffffffff26633474ff <|
  consChunk 288 0x7ffffffffffffc9a08dfcabc8000000000000154b46110d580000000000000214797e625 <|
  consChunk 288 0x800000000000005d963123ab8000000000000004fb10ad9b80000000000000fc4c35fcaa <|
  consChunk 288 0x7ffffffffffffeda399d95157fffffffffffffaa4006bc93800000000000017e69f4bdc2 <|
  consChunk 288 0x8000000000000051fe2aaeff7ffffffffffffff47a9bb831800000000000009835b48cd5 <|
  consChunk 288 0x80000000000000131e7c700680000000000000ce8e7471177fffffffffffffd9debdcf8b <|
  consChunk 288 0x800000000000005ea7acc0307fffffffffffffc746dfca4a7fffffffffffff2e871f7f96 <|
  consChunk 288 0x800000028e6c668ced736a7a80000002b0a2f600cd27e676800000000000004692a48559 <|
  consChunk 288 0x800000004383b44819726b4b80000000547d4d7f1a5f982f80000000cc21640c7a2fb5ad <|
  consChunk 288 0x8000000002cc7115bd0306a0800000001503c3df1f9170d9800000002df279b792299e26 <|
  consChunk 288 0x80000000043fd885d2a814bf800000000ab6eb96d41e25b9800000000ffe14c046c996b0 <|
  consChunk 288 0x8000000001934f18dff234bf8000000003a4341cb37c39c88000000000f10be3b449677a <|
  consChunk 288 0x8000000001d0e89feb152d22800000000032f1c1b9a1f82380000000023e26cdc2e0a2ad <|
  consChunk 288 0x8000000000cd33da77382f5f80000000015fc7cb194b32a78000000000654aa48cb004c7 <|
  consChunk 288 0x80000000002b31cfca92287b8000000000d4472b3fcd63e1800000000019cb74bd322e15 <|
  consChunk 288 0x8000000000000099d58019d78000000000292978a074e48a80000000009aa7d24fde35af <|
  0x8000000000097140c4f7eb3f800000000009960565140b2980000000000000006dae5ade

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3292` pass. -/
theorem node3292_first : firstCheck 3292 node3292 = true := by
  cega

/-- The fields `13` to `24` of the node `3292` pass. -/
theorem node3292_second : fieldsCheck 13 12 3292 node3292 = true := by
  cega

/-- The stored value of the node `3293`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3293 : ℕ :=
  consChunk 288 0x80000000000003fe013f5b9480000000000016aaf32bab447fffffffffffebad9d31c614 <|
  consChunk 288 0x8000000000000291acfbdaf77ffffffffffff957d9fd58a27fffffffffffff18e0e11c85 <|
  consChunk 288 0x7ffffffffffffc95d178d6bd8000000000000156a9c5c464800000000000001cdd948f04 <|
  consChunk 288 0x800000000000005918809b2d8000000000000003d6f27809800000000000010c3157545f <|
  consChunk 288 0x7ffffffffffffed1f8e4f44d7fffffffffffffa90b2c6eb180000000000001805a6f38f8 <|
  consChunk 288 0x800000000000005517ae2e247ffffffffffffffb85a341aa8000000000000095925a2ddf <|
  consChunk 288 0x8000000000000015417b04db80000000000000ca06b2336c7fffffffffffffda3d3d9033 <|
  consChunk 288 0x800000000000005ccef7ff937fffffffffffffc87f156f397fffffffffffff26a950ba94 <|
  consChunk 288 0x800000028e647a8a61a1a04c80000002b2ddf29ae8d4a5fb8000000000000047ffe75e4b <|
  consChunk 288 0x80000000438f7343a95ae2098000000054acb86d23d778ba80000000cc9a8867c1bab0d2 <|
  consChunk 288 0x8000000002c986760f68dd2280000000151aad378b21dfc2800000002e0c8df733d556dc <|
  consChunk 288 0x800000000447de5f2c334159800000000ab97344095f4302800000000ffc27cbb6d03948 <|
  consChunk 288 0x800000000194ad08e693e66f80000000039fb5eab5608ff98000000000f2a0f102a511b0 <|
  consChunk 288 0x8000000001d2f8c3b0d16b0180000000003229c86a97103480000000023fc6d1c0b43be8 <|
  consChunk 288 0x8000000000caaf8b8bcc745e80000000016009c15e77d8a38000000000674619bb740cea <|
  consChunk 288 0x80000000002a2814061f502f8000000000d57ac27b374439800000000019aad3f5ff7cf8 <|
  consChunk 288 0x8000000000000095e599b26080000000002871e9dec7bd1a80000000009b55d437323e0f <|
  0x80000000000978a1d55407a88000000000099d343709ad2780000000000000006bd77cd6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3293` pass. -/
theorem node3293_first : firstCheck 3293 node3293 = true := by
  cega

/-- The fields `13` to `24` of the node `3293` pass. -/
theorem node3293_second : fieldsCheck 13 12 3293 node3293 = true := by
  cega

/-- The stored value of the node `3294`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3294 : ℕ :=
  consChunk 288 0x80000000000004200d9c61d980000000000016d9330a3e757fffffffffffeb95c8302512 <|
  consChunk 288 0x80000000000002a79e2b6ee87ffffffffffff94aec47b5f57fffffffffffff0bf0d97f53 <|
  consChunk 288 0x7ffffffffffffc926b06fe8980000000000001584681086080000000000000189b13b91b <|
  consChunk 288 0x800000000000005483b9138a8000000000000002aa6b2044800000000000011bebad61d2 <|
  consChunk 288 0x7ffffffffffffec9e8bbb99f7fffffffffffffa7e473a4d48000000000000181c1d387f3 <|
  consChunk 288 0x8000000000000057fc6d157b80000000000000028db0b50b8000000000000092bb389c31 <|
  consChunk 288 0x8000000000000017499f6cb080000000000000c52cbc918d7fffffffffffffda8aa85b3d <|
  consChunk 288 0x800000000000005ab481852f7fffffffffffffc9f36cc8597fffffffffffff1f170a611d <|
  consChunk 288 0x800000028e6acdbc763742bf80000002b5263d274bd2c01280000000000000495c51ca39 <|
  consChunk 288 0x80000000439ce77e59747f558000000054e124f987e546f480000000cd2220669be92d03 <|
  consChunk 288 0x8000000002c6ba8d905a6940800000001532b341f48f69ac800000002e2a1129023d3eb1 <|
  consChunk 288 0x80000000045022e5a598ef9c800000000abcf884ccf36831800000000ffa75d151eb4f9f <|
  consChunk 288 0x8000000001962537463b7c7480000000039b2acf0666a0d88000000000f450d69ef20cee <|
  consChunk 288 0x8000000001d5228d1ceedc5f800000000031629e6dec9f1c8000000002419a924fa2b15b <|
  consChunk 288 0x8000000000c834d74663cc318000000001605f4d6802f1688000000000693a00c23b01a3 <|
  consChunk 288 0x8000000000291e3a1cc5b7948000000000d6b4927daa83118000000000198d8c47ab0568 <|
  consChunk 288 0x8000000000000092123a6cff800000000027be18db1bf52780000000009c0e595a47ba6a <|
  0x8000000000097fe4e729ab12800000000009a44403f5115a80000000000000006a05946f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3294` pass. -/
theorem node3294_first : firstCheck 3294 node3294 = true := by
  cega

/-- The fields `13` to `24` of the node `3294` pass. -/
theorem node3294_second : fieldsCheck 13 12 3294 node3294 = true := by
  cega

/-- The stored value of the node `3295`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3295 : ℕ :=
  consChunk 288 0x800000000000044113949d418000000000001703685c73467fffffffffffeb801c274927 <|
  consChunk 288 0x80000000000002bd17d09abc7ffffffffffff93f6171eb587ffffffffffffeff8d6a3d7c <|
  consChunk 288 0x7ffffffffffffc8fce53c6f480000000000001598ed0b1dd80000000000000147a125c34 <|
  consChunk 288 0x800000000000004fdc7d478680000000000000017030fcb7800000000000012b77efa9fb <|
  consChunk 288 0x7ffffffffffffec20c2d8be87fffffffffffffa6cb5477718000000000000182a3ff3cff <|
  consChunk 288 0x800000000000005aa84ef6ed800000000000000993a9fb88800000000000008fb302ca4e <|
  consChunk 288 0x8000000000000019347acf7780000000000000c005f1e9087fffffffffffffdac7efb030 <|
  consChunk 288 0x800000000000005857d98a617fffffffffffffcba0c501c07fffffffffffff17d305f394 <|
  consChunk 288 0x800000028e7f56589828583380000002b77bc348a8d18e5c800000000000004aa39096ab <|
  consChunk 288 0x8000000043ac0e1b2f29cdad80000000551a6fda2f883e0c80000000cdb7bc349ca8ed13 <|
  consChunk 288 0x8000000002c40de404369a0680000000154bd084cd4bab2c800000002e4ae58d829d6393 <|
  consChunk 288 0x800000000458a4a7e93953ce800000000ac172ec9577d5b5800000000ff8ffec712e3386 <|
  consChunk 288 0x800000000197b6f4c31e0596800000000396942232b893338000000000f61b6204084a30 <|
  consChunk 288 0x8000000001d765721c51a7df8000000000309d385c3405ec8000000002439f2643211b27 <|
  consChunk 288 0x8000000000c5c6bb19771af5800000000160c7ad3779d8ba80000000006b249a02f1deef <|
  consChunk 288 0x80000000002815aa6a295e028000000000d7f306cb8bab2180000000001972ed85de4e91 <|
  consChunk 288 0x800000000000008e5a87e0c28000000000270d0caa12874480000000009cd05e926e836f <|
  0x800000000009870bb4d59144800000000009ab3695e54d2480000000000000006838ea00

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3295` pass. -/
theorem node3295_first : firstCheck 3295 node3295 = true := by
  cega

/-- The fields `13` to `24` of the node `3295` pass. -/
theorem node3295_second : fieldsCheck 13 12 3295 node3295 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

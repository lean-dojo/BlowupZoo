/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0433
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3560` to `3567` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3560` to `3567`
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

* `node3560` to `node3567`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3560_first`, `_second` to `node3567_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3560`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3560 : ℕ :=
  consChunk 288 0x80000000000006a50314f801800000000000081ace3e4bf57ffffffffffff7b67e97a928 <|
  consChunk 288 0x800000000000029871808cb37ffffffffffffcb6455e4cf67ffffffffffffb63ff4f5465 <|
  consChunk 288 0x7ffffffffffffe27b44e7bb180000000000000bc31faaec27ffffffffffffde7055be926 <|
  consChunk 288 0x8000000000000073d53ba1117fffffffffffff116e73219b8000000000000163449f75d7 <|
  consChunk 288 0x7fffffffffffff5f8236e0697fffffffffffff6db45a6d0c80000000000000a72e765a93 <|
  consChunk 288 0x7fffffffffffffb2ac51628680000000000000958013e4998000000000000010964e64f7 <|
  consChunk 288 0x7fffffffffffffeae256a6a1800000000000006f7bf6e9ae7fffffffffffffa70a3c1c32 <|
  consChunk 288 0x7fffffffffffffb95a051ece7fffffffffffffe74352b3937fffffffffffff96e75deb1e <|
  consChunk 288 0x8000000629e43ab6157feee48000000676a37081149a57e080000000000000143303bf54 <|
  consChunk 288 0x800000010a4abae6051ea0c08000000204e512812f9d558d800000042951fc5bccf0b215 <|
  consChunk 288 0x800000000c10fd64685d80558000000069670d7178583b6d80000000a40b7f73b41926aa <|
  consChunk 288 0x80000000151c8d12f5c91f67800000002dcd85642e15286e800000004fb19d4ec5e7c946 <|
  consChunk 288 0x80000000087a04c34b681934800000000a9b9f40aa6ee9388000000005aad856e80974c6 <|
  consChunk 288 0x8000000007fa440747d5feca800000000068c15cb1b66d248000000009f83f334508fb56 <|
  consChunk 288 0x800000000430666e95f4941d8000000002970b3ba5478acc80000000022bca220e55dade <|
  consChunk 288 0x800000000042be04a28a053780000000040f42db4eb9355b80000000003f8e37a62ddbe9 <|
  consChunk 288 0x8000000000000000b3bf8eb9800000000044593550ba6d9e800000000253a62c13aed138 <|
  0x80000000000cc1554507021e80000000000cc3f92aeac6f780000000000000000576e784

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3560` pass. -/
theorem node3560_first : firstCheck 3560 node3560 = true := by
  cega

/-- The fields `13` to `24` of the node `3560` pass. -/
theorem node3560_second : fieldsCheck 13 12 3560 node3560 = true := by
  cega

/-- The stored value of the node `3561`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3561 : ℕ :=
  consChunk 288 0x800000000000069bcb886e40800000000000080d0f560c907ffffffffffff7c56cd1fdbb <|
  consChunk 288 0x80000000000002957005479e7ffffffffffffcb8f9e33f9b7ffffffffffffb6895b55616 <|
  consChunk 288 0x7ffffffffffffe2a7934f4c180000000000000baeca282e07ffffffffffffdea56e85cae <|
  consChunk 288 0x8000000000000073c3e2a22f7fffffffffffff11dfe8d5bf80000000000001621126b715 <|
  consChunk 288 0x7fffffffffffff60aeecc9907fffffffffffff6e524cffaf80000000000000a664dc7a3f <|
  consChunk 288 0x7fffffffffffffb36d1b3ebe80000000000000948dc94efa80000000000000111c1c2b79 <|
  consChunk 288 0x7fffffffffffffeb85fe7e02800000000000006f1c46e5067fffffffffffffa79df2d043 <|
  consChunk 288 0x7fffffffffffffb9771c432d7fffffffffffffe7cfba95fb7fffffffffffff97034e3052 <|
  consChunk 288 0x800000062b83b0d334ea37ab8000000677542dfc5d1033bb80000000000000143b4b8e21 <|
  consChunk 288 0x800000010b82fb344aa16568800000020709843caba607f4800000042bf79662a3f52a67 <|
  consChunk 288 0x800000000c12b39242383ed980000000697638c915a87edf80000000a47d48c9c48e57b7 <|
  consChunk 288 0x800000001541a2510dd4dc29800000002e0a50d273e971b4800000004fd2993ebadccd62 <|
  consChunk 288 0x8000000008811a42b4f474f4800000000aa196e8a226513b8000000005b45fc880575809 <|
  consChunk 288 0x8000000007fda394306f9e5c80000000006a84963d9129218000000009f438441d982df9 <|
  consChunk 288 0x800000000437e2b6d6283c7f8000000002984af0d283b5ea80000000022957bce84a536e <|
  consChunk 288 0x800000000040dc0a3171d26080000000041691c4bd88a94a80000000003e8235cf7ccef9 <|
  consChunk 288 0x8000000000000000b09643ea800000000044bfe6d41d610e8000000002550a30d900ac75 <|
  0x80000000000cbff5d69249d280000000000cc290da1f45b18000000000000000056820f1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3561` pass. -/
theorem node3561_first : firstCheck 3561 node3561 = true := by
  cega

/-- The fields `13` to `24` of the node `3561` pass. -/
theorem node3561_second : fieldsCheck 13 12 3561 node3561 = true := by
  cega

/-- The stored value of the node `3562`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3562 : ℕ :=
  consChunk 288 0x800000000000069284847c5680000000000007ff47c4552a7ffffffffffff7d461f75f33 <|
  consChunk 288 0x80000000000002926c1e50897ffffffffffffcbbb9cf43db7ffffffffffffb6d3d603d66 <|
  consChunk 288 0x7ffffffffffffe2d44ae211a80000000000000b9a71b5b0b7ffffffffffffdeda8ac6db5 <|
  consChunk 288 0x8000000000000073b1d2717a7fffffffffffff125640c08c8000000000000160d35bcf97 <|
  consChunk 288 0x7fffffffffffff61d7fdfd697fffffffffffff6ef2d975f280000000000000a59f22bd4a <|
  consChunk 288 0x7fffffffffffffb431b7ec5e80000000000000939aeaf3f080000000000000119fca8b8b <|
  consChunk 288 0x7fffffffffffffec265a8cb9800000000000006eb474f3407fffffffffffffa830c803ec <|
  consChunk 288 0x7fffffffffffffb9915d6f427fffffffffffffe85e4421217fffffffffffff97237e0d60 <|
  consChunk 288 0x800000062d1aec625ac91b5e8000000677fd2c2482ca826380000000000000143d4159b1 <|
  consChunk 288 0x800000010cbbff043859413880000002092c9c7d323436d8800000042e9743c050db68c1 <|
  consChunk 288 0x800000000c1451ba9b5307518000000069852445a2559e3480000000a4efe88026df82a7 <|
  consChunk 288 0x80000000156702cfaceb6a49800000002e467fcae09f4331800000004ff235f325a810de <|
  consChunk 288 0x80000000088819c1a85f33fe800000000aa7feb9bbfd16138000000005be179023e9c643 <|
  consChunk 288 0x800000000800def0308d4a4480000000006c528f3cbc7e8c8000000009f05a4a68c6546b <|
  consChunk 288 0x80000000043f11f92e1c942880000000029994c99ef67a68800000000226ab36d238331b <|
  consChunk 288 0x80000000003ef2780fa9cf4280000000041df78c49bf440280000000003d8280f767313d <|
  consChunk 288 0x8000000000000000ad7c9d648000000000450eed6fbf67028000000002569376c1ad6e93 <|
  0x80000000000cbe8e20e6addd80000000000cc120552975dd8000000000000000055973fa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3562` pass. -/
theorem node3562_first : firstCheck 3562 node3562 = true := by
  cega

/-- The fields `13` to `24` of the node `3562` pass. -/
theorem node3562_second : fieldsCheck 13 12 3562 node3562 = true := by
  cega

/-- The stored value of the node `3563`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3563 : ℕ :=
  consChunk 288 0x80000000000006892ed21b9180000000000007f1784d27427ffffffffffff7e35d45287e <|
  consChunk 288 0x800000000000028f662c44e37ffffffffffffcbe84a59a527ffffffffffffb71f5a4b210 <|
  consChunk 288 0x7ffffffffffffe30162d75cb80000000000000b8619099247ffffffffffffdf0fa38c38c <|
  consChunk 288 0x80000000000000739f0c202f7fffffffffffff12d162aeec800000000000015f8ba0d9a3 <|
  consChunk 288 0x7fffffffffffff62fd30f6c17fffffffffffff6f95f69d6280000000000000a4dd4f00fc <|
  consChunk 288 0x7fffffffffffffb4f9c47d248000000000000092a7bbd73b80000000000000122130535e <|
  consChunk 288 0x7fffffffffffffecc357f904800000000000006e44c084497fffffffffffffa8c2b26557 <|
  consChunk 288 0x7fffffffffffffb9a8f7ba147fffffffffffffe8eeb128417fffffffffffff9748077186 <|
  consChunk 288 0x800000062eaa07b563df6bb280000006789e888fa315b7b5800000000000001439015bd9 <|
  consChunk 288 0x800000010df5cc3e2d998c6b800000020b4e5f0b92d7dc4c8000000431311167a67b170f <|
  consChunk 288 0x800000000c15d93338906c1e800000006993da87595c219180000000a563682148877594 <|
  consChunk 288 0x80000000158caca51ac3a553800000002e820e5d02f6fec780000000501078a9ffb5887a <|
  consChunk 288 0x80000000088f02ae2aa415a6800000000aaed86bf26a7f728000000005c7ffde04d9623f <|
  consChunk 288 0x800000000803f881451052a080000000006e2b2532b8f5708000000009eca974f84a8daf <|
  consChunk 288 0x800000000445f15350fc7bc780000000029ae90b4b7e043c800000000223c65896c4d40d <|
  consChunk 288 0x80000000003d02d808410457800000000425716b5683d3ad80000000003c8f35e31f4751 <|
  consChunk 288 0x8000000000000000aa7254a680000000004545abf92c6a708000000002584281ccd0d175 <|
  0x80000000000cbd1e46afa08280000000000cbfa7be8d7dbe8000000000000000054ae07b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3563` pass. -/
theorem node3563_first : firstCheck 3563 node3563 = true := by
  cega

/-- The fields `13` to `24` of the node `3563` pass. -/
theorem node3563_second : fieldsCheck 13 12 3563 node3563 = true := by
  cega

/-- The stored value of the node `3564`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3564 : ℕ :=
  consChunk 288 0x800000000000067fcb4bdb5f80000000000007e3a1c7d15e7ffffffffffff7f25de6c534 <|
  consChunk 288 0x800000000000028c5e9ad7c67ffffffffffffcc159dc7cad7ffffffffffffb76bdc8808a <|
  consChunk 288 0x7ffffffffffffe32ed1f2cde80000000000000b71c3065147ffffffffffffdf44b15d6de <|
  consChunk 288 0x80000000000000738b9401897fffffffffffff13513032f3800000000000015e3a5f5926 <|
  consChunk 288 0x7fffffffffffff641e4b27577fffffffffffff703b99a4bc80000000000000a41f6a1474 <|
  consChunk 288 0x7fffffffffffffb5c4dcb7d58000000000000091b480c74f8000000000000012a0256cdf <|
  consChunk 288 0x7fffffffffffffed5ce63129800000000000006dcd6e50a57fffffffffffffa953a7448f <|
  consChunk 288 0x7fffffffffffffb9be1992967fffffffffffffe980c4a41e7fffffffffffff9770fef0fd <|
  consChunk 288 0x800000063030f54838ad189980000006793838f20cc070fb80000000000000142eaa40ff <|
  consChunk 288 0x800000010f305df2514fe58a800000020d6ebe831d5e08928000000433c4ee4379b16cad <|
  consChunk 288 0x800000000c174a971447242a8000000069a26027c7d0f39c80000000a5d7c9129982e006 <|
  consChunk 288 0x8000000015b29c012ec64d36800000002ebcf542670e38d080000000502d61b50c9bf64d <|
  consChunk 288 0x800000000895d4818b2b6068800000000ab6249de8c0c9a58000000005d218525350a121 <|
  consChunk 288 0x800000000806f2531c7caa1c8000000000700e30703ac01b8000000009e92909237cdb3d <|
  consChunk 288 0x80000000044c7d98ca21085d80000000029c4800123b2a95800000000220aaad801b6cb3 <|
  consChunk 288 0x80000000003b0ec956b3971680000000042cfc45dbbf8fe680000000003ba86ff3af6bdb <|
  consChunk 288 0x8000000000000000a777246f80000000004563ac039bfa0980000000025a17b45567de53 <|
  0x80000000000cbba6421abd6a80000000000cbe2710520a9f8000000000000000053c664f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3564` pass. -/
theorem node3564_first : firstCheck 3564 node3564 = true := by
  cega

/-- The fields `13` to `24` of the node `3564` pass. -/
theorem node3564_second : fieldsCheck 13 12 3564 node3564 = true := by
  cega

/-- The stored value of the node `3565`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3565 : ℕ :=
  consChunk 288 0x80000000000006765ab7e5e280000000000007d5c4f70b0b7ffffffffffff801631b9887 <|
  consChunk 288 0x800000000000028955c645ea7ffffffffffffcc438fa5a6c7ffffffffffffb7b9523704b <|
  consChunk 288 0x7ffffffffffffe35c8fc9f6180000000000000b5d723c4d07ffffffffffffdf79ada85ae <|
  consChunk 288 0x80000000000000737769594c7fffffffffffff13d592337a800000000000015cdff6d6f3 <|
  consChunk 288 0x7fffffffffffff653b1ad2a17fffffffffffff70e3b785ff80000000000000a365746ca2 <|
  consChunk 288 0x7fffffffffffffb692a1a2688000000000000090c179bdf780000000000000131c85d042 <|
  consChunk 288 0x7fffffffffffffedf2f4a95c800000000000006d4ec15dd67fffffffffffffa9e39c4cb9 <|
  consChunk 288 0x7fffffffffffffb9d0f400037fffffffffffffea1440518b7fffffffffffff979e78bf57 <|
  consChunk 288 0x8000000631af82857cfa34868000000679ca0e356b52003680000000000000141e5f0cd4 <|
  consChunk 288 0x80000001106ba49006a7bfda800000020f8d9cd9aa11e969800000043652acd6c285a544 <|
  consChunk 288 0x800000000c18a5cd779f3ac68000000069b0b3f6a4c6ae9680000000a64d04cc67eebeb6 <|
  consChunk 288 0x8000000015d8cb3798d7dfb3800000002ef729f90595eb87800000005048ecb18a9c8351 <|
  consChunk 288 0x80000000089c8ebffae7db91800000000abde2dc9cd7de378000000005dc5ffd9492b2a4 <|
  consChunk 288 0x800000000809ce1898ad00a0800000000071fb87c59ee7f68000000009e5db6a6625d54e <|
  consChunk 288 0x800000000452b35949627b1d80000000029db1f6b757dfd080000000021d598881885abe <|
  consChunk 288 0x80000000003917fbec4603c480000000043494ad7b70c1e780000000003ace46c6b7977e <|
  consChunk 288 0x8000000000000000a48ac8ac800000000045689e5c1eb6be80000000025c134e73cfc353 <|
  0x80000000000cba25e832b37b80000000000cbc9e1f5b382c8000000000000000052e0550

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3565` pass. -/
theorem node3565_first : firstCheck 3565 node3565 = true := by
  cega

/-- The fields `13` to `24` of the node `3565` pass. -/
theorem node3565_second : fieldsCheck 13 12 3565 node3565 = true := by
  cega

/-- The stored value of the node `3566`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3566 : ℕ :=
  consChunk 288 0x800000000000066cdda68e5180000000000007c7e265b3067ffffffffffff8106c587246 <|
  consChunk 288 0x80000000000002864be441bb7ffffffffffffcc721af615a7ffffffffffffb807b3c12f1 <|
  consChunk 288 0x7ffffffffffffe38a95dcaed80000000000000b49287ca117ffffffffffffdfae93f9a81 <|
  consChunk 288 0x8000000000000073627f4b3d7fffffffffffff145e848242800000000000015b7cadfa71 <|
  consChunk 288 0x7fffffffffffff66537f761d7fffffffffffff718e4670d280000000000000a2af5c8b27 <|
  consChunk 288 0x7fffffffffffffb762befaff800000000000008fcedc166480000000000000139633d758 <|
  consChunk 288 0x7fffffffffffffee85712114800000000000006cc8f5009a7fffffffffffffaa728938b4 <|
  consChunk 288 0x7fffffffffffffb9e1bd926f7fffffffffffffeaa8e2d8ba7fffffffffffff97d08d1997 <|
  consChunk 288 0x80000006332562cdf6b2e640800000067a53bfbf35da8096800000000000001408488e08 <|
  consChunk 288 0x8000000111a78875fe2aa2528000000211aacf9c4e6399d28000000438da0b35664a603d <|
  consChunk 288 0x800000000c19ea3963cd584e8000000069bed07f4076f79b80000000a6c30ed0ab15ac5b <|
  consChunk 288 0x8000000015ff332e154f2910800000002f309f9a5e31118380000000506311d7337c97df <|
  consChunk 288 0x8000000008a330f6205534a9800000000ac611e3baa33d748000000005e6d57eb2b92d84 <|
  consChunk 288 0x80000000080c8d43fbe22875800000000073f3026c0415b48000000009e2c24f85c674b5 <|
  consChunk 288 0x8000000004588eff63ae940f80000000029f27412d4b5e2c800000000219d41c3182cfb0 <|
  consChunk 288 0x80000000003720284219c4bb80000000043c36f197330d5f80000000003a00c9a5448814 <|
  consChunk 288 0x8000000000000000a1acfe768000000000455458a2e0f85480000000025e357147a27e88 <|
  0x80000000000cb89cfb55e1ec80000000000cbb0cade134bb8000000000000000051fbd5b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3566` pass. -/
theorem node3566_first : firstCheck 3566 node3566 = true := by
  cega

/-- The fields `13` to `24` of the node `3566` pass. -/
theorem node3566_second : fieldsCheck 13 12 3566 node3566 = true := by
  cega

/-- The stored value of the node `3567`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3567 : ℕ :=
  consChunk 288 0x8000000000000663545c9e0380000000000007b9fa4fc90a7ffffffffffff81f795d5ba2 <|
  consChunk 288 0x800000000000028340f54eaf7ffffffffffffcca13e5d3027ffffffffffffb856fda5801 <|
  consChunk 288 0x7ffffffffffffe3b8e04406680000000000000b34e694cd17ffffffffffffdfe362c139f <|
  consChunk 288 0x80000000000000734cb890ec7fffffffffffff14ec1cfbdd800000000000015a10a95245 <|
  consChunk 288 0x7fffffffffffff67676eefa17fffffffffffff723b3ee63180000000000000a1fcf92af1 <|
  consChunk 288 0x7fffffffffffffb834ee79e2800000000000008edcced54780000000000000140d197408 <|
  consChunk 288 0x7fffffffffffffef1446cc49800000000000006c3c391f187fffffffffffffab00692350 <|
  consChunk 288 0x7fffffffffffffb9f0b4560e7fffffffffffffeb3e66e8477fffffffffffff98075b29a1 <|
  consChunk 288 0x8000000634924062cd9319a7800000067ad4fc77966654c58000000000000013ec960957 <|
  consChunk 288 0x8000000112e3ee51005f99078000000213c626fbc6a6964e800000043b5abfa1bcb633ff <|
  consChunk 288 0x800000000c1b170708153be38000000069ccae8273cca62680000000a739d7f5b1a122ad <|
  consChunk 288 0x800000001625cc17d2b7a99d800000002f69484257fa944680000000507bc8167d737bbe <|
  consChunk 288 0x8000000008a9bab5333d75c7800000000aceb008fccb7cc78000000005f177389b182796 <|
  consChunk 288 0x80000000080f31304875ae3d800000000075f4778a8d5a438000000009dfdf19938a84f0 <|
  consChunk 288 0x80000000045e0d01c5b2eab38000000002a0a832958aaec98000000002161b9fe1cfc72f <|
  consChunk 288 0x80000000003529053469d77b800000000443df395af5a26c8000000000393ff9f0fb99ea <|
  consChunk 288 0x80000000000000009edd840680000000004526d0ae50ed798000000002607e256332fb1e <|
  0x80000000000cb70b2ce3b26980000000000cb9726d1d9bad800000000000000005118e4c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3567` pass. -/
theorem node3567_first : firstCheck 3567 node3567 = true := by
  cega

/-- The fields `13` to `24` of the node `3567` pass. -/
theorem node3567_second : fieldsCheck 13 12 3567 node3567 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

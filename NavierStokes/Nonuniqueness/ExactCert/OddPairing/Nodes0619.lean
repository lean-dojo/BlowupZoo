/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0607
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4952` to `4959` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4952` to `4959`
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

* `node4952` to `node4959`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4952_first`, `_second` to `node4959_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4952`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4952 : ℕ :=
  consChunk 288 0x8000000000045580dc4d2bd7800000000005d1c524339d9e7ffffffffffe53ffbcaa8bb1 <|
  consChunk 288 0x80000000000215ed9132c96e7ffffffffffdce4fc8e9fbb77ffffffffffd38afc95bd402 <|
  consChunk 288 0x7ffffffffffeb3dd24d5208d800000000000d79ac52784fe7ffffffffffef27ebb12a323 <|
  consChunk 288 0x800000000000c251189a7b0b7fffffffffff693471c86133800000000000ba6f386972e4 <|
  consChunk 288 0x7fffffffffff956726c823247fffffffffff8ef246abe2678000000000003dda13eb8717 <|
  consChunk 288 0x7ffffffffffff16cd5d193ed8000000000007bc9e04ae1d27fffffffffffcf834c413771 <|
  consChunk 288 0x80000000000021067fabd7f18000000000002a00cd1b37127fffffffffffad02cbdf1a61 <|
  consChunk 288 0x7fffffffffffdd2ab1f196cb7fffffffffffd70e6d8aa1ca7fffffffffffa71585a68342 <|
  consChunk 288 0x8000000f44f30136b93655908000000a767a80352579034e7ffffffffffffe33aba55df2 <|
  consChunk 288 0x800000020250bc3e61d85e9b80000001ad1f88ea52c6831a8000000478764b0e9225b0be <|
  consChunk 288 0x800000000fdc033b6a367c3b80000000b1b581a8f35df5b780000000afb3d7d8c3a81218 <|
  consChunk 288 0x800000002939beebf7d247ec8000000033e8d845018c01f680000000512a7ac275a5dd3f <|
  consChunk 288 0x8000000006d6d5711de9924380000000124af63a86b6545080000000070fee9b6f6856e5 <|
  consChunk 288 0x80000000092b7ac63884664c800000000224cc80baba30a180000000124834a2f5e578d3 <|
  consChunk 288 0x80000000083cac3310f30db98000000002eedc03a3b50aa48000000000e1da3c6e775fe4 <|
  consChunk 288 0x8000000000491bf588342af680000000045ca60d28fb3fec8000000001efe9e95a920e6c <|
  consChunk 288 0x80000000000061cdaefc629d800000000005e372e1abd28d8000000002ff815f2c12050e <|
  0x800000000018efcc9e7d2b1380000000001e01c6a5806f78800000000000000a09bf8c24

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4952` pass. -/
theorem node4952_first : firstCheck 4952 node4952 = true := by
  cega

/-- The fields `13` to `24` of the node `4952` pass. -/
theorem node4952_second : fieldsCheck 13 12 4952 node4952 = true := by
  cega

/-- The stored value of the node `4953`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4953 : ℕ :=
  consChunk 288 0x800000000004f3aebfbc8ec5800000000006ec72a065acab7ffffffffffd8a7b33e574b4 <|
  consChunk 288 0x80000000000257c0dbf721db7ffffffffffd680615bce95a7ffffffffffcd2bfb7029d41 <|
  consChunk 288 0x7ffffffffffe885c1ed7d2fa800000000000ece4eeaacb957ffffffffffeb7f291443297 <|
  consChunk 288 0x800000000000cb17b80533db7fffffffffff4c63a1b4e83c800000000000dbe3093be968 <|
  consChunk 288 0x7fffffffffff82046a3d7d1b7fffffffffff82149196727980000000000050577bc27635 <|
  consChunk 288 0x7fffffffffffed8c7ee61ca18000000000008ac49e57032b7fffffffffffd22bad5466ab <|
  consChunk 288 0x8000000000001ddbd8367e178000000000003648be74adab7fffffffffffa4b0876c3580 <|
  consChunk 288 0x7fffffffffffd564f720a7f07fffffffffffd4c537410de37fffffffffff9cde62f94a5f <|
  consChunk 288 0x8000000d009aa59e6e9d457280000008e5b83869f03569c07ffffffffffffde7221c6950 <|
  consChunk 288 0x80000001bf86527d65d03a3380000001771dd7f16508e5fa800000040341267aadba4359 <|
  consChunk 288 0x800000000ebb05a2f66ef731800000009a08802167eb2ffc800000009e0aba33a9e03cd5 <|
  consChunk 288 0x8000000023d4abbed4784fa2800000002d1b4e692c1c396080000000484cb33b8f7884de <|
  consChunk 288 0x8000000006358870857e1666800000000fc5ac6b6ea610c88000000007e973e8594025fd <|
  consChunk 288 0x80000000083776dfb051cd118000000002139ba37636b79a800000000ff017dd71336bfe <|
  consChunk 288 0x80000000072bf8fed4a801b98000000002bdf76c3d7a3e508000000000c41d37562c59d3 <|
  consChunk 288 0x800000000052ed629fc889718000000003ed5c3e25e1400a8000000001d34ddabbd8508c <|
  consChunk 288 0x800000000000614be09714e6800000000005e22fcbf0726480000000029f5231e84644ce <|
  0x80000000001816635ad7a9fb80000000001e1f6ca91643d5800000000000000a0b6a2adc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4953` pass. -/
theorem node4953_first : firstCheck 4953 node4953 = true := by
  cega

/-- The fields `13` to `24` of the node `4953` pass. -/
theorem node4953_second : fieldsCheck 13 12 4953 node4953 = true := by
  cega

/-- The stored value of the node `4954`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4954 : ℕ :=
  consChunk 288 0x8000000000058bdd367ca362800000000007fe3c6c5306477ffffffffffcc519bfa1b96f <|
  consChunk 288 0x80000000000296cb290740cf7ffffffffffd05084f747f767ffffffffffc70b9879fc1bc <|
  consChunk 288 0x7ffffffffffe5e9b99eb69d880000000000101224e19cd157ffffffffffe7f1d026fdaa6 <|
  consChunk 288 0x800000000000d30daf4ef9917fffffffffff30776e1600d1800000000000fc3af855d3af <|
  consChunk 288 0x7fffffffffff6f359d35e7b67fffffffffff75c9e768fc2880000000000062569efe4934 <|
  consChunk 288 0x7fffffffffffe9cf8d55d39a8000000000009911b781b8917fffffffffffd4f93f290fab <|
  consChunk 288 0x8000000000001a970421cf5c8000000000004252a02d414e7fffffffffff9cc6628f8063 <|
  consChunk 288 0x7fffffffffffcdcab5df33b87fffffffffffd2a8bac5de4c7fffffffffff93296ac205d3 <|
  consChunk 288 0x8000000b19425b43dec927e68000000779a10ffada6205b07ffffffffffffd9771d89450 <|
  consChunk 288 0x8000000188f97a659565a97d800000014ed746c138fe08c780000003ae6b39416ef327fb <|
  consChunk 288 0x800000000e51bed19099ee0380000000861e6b3e9b1e7a6380000000927a440e9b073102 <|
  consChunk 288 0x800000001f603769ab8b736c8000000027a55be115db0cb88000000042005e4ba426cabf <|
  consChunk 288 0x8000000005d1aca8493294e4800000000d9dc42e68bd87d68000000008f1dc8364b467ff <|
  consChunk 288 0x800000000797de3d5c60a16b8000000002004f0e4bdfcc98800000000e01736a44c8d880 <|
  consChunk 288 0x80000000063cbb45f8f0a1bb8000000002a827dc12ca196b8000000000abcfcc5adcdfa6 <|
  consChunk 288 0x80000000005f0523b081f6a58000000003a7fe564386eeaa8000000001b5a8c8a742b345 <|
  consChunk 288 0x80000000000060b37c540f5b800000000005e4f4f94a54e680000000024dfec26cf5cc1d <|
  0x8000000000182499c74b9c7f80000000001e2f2ceef0f752800000000000000a0bf4e738

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4954` pass. -/
theorem node4954_first : firstCheck 4954 node4954 = true := by
  cega

/-- The fields `13` to `24` of the node `4954` pass. -/
theorem node4954_second : fieldsCheck 13 12 4954 node4954 = true := by
  cega

/-- The stored value of the node `4955`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4955 : ℕ :=
  consChunk 288 0x8000000000061d2dd08489648000000000090594ca2f1b1b7ffffffffffc04f2e83cb860 <|
  consChunk 288 0x800000000002d2aeebb933d17ffffffffffca5e58e71e9937ffffffffffc132d52c32dfc <|
  consChunk 288 0x7ffffffffffe36d9807a2bd080000000000114344e7e23fd7ffffffffffe484f5db7dc47 <|
  consChunk 288 0x800000000000da25e76dcb837fffffffffff1598ec14c5cc8000000000011b48c2539eae <|
  consChunk 288 0x7fffffffffff5d16c1a0a01d7fffffffffff6a248811bf9980000000000073beb2531dc4 <|
  consChunk 288 0x7fffffffffffe63a911402ed800000000000a69c1eb417687fffffffffffd7e8e51ea14f <|
  consChunk 288 0x800000000000173bd64a32d68000000000004e0ce4f23f857fffffffffff955028ad5a24 <|
  consChunk 288 0x7fffffffffffc6668f88d7717fffffffffffd0bd107d4dc37fffffffffff8a050ee66a9f <|
  consChunk 288 0x8000000992938cffd2ac8ad280000006351584a48bde59107ffffffffffffd458a7941ba <|
  consChunk 288 0x800000015f12cefbb40b552080000001348f2233cd5fbcb8800000037a830aa992d783b3 <|
  consChunk 288 0x800000000e9f43c11f2921f980000000761f3c5754c15bdb800000008d116efcdc951218 <|
  consChunk 288 0x800000001be5e59ef934aea8800000002391178382329aba800000003e4f2accdcfa2604 <|
  consChunk 288 0x8000000005ab87d711617a2e800000000bd751edc68787b7800000000a2579bf85a8e9c2 <|
  consChunk 288 0x80000000074ce160fcc6a22f8000000001eb0793d17ba2be800000000c8104bce62c54e0 <|
  consChunk 288 0x80000000057193cac30240c18000000002ad4dd3ae8dfa27800000000098fc5d276c1e5b <|
  consChunk 288 0x80000000006d43d54be96de780000000038c541483208fb08000000001973a2a4730106a <|
  consChunk 288 0x800000000000600525ac7ad8800000000005eb149655d12380000000020c679a5461ea0a <|
  0x80000000001825dd688b961280000000001e310f35fe7f91800000000000000a0b46ff2f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4955` pass. -/
theorem node4955_first : firstCheck 4955 node4955 = true := by
  cega

/-- The fields `13` to `24` of the node `4955` pass. -/
theorem node4955_second : fieldsCheck 13 12 4955 node4955 = true := by
  cega

/-- The stored value of the node `4956`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4956 : ℕ :=
  consChunk 288 0x800000000006a6c9b5bf47a780000000000a00f8188e88ad7ffffffffffb4b1b1b3ed29d <|
  consChunk 288 0x8000000000030b124af1f32c7ffffffffffc4b291b5d4e7e7ffffffffffbbaa63436b753 <|
  consChunk 288 0x7ffffffffffe115178dfadff80000000000125fde416b00d7ffffffffffe13d91cc462f4 <|
  consChunk 288 0x800000000000e054b0c59f737ffffffffffefbf03cb92c4580000000000138df742a7bbe <|
  consChunk 288 0x7fffffffffff4bc348d7e1e67fffffffffff5f35e63366a880000000000084776957c525 <|
  consChunk 288 0x7fffffffffffe2d1e87f2482800000000000b34fc330711e7fffffffffffdaf721b0e0e4 <|
  consChunk 288 0x80000000000013ce755a1c46800000000000596611c3cb8d7fffffffffff8e590e2cf068 <|
  consChunk 288 0x7fffffffffffbf431720fcf57fffffffffffcf06057915417fffffffffff817ef4527014 <|
  consChunk 288 0x800000086f3b02e0b57fc0be800000051a98be1182127b867ffffffffffffcf26c0724bb <|
  consChunk 288 0x800000014219e37a4e363c37800000012862996f44f99d0c8000000367be31beb08aacce <|
  consChunk 288 0x800000000fa09454d12cee9a800000006a28ee7039eaadc6800000008dce1dfc8a905605 <|
  consChunk 288 0x80000000196cab9a2f607a368000000020e4fe90933d95bc800000003d3ba012bd0bb7e7 <|
  consChunk 288 0x8000000005c2b1098368eac8800000000a75834425224251800000000b800816684777e3 <|
  consChunk 288 0x800000000755c24499ec174e8000000001d3ee2e41d30060800000000b72659750c14190 <|
  consChunk 288 0x8000000004cccf9ad23741a88000000002ccfbeb81a66b4680000000008ba25f98c5a81f <|
  consChunk 288 0x80000000007d7fa6352fa6ea800000000399ab978b9893fb800000000178483919f1c2f3 <|
  consChunk 288 0x8000000000005f419aa048e6800000000005f40ad2379bcc8000000001db4bdfc58ac5c1 <|
  0x8000000000181a2ac83b117f80000000001e255b0764f61e800000000000000a095c2f1f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4956` pass. -/
theorem node4956_first : firstCheck 4956 node4956 = true := by
  cega

/-- The fields `13` to `24` of the node `4956` pass. -/
theorem node4956_second : fieldsCheck 13 12 4956 node4956 = true := by
  cega

/-- The stored value of the node `4957`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4957 : ℕ :=
  consChunk 288 0x80000000000727e3cafcc55380000000000aeef0a0ce267c7ffffffffffa98a120482302 <|
  consChunk 288 0x8000000000033fa00c65cd1a7ffffffffffbf559159d78c07ffffffffffb67a8e479f710 <|
  consChunk 288 0x7ffffffffffdee3c4bc159778000000000013663db8585a37ffffffffffde20722c5d219 <|
  consChunk 288 0x800000000000e58fe98b139b7ffffffffffee3a42a8dda8080000000000154d3d9cc463e <|
  consChunk 288 0x7fffffffffff3b55d07b3efa7fffffffffff550e7816be0080000000000094692ef4ab3b <|
  consChunk 288 0x7fffffffffffdf99b76e2ad5800000000000bf19c60667407fffffffffffde201afdc993 <|
  consChunk 288 0x800000000000105355b341ef800000000000644ce611ce087fffffffffff87eb919f6d68 <|
  consChunk 288 0x7fffffffffffb86ab99d08a17fffffffffffcd870da29d1e7fffffffffff79a3cd58d82f <|
  consChunk 288 0x80000007b0d3dd0b3f6cc99e800000042c43e1cf5b8cc7fd7ffffffffffffc9f2444c365 <|
  consChunk 288 0x800000013232c1e5fac4602c800000012a467f1e13b271118000000375f45341910f366c <|
  consChunk 288 0x8000000011508cdf5e66505680000000624e9fbd3524f02080000000949c4c6574a7b036 <|
  consChunk 288 0x8000000017f8b7686f53e27f800000001fa3b336cac58ede800000003ec0bade466ade62 <|
  consChunk 288 0x80000000061609e4a26f845880000000097a898fed71327e800000000cfcb7319f110b94 <|
  consChunk 288 0x8000000007b0cc7845ebbadb8000000001bb33f24d8c9a13800000000ad7f01bf57be8ad <|
  consChunk 288 0x8000000004505ad96346ab6980000000030674b4afa4c394800000000083b5f7af7f061b <|
  consChunk 288 0x80000000008f847a0ceb1a298000000003ced719bd35f38d8000000001591f760a0da467 <|
  consChunk 288 0x8000000000005e69b2b360be800000000005ff78bc8fe79d8000000001bb4492a2dbd5d8 <|
  0x80000000001801a44fbc7fe380000000001e0c1d2bce5069800000000000000a063aaf8d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4957` pass. -/
theorem node4957_first : firstCheck 4957 node4957 = true := by
  cega

/-- The fields `13` to `24` of the node `4957` pass. -/
theorem node4957_second : fieldsCheck 13 12 4957 node4957 = true := by
  cega

/-- The stored value of the node `4958`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4958 : ℕ :=
  consChunk 288 0x8000000000079fbade1e0d6080000000000bce1a7d17189d7ffffffffff9ee8b759bb72a <|
  consChunk 288 0x800000000003700882ff1b637ffffffffffba4f511e0f4d97ffffffffffb1ab24ad1a476 <|
  consChunk 288 0x7ffffffffffdcdcf47aea637800000000001454d28c74d527ffffffffffdb322f5659c66 <|
  consChunk 288 0x800000000000e9cf224ca0937ffffffffffeccd9c3df15128000000000016efcefe54b7d <|
  consChunk 288 0x7fffffffffff2be7dca191357fffffffffff4bbd88af2909800000000000a37d6046c618 <|
  consChunk 288 0x7fffffffffffdc95ddc246c1800000000000c9e8afa30d2b7fffffffffffe15fa087566e <|
  consChunk 288 0x8000000000000ccf3220f0638000000000006eb0866f287c7fffffffffff82115d2f0d7e <|
  consChunk 288 0x7fffffffffffb1e7a4d430567fffffffffffcc43366b066e7fffffffffff727f346683cb <|
  consChunk 288 0x8000000757d4f48ea6562774800000036bb9f6f9a29cf4417ffffffffffffc4ccb321cca <|
  consChunk 288 0x800000012f5bb9cb140aa65f800000013a0572eeca294e3c80000003a49b138dc1888e05 <|
  consChunk 288 0x8000000013a7de5700225467800000005e97c8f46dbe828980000000a1556ddadaaaaedc <|
  consChunk 288 0x80000000178b3cbd8c4a1ee9800000001fcbc39cf1eac86d8000000042d19ddd2ef34a42 <|
  consChunk 288 0x8000000006a3ba18c0bd3c188000000008e78612d102ba29800000000e96347dd33fbd44 <|
  consChunk 288 0x80000000085b5023bfd89cff8000000001a111e0e0e91835800000000ab2a53bb4eb3f3f <|
  consChunk 288 0x8000000003fdb3c7a27ec38c800000000358a99e72f3a1888000000000811f9d23690f1b <|
  consChunk 288 0x8000000000a31446e058001880000000042a2c487f0c5b9780000000013a1207837d5483 <|
  consChunk 288 0x8000000000005d7e5da313158000000000060d1ce02eba4f8000000001acbfe14ec8829a <|
  0x800000000017dd5b4967acb080000000001de68891a6473b800000000000000a02700c97

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4958` pass. -/
theorem node4958_first : firstCheck 4958 node4958 = true := by
  cega

/-- The fields `13` to `24` of the node `4958` pass. -/
theorem node4958_second : fieldsCheck 13 12 4958 node4958 = true := by
  cega

/-- The stored value of the node `4959`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4959 : ℕ :=
  consChunk 288 0x8000000000080d9bd435ff5880000000000c9d278bcfb2607ffffffffff94dd5995a980d <|
  consChunk 288 0x8000000000039c027e1ebb857ffffffffffb5a74b3cc94c97ffffffffffad4360c9f24c6 <|
  consChunk 288 0x7ffffffffffdb03ba35ecf9580000000000152a335251b5b7ffffffffffd8771f13b863c <|
  consChunk 288 0x800000000000ed0bc043555e7ffffffffffeb7b3f24de8f3800000000001873457d26ffe <|
  consChunk 288 0x7fffffffffff1d918fd745927fffffffffff4351093e70cc800000000000b19e89928dc3 <|
  consChunk 288 0x7fffffffffffd9c9ed7a803f800000000000d3aca4f30b047fffffffffffe4b13213d62c <|
  consChunk 288 0x80000000000009470371e4cf8000000000007880a9a6523d7fffffffffff7cd328b0716f <|
  consChunk 288 0x7fffffffffffabc3ad3629437fffffffffffcb3d1a3eb3c67fffffffffff6c1b8775ba5f <|
  consChunk 288 0x8000000763813fc3c9623b5c80000002da1ca35ca8d9c4797ffffffffffffbfc7eba6021 <|
  consChunk 288 0x80000001396b93596069dbd980000001573e891c21707efb80000003f2c32c1e36077ef1 <|
  consChunk 288 0x80000000169d0e2701115c1c800000005eff912b8b09ba5880000000b3c008a8bacb8984 <|
  consChunk 288 0x800000001822493031c2150b8000000021577bbe152d2f2b80000000495959f332efaeeb <|
  consChunk 288 0x8000000007692d482d81703f8000000008bc7843de538bf2800000001046b87285315d12 <|
  consChunk 288 0x800000000951a05e4744bb49800000000185c8960face3e9800000000b021662e14c1818 <|
  consChunk 288 0x8000000003d5de60382a971e8000000003c23afe424f4d67800000000083bbd49a9c2a67 <|
  consChunk 288 0x8000000000b7e7af3693c46e8000000004a985690274d5f580000000011b76eea0cf2573 <|
  consChunk 288 0x8000000000005c80a1d3265b8000000000061cca0b91c7858000000001affcb07ec47ace <|
  0x800000000017ad0ca87a948a80000000001db452402887d28000000000000009fd7798ff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4959` pass. -/
theorem node4959_first : firstCheck 4959 node4959 = true := by
  cega

/-- The fields `13` to `24` of the node `4959` pass. -/
theorem node4959_second : fieldsCheck 13 12 4959 node4959 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0951
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7704` to `7711` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7704` to `7711`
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

* `node7704` to `node7711`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7704_first`, `_second` to `node7711_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7704`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7704 : ℕ :=
  consChunk 288 0x80000000000000d8fe51402480000000000000e94e9fd1987fffffffffffff1ee2850e9d <|
  consChunk 288 0x800000000000007b54b84a197fffffffffffff67519b94ed7fffffffffffff49a40eed59 <|
  consChunk 288 0x7fffffffffffffbe7a60bb44800000000000001dfe9e38e17fffffffffffffa8147904dd <|
  consChunk 288 0x80000000000000137f6e50037fffffffffffffdb069244e580000000000000303d381ed4 <|
  consChunk 288 0x7fffffffffffffe37edb45f87fffffffffffffe78f6db66c800000000000001f4dbd8f89 <|
  consChunk 288 0x7ffffffffffffff5bd400da1800000000000001a3bb9009480000000000000025dab48da <|
  consChunk 288 0x7ffffffffffffffce3e559ec800000000000000ff797f2437ffffffffffffff1bdad8b13 <|
  consChunk 288 0x7ffffffffffffff6a461b9047ffffffffffffffee5e5e5957ffffffffffffff23f4ba40a <|
  consChunk 288 0x8000000575ac17b1429c4707800000057d1a06a9ec655a0a800000000000000096338fb2 <|
  consChunk 288 0x80000001895728363690364e8000000289a0e658533b050c8000000445dc7336ab24762f <|
  consChunk 288 0x800000000daaf8d37eaa64cb800000007e8874a878144e6a80000000ef101807906cbfce <|
  consChunk 288 0x800000001ac570997cc48180800000002f57f1f766da6865800000004f0ae4b92e58422c <|
  consChunk 288 0x800000000743328fd6ae5982800000001076478f890159468000000008bb1b0db8408976 <|
  consChunk 288 0x800000000ca9da925aad47648000000000ac82a73c953b35800000000e3e92bc197a9a8a <|
  consChunk 288 0x8000000004386baa7c35f5af8000000005e951c4a8c5a30680000000015c7a58cf46c2fb <|
  consChunk 288 0x800000000011decdae88886c80000000042e3536dd7e22e18000000000485b98d4372534 <|
  consChunk 288 0x80000000000000002684796480000000000b5ffc326cca0880000000020d386743b553b2 <|
  0x80000000000971d9654d889e80000000000971667046b1ca800000000000000002e7add3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7704` pass. -/
theorem node7704_first : firstCheck 7704 node7704 = true := by
  cega

/-- The fields `13` to `24` of the node `7704` pass. -/
theorem node7704_second : fieldsCheck 13 12 7704 node7704 = true := by
  cega

/-- The stored value of the node `7705`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7705 : ℕ :=
  consChunk 288 0x80000000000000d6b81891d480000000000000e67739e0707fffffffffffff2200662455 <|
  consChunk 288 0x800000000000007ac9b452687fffffffffffff682b9975de7fffffffffffff4b0f54d1cb <|
  consChunk 288 0x7fffffffffffffbeeca2acef800000000000001dd9b4112d7fffffffffffffa87cfe0eec <|
  consChunk 288 0x80000000000000135226c2e27fffffffffffffdb5f7c40ab800000000000002fcdf15725 <|
  consChunk 288 0x7fffffffffffffe3a15636887fffffffffffffe7b212907a800000000000001f16086be5 <|
  consChunk 288 0x7ffffffffffffff5c1916106800000000000001a23920ef4800000000000000256383e49 <|
  consChunk 288 0x7ffffffffffffffce1d07c17800000000000000fe95b13837ffffffffffffff1c691aea8 <|
  consChunk 288 0x7ffffffffffffff6caee90547ffffffffffffffee1dd8b7a7ffffffffffffff2598182ba <|
  consChunk 288 0x800000057168123fb05228a98000000577ecdc896a69606d80000000000000009443e42b <|
  consChunk 288 0x80000001898f5cd4b9222d118000000289207374d1071ae5800000044398f1d3776b156d <|
  consChunk 288 0x800000000daf1d3acacfd71b800000007eb5739a734a1f0c80000000ef696d079245b4f7 <|
  consChunk 288 0x800000001ab307e98581e69c800000002f42f5afb9e7324b800000004f09e3c123d6123f <|
  consChunk 288 0x80000000073aaf3c7cb5a8c88000000010703aea36bf24458000000008b5d64bd8ab0f5f <|
  consChunk 288 0x800000000caead39ddd769838000000000ab30d8c9db70fc800000000e3fa29b0c1756f4 <|
  consChunk 288 0x80000000043c60cece6cb0038000000005f08d13ba92816f80000000015e1c4ea101662b <|
  consChunk 288 0x8000000000124e929b49c1468000000004333f021dff18a7800000000049c3b8f0fcec43 <|
  consChunk 288 0x8000000000000000265bc20480000000000b5617af57fe1080000000020c9ad57f3652ed <|
  0x8000000000096c1f1a344a1a8000000000096bac0638a8ce800000000000000002e5428c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7705` pass. -/
theorem node7705_first : firstCheck 7705 node7705 = true := by
  cega

/-- The fields `13` to `24` of the node `7705` pass. -/
theorem node7705_second : fieldsCheck 13 12 7705 node7705 = true := by
  cega

/-- The stored value of the node `7706`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7706 : ℕ :=
  consChunk 288 0x80000000000000d4649b7a6d80000000000000e393d32a2c7fffffffffffff2527a43fed <|
  consChunk 288 0x800000000000007a380126257fffffffffffff690f807dcb7fffffffffffff4c86e24882 <|
  consChunk 288 0x7fffffffffffffbf61182a95800000000000001db3a826797fffffffffffffa8e90b17a5 <|
  consChunk 288 0x8000000000000013231a17e17fffffffffffffdbbb18720b800000000000002f5c535e58 <|
  consChunk 288 0x7fffffffffffffe3c5e9ec117fffffffffffffe7d5ff9042800000000000001edb98b5d0 <|
  consChunk 288 0x7ffffffffffffff5c5cefd88800000000000001a09f8577580000000000000024e7fe555 <|
  consChunk 288 0x7ffffffffffffffce0464093800000000000000fdb55c7e07ffffffffffffff1d0711528 <|
  consChunk 288 0x7ffffffffffffff6f1de69a17ffffffffffffffeddd34e647ffffffffffffff273989b1f <|
  consChunk 288 0x800000056d152c08f485aed98000000572b32d53ca18df59800000000000000092e623ec <|
  consChunk 288 0x8000000189c215b7737bf64e800000028896d646cf007cbc800000044147b631e77bb0f9 <|
  consChunk 288 0x800000000db3381d9362c22a800000007ee1d37630c25c9080000000efc03a4f16bd767f <|
  consChunk 288 0x800000001aa05e7b2eff2822800000002f2df224ad7f1cf1800000004f08db1d2d1d991e <|
  consChunk 288 0x8000000007321775dd28f7af800000001069b052539c5bbb8000000008b06760814d2555 <|
  consChunk 288 0x800000000cb32e90041ceb028000000000a9df1dd93333e5800000000e403db78cca34ec <|
  consChunk 288 0x800000000440640b5f985f568000000005f7a2f9c158304980000000015fc877afb67e2a <|
  consChunk 288 0x800000000012c2212f7c6a58800000000438627b8dc8bd4180000000004b2b2ccee50a3b <|
  consChunk 288 0x80000000000000002634234c80000000000b4f372512213280000000020c2587e78505dd <|
  0x800000000009665412f4c7ed80000000000965e0dde8d122800000000000000002e2d0a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7706` pass. -/
theorem node7706_first : firstCheck 7706 node7706 = true := by
  cega

/-- The fields `13` to `24` of the node `7706` pass. -/
theorem node7706_second : fieldsCheck 13 12 7706 node7706 = true := by
  cega

/-- The stored value of the node `7707`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7707 : ℕ :=
  consChunk 288 0x80000000000000d2039a9e7180000000000000e0a42cf1757fffffffffffff28587e7a99 <|
  consChunk 288 0x80000000000000799f4ad6b87fffffffffffff69fd9ecc9d7fffffffffffff4e0afb11fa <|
  consChunk 288 0x7fffffffffffffbfd7f547f8800000000000001d8c62db177fffffffffffffa958e7aefc <|
  consChunk 288 0x8000000000000012f235adc57fffffffffffffdc19803600800000000000002ee83cfd55 <|
  consChunk 288 0x7fffffffffffffe3ecbd34887fffffffffffffe7fb3537e6800000000000001e9e4d5703 <|
  consChunk 288 0x7ffffffffffffff5ca176abf8000000000000019eecf98bf8000000000000002469350a1 <|
  consChunk 288 0x7ffffffffffffffcdf4770a7800000000000000fcd6f5bfb7ffffffffffffff1db53cbca <|
  consChunk 288 0x7ffffffffffffff7192c8bfb7ffffffffffffffed9ccc9ec7ffffffffffffff28d98b733 <|
  consChunk 288 0x8000000568b31c64a543b98b800000056d6cbc5fbe4f707880000000000000009216d633 <|
  consChunk 288 0x8000000189ef216fa239a0cc800000028803d0ae89aedc4a800000043ee8745577933cc6 <|
  consChunk 288 0x800000000db74772416aae54800000007f0d8149690e5f6d80000000f0145c20c384fd35 <|
  consChunk 288 0x800000001a8d72a225203da7800000002f18e2536147bbc0800000004f07c084646da696 <|
  consChunk 288 0x8000000007296b3d9170d2c7800000001062a57e0d6c570d8000000008aacdd619f3c2f7 <|
  consChunk 288 0x800000000cb75b14ed28e5328000000000a88d789920e787800000000e405fd70a66e50d <|
  consChunk 288 0x80000000044474a14995aba78000000005fe920cac7f68a38000000001617dc7446a1ab5 <|
  consChunk 288 0x800000000013393a3c06ec9a80000000043d9e7964ae3d2980000000004c91d034cba66f <|
  consChunk 288 0x8000000000000000260d950b80000000000b4b6a52cd79ac80000000020bd7b2b049e401 <|
  0x80000000000960786838863c8000000000096005100e5d3f800000000000000002e0582e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7707` pass. -/
theorem node7707_first : firstCheck 7707 node7707 = true := by
  cega

/-- The fields `13` to `24` of the node `7707` pass. -/
theorem node7707_second : fieldsCheck 13 12 7707 node7707 = true := by
  cega

/-- The stored value of the node `7708`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7708 : ℕ :=
  consChunk 288 0x80000000000000cf94e1c66d80000000000000dda81428047fffffffffffff2b9328b8d6 <|
  consChunk 288 0x8000000000000078ff44a67a7fffffffffffff6af63a171e7fffffffffffff4f9bd94eb4 <|
  consChunk 288 0x7fffffffffffffc05169ad7e800000000000001d63ce610c7fffffffffffffa9ccd5ec4e <|
  consChunk 288 0x8000000000000012bf690a377fffffffffffffdc7ac99a8c800000000000002e7190bfd9 <|
  consChunk 288 0x7fffffffffffffe415f431097fffffffffffffe821b332d4800000000000001e5e0856b7 <|
  consChunk 288 0x7ffffffffffffff5ce88680b8000000000000019d1fd6ad480000000000000023e834eb3 <|
  consChunk 288 0x7ffffffffffffffcded45190800000000000000fbf8fcccd7ffffffffffffff1e740c7e6 <|
  consChunk 288 0x7ffffffffffffff740d308607ffffffffffffffed5cf835e7ffffffffffffff2a788cdae <|
  consChunk 288 0x800000056441abd4267ccbec8000000568195c94c88818db800000000000000091d1ffed <|
  consChunk 288 0x800000018a16565fa7c7e1f48000000287672f5f4403575f800000043c7aef961d510da0 <|
  consChunk 288 0x800000000dbb499d46055b0d800000007f386ddc469463ad80000000f065b47bb0142461 <|
  consChunk 288 0x800000001a7a43c038e18092800000002f03c3143b5cc61d800000004f068c79d71d2e9e <|
  consChunk 288 0x800000000720aa9a51ffe43880000000105b18e0206bbce08000000008a5099db24f32df <|
  consChunk 288 0x800000000cbb2f98482a2d9c8000000000a73bd54806429e800000000e4005565b8b8b07 <|
  consChunk 288 0x80000000044891f4628e6ddf80000000060558eaf162215b8000000001633b334ccc47a9 <|
  consChunk 288 0x800000000013b39a8b370581800000000442f20344e2ea6f80000000004df77942a0449c <|
  consChunk 288 0x800000000000000025e80f3780000000000b4aba8c0003ca80000000020bb08a26df392b <|
  0x8000000000095a8c3638887b8000000000095a18b8efdc1f800000000000000002ddd946

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7708` pass. -/
theorem node7708_first : firstCheck 7708 node7708 = true := by
  cega

/-- The fields `13` to `24` of the node `7708` pass. -/
theorem node7708_second : fieldsCheck 13 12 7708 node7708 = true := by
  cega

/-- The stored value of the node `7709`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7709 : ℕ :=
  consChunk 288 0x80000000000000cd1865098880000000000000da9f802e3d7fffffffffffff2ed7ae254e <|
  consChunk 288 0x800000000000007857bce0f97fffffffffffff6bf97999a87fffffffffffff51399487e2 <|
  consChunk 288 0x7fffffffffffffc0cd91b277800000000000001d39dc8a267fffffffffffffaa4501b86c <|
  consChunk 288 0x80000000000000128aabd2167fffffffffffffdcdefd9a50800000000000002df841832e <|
  consChunk 288 0x7fffffffffffffe441a932b27fffffffffffffe84976f539800000000000001e1ab6fa42 <|
  consChunk 288 0x7ffffffffffffff5d33a757c8000000000000019b36e3b8c8000000000000002365e970b <|
  consChunk 288 0x7ffffffffffffffcdeedeb66800000000000000fb1a4bd4f7ffffffffffffff1f43c408c <|
  consChunk 288 0x7ffffffffffffff768c7f9b17ffffffffffffffed1e2660c7ffffffffffffff2c16b2096 <|
  consChunk 288 0x800000055fc0c4525fde1b148000000562b8ff4dc191c7e280000000000000009211ef14 <|
  consChunk 288 0x800000018a3799be9eb807c58000000286c0d4236b5f6f528000000439ff095d0c2f19b7 <|
  consChunk 288 0x800000000dbf3db5d73eec09800000007f62901190adc45180000000f0b42fa0ae56dc41 <|
  consChunk 288 0x800000001a66d319ccf362e5800000002eee9438d6a224cd800000004f053bd1e427e973 <|
  consChunk 288 0x800000000717d5aa3878c0838000000010530a56fe3f162580000000089f1b5d97a9af2c <|
  consChunk 288 0x800000000cbea9817af5f4148000000000a5ea0ee86403a4800000000e3f2bae64a8d976 <|
  consChunk 288 0x80000000044cbba0c009285e80000000060bf64dc2a33b46800000000164ffca0a2c0032 <|
  consChunk 288 0x80000000001430f8ad57a6a98000000004485c638818b23d80000000004f5bf694ce3225 <|
  consChunk 288 0x800000000000000025c389eb80000000000b4d28a74ae91e80000000020baf5389e56ebf <|
  0x800000000009548f942d6935800000000009541befd35142800000000000000002db5401

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7709` pass. -/
theorem node7709_first : firstCheck 7709 node7709 = true := by
  cega

/-- The fields `13` to `24` of the node `7709` pass. -/
theorem node7709_second : fieldsCheck 13 12 7709 node7709 = true := by
  cega

/-- The stored value of the node `7710`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7710 : ℕ :=
  consChunk 288 0x80000000000000ca8e551fbf80000000000000d78aa8339b7fffffffffffff3225dcaf68 <|
  consChunk 288 0x8000000000000077a8aacffa7fffffffffffff6d0756a2ba7fffffffffffff52e4103dc9 <|
  consChunk 288 0x7fffffffffffffc14c6bd094800000000000001d0e8ae4b37fffffffffffffaac175021d <|
  consChunk 288 0x800000000000001254020cb87fffffffffffffdd461128be800000000000002d7c5b61c8 <|
  consChunk 288 0x7fffffffffffffe46fe7a2b27fffffffffffffe8727ada84800000000000001dd457935f <|
  consChunk 288 0x7ffffffffffffff5d83d93a480000000000000199318ceb780000000000000022e306656 <|
  consChunk 288 0x7ffffffffffffffcdf9709d7800000000000000fa3a5013c7ffffffffffffff202469d5f <|
  consChunk 288 0x7ffffffffffffff790fba7b67ffffffffffffffece0ee51e7ffffffffffffff2db3a8c00 <|
  consChunk 288 0x800000055b307a7d043ad7ef800000055d4bbcb7341e9aca800000000000000092ce50be <|
  consChunk 288 0x800000018a52e373f9ea7721800000028610bba3581f87f9800000043774c977ccfe8539 <|
  consChunk 288 0x800000000dc323a3a35e34d4800000007f8be5f3803f946180000000f0ffc665212f7bcd <|
  consChunk 288 0x800000001a53243d1afd3f4a800000002ed958fcaeb05848800000004f03d04321b91f04 <|
  consChunk 288 0x80000000070eecb00f0b661b80000000104a7b92d3274c2f80000000089904985f88d2f2 <|
  consChunk 288 0x800000000cc1c6f9658b61a78000000000a497f7a15c6d96800000000e3dd1c2afe246bc <|
  consChunk 288 0x800000000450f1829dbe9e1180000000061269161e92c4a0800000000166cac117f5ad74 <|
  consChunk 288 0x800000000014b10494fe4a8080000000044ddd2b6dcb04ce800000000050bf103b0a70d6 <|
  consChunk 288 0x8000000000000000259ffd6c80000000000b52ab7dec6a0380000000020bd36ddbf94220 <|
  0x8000000000094e82950389c98000000000094e0ec7b264d2800000000000000002d8c877

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7710` pass. -/
theorem node7710_first : firstCheck 7710 node7710 = true := by
  cega

/-- The fields `13` to `24` of the node `7710` pass. -/
theorem node7710_second : fieldsCheck 13 12 7710 node7710 = true := by
  cega

/-- The stored value of the node `7711`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7711 : ℕ :=
  consChunk 288 0x80000000000000c7f726629e80000000000000d46a0a84007fffffffffffff357d3e103e <|
  consChunk 288 0x8000000000000076f233b9ff7fffffffffffff6e1f971d5f7fffffffffffff549af5d35b <|
  consChunk 288 0x7fffffffffffffc1cdd4c4da800000000000001ce1e43cc07fffffffffffffab421376c0 <|
  consChunk 288 0x80000000000000121b7dc0147fffffffffffffddafe2997b800000000000002cfe070251 <|
  consChunk 288 0x7fffffffffffffe4a0aa14c37fffffffffffffe89cb5f3d2800000000000001d8afbb348 <|
  consChunk 288 0x7ffffffffffffff5dd97f0f4800000000000001970ff7dc7800000000000000225ffd87b <|
  consChunk 288 0x7ffffffffffffffce0d4bc89800000000000000f9591f5bc7ffffffffffffff2115c35c0 <|
  consChunk 288 0x7ffffffffffffff7b957f8647ffffffffffffffeca617fea7ffffffffffffff2f4e99dbb <|
  consChunk 288 0x8000000556910d9216668f228000000557d1d3d0d37ff7a0800000000000000093fbc8b9 <|
  consChunk 288 0x800000018a683dee48806d97800000028556fd66974e23818000000434dc5e2b12104c5d <|
  consChunk 288 0x800000000dc6fc0ec3215937800000007fb474302d896c3080000000f1487dcd00df236c <|
  consChunk 288 0x800000001a3f3ce5c8a1bdaa800000002ec417b075f6683b800000004f024fe2c0d256e4 <|
  consChunk 288 0x800000000705f018b2da0112800000001041701b6586c5d0800000000892c7a3b9bbca79 <|
  consChunk 288 0x800000000cc486ec567b74318000000000a34562d30b92a6800000000e3bf7e819c37903 <|
  consChunk 288 0x80000000045533ae597a89a2800000000618b051d2eb1bc28000000001689b7a1045692b <|
  consChunk 288 0x8000000000153369576bcf8f80000000045374294ee08ff3800000000052208b4c9fa00e <|
  consChunk 288 0x8000000000000000257d622780000000000b5b2f7b2cbba980000000020c1c51371188da <|
  0x80000000000948655437617780000000000947f15c16b2e8800000000000000002d636c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7711` pass. -/
theorem node7711_first : firstCheck 7711 node7711 = true := by
  cega

/-- The fields `13` to `24` of the node `7711` pass. -/
theorem node7711_second : fieldsCheck 13 12 7711 node7711 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

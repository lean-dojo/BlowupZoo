/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0621
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5064` to `5071` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5064` to `5071`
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

* `node5064` to `node5071`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5064_first`, `_second` to `node5071_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5064`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5064 : ℕ :=
  consChunk 288 0x80000000000007642788258f8000000000001e6c7544ffd97fffffffffffe0c7747e4585 <|
  consChunk 288 0x80000000000003c22c3d29bf7ffffffffffff84476a6432c7ffffffffffff83a67194bf8 <|
  consChunk 288 0x7ffffffffffffddd68292dc680000000000001a56dfed71c7ffffffffffffb0b02fc03e5 <|
  consChunk 288 0x800000000000010c910a06707fffffffffffff3d7ec5ad4b8000000000000365f97ca29a <|
  consChunk 288 0x7fffffffffffffa4a4c50bf77ffffffffffffef831b4a305800000000000023052f07a65 <|
  consChunk 288 0x7fffffffffffff17a92d9a71800000000000016c85a9e7728000000000000033917f91cd <|
  consChunk 288 0x7fffffffffffffe745d6d3a980000000000000359b0d35af7fffffffffffff48d90620d4 <|
  consChunk 288 0x7fffffffffffffb314423cca7ffffffffffffffafd43a76f7ffffffffffffeef318714c3 <|
  consChunk 288 0x80000000003f9cac5b803a998000000005e40347a6ac82c18000000000000027b0eb168e <|
  consChunk 288 0x80000000001ca7de9e18937480000000000762d80c30e3fc80000000003eb28d9ed858e9 <|
  consChunk 288 0x800000000006df168d4a611f800000000016a11a6d84da3280000000000479e737a58ed7 <|
  consChunk 288 0x800000000003047f6d01a601800000000009b2dca0695f6a800000000001c5a5ab836b5d <|
  consChunk 288 0x8000000000005245df916a528000000000099b7cf528e56e800000000002d87e11da46b7 <|
  consChunk 288 0x80000000000129f13c96a7378000000000012632ab17e1ee800000000003c07198ffd899 <|
  consChunk 288 0x80000000000227d77165e9b2800000000000408f98739ab280000000000448f02d1c4b77 <|
  consChunk 288 0x80000000000168a724c3337b8000000000016d1af075db438000000000007f4795c6cc03 <|
  consChunk 288 0x80000000000003632c19fa8280000000000209a0877e5db480000000000081b0f10d0e1e <|
  0x800000000000fdd9fa257adf8000000000015c0bea2401b6800000000000000146250505

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5064` pass. -/
theorem node5064_first : firstCheck 5064 node5064 = true := by
  cega

/-- The fields `13` to `24` of the node `5064` pass. -/
theorem node5064_second : fieldsCheck 13 12 5064 node5064 = true := by
  cega

/-- The stored value of the node `5065`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5065 : ℕ :=
  consChunk 288 0x800000000000072311c475b98000000000001d5c1b1dcc757fffffffffffe1c61df9045a <|
  consChunk 288 0x80000000000003a0070c48db7ffffffffffff8887db26e4d7ffffffffffff87ff0beae70 <|
  consChunk 288 0x7ffffffffffffdf15165b71c800000000000019612c41e467ffffffffffffb35f69dec66 <|
  consChunk 288 0x8000000000000104d5bb16ab7fffffffffffff46ae1d3d4f800000000000034949537b0c <|
  consChunk 288 0x7fffffffffffffaa846913817fffffffffffff00e34cc2bb800000000000021e6cc66191 <|
  consChunk 288 0x7fffffffffffff1e6ee850b780000000000001619a8245f980000000000000310a3c8869 <|
  consChunk 288 0x7fffffffffffffe98c80fdb380000000000000312d9fb20b7fffffffffffff4ecd27ba74 <|
  consChunk 288 0x7fffffffffffffb7a6a2be357ffffffffffffffacc254b617ffffffffffffef6a6698be9 <|
  consChunk 288 0x80000000003f4f04e4ac00ff8000000005dd7aee9ccb35c2800000000000002746505f78 <|
  consChunk 288 0x80000000001b5bb62a33887f8000000000072d3086eb068e80000000003bd6dfd501341f <|
  consChunk 288 0x8000000000069f623457e166800000000015ad2dfc2906008000000000044b66c4ebf146 <|
  consChunk 288 0x800000000002f0d79dbf4481800000000009556851da5fd6800000000001b437b227f6b1 <|
  consChunk 288 0x800000000000507280a7224c8000000000093b6a6fb82915800000000002ba516c6658c1 <|
  consChunk 288 0x800000000001271470179587800000000001156158232c9e800000000003ab9c7f7fd31e <|
  consChunk 288 0x80000000000222171cd5f73b8000000000003eeb32b4d2888000000000042179ab350f99 <|
  consChunk 288 0x8000000000015499ecd385da80000000000169a2e039605f800000000000785fbf5bbff2 <|
  consChunk 288 0x800000000000034561d77235800000000001f553426800c380000000000082fb3fa329e2 <|
  0x800000000000fff8be2726e380000000000157d66985059680000000000000013f8dd955

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5065` pass. -/
theorem node5065_first : firstCheck 5065 node5065 = true := by
  cega

/-- The fields `13` to `24` of the node `5065` pass. -/
theorem node5065_second : fieldsCheck 13 12 5065 node5065 = true := by
  cega

/-- The stored value of the node `5066`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5066 : ℕ :=
  consChunk 288 0x80000000000006e484b424538000000000001c56b175cbf87fffffffffffe2bb224c4bbe <|
  consChunk 288 0x800000000000037f43b736327ffffffffffff8c9d948e4b47ffffffffffff8c2b1348e4c <|
  consChunk 288 0x7ffffffffffffe0468d429a08000000000000187613dea0b7ffffffffffffb5f43cde79a <|
  consChunk 288 0x80000000000000fd62344a2f7fffffffffffff4f6cf14724800000000000032dad7aa585 <|
  consChunk 288 0x7fffffffffffffb00f783ff87fffffffffffff093eda1068800000000000020d28497067 <|
  consChunk 288 0x7fffffffffffff25025a9acb80000000000001571108f183800000000000002e9dd0e219 <|
  consChunk 288 0x7fffffffffffffebb233ac83800000000000002d05e845497fffffffffffff5488bcd72b <|
  consChunk 288 0x7fffffffffffffbbf8ad971c7ffffffffffffffa9ac8ec957ffffffffffffefde28bee1e <|
  consChunk 288 0x80000000003f06e32f6496258000000005d6cd8ee5296d9c8000000000000026d55fa823 <|
  consChunk 288 0x80000000001a24e24e96e76e800000000006fafcb95504fa80000000003929e097093d2a <|
  consChunk 288 0x800000000006627d2e2cc2cb800000000014c7818aae20ac8000000000041f7b1513adcd <|
  consChunk 288 0x800000000002dd39f548e382800000000008fcc702484dd7800000000001a38ad40f6e27 <|
  consChunk 288 0x8000000000004eac5f3e2a89800000000008e03add31014e8000000000029dc710c6c6b9 <|
  consChunk 288 0x800000000001242a518cf3bd80000000000105a568c3bec080000000000396d954adf9d3 <|
  consChunk 288 0x8000000000021bf2511f1f178000000000003d5563865d42800000000003fbb5ff5f8979 <|
  consChunk 288 0x80000000000141bc550284688000000000016603e5d5505a800000000000720767fea0cc <|
  consChunk 288 0x8000000000000328c9708485800000000001e1e30bc26dac8000000000008406924cf901 <|
  0x8000000000010212bd4a00d280000000000153b9196d96c48000000000000001392379c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5066` pass. -/
theorem node5066_first : firstCheck 5066 node5066 = true := by
  cega

/-- The fields `13` to `24` of the node `5066` pass. -/
theorem node5066_second : fieldsCheck 13 12 5066 node5066 = true := by
  cega

/-- The stored value of the node `5067`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5067 : ℕ :=
  consChunk 288 0x80000000000006a868caa8468000000000001b5bbf12cd927fffffffffffe3a6e75afda7 <|
  consChunk 288 0x800000000000035fd4a5aeec7ffffffffffff908a4545e467ffffffffffff902c5addeac <|
  consChunk 288 0x7ffffffffffffe16b60cb3e2800000000000017951e8e8d87ffffffffffffb86faa50f02 <|
  consChunk 288 0x80000000000000f633d005647fffffffffffff57bf5a8ac380000000000003131b9f6fd1 <|
  consChunk 288 0x7fffffffffffffb549936bbf7fffffffffffff11480add1880000000000001fc801b5389 <|
  consChunk 288 0x7fffffffffffff2b645f7d0f800000000000014ce5cc92d7800000000000002c4af78c4b <|
  consChunk 288 0x7fffffffffffffedb8c76e5c800000000000002920879a2f7fffffffffffff5a0e106f87 <|
  consChunk 288 0x7fffffffffffffc00da795e77ffffffffffffffa69d0994a7fffffffffffff04e7654868 <|
  consChunk 288 0x80000000003ec36789176d268000000005d0004ca246ef3880000000000000265ebfd1ad <|
  consChunk 288 0x800000000019011bac252b5b800000000006cc1836479588800000000036a6a30841bced <|
  consChunk 288 0x800000000006284a66831fb1800000000013eeb14d482ad3800000000003f6176fa28880 <|
  consChunk 288 0x800000000002c9c637b55805800000000008a87efb903fbc80000000000193a78e599fc5 <|
  consChunk 288 0x8000000000004cf1e4d306b98000000000088984805595d280000000000282bdf9237363 <|
  consChunk 288 0x800000000001212eda04b4a9800000000000f6e98836b749800000000003823d7440f0fe <|
  consChunk 288 0x800000000002157930fa00a58000000000003bccfa922f52800000000003d785e1818dfa <|
  consChunk 288 0x8000000000012ff911d36e56800000000001623e32cd24b98000000000006c311ce47c77 <|
  consChunk 288 0x800000000000030d54deed2b800000000001cf44c058ef9c80000000000084d755f42b45 <|
  0x8000000000010427fd67b2248000000000014fb344cd6663800000000000000132e46d48

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5067` pass. -/
theorem node5067_first : firstCheck 5067 node5067 = true := by
  cega

/-- The fields `13` to `24` of the node `5067` pass. -/
theorem node5067_second : fieldsCheck 13 12 5067 node5067 = true := by
  cega

/-- The stored value of the node `5068`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5068 : ℕ :=
  consChunk 288 0x800000000000066ea703fd398000000000001a6acfefaaa77fffffffffffe489cf0179f4 <|
  consChunk 288 0x8000000000000341acbe7a147ffffffffffff944f8c01d8a7ffffffffffff9404a2840e5 <|
  consChunk 288 0x7ffffffffffffe284068f3ae800000000000016bdda0e2c37ffffffffffffbad2a96198d <|
  consChunk 288 0x80000000000000ef48097d0b7fffffffffffff5fa94ea67180000000000002f989e6531d <|
  consChunk 288 0x7fffffffffffffba362df2017fffffffffffff19026cae5c80000000000001ec6f15410c <|
  consChunk 288 0x7fffffffffffff3195d1f4dd8000000000000143157ab9d5800000000000002a10712b16 <|
  consChunk 288 0x7fffffffffffffefa208a8e880000000000000257a50f9f47fffffffffffff5f5f5bdfda <|
  consChunk 288 0x7fffffffffffffc3e8ace50b7ffffffffffffffa39cce0617fffffffffffff0bb667ad49 <|
  consChunk 288 0x80000000003e83bca83cf4918000000005c917ea32c4640e8000000000000025e2fb14c6 <|
  consChunk 288 0x800000000017ee51437278ca800000000006a05d5f94eea580000000003448bb01f0c21a <|
  consChunk 288 0x800000000005f0aeded766df8000000000132173bb13e079800000000003cf2f28384507 <|
  consChunk 288 0x800000000002b69bc3bc9181800000000008581af7bc65c580000000000184963fa32872 <|
  consChunk 288 0x8000000000004b41e0b6d8c280000000000836e333e52661800000000002691713e5eece <|
  consChunk 288 0x8000000000011e1db1149dbb800000000000e91a8e2acb458000000000036dddeae3d5ff <|
  consChunk 288 0x8000000000020ebb7ca17e3c8000000000003a5108d8c3e7800000000003b4cab74b29be <|
  consChunk 288 0x8000000000011f3c79dd2a8d8000000000015e51a04fa6a080000000000066d0aff015cc <|
  consChunk 288 0x80000000000002f2f6d31f35800000000001bd6e1f2e5ab38000000000008571e3b9e5f3 <|
  0x8000000000010638840f8d798000000000014bc42660e26d80000000000000012ccf495d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5068` pass. -/
theorem node5068_first : firstCheck 5068 node5068 = true := by
  cega

/-- The fields `13` to `24` of the node `5068` pass. -/
theorem node5068_second : fieldsCheck 13 12 5068 node5068 = true := by
  cega

/-- The stored value of the node `5069`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5069 : ℕ :=
  consChunk 288 0x8000000000000637287ac184800000000000198374ce0f757fffffffffffe56437a7e975 <|
  consChunk 288 0x8000000000000324bf153dbc7ffffffffffff97eefd7f6287ffffffffffff97b59c49fd7 <|
  consChunk 288 0x7ffffffffffffe390f4d956a800000000000015efd825f1c7ffffffffffffbd1e2b9b505 <|
  consChunk 288 0x80000000000000e89c582f427fffffffffffff672ed6814180000000000002e0eead94c9 <|
  consChunk 288 0x7fffffffffffffbed8b518547fffffffffffff20716a308680000000000001dcf0203266 <|
  consChunk 288 0x7fffffffffffff3797a75c5e80000000000001399cc959ac8000000000000027ed19f770 <|
  consChunk 288 0x7ffffffffffffff16fa42df980000000000000221031847d7fffffffffffff647ec4debf <|
  consChunk 288 0x7fffffffffffffc78cb544bc7ffffffffffffffa0b2ed6177fffffffffffff1251103aef <|
  consChunk 288 0x80000000003e4714100554788000000005c218aeb55e335a8000000000000025628bf078 <|
  consChunk 288 0x800000000016eaafd9ea920780000000000677a0df98bb4a8000000000320c448c533e81 <|
  consChunk 288 0x800000000005bb8ffe33a1638000000000125ea1c047a10a800000000003aab11e363185 <|
  consChunk 288 0x800000000002a3d63513022a8000000000080b30388e5e3e800000000001765c4566d604 <|
  consChunk 288 0x800000000000499b70b087f6800000000007e7fbcc4da69b80000000000250b577724482 <|
  consChunk 288 0x8000000000011af2e58d6320800000000000dc271542a8f180000000000359cd416182ab <|
  consChunk 288 0x80000000000207c792d5520f80000000000038e0ceb16faa800000000003936810efb22b <|
  consChunk 288 0x8000000000010f7488018ef38000000000015a3e2b3ea29180000000000061db1c831aaa <|
  consChunk 288 0x80000000000002d9a2aa852e800000000001ac5593e5bf0a80000000000085da60949edc <|
  0x800000000001084441e2e04a80000000000147eb07ad89d1800000000000000126e2b175

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5069` pass. -/
theorem node5069_first : firstCheck 5069 node5069 = true := by
  cega

/-- The fields `13` to `24` of the node `5069` pass. -/
theorem node5069_second : fieldsCheck 13 12 5069 node5069 = true := by
  cega

/-- The stored value of the node `5070`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5070 : ℕ :=
  consChunk 288 0x8000000000000601d61ac1c980000000000018a542ca17e37fffffffffffe6367cb15ec2 <|
  consChunk 288 0x8000000000000308feaa18f37ffffffffffff9b6a29442b27ffffffffffff9b40f12d2a5 <|
  consChunk 288 0x7ffffffffffffe492a6183cd8000000000000152aad0f7017ffffffffffffbf5320d4b98 <|
  consChunk 288 0x80000000000000e22e153d477fffffffffffff6e5437be6180000000000002c94059c84c <|
  consChunk 288 0x7fffffffffffffc334af9ae57fffffffffffff2798497c3e80000000000001cdfe13b43a <|
  consChunk 288 0x7fffffffffffff3d6b0357d480000000000001307865c6f18000000000000025dff9944f <|
  consChunk 288 0x7ffffffffffffff32318b6eb800000000000001edf1aabfb7fffffffffffff696e5b8227 <|
  consChunk 288 0x7fffffffffffffcafc986fe47ffffffffffffff9de3e8ab07fffffffffffff18b8f2a063 <|
  consChunk 288 0x80000000003e0ca68902962b8000000005bb0649b2319fbb8000000000000024dde93398 <|
  consChunk 288 0x800000000015f4aa00cb333f80000000000651aefa27c89c80000000002fededbe56a841 <|
  consChunk 288 0x80000000000588d2152fdd43800000000011a53ecff0cdea8000000000038884582f04c8 <|
  consChunk 288 0x800000000002918a3aa0d21c800000000007c16482c2cf9780000000000168f9a04240e0 <|
  consChunk 288 0x80000000000047fdea6fcfdc8000000000079c7f5079ca47800000000002397ed407f4c5 <|
  consChunk 288 0x80000000000117abb1d17ec0800000000000cfff2b562a1e80000000000346196727f573 <|
  consChunk 288 0x80000000000200a97a306e30800000000000377bab59504e80000000000373450dca624c <|
  consChunk 288 0x8000000000010090d72b2bda800000000001560473fb7cf38000000000005d467c266e2a <|
  consChunk 288 0x80000000000002c14c6639318000000000019bf20380187f80000000000086149bc04e94 <|
  0x8000000000010a4b3ac3303880000000000144273d88a9418000000000000001211d5659

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5070` pass. -/
theorem node5070_first : firstCheck 5070 node5070 = true := by
  cega

/-- The fields `13` to `24` of the node `5070` pass. -/
theorem node5070_second : fieldsCheck 13 12 5070 node5070 = true := by
  cega

/-- The stored value of the node `5071`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5071 : ℕ :=
  consChunk 288 0x80000000000005ce9883800980000000000017cfd30474227fffffffffffe700f6b4dcbe <|
  consChunk 288 0x80000000000002ee5e496a247ffffffffffff9ec29c12c097ffffffffffff9ea843f7638 <|
  consChunk 288 0x7ffffffffffffe5899a69be68000000000000146dee77a1a7ffffffffffffc17279691e5 <|
  consChunk 288 0x80000000000000dbfa6fbec97fffffffffffff751e08209480000000000002b275372e5f <|
  consChunk 288 0x7fffffffffffffc74dce9d5f7fffffffffffff2e7a2afc3b80000000000001bf93a2a063 <|
  consChunk 288 0x7fffffffffffff431140ebbd8000000000000127a4ecd41a8000000000000023e849ec05 <|
  consChunk 288 0x7ffffffffffffff4bdb002c6800000000000001be3f47dad7fffffffffffff6e3018b1d4 <|
  consChunk 288 0x7fffffffffffffce3b11c6de7ffffffffffffff9b31825157fffffffffffff1eefbd92b0 <|
  consChunk 288 0x80000000003dd3b85cc6e9808000000005b3e3bd781b80298000000000000024558ef390 <|
  consChunk 288 0x8000000000150afcbf032a1e8000000000062e4b671bd46080000000002deafba3245717 <|
  consChunk 288 0x800000000005585770a931da800000000010f47dfdad994380000000000368869246b752 <|
  consChunk 288 0x8000000000027fc36d2089c58000000000077a725999fc058000000000015c67b1d3c3e8 <|
  consChunk 288 0x8000000000004668c7968d09800000000007542d1bf7ea28800000000002235bf11311d9 <|
  consChunk 288 0x800000000001144718e3be1d800000000000c4941c5714a780000000000332ca44be0f5d <|
  consChunk 288 0x800000000001f96a32b94fa480000000000036210f72c6a2800000000003544d52d574df <|
  consChunk 288 0x800000000000f28291bf08e080000000000151a6216f3e63800000000000590a01e83126 <|
  consChunk 288 0x80000000000002a9e8a2331d8000000000018c3aa3d7ff3b8000000000008623f403cd37 <|
  0x8000000000010c4d719a726780000000000140781c3c2a1780000000000000011b7df5a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5071` pass. -/
theorem node5071_first : firstCheck 5071 node5071 = true := by
  cega

/-- The fields `13` to `24` of the node `5071` pass. -/
theorem node5071_second : fieldsCheck 13 12 5071 node5071 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

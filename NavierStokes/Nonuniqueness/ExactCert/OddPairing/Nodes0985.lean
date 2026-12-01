/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0973
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7880` to `7887` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7880` to `7887`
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

* `node7880` to `node7887`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7880_first`, `_second` to `node7887_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7880`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7880 : ℕ :=
  consChunk 288 0x7fffffffffffff76593595507fffffffffffff74e2163c1780000000000000857b39fd51 <|
  consChunk 288 0x7fffffffffffffabac9ead718000000000000064a0c614c280000000000000758d256797 <|
  consChunk 288 0x8000000000000030ab4621d37fffffffffffffea8a7236c1800000000000003f5f57e42c <|
  consChunk 288 0x7ffffffffffffff4749f94388000000000000017a67fdc3d7fffffffffffffdd80153f38 <|
  consChunk 288 0x800000000000000e4c92080a800000000000000d09edcbd07fffffffffffffee9db44fed <|
  consChunk 288 0x8000000000000005fcbeab0c7ffffffffffffff2496afe90800000000000000031d00c6c <|
  consChunk 288 0x800000000000000122d2686e7ffffffffffffff4b7239bf48000000000000006b470661e <|
  consChunk 288 0x800000000000000901d2f2ae7ffffffffffffffeba24efde800000000000000b838bf923 <|
  consChunk 288 0x80000000f3599e26a969e5bc80000000e23c07ca1f736e9480000000000000010fb81452 <|
  consChunk 288 0x80000000762adf7ad6f02870800000009cb674936e88a66480000000da5c7c825b37f097 <|
  consChunk 288 0x8000000006fd0f64adba475d800000003b746ca9b6cf5507800000005a9e8269885f8324 <|
  consChunk 288 0x800000000dd7b34b9164f318800000001a667e2c7f0cfe59800000002a703a306865fdd5 <|
  consChunk 288 0x8000000000f2dc13c76291528000000007a3938b2126556e80000000048ea35ada2fb7ae <|
  consChunk 288 0x8000000002dac5e1f5ae6f4a800000000036de117707eb73800000000512f81cd17ef171 <|
  consChunk 288 0x8000000001a34d3336dee97f8000000000f8b11819c6ede480000000011b8ba9e24bf3db <|
  consChunk 288 0x80000000001ad1034732bda9800000000196d06eed37734780000000001f7e146fa84fd0 <|
  consChunk 288 0x8000000000000000142579ac80000000001aaa715968bbae800000000100d8809df76e2f <|
  0x8000000000033a5a44728ebe80000000000339c04f07351c8000000000000000018f0db5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7880` pass. -/
theorem node7880_first : firstCheck 7880 node7880 = true := by
  cega

/-- The fields `13` to `24` of the node `7880` pass. -/
theorem node7880_second : fieldsCheck 13 12 7880 node7880 = true := by
  cega

/-- The stored value of the node `7881`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7881 : ℕ :=
  consChunk 288 0x7fffffffffffff7751e29bf57fffffffffffff75efc05d4f80000000000000846d7ce76e <|
  consChunk 288 0x7fffffffffffffabddbdc36a800000000000006430ccf46e8000000000000074da6a4e7b <|
  consChunk 288 0x8000000000000030d0f310e47fffffffffffffea82d467d6800000000000003f62e4b67a <|
  consChunk 288 0x7ffffffffffffff45f0f057d8000000000000017cd52ea317fffffffffffffdd4f6df564 <|
  consChunk 288 0x800000000000000e55688299800000000000000d109618427fffffffffffffee85668352 <|
  consChunk 288 0x8000000000000005f95d2f147ffffffffffffff24d6bf3868000000000000000364a0c93 <|
  consChunk 288 0x80000000000000011f72f2017ffffffffffffff4c28d92198000000000000006a7f6f776 <|
  consChunk 288 0x8000000000000008f95695687ffffffffffffffeb1fd14d5800000000000000b7373cddc <|
  consChunk 288 0x80000000ee2a68923ad0405680000000dd5b0c19e74bf17780000000000000011e53966a <|
  consChunk 288 0x8000000073ec88186c741132800000009994e49c07f866a680000000d5d380f10bd940e7 <|
  consChunk 288 0x8000000006e16650f050a435800000003a7d88a5156d5c468000000059029bf554d27640 <|
  consChunk 288 0x800000000db581305d57148d800000001a16057b408df6778000000029d5b8af205e1e38 <|
  consChunk 288 0x8000000000ee2aea826eeb1f80000000079696948115107480000000048548ab4604edb3 <|
  consChunk 288 0x8000000002d0db2f26f60be6800000000037d5d14e84ee00800000000509de0555b0d51d <|
  consChunk 288 0x80000000019fd1622e9e146a8000000000f1a1edb23eabf280000000011c4ad913c388a6 <|
  consChunk 288 0x800000000019ca8faafc086480000000018edebd0bd3bbcc80000000001e52459fe58763 <|
  consChunk 288 0x800000000000000013f9de05800000000019bf25385252228000000000faa17eccad203c <|
  0x8000000000033010490335fd8000000000032f76b2f07f848000000000000000018c612b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7881` pass. -/
theorem node7881_first : firstCheck 7881 node7881 = true := by
  cega

/-- The fields `13` to `24` of the node `7881` pass. -/
theorem node7881_second : fieldsCheck 13 12 7881 node7881 = true := by
  cega

/-- The stored value of the node `7882`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7882 : ℕ :=
  consChunk 288 0x7fffffffffffff7851a628c97fffffffffffff77040f81f9800000000000008359c7da35 <|
  consChunk 288 0x7fffffffffffffac1582a5d78000000000000063b9e4da9f800000000000007420b3867e <|
  consChunk 288 0x8000000000000030f247997f7fffffffffffffea7d232ce2800000000000003f60eb64c2 <|
  consChunk 288 0x7ffffffffffffff449ec920e8000000000000017f2c1d3f47fffffffffffffdd219053dd <|
  consChunk 288 0x800000000000000e5e61b91f800000000000000d166eed227fffffffffffffee6d6ab28a <|
  consChunk 288 0x8000000000000005f67b29c37ffffffffffffff2517fe06180000000000000003b314403 <|
  consChunk 288 0x80000000000000011bb94fc77ffffffffffffff4cde7342e80000000000000069b259e7e <|
  consChunk 288 0x8000000000000008efdf82937ffffffffffffffea9c55bbf800000000000000b62c21dcb <|
  consChunk 288 0x80000000e908b2a18baa353a80000000d887658619be285380000000000000012cd87424 <|
  consChunk 288 0x8000000071b184b9f45695ac80000000967981b12435d27b80000000d1552f827ed3f8a8 <|
  consChunk 288 0x8000000006c5b070d1a7831f8000000039869f53611fe3ae800000005768119331f3a96d <|
  consChunk 288 0x800000000d92b3e5df3a4fe28000000019c4a5452c154c5e80000000293a75146d7bff42 <|
  consChunk 288 0x8000000000e98c05a46f335280000000078942eee107265d80000000047bb4c471112ff4 <|
  consChunk 288 0x8000000002c7091f2d57fbad800000000038cf41269a7355800000000500aa5ab20ed297 <|
  consChunk 288 0x80000000019c68545aef68108000000000eab8cdcaf73cfe80000000011d0c1d7110fb02 <|
  consChunk 288 0x800000000018cc818089edae80000000018711b38a0f360980000000001d36698c4b712a <|
  consChunk 288 0x800000000000000013ce1931800000000018d4163ac428e48000000000f48a3eed1f1812 <|
  0x80000000000325ccad43c566800000000003253378dbc04280000000000000000189b3b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7882` pass. -/
theorem node7882_first : firstCheck 7882 node7882 = true := by
  cega

/-- The fields `13` to `24` of the node `7882` pass. -/
theorem node7882_second : fieldsCheck 13 12 7882 node7882 = true := by
  cega

/-- The stored value of the node `7883`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7883 : ℕ :=
  consChunk 288 0x7fffffffffffff79584a86a67fffffffffffff781ecb860580000000000000824050ba57 <|
  consChunk 288 0x7fffffffffffffac53d755a280000000000000633c2f61c38000000000000073602cd1da <|
  consChunk 288 0x80000000000000310f4062507fffffffffffffea795cefad800000000000003f597484fc <|
  consChunk 288 0x7ffffffffffffff435412ea2800000000000001816bfcf547fffffffffffffdcf687bd63 <|
  consChunk 288 0x800000000000000e67776dcc800000000000000d1b7be1127fffffffffffffee55cc46b4 <|
  consChunk 288 0x8000000000000005f416f10e7ffffffffffffff255a49da9800000000000000040801ab4 <|
  consChunk 288 0x800000000000000117a704007ffffffffffffff4d92a506880000000000000068e0352d0 <|
  consChunk 288 0x8000000000000008e57866b47ffffffffffffffea17dbee6800000000000000b5183631d <|
  consChunk 288 0x80000000e3f483929dbb2a0e80000000d3c115b6721debe780000000000000013b4559b7 <|
  consChunk 288 0x800000006f79e7e94f6fb4128000000093645dcda5e8d7ee80000000cce1973ea2640f7e <|
  consChunk 288 0x8000000006a9ef378e933ba080000000388fbd3fad7b87d28000000055cef4949e7dd211 <|
  consChunk 288 0x800000000d6f4a9bd17b1eaa8000000019726055726796d580000000289e777914413916 <|
  consChunk 288 0x8000000000e4ff21ce1e729280000000077b95c712321488800000000471e6d7000e9532 <|
  consChunk 288 0x8000000002bd4e6a04f34524800000000039c9ce05c1b4418000000004f75a81631c2438 <|
  consChunk 288 0x80000000019911c4e9334c1d8000000000e3f5365d64967780000000011dcec1a3adbf60 <|
  consChunk 288 0x800000000017d7f2d30eebf480000000017f68da8ff45d8e80000000001c2b228685a593 <|
  consChunk 288 0x800000000000000013a22c56800000000017ea2df198d70a8000000000ee9268c936987c <|
  0x8000000000031b8f9fd9d18f8000000000031af6cf6fc7ff80000000000000000187054f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7883` pass. -/
theorem node7883_first : firstCheck 7883 node7883 = true := by
  cega

/-- The fields `13` to `24` of the node `7883` pass. -/
theorem node7883_second : fieldsCheck 13 12 7883 node7883 = true := by
  cega

/-- The stored value of the node `7884`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7884 : ℕ :=
  consChunk 288 0x7fffffffffffff7a65c9f1c97fffffffffffff793feebea48000000000000081211cbe73 <|
  consChunk 288 0x7fffffffffffffac98c6429f8000000000000062b7aa041e800000000000007298d8ff04 <|
  consChunk 288 0x800000000000003127c192427fffffffffffffea77899e5f800000000000003f4c6d5a4e <|
  consChunk 288 0x7ffffffffffffff4212017b68000000000000018392f846c7fffffffffffffdcce74807b <|
  consChunk 288 0x800000000000000e7096ca00800000000000000d1fbe7f607fffffffffffffee3ea4ccea <|
  consChunk 288 0x8000000000000005f226966b7ffffffffffffff259e0b7138000000000000000462d66a6 <|
  consChunk 288 0x8000000000000001134053767ffffffffffffff4e459b5e78000000000000006809484ae <|
  consChunk 288 0x8000000000000008da27861a7ffffffffffffffe99294b77800000000000000b3fbd64d8 <|
  consChunk 288 0x80000000deee0faa6ba8b58280000000cf0848417724a1ec8000000000000001499685e6 <|
  consChunk 288 0x800000006d45da959aaa58c1800000009055a7a95fd25a9b80000000c878eee9fb5d652f <|
  consChunk 288 0x80000000068e25ae86955b49800000003798fbef797301a8800000005437688b65f2e3cf <|
  consChunk 288 0x800000000d4b48635ee53b0580000000191f406d32329f71800000002801d22e7afeaf56 <|
  consChunk 288 0x8000000000e08436a688e4dd80000000076d8e7488436460800000000467df56555f8655 <|
  consChunk 288 0x8000000002b3aaab775a6f4480000000003ac4ca394c7a6e8000000004eded3537f09433 <|
  consChunk 288 0x800000000195cd9c22fff4ec8000000000dd56eb46a6f16280000000011e91f2d657e5ce <|
  consChunk 288 0x800000000016edb88149ce67800000000177e428ac00251780000000001b30ca2c2bce5a <|
  consChunk 288 0x8000000000000000137618a1800000000017022e275bfe2c8000000000e8b9ea081869ad <|
  0x80000000000311595c8b506d80000000000310c0f273bdc680000000000000000184560b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7884` pass. -/
theorem node7884_first : firstCheck 7884 node7884 = true := by
  cega

/-- The fields `13` to `24` of the node `7884` pass. -/
theorem node7884_second : fieldsCheck 13 12 7884 node7884 = true := by
  cega

/-- The stored value of the node `7885`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7885 : ℕ :=
  consChunk 288 0x7fffffffffffff7b7a46412a7fffffffffffff7a679d520c800000000000007ffc08b112 <|
  consChunk 288 0x7ffffffffffffface474403880000000000000622c34ad428000000000000071ca992fc8 <|
  consChunk 288 0x80000000000000313b9b966a7fffffffffffffea77b8d760800000000000003f39ad0c1e <|
  consChunk 288 0x7ffffffffffffff40da4c9b6800000000000001859e652367fffffffffffffdca987b7ae <|
  consChunk 288 0x800000000000000e79a2bf6e800000000000000d233677ed7fffffffffffffee281933f7 <|
  consChunk 288 0x8000000000000005f09987877ffffffffffffff25e41efc680000000000000004c2d4390 <|
  consChunk 288 0x80000000000000010e8b98407ffffffffffffff4ef7f9693800000000000000672db5a0d <|
  consChunk 288 0x8000000000000008cdef64897ffffffffffffffe90cd6b79800000000000000b2d7047df <|
  consChunk 288 0x80000000d9f5b20aedd3080980000000ca5d4d076a3ad665800000000000000157c65de1 <|
  consChunk 288 0x800000006b1598d1f47b78d8800000008d4da6937c1bb7a580000000c41b8f6ec0971cfb <|
  consChunk 288 0x800000000672583f577273668000000036a28018b41044278000000052a1a0ace48e01f8 <|
  consChunk 288 0x800000000d26b3c9e20bb1ca8000000018cb55750b157131800000002764a0700b1a9667 <|
  consChunk 288 0x8000000000dc1b715dce0b0680000000075f2e4af5c81b1880000000045d9fd80d57557c <|
  consChunk 288 0x8000000002aa1e4dd3a37deb80000000003bbf7236c203818000000004e4626c1ff3a5c8 <|
  consChunk 288 0x8000000001929be4837a53238000000000d6ddf08ab5e7bb80000000011f54c19c2e6759 <|
  consChunk 288 0x8000000000160e640e95eb9080000000017083f203a853b180000000001a4775a331fbcc <|
  consChunk 288 0x80000000000000001349df468000000000161cafb0ba1d8c8000000000e300ec09172e2c <|
  0x800000000003072a23899fdb8000000000030692221a251f80000000000000000181a5ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7885` pass. -/
theorem node7885_first : firstCheck 7885 node7885 = true := by
  cega

/-- The fields `13` to `24` of the node `7885` pass. -/
theorem node7885_second : fieldsCheck 13 12 7885 node7885 = true := by
  cega

/-- The stored value of the node `7886`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7886 : ℕ :=
  consChunk 288 0x7fffffffffffff7c95f7dc5b7fffffffffffff7b961366a9800000000000007ed0da09a0 <|
  consChunk 288 0x7fffffffffffffad371491838000000000000061999ede128000000000000070f53b9078 <|
  consChunk 288 0x80000000000000314a9457687fffffffffffffea79fe59b9800000000000003f20fed6a5 <|
  consChunk 288 0x7ffffffffffffff3faef3133800000000000001878b27bd87fffffffffffffdc87fb6bb6 <|
  consChunk 288 0x800000000000000e827886a5800000000000000d25e239627fffffffffffffee12549fcd <|
  consChunk 288 0x8000000000000005ef5b7f617ffffffffffffff262da4bdc800000000000000052727346 <|
  consChunk 288 0x8000000000000001099033ff7ffffffffffffff4faaa7125800000000000000664d86b2f <|
  consChunk 288 0x8000000000000008c0d043317ffffffffffffffe8870bd6e800000000000000b1a98ca18 <|
  consChunk 288 0x80000000d50bdde020645fee80000000c5c08a776bf620c5800000000000000165ce5e7d <|
  consChunk 288 0x8000000068e96a58850f8195800000008a4cb0d648517bba80000000bfc9e6aaf1575a9a <|
  consChunk 288 0x8000000006568c319761b3578000000035ac7567f3284c2480000000510dd9c5893caa55 <|
  consChunk 288 0x800000000d0195b8096aac37800000001876b360b722a4f28000000026c70329f50de2df <|
  consChunk 288 0x8000000000d7c523427ebf4c80000000075077ffd19d10cf8000000004532ab69c4bc14d <|
  consChunk 288 0x8000000002a0aa4675ff03f380000000003cb8f4f5cf6ef58000000004dabaf3614018e9 <|
  consChunk 288 0x80000000018f7cb53fb635e08000000000d08a7562b10bbb8000000001201624d77d830b <|
  consChunk 288 0x8000000000153a536f636a8980000000016948c3042d01cd8000000000196f061855d392 <|
  consChunk 288 0x8000000000000000131d817f8000000000153a2bdaca06d58000000000dd67bbe32be84d <|
  0x800000000002fd02354d5cc9800000000002fc6a9edcb4a78000000000000000017ef4fd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7886` pass. -/
theorem node7886_first : firstCheck 7886 node7886 = true := by
  cega

/-- The fields `13` to `24` of the node `7886` pass. -/
theorem node7886_second : fieldsCheck 13 12 7886 node7886 = true := by
  cega

/-- The stored value of the node `7887`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7887 : ℕ :=
  consChunk 288 0x7fffffffffffff7db917cf207fffffffffffff7ccb8e2780800000000000007d9f5507df <|
  consChunk 288 0x7fffffffffffffad90d9b9888000000000000060ffb8720e8000000000000070188e3363 <|
  consChunk 288 0x80000000000000315472d0107fffffffffffffea7e6d85ac800000000000003f022eedc8 <|
  consChunk 288 0x7ffffffffffffff3e91eec4a80000000000000189562ded67fffffffffffffdc6a08b871 <|
  consChunk 288 0x800000000000000e8af53b10800000000000000d27bfd2d67fffffffffffffedfd81f927 <|
  consChunk 288 0x8000000000000005ee5820017ffffffffffffff267bc4879800000000000000058eff8af <|
  consChunk 288 0x800000000000000104555dce7ffffffffffffff505e934548000000000000006568bd3e0 <|
  consChunk 288 0x8000000000000008b2ca1dbc7ffffffffffffffe8019bc45800000000000000b0733267b <|
  consChunk 288 0x80000000d0310a2bc2b158c880000000c1326ac846b2ea74800000000000000173a83456 <|
  consChunk 288 0x8000000066c1987ab9bea9a18000000087531ec59dc8dfe480000000bb84658f5ef8cf97 <|
  consChunk 288 0x80000000063ac6f8d9bc8f9e8000000034b708c567653e2e800000004f7c5213670f577c <|
  consChunk 288 0x800000000cdbf7d28f13b3c48000000018216f393c5b96228000000026291c89c783c758 <|
  consChunk 288 0x8000000000d381a84da0965b8000000007416ec34305b407800000000448828a6bc5226f <|
  consChunk 288 0x8000000002974fb22f743e3780000000003db07d76d504d08000000004d0f7dabb235bc3 <|
  consChunk 288 0x80000000018c701571acd0c68000000000ca5cb4c3c14063800000000120d4fc65f1837c <|
  consChunk 288 0x80000000001471cac456e209800000000162332e5e8d62ec800000000018a74154fe87be <|
  consChunk 288 0x800000000000000012f1008a8000000000145b0e20b97ff78000000000d7eea9e6a1b263 <|
  0x800000000002f2e1d19e3444800000000002f24aa88426c38000000000000000017c4340

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7887` pass. -/
theorem node7887_first : firstCheck 7887 node7887 = true := by
  cega

/-- The fields `13` to `24` of the node `7887` pass. -/
theorem node7887_second : fieldsCheck 13 12 7887 node7887 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

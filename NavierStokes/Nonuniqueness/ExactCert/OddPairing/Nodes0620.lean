/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0608
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4960` to `4967` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4960` to `4967`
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

* `node4960` to `node4967`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4960_first`, `_second` to `node4967_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4960`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4960 : ℕ :=
  consChunk 288 0x80000000000870e3d31fa2e680000000000d5ae363f10f817ffffffffff8b76d45d97fe4 <|
  consChunk 288 0x800000000003c34c3698b4847ffffffffffb164646da7c0f7ffffffffffa949d1edfdbb3 <|
  consChunk 288 0x7ffffffffffd95ade07baca48000000000015e522b1e719e7ffffffffffd5f347c1d3f80 <|
  consChunk 288 0x800000000000ef411ce545867ffffffffffea45310e27b098000000000019d56cc64cf62 <|
  consChunk 288 0x7fffffffffff106961b1b5967fffffffffff3bd5642e6dbf800000000000beb8a486b78e <|
  consChunk 288 0x7fffffffffffd73920716105800000000000dc579b6202a77fffffffffffe810079b6e27 <|
  consChunk 288 0x80000000000005bff70b1c8580000000000081adc7bdc6b97fffffffffff78389cb53c3b <|
  consChunk 288 0x7fffffffffffa608327e1fd27fffffffffffca76d4ec7d597fffffffffff6681c4cb54eb <|
  consChunk 288 0x80000007d1dbdf6cfb66429a8000000278021400a50fa39e7ffffffffffffbaf5da1aa53 <|
  consChunk 288 0x8000000150103c54b21f5aa780000001816486791a27b127800000045f16d5c131704e8c <|
  consChunk 288 0x800000001a247e8cb8ce53ba800000006374459374345a9b80000000cb8f9433202bae22 <|
  consChunk 288 0x8000000019b8a1e52cc3741980000000243cc498da38588880000000523ad2bd17457045 <|
  consChunk 288 0x80000000086313aa6d0ab43c8000000008f82f136d82e83480000000120816acee19f03b <|
  consChunk 288 0x800000000a8f154e8f3e350b8000000001699fd1a89e2c2b800000000bc453609c8c1904 <|
  consChunk 288 0x8000000003d958eac92b828d8000000004417957429154b080000000008b5b0683c4d485 <|
  consChunk 288 0x8000000000cdaed9179eba1680000000054a4479d1e832218000000000fda9105f3732f8 <|
  consChunk 288 0x8000000000005b719a72be108000000000062e5d0e709f0f8000000001c506764fd07655 <|
  0x80000000001770c0b666c9c480000000001d755edda56d8b8000000000000009f73b564d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4960` pass. -/
theorem node4960_first : firstCheck 4960 node4960 = true := by
  cega

/-- The fields `13` to `24` of the node `4960` pass. -/
theorem node4960_second : fieldsCheck 13 12 4960 node4960 = true := by
  cega

/-- The stored value of the node `4961`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4961 : ℕ :=
  consChunk 288 0x800000000008c9025eb9d8d280000000000e06373b7bb84b7ffffffffff82c2fa91255af <|
  consChunk 288 0x800000000003e5ac357eccf07ffffffffffad8cd5b7787ac7ffffffffffa5c445fd200ac <|
  consChunk 288 0x7ffffffffffd7e4d3187031a80000000000168493f110b9c7ffffffffffd3aa5385e3ad4 <|
  consChunk 288 0x800000000000f06ca20680af7ffffffffffe92d4823c1340800000000001b14495800c96 <|
  consChunk 288 0x7fffffffffff0483d515e3597fffffffffff355551c2d596800000000000cab956b5f2e0 <|
  consChunk 288 0x7fffffffffffd4e64e16117d800000000000e3dd8ad6d5787fffffffffffeb771a422c08 <|
  consChunk 288 0x800000000000023f6474a6838000000000008a294a3d880d7fffffffffff744837063a1f <|
  consChunk 288 0x7fffffffffffa0be03ae50577fffffffffffc9f1f923f0957fffffffffff61b969a3bd10 <|
  consChunk 288 0x800000089fa07b783c957a7280000002456c68ef7964d8077ffffffffffffb6681e4e44f <|
  consChunk 288 0x8000000172ce0479258f3b4380000001b7bdc6e761026bc280000004e7d9b76c5dee2613 <|
  consChunk 288 0x800000001e308058d0d9efc1800000006bd6fc909bc3573980000000e864a4aaac0efad0 <|
  consChunk 288 0x800000001c45acba3da714f680000000286d13354ae312ed800000005d50c3953db66d1b <|
  consChunk 288 0x80000000098d65b05f7875d98000000009983de8a86489ee8000000013d3d0e60d6af960 <|
  consChunk 288 0x800000000c0e127acc8777ba80000000014ce5d46bb31e86800000000cf5dd8aa96674ff <|
  consChunk 288 0x80000000040811f5a86e0eda8000000004d467fb0e0bb725800000000097c17d917bb929 <|
  consChunk 288 0x8000000000e41281e17e23658000000006095878d497b2348000000000e1060f1e1e4b5a <|
  consChunk 288 0x8000000000005a52755a6ff780000000000641b2708fcfa78000000001ebb18cab663cbd <|
  0x80000000001728f67981ae9880000000001d29fe918d9c918000000000000009f0b60355

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4961` pass. -/
theorem node4961_first : firstCheck 4961 node4961 = true := by
  cega

/-- The fields `13` to `24` of the node `4961` pass. -/
theorem node4961_second : fieldsCheck 13 12 4961 node4961 = true := by
  cega

/-- The stored value of the node `4962`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4962 : ℕ :=
  consChunk 288 0x800000000009157b60b2bf5680000000000e9e2daf5910717ffffffffff7ace6a0e54318 <|
  consChunk 288 0x80000000000402f2301a44ae7ffffffffffaa2616e5ae59b7ffffffffffa2b7b3fa6630a <|
  consChunk 288 0x7ffffffffffd6a3ae5f0610c800000000001707af32feed87ffffffffffd19f83cb94725 <|
  consChunk 288 0x800000000000f08de1ab35467ffffffffffe835248e162d4800000000001c2e1f83153ef <|
  consChunk 288 0x7ffffffffffef9f32f9adb337fffffffffff2fd9af53767e800000000000d5902eea5afa <|
  consChunk 288 0x7fffffffffffd2d3e1904ff4800000000000ea349ca69f9b7fffffffffffeee12e6ea330 <|
  consChunk 288 0x7ffffffffffffecac1d2898a80000000000091e5bcd32db67fffffffffff710730f52aa1 <|
  consChunk 288 0x7fffffffffff9bed42b749a97fffffffffffc9af8725db927fffffffffff5dc8538c7a8d <|
  consChunk 288 0x80000009c840910768c055a08000000241c2feca7345143a7ffffffffffffb22fad17b80 <|
  consChunk 288 0x80000001a0ff7dd8d26e13e580000001f964e21ff50fbfb6800000058aea85b2d9d7a129 <|
  consChunk 288 0x8000000022b16ec4c27578cb8000000077fb6b583994a0f18000000109cd6c0e9ef0314e <|
  consChunk 288 0x800000001fbd66e17a1d5c29800000002dd569cf7571ab42800000006a6de8dea249b704 <|
  consChunk 288 0x800000000ae36ae69e9ce10c800000000a98f616e760ef138000000015a32caca1ab5330 <|
  consChunk 288 0x800000000dc8119d325c3c9880000000012fee8c18d4afd6800000000e91a11326a32c7f <|
  consChunk 288 0x800000000461602619f2fc00800000000578c11a220e8b198000000000a8a794cfe5fe2b <|
  consChunk 288 0x8000000000fab54e5bf893218000000006e344e93a09714e8000000000c5ecf0fee5dfbb <|
  consChunk 288 0x800000000000592470a60aca800000000006569d3a620a85800000000223982194509116 <|
  0x800000000016d5f68ee057f580000000001cd2bd735505138000000000000009e98e8555

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4962` pass. -/
theorem node4962_first : firstCheck 4962 node4962 = true := by
  cega

/-- The fields `13` to `24` of the node `4962` pass. -/
theorem node4962_second : fieldsCheck 13 12 4962 node4962 = true := by
  cega

/-- The stored value of the node `4963`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4963 : ℕ :=
  consChunk 288 0x80000000000955e910b9d36080000000000f21f65a85516d7ffffffffff73a460784bcf7 <|
  consChunk 288 0x8000000000041af7d3ff77c87ffffffffffa734ca0d01d907ffffffffffa02827fbd4169 <|
  consChunk 288 0x7ffffffffffd5991dfd070ec80000000000176dd553383937ffffffffffcfd5a550e5c52 <|
  consChunk 288 0x800000000000efa6a88ff1597ffffffffffe75e2a3f95b48800000000001d217a0989266 <|
  consChunk 288 0x7ffffffffffef0c733a383347fffffffffff2b6959cec174800000000000df2edfd07ac2 <|
  consChunk 288 0x7fffffffffffd103d0cab587800000000000ef55565e32517ffffffffffff248df18bcb6 <|
  consChunk 288 0x7ffffffffffffb679732b9b880000000000098d6fd4eface7fffffffffff6e7968022854 <|
  consChunk 288 0x7fffffffffff979d4841bcff7fffffffffffc9afe4c1c7c37fffffffffff5ab2a534ea10 <|
  consChunk 288 0x8000000b45e646dd012b704c800000026bcdefeb363585a87ffffffffffffae5c72249b6 <|
  consChunk 288 0x80000001d9d613690a53714780000002454a1f6c48ba696c8000000645c678311e4caef0 <|
  consChunk 288 0x800000002795d5d1de732a718000000087a7f46e376d2910800000012f4696b97f71fac6 <|
  consChunk 288 0x8000000024106a9b9fdc2ab680000000345e6d108bc8b8f780000000795d5089faa26b47 <|
  consChunk 288 0x800000000c5fc448d6f745d1800000000bf5656fa0d3f67980000000176f4ba77e86e181 <|
  consChunk 288 0x800000000fb5b2355bce7fa78000000001131288fd7bbcef800000001090f56790481a56 <|
  consChunk 288 0x8000000004e3fc4a81dee69d80000000062bfb54f8b9aae38000000000bdba19ccde16b7 <|
  consChunk 288 0x8000000001113555fbcd172e8000000007d42ba502218f078000000000acbc914c8dfdb0 <|
  consChunk 288 0x80000000000057e8d80de0628000000000066cdfcf5652a780000000026c17ece7f8cef2 <|
  0x800000000016784074c615e480000000001c6ff26e319cb88000000000000009e115d520

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4963` pass. -/
theorem node4963_first : firstCheck 4963 node4963 = true := by
  cega

/-- The fields `13` to `24` of the node `4963` pass. -/
theorem node4963_second : fieldsCheck 13 12 4963 node4963 = true := by
  cega

/-- The stored value of the node `4964`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4964 : ℕ :=
  consChunk 288 0x80000000000989fdb22ce13e80000000000f90e9297a28e97ffffffffff6d4e91cdd9d9e <|
  consChunk 288 0x8000000000042da17df878aa7ffffffffffa4bca892363247ffffffffff9e18b1022100e <|
  consChunk 288 0x7ffffffffffd4c6616e77cc48000000000017b6a341792707ffffffffffce4f05051d6c2 <|
  consChunk 288 0x800000000000edbb0a63030d7ffffffffffe6a97b2d4dcbd800000000001ded302ec4033 <|
  consChunk 288 0x7ffffffffffee90cdee2fb817fffffffffff28090c544292800000000000e78976772d47 <|
  consChunk 288 0x7fffffffffffcf7794d6086e800000000000f33abf37498b7ffffffffffff5a8aa6f4471 <|
  consChunk 288 0x7ffffffffffff81b709920868000000000009ef269e5c2467fffffffffff6ca1495d1ca2 <|
  consChunk 288 0x7fffffffffff93d48820e01e7fffffffffffc9f2d6c2d4fa7fffffffffff587aaf838839 <|
  consChunk 288 0x8000000d117d49a5f7276eea80000002c1b4222ff80342347ffffffffffffaafcf69fc4f <|
  consChunk 288 0x800000021c5b649e80c22638800000029a35c49cf781dc7180000007158eb13118fd31fa <|
  consChunk 288 0x800000002ccaa35fb0635483800000009a95f436bc26497280000001583c877794ec91b8 <|
  consChunk 288 0x80000000292c0563fed5cd5a800000003bec8eba92932db08000000089e2d3c2ae2a0d28 <|
  consChunk 288 0x800000000dfc7a2a45af6a48800000000da75a719016a25880000000193146002df36fdc <|
  consChunk 288 0x8000000011cecdedd2b3c2258000000000f6adb98179b20b8000000012eba545a23c10ff <|
  consChunk 288 0x80000000058dfe0f3207976f8000000006eb50d7a9b126ff8000000000d69ae33722233f <|
  consChunk 288 0x8000000001272de73b27d92a8000000008d7d8f40de9cbb4800000000095d1ddeccf9109 <|
  consChunk 288 0x80000000000056a10204cf6880000000000684279bb9a4f18000000002c450d276272544 <|
  0x800000000016109dc2e7e4d380000000001c028e47599b558000000000000009d79bbf03

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4964` pass. -/
theorem node4964_first : firstCheck 4964 node4964 = true := by
  cega

/-- The fields `13` to `24` of the node `4964` pass. -/
theorem node4964_second : fieldsCheck 13 12 4964 node4964 = true := by
  cega

/-- The stored value of the node `4965`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4965 : ℕ :=
  consChunk 288 0x800000000009b1851bf41b5780000000000fea89567c004e7ffffffffff67d501aefc356 <|
  consChunk 288 0x8000000000043aded69fe2a57ffffffffffa2c07228b52647ffffffffff9c8b512d20ee9 <|
  consChunk 288 0x7ffffffffffd42c42c6d6f5d8000000000017e1f4c3d15b77ffffffffffcd0d65fffd4ea <|
  consChunk 288 0x800000000000ead166b751417ffffffffffe617f21ab4cb0800000000001e906b1004c8a <|
  consChunk 288 0x7ffffffffffee2ce2ef9e7b77fffffffffff25bb43c44d8f800000000000ee968b41f8cb <|
  consChunk 288 0x7fffffffffffce3023fce4b0800000000000f5e27f14b2c57ffffffffffff8faffeae2dc <|
  consChunk 288 0x7ffffffffffff4ebcebd2f5f800000000000a42f0ca7ef1d7fffffffffff6b7fc0d69ea8 <|
  consChunk 288 0x7fffffffffff909876fd02c17fffffffffffca777bfd321c7fffffffffff5720dfb4a042 <|
  consChunk 288 0x8000000f22c2173d3d4339908000000340fc2e557ff029027ffffffffffffa81e103eb73 <|
  consChunk 288 0x80000002677370dd9dee55f480000002f6cb4786dcfdabbd80000007f70fa8d640e00514 <|
  consChunk 288 0x80000000323b62d91f8b382080000000b0724f6cbadcac0180000001840cf4ab3ad90d76 <|
  consChunk 288 0x800000002efa5f787b3db5048000000044604e971ecbef8d800000009bbbba93f6c5890d <|
  consChunk 288 0x800000000fb30dc45d85b416800000000fa76e6de967dff9800000001ae24675be9ec86b <|
  consChunk 288 0x80000000140a91c93daa75948000000000db1deb5c35b457800000001597ff017fbe81a6 <|
  consChunk 288 0x80000000065cdba88819e38a8000000007b3c800b198d59b8000000000f2e198bebf72b6 <|
  consChunk 288 0x80000000013c3980f97cbe708000000009e9d1d06d1e2e0980000000008185e5ba2053b2 <|
  consChunk 288 0x800000000000554e4ca1c9508000000000069c0c05744c9180000000032b249522f9cfeb <|
  0x8000000000159fe58534bd1180000000001b8b88cf42a8968000000000000009cd13a365

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4965` pass. -/
theorem node4965_first : firstCheck 4965 node4965 = true := by
  cega

/-- The fields `13` to `24` of the node `4965` pass. -/
theorem node4965_second : fieldsCheck 13 12 4965 node4965 = true := by
  cega

/-- The stored value of the node `4966`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4966 : ℕ :=
  consChunk 288 0x800000000009cc65ff4adc368000000000102e87fb9233eb7ffffffffff633de03c5f3d0 <|
  consChunk 288 0x80000000000442ab4fdfd8487ffffffffffa141de3ce9b3a7ffffffffff9b80f0be64901 <|
  consChunk 288 0x7ffffffffffd3cb11302129e8000000000017efe685c5e6c7ffffffffffcc11f8d2a69f3 <|
  consChunk 288 0x800000000000e6f265dcebcb7ffffffffffe5aa1e1c68d18800000000001f0aaa1fe9254 <|
  consChunk 288 0x7ffffffffffede11edbf5e817fffffffffff2480282b0e52800000000000f44f6c2278a1 <|
  consChunk 288 0x7fffffffffffcd2dedb70e6a800000000000f74cf5f5711e7ffffffffffffc3a4fd2dd37 <|
  consChunk 288 0x7ffffffffffff1de16808848800000000000a885c330e2297fffffffffff6b142bdaa789 <|
  consChunk 288 0x7fffffffffff8ded71ca61347fffffffffffcb3c4a3fb1d97fffffffffff56a3b334868e <|
  consChunk 288 0x800000117057ff675234cdcc80000003e690621d2f76ed657ffffffffffffa5ca9af1dde <|
  consChunk 288 0x80000002b9df98e7c6f9035980000003598d63e20e36345d80000008e6caa0cf19115136 <|
  consChunk 288 0x8000000037d28307c5afb16d80000000c8de45d5c1a723fe80000001b208e578a749693f <|
  consChunk 288 0x800000003562b53ec722688e800000004d9691e9270b340b80000000ae9f893af5e55b09 <|
  consChunk 288 0x80000000117c8e64bbb2ac778000000011ed15d746acac0a800000001c7ba77f7b2f7b85 <|
  consChunk 288 0x80000000165f9be76b97cd5b8000000000c0c1162f7f208380000000188aed466dcfd075 <|
  consChunk 288 0x80000000074d6cb5f81de6a48000000008823d883abc76f18000000001121ca6c434174b <|
  consChunk 288 0x80000000014ff3f9cfb15bb6800000000b05642e403af5628000000000702bc10c84fb5f <|
  consChunk 288 0x80000000000053f21a5d216a800000000006b410bba1b65180000000039f37bc4085f8d5 <|
  0x80000000001526209b74d03080000000001b0a98a1b809678000000000000009c139de00

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4966` pass. -/
theorem node4966_first : firstCheck 4966 node4966 = true := by
  cega

/-- The fields `13` to `24` of the node `4966` pass. -/
theorem node4966_second : fieldsCheck 13 12 4966 node4966 = true := by
  cega

/-- The stored value of the node `4967`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4967 : ℕ :=
  consChunk 288 0x800000000009daa2e29ed9c08000000000105cc6277c101f7ffffffffff5f8d6b801f0d8 <|
  consChunk 288 0x800000000004450e7f0e3a367ffffffffffa0419038ce4127ffffffffff9af954516755a <|
  consChunk 288 0x7ffffffffffd3a29cdabc8358000000000017e0d75dc85247ffffffffffcb5d546ded943 <|
  consChunk 288 0x800000000000e228ed0178837ffffffffffe5603ef215bae800000000001f5bc6a58d994 <|
  consChunk 288 0x7ffffffffffedadb869ebaa17fffffffffff24557ceea8f8800000000000f8b03f2c91cc <|
  consChunk 288 0x7fffffffffffcc70d88058bb800000000000f77d4aeee8587fffffffffffff611c1d7c67 <|
  consChunk 288 0x7fffffffffffeef77f414f71800000000000abf161ab8a1f7fffffffffff6b5c51106618 <|
  consChunk 288 0x7fffffffffff8bd6a7a0a5997fffffffffffcc3f0d7dba917fffffffffff56ffb1cd729a <|
  consChunk 288 0x80000013efe5f9e7705c7a2480000004aec60fa587e5e2387ffffffffffffa40b3e1c105 <|
  consChunk 288 0x8000000312427779e9dbce4080000003c0e311bacf69fc8c80000009e1011833b28a91c0 <|
  consChunk 288 0x800000003d79a54f1fa3459c80000000e3708a0ed3ededbe80000001e1770b7323bbbc06 <|
  consChunk 288 0x800000003c49a2a3bc38c327800000005769111ec7deb56f80000000c240f5cef0914a19 <|
  consChunk 288 0x800000001351b2175611b09c80000000146eb6cf5e17ded4800000001df710d8698bf5e9 <|
  consChunk 288 0x8000000018c41d9106a1ca9a8000000000a7f377ae2471cd800000001bb8186bcf790c91 <|
  consChunk 288 0x80000000085bf092ea28ad038000000009537010311ae2aa800000000133d257ffd3036d <|
  consChunk 288 0x800000000161fcca4eff2d2d800000000c25b90dba1eb27c8000000000620e620e11f3ec <|
  consChunk 288 0x800000000000528dceab88b1800000000006cbab3dcc62a680000000041ef3c78ec3d90d <|
  0x800000000014a3e7f82f24c080000000001a806e2d64f9ac8000000000000009b40dc4d8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4967` pass. -/
theorem node4967_first : firstCheck 4967 node4967 = true := by
  cega

/-- The fields `13` to `24` of the node `4967` pass. -/
theorem node4967_second : fieldsCheck 13 12 4967 node4967 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

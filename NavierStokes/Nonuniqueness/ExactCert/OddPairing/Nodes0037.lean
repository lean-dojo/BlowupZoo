/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0025
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `296` to `303` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `296` to `303`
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

* `node0296` to `node0303`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0296_first`, `_second` to `node0303_first`, `_second`: the two tests of a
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

/-- The stored value of the node `296`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0296 : ℕ :=
  consChunk 288 0x800000000000000ca83cbe93800000000000002ac17919537fffffffffffffc7abf316e7 <|
  consChunk 288 0x7ffffffffffffff2201be4e780000000000000105f43cbeb80000000000000080e0a42c6 <|
  consChunk 288 0x7ffffffffffffffb848f4f2a7fffffffffffffff3fe2402e8000000000000005121bcc60 <|
  consChunk 288 0x80000000000000037e979abe7ffffffffffffff87a2e0e0b8000000000000008ede0ac13 <|
  consChunk 288 0x800000000000000151a554347ffffffffffffffc4fa5c75d80000000000000029916a851 <|
  consChunk 288 0x8000000000000003efc188ad7ffffffffffffffbb5a2b7288000000000000001c3b5bda0 <|
  consChunk 288 0x80000000000000002d2f171c7ffffffffffffffa006a3a2a80000000000000037c4e38ca <|
  consChunk 288 0x7ffffffffffffffd9f14a8f0800000000000000020180a6a80000000000000031235b6f0 <|
  consChunk 288 0x800000000235b4574bc2222880000000040de372b93783dd7fffffffffffffff36484c75 <|
  consChunk 288 0x800000000095e9dd5fd9717d80000000004640260f72583280000000002bf2093df04c59 <|
  consChunk 288 0x8000000000009f8f4e0cd837800000000009e77ffe74dda4800000000055e8f000dba18c <|
  consChunk 288 0x80000000001b1df896182fe8800000000039f43a6eee12ff80000000001dfff18192a2f5 <|
  consChunk 288 0x800000000017f1944085b41a800000000003cf002eb6e6dc800000000009e59098d83539 <|
  consChunk 288 0x800000000008fe0791027e428000000000236afd7e6297138000000000031c3001d0171c <|
  consChunk 288 0x800000000017115640eac82c80000000000e1d2cff97f708800000000013e5cf6bf2fd48 <|
  consChunk 288 0x80000000000a1ce29b21be3880000000000627fc7013f2c68000000000056e4ca8801625 <|
  consChunk 288 0x80000000000000002301fc7980000000000b464d740c139a80000000000464581daac028 <|
  0x80000000000065da490339ca800000000000662b855faf0f8000000000000000028f29d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `296` pass. -/
theorem node0296_first : firstCheck 296 node0296 = true := by
  cega

/-- The fields `13` to `24` of the node `296` pass. -/
theorem node0296_second : fieldsCheck 13 12 296 node0296 = true := by
  cega

/-- The stored value of the node `297`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0297 : ℕ :=
  consChunk 288 0x800000000000000c54cfa9bb800000000000002a51a37ed77fffffffffffffc81a59a8bd <|
  consChunk 288 0x7ffffffffffffff2585208cb80000000000000104d8a48da80000000000000082f048c3d <|
  consChunk 288 0x7ffffffffffffffb5bc92e437fffffffffffffff57682c9b8000000000000004d2c802b4 <|
  consChunk 288 0x80000000000000035b0f4a6e7ffffffffffffff89e1ac9bf8000000000000008ea7acd3c <|
  consChunk 288 0x80000000000000018129e2a97ffffffffffffffc5c399c18800000000000000264efbd26 <|
  consChunk 288 0x8000000000000003ee672ccd7ffffffffffffffba1291e4c8000000000000001bf0ecabd <|
  consChunk 288 0x800000000000000036bd4e987ffffffffffffffa2383096e80000000000000037c41810e <|
  consChunk 288 0x7ffffffffffffffd70b9607a800000000000000032113de18000000000000002d4cc2e1b <|
  consChunk 288 0x8000000002332c1c092491f580000000040fb782b3d82c627fffffffffffffff2c1c3ce3 <|
  consChunk 288 0x800000000096c28ee499545780000000004835ffca97aca480000000002a58dcedb4e587 <|
  consChunk 288 0x80000000000097bf6059b7ff80000000000955b29df578748000000000544689c31a8557 <|
  consChunk 288 0x80000000001a40325953427b80000000003a46a6e19c5c6280000000001f66b912bf4f73 <|
  consChunk 288 0x800000000017dbcee6a64bcd800000000003d78289681cd880000000000953fc62b089c9 <|
  consChunk 288 0x8000000000094efa62e539bb800000000023c904fd8580e68000000000038dc23d38cbe6 <|
  consChunk 288 0x8000000000162f43e08c8ff880000000000dfd1151f6a7a0800000000013cfd8948e45eb <|
  consChunk 288 0x80000000000a846c9205f2b88000000000057f73e5bf53a7800000000005b7b5ab6c478a <|
  consChunk 288 0x800000000000000023153f2780000000000b742100e3b0c3800000000004dcb8d5f0f4b2 <|
  0x800000000000661c01b6b221800000000000666b6298b613800000000000000002923941

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `297` pass. -/
theorem node0297_first : firstCheck 297 node0297 = true := by
  cega

/-- The fields `13` to `24` of the node `297` pass. -/
theorem node0297_second : fieldsCheck 13 12 297 node0297 = true := by
  cega

/-- The stored value of the node `298`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0298 : ℕ :=
  consChunk 288 0x800000000000000c00fb93f28000000000000029dfaa5a427fffffffffffffc88bc7c527 <|
  consChunk 288 0x7ffffffffffffff2908c2fcb80000000000000103af8382c80000000000000084f43d191 <|
  consChunk 288 0x7ffffffffffffffb355fbcf87fffffffffffffff6e52c4e6800000000000000494aca203 <|
  consChunk 288 0x80000000000000033728a9a97ffffffffffffff8c362d3928000000000000008e4b27476 <|
  consChunk 288 0x8000000000000001af4633ff7ffffffffffffffc6949c08280000000000000023119b9f2 <|
  consChunk 288 0x8000000000000003eb78019d7ffffffffffffffb8e35e4f38000000000000001b9ad199f <|
  consChunk 288 0x8000000000000000402633087ffffffffffffffa47f79a7980000000000000037b85c052 <|
  consChunk 288 0x7ffffffffffffffd4493bbe680000000000000004340e941800000000000000297b445ad <|
  consChunk 288 0x8000000002309abd8154259b800000000411815b8b9247d37fffffffffffffff231620c1 <|
  consChunk 288 0x80000000009791d91c3fc5d180000000004a3412781546c4800000000028caa8663859f6 <|
  consChunk 288 0x80000000000091f9603ab5c9800000000008d1265c0dfee98000000000529fdc0e23d177 <|
  consChunk 288 0x8000000000195d3c10baba2680000000003a87a7bf78df84800000000020d0a426dfd907 <|
  consChunk 288 0x800000000017c6903b76834b800000000003ee14191f2bb3800000000008c4ef1ad2d5c8 <|
  consChunk 288 0x8000000000099e3fd3335ffe800000000024204508e7c166800000000004077add9e219d <|
  consChunk 288 0x8000000000154538f1b0361280000000000dddadcc0204af800000000013aec576dd8c2c <|
  consChunk 288 0x80000000000aefc2b711a0b2800000000004e1a3d4ed0822800000000006082b6e26cf16 <|
  consChunk 288 0x80000000000000002328dc4380000000000b9ccdf64357498000000000055bd02dd3a704 <|
  0x800000000000665d1bb1e7ea80000000000066aa9b42954c8000000000000000029544ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `298` pass. -/
theorem node0298_first : firstCheck 298 node0298 = true := by
  cega

/-- The fields `13` to `24` of the node `298` pass. -/
theorem node0298_second : fieldsCheck 13 12 298 node0298 = true := by
  cega

/-- The stored value of the node `299`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0299 : ℕ :=
  consChunk 288 0x800000000000000bad113cae80000000000000296bde23577fffffffffffffc8fff43b39 <|
  consChunk 288 0x7ffffffffffffff2c8f25495800000000000001027585dbc80000000000000086e847840 <|
  consChunk 288 0x7ffffffffffffffb113202717fffffffffffffff84acdf1a800000000000000457ab251c <|
  consChunk 288 0x800000000000000313010a807ffffffffffffff8e9dbe5c28000000000000008dcb019a5 <|
  consChunk 288 0x8000000000000001dbdca2127ffffffffffffffc76d2a1728000000000000001fdbcfc24 <|
  consChunk 288 0x8000000000000003e6f205697ffffffffffffffb7cd51dde8000000000000001b38bb02f <|
  consChunk 288 0x80000000000000004960cb267ffffffffffffffa6dbb231980000000000000037a184ed1 <|
  consChunk 288 0x7ffffffffffffffd1aabdb868000000000000000539e833380000000000000025b01768c <|
  consChunk 288 0x80000000022e0428d0262763800000000413463987d31a6c7fffffffffffffff1b34f8f4 <|
  consChunk 288 0x800000000098554d20b8877680000000004c383b02658c9c80000000002747c422a1bfd5 <|
  consChunk 288 0x8000000000008e3b8cbc2ffb80000000000859f8c828a93a800000000050f3e3516cf118 <|
  consChunk 288 0x800000000018764c0a98d8b380000000003ab81ff7bf593a8000000000223de7e9cfab0c <|
  consChunk 288 0x800000000017b1d12afb65ba80000000000412b4300a96ed800000000008390291951ea0 <|
  consChunk 288 0x800000000009eb62f23d851f8000000000247042b45e302880000000000488803a79650c <|
  consChunk 288 0x800000000014542a527ff7e180000000000dbf08d6ab73ba800000000013826537ce98d3 <|
  consChunk 288 0x80000000000b5e5a40f2570a8000000000044f1d1e9ebb788000000000065fafddef9b60 <|
  consChunk 288 0x8000000000000000233cd89c80000000000bbff40f63a920800000000005e0a4639ad66f <|
  0x800000000000669e10c58f5280000000000066e9a9278b8f800000000000000002984bfe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `299` pass. -/
theorem node0299_first : firstCheck 299 node0299 = true := by
  cega

/-- The fields `13` to `24` of the node `299` pass. -/
theorem node0299_second : fieldsCheck 13 12 299 node0299 = true := by
  cega

/-- The stored value of the node `300`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0300 : ℕ :=
  consChunk 288 0x800000000000000b598d90c98000000000000028f6be3b9b7fffffffffffffc97668b16b <|
  consChunk 288 0x7ffffffffffffff301c974bb80000000000000101254ed5280000000000000088c5d8b3d <|
  consChunk 288 0x7ffffffffffffffaef092c4f7fffffffffffffff9a89cc6480000000000000041b8ca5cc <|
  consChunk 288 0x8000000000000002eebe15af7ffffffffffffff9114dae578000000000000008d2ae9aeb <|
  consChunk 288 0x800000000000000206c65fc87ffffffffffffffc84cdfdfe8000000000000001cb0cd023 <|
  consChunk 288 0x8000000000000003e0ce492c7ffffffffffffffb6d19870c8000000000000001aca41b5a <|
  consChunk 288 0x800000000000000052656cf27ffffffffffffffa94c73b9f800000000000000377f39213 <|
  consChunk 288 0x7ffffffffffffffcf303d76180000000000000006323de8280000000000000021ec0bc02 <|
  consChunk 288 0x80000000022b6c3c5425a6fd8000000004150b6587eba1657fffffffffffffff14755e0a <|
  consChunk 288 0x8000000000990a5e816f16de80000000004e401d0abc5183800000000025d04ed2126aa8 <|
  consChunk 288 0x8000000000008c86391e72e5800000000007f05edb166dbf80000000004f41a1634862d4 <|
  consChunk 288 0x8000000000178c94684da1ea80000000003ad90891572b03800000000023aed5f20c46f7 <|
  consChunk 288 0x8000000000179d8af708f77880000000000445424e99ed41800000000007b0cb5d5db2d0 <|
  consChunk 288 0x80000000000a35efa6fa733e800000000024b88349d6cd828000000000050fe775fa53a6 <|
  consChunk 288 0x8000000000135d18cc39bb6c80000000000da127e0a0f9fe8000000000134a962ee96018 <|
  consChunk 288 0x80000000000bcfa201b917a3800000000003c862f242517b800000000006be3e7f66e060 <|
  consChunk 288 0x80000000000000002351391a80000000000bdd3ca296bcfa8000000000066a372e2082e6 <|
  0x80000000000066df5c8b3d2b800000000000672907da9d5b8000000000000000029b4f20

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `300` pass. -/
theorem node0300_first : firstCheck 300 node0300 = true := by
  cega

/-- The fields `13` to `24` of the node `300` pass. -/
theorem node0300_second : fieldsCheck 13 12 300 node0300 = true := by
  cega

/-- The stored value of the node `301`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0301 : ℕ :=
  consChunk 288 0x800000000000000b070035dc800000000000002880de1c437fffffffffffffc9ee9b7335 <|
  consChunk 288 0x7ffffffffffffff33b624858800000000000000ffb8ac5598000000000000008a8567f51 <|
  consChunk 288 0x7ffffffffffffffacea588a57fffffffffffffffb00047e68000000000000003e0106957 <|
  consChunk 288 0x8000000000000002ca8890207ffffffffffffff9397a5a4c8000000000000008c6f0465c <|
  consChunk 288 0x80000000000000022fd9af757ffffffffffffffc93341bf7800000000000000199405751 <|
  consChunk 288 0x8000000000000003d904c4b97ffffffffffffffb5f1836618000000000000001a4effff9 <|
  consChunk 288 0x80000000000000005b2cab097ffffffffffffffabd17a08e80000000000000037510705b <|
  consChunk 288 0x7ffffffffffffffccd9a2d8e800000000000000071cbe2ff8000000000000001e2fbedaf <|
  consChunk 288 0x800000000228d5f1a9ebf629800000000416d50aabc1206e7fffffffffffffff0ed2930c <|
  consChunk 288 0x800000000099aeeabc204ff68000000000504999e57d9e02800000000024642b559211a7 <|
  consChunk 288 0x8000000000008cdae827c4f480000000000794a2230cea6180000000004d886dcd1f9184 <|
  consChunk 288 0x800000000016a12603bcb82680000000003aeb30641d9c2080000000002523a113efadc1 <|
  consChunk 288 0x80000000001789b71cd98f8780000000000485856e109d1f8000000000072ccca30d12bd <|
  consChunk 288 0x80000000000a7d782cd81972800000000024f899e6eee6878000000000059cbf903023f0 <|
  consChunk 288 0x800000000012611d56b2ccd280000000000d840ff6dc6d44800000000013075619741531 <|
  consChunk 288 0x80000000000c43008fa43a418000000000034debbcf7da1680000000000723cb013ed6ae <|
  consChunk 288 0x8000000000000000236602c080000000000bf457b19ca79f800000000006f785351d6bf3 <|
  0x80000000000067215f5e8cbc800000000000676917b0d13a8000000000000000029e4e00

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `301` pass. -/
theorem node0301_first : firstCheck 301 node0301 = true := by
  cega

/-- The fields `13` to `24` of the node `301` pass. -/
theorem node0301_second : fieldsCheck 13 12 301 node0301 = true := by
  cega

/-- The stored value of the node `302`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0302 : ℕ :=
  consChunk 288 0x800000000000000ab5edf3b680000000000000280ac6162b7fffffffffffffca680d83fe <|
  consChunk 288 0x7ffffffffffffff376055a79800000000000000fe29fa6a98000000000000008c2006ed8 <|
  consChunk 288 0x7ffffffffffffffaafcd5bef7fffffffffffffffc524a94f8000000000000003a4fc929e <|
  consChunk 288 0x8000000000000002a686701e7ffffffffffffff96228498b8000000000000008b9b25e24 <|
  consChunk 288 0x800000000000000256f0ef937ffffffffffffffca1fd4b168000000000000001688a7e1d <|
  consChunk 288 0x8000000000000003cf909acb7ffffffffffffffb52e39a0080000000000000019c6ac1d4 <|
  consChunk 288 0x800000000000000063ae3e647ffffffffffffffae6a55ea8800000000000000371681f2a <|
  consChunk 288 0x7ffffffffffffffcaa6ca62280000000000000007f9136c08000000000000001a7bdaabd <|
  consChunk 288 0x80000000022642bd09863e9d800000000418a54c7c173ef17fffffffffffffff0a47a5ec <|
  consChunk 288 0x80000000009a41aa03ccf502800000000052533c43427e0c800000000023030fb07c2211 <|
  consChunk 288 0x8000000000008f3ab27e430580000000000747161d2fb97e80000000004bc8319e8917ad <|
  consChunk 288 0x800000000015b4dd1e2caad580000000003aef08646b68d08000000000269c27addc3fe8 <|
  consChunk 288 0x800000000017764f250f45e2800000000004d337a85eb95c800000000006ad701598b0c2 <|
  consChunk 288 0x80000000000ac19a4d3dfe79800000000025303316401c408000000000062e1dc07135b5 <|
  consChunk 288 0x800000000011617091c5e07080000000000d67c65ac08bf0800000000012b8ce84fa2cdd <|
  consChunk 288 0x80000000000cb7d2359ac736800000000002e02031eb974e800000000007903f2d68e8c9 <|
  consChunk 288 0x8000000000000000237b3aa880000000000c04f97ccd32468000000000078785425f9ff7 <|
  0x80000000000067644f12497a80000000000067aa0e765524800000000000000002a14887

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `302` pass. -/
theorem node0302_first : firstCheck 302 node0302 = true := by
  cega

/-- The fields `13` to `24` of the node `302` pass. -/
theorem node0302_second : fieldsCheck 13 12 302 node0302 = true := by
  cega

/-- The stored value of the node `303`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0303 : ℕ :=
  consChunk 288 0x800000000000000a66b5649c800000000000002794d669337fffffffffffffcae26672ec <|
  consChunk 288 0x7ffffffffffffff3b1e0d129800000000000000fc7569a278000000000000008d90d5625 <|
  consChunk 288 0x7ffffffffffffffa925a5d8d7fffffffffffffffda039c9e80000000000000036a2d5d10 <|
  consChunk 288 0x800000000000000282d588447ffffffffffffff98b2ad45c8000000000000008ab21c959 <|
  consChunk 288 0x80000000000000027bf0f8dd7ffffffffffffffcb123624280000000000000013912bcf1 <|
  consChunk 288 0x8000000000000003c473e04a7ffffffffffffffb4886e1c380000000000000019312e646 <|
  consChunk 288 0x80000000000000006be029cb7ffffffffffffffb116277b980000000000000036cf5e7c4 <|
  consChunk 288 0x7ffffffffffffffc897b0ae580000000000000008c6d230280000000000000016d14f98a <|
  consChunk 288 0x800000000223b24500a3307480000000041a7bd116a60a107fffffffffffffff06d05fcc <|
  consChunk 288 0x80000000009ac2706fecb6168000000000545c8034c3372e800000000021aca0cb0ebb4a <|
  consChunk 288 0x80000000000093a46fa9c9338000000000070808e421100d80000000004a0182262da67b <|
  consChunk 288 0x800000000014c85b9f74a32980000000003ae487fb1bb5d180000000002817cfff997677 <|
  consChunk 288 0x800000000017634c697678c18000000000052e13116cc30680000000000633039d3dfb48 <|
  consChunk 288 0x80000000000b02031e2cca198000000000255f1bd1b778c0800000000006c3280f5740f2 <|
  consChunk 288 0x8000000000105f6b89ccf59280000000000d4c50f53856a18000000000125f5a940ca88d <|
  consChunk 288 0x80000000000d2d6781e1a67a8000000000027f58aecf03e78000000000080378c3f55823 <|
  consChunk 288 0x80000000000000002390e60280000000000c0ed96c05839f8000000000081927db90336f <|
  0x80000000000067a81fc74dbc80000000000067ebe04549f8800000000000000002a43ea3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `303` pass. -/
theorem node0303_first : firstCheck 303 node0303 = true := by
  cega

/-- The fields `13` to `24` of the node `303` pass. -/
theorem node0303_second : fieldsCheck 13 12 303 node0303 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0143
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1240` to `1247` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1240` to `1247`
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

* `node1240` to `node1247`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1240_first`, `_second` to `node1247_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1240`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1240 : ℕ :=
  consChunk 288 0x800000000000000f6b4d78d68000000000000054d482b3697fffffffffffffb471d47971 <|
  consChunk 288 0x800000000000000c8d8b397e7fffffffffffffeedb2b57a57fffffffffffffe85c13fc62 <|
  consChunk 288 0x7ffffffffffffff8bec3f5088000000000000006c93ba0377ffffffffffffff62655557a <|
  consChunk 288 0x800000000000000374f6a6bb7ffffffffffffffc525866678000000000000006f06570e2 <|
  consChunk 288 0x7ffffffffffffffd2eb3f6d47ffffffffffffffd5027e66480000000000000036b8c98df <|
  consChunk 288 0x7fffffffffffffff29febf69800000000000000329dad4ba7ffffffffffffffffe789b83 <|
  consChunk 288 0x7fffffffffffffff98ad03f58000000000000001e470fd9d7ffffffffffffffe5cabe90c <|
  consChunk 288 0x7ffffffffffffffe980175657fffffffffffffff928a90597ffffffffffffffdfe322fff <|
  consChunk 288 0x80000000000000009dd590de80000000000000008ff98d527ffffffffffffffff2828590 <|
  consChunk 288 0x800000000000000057bc397780000000000000006c69ed2380000000000000008fac2d62 <|
  consChunk 288 0x800000000000000006b2a68c80000000000000003751650f800000000000000049a11ff5 <|
  consChunk 288 0x8000000000000000154772308000000000000000212afdc680000000000000002c6b91d6 <|
  consChunk 288 0x8000000000000000005b8f2b80000000000000000f108e47800000000000000007ea9dfe <|
  consChunk 288 0x8000000000000000047a49ee80000000000000000193ee7880000000000000000b554f3e <|
  consChunk 288 0x800000000000000005811bc68000000000000000007cddd88000000000000000055b6e58 <|
  consChunk 288 0x80000000000000000146f670800000000000000002974a198000000000000000013339b0 <|
  consChunk 288 0x8000000000000008c74ad127800000000000000000d9d242800000000000000001344cda <|
  0x800000000000005c1a518a468000000000000eecc04108008000000000000001a7ad6c97

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1240` pass. -/
theorem node1240_first : firstCheck 1240 node1240 = true := by
  cega

/-- The fields `13` to `24` of the node `1240` pass. -/
theorem node1240_second : fieldsCheck 13 12 1240 node1240 = true := by
  cega

/-- The stored value of the node `1241`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1241 : ℕ :=
  consChunk 288 0x800000000000000f2448d218800000000000005353b07c7f7fffffffffffffb5c8c3f824 <|
  consChunk 288 0x800000000000000c53d4c8327fffffffffffffef29c6c57f7fffffffffffffe8c813d7b6 <|
  consChunk 288 0x7ffffffffffffff8e05c51df8000000000000006aa44f1077ffffffffffffff653cc9c8a <|
  consChunk 288 0x800000000000000364f5fd307ffffffffffffffc6384ca018000000000000006d04139a9 <|
  consChunk 288 0x7ffffffffffffffd3bd3f9ad7ffffffffffffffd5c4aead380000000000000035b8c4d84 <|
  consChunk 288 0x7fffffffffffffff2e1c2cb780000000000000031b4a1c237ffffffffffffffffeb20fe3 <|
  consChunk 288 0x7fffffffffffffff9a513f5e8000000000000001db9ea5c17ffffffffffffffe6410c65c <|
  consChunk 288 0x7ffffffffffffffe9e6c72467fffffffffffffff944f9fde7ffffffffffffffe07743773 <|
  consChunk 288 0x80000000000000008ef50cf880000000000000007bf2931a7ffffffffffffffff2e0dd02 <|
  consChunk 288 0x8000000000000000562a5f3c8000000000000000688f2c8b800000000000000082531bdc <|
  consChunk 288 0x8000000000000000074c6c7980000000000000003a90fa0280000000000000004cd3aafc <|
  consChunk 288 0x8000000000000000198bf6a38000000000000000258dd569800000000000000031fdfd3c <|
  consChunk 288 0x8000000000000000002cccd7800000000000000011b91cd180000000000000000956cb79 <|
  consChunk 288 0x80000000000000000454772b800000000000000002628be580000000000000000dabbde9 <|
  consChunk 288 0x80000000000000000693eff4800000000000000000394e93800000000000000006f27c7a <|
  consChunk 288 0x800000000000000001f423c380000000000000000234a5a8800000000000000001d88d71 <|
  consChunk 288 0x80000000000000089f98faa6800000000000000001554c0c800000000000000000d54eed <|
  0x800000000000006ad890e5d58000000000000ec8c12522488000000000000001a7aca9f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1241` pass. -/
theorem node1241_first : firstCheck 1241 node1241 = true := by
  cega

/-- The fields `13` to `24` of the node `1241` pass. -/
theorem node1241_second : fieldsCheck 13 12 1241 node1241 = true := by
  cega

/-- The stored value of the node `1242`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1242 : ℕ :=
  consChunk 288 0x800000000000000edfe71b008000000000000051db91e5a27fffffffffffffb717c64948 <|
  consChunk 288 0x800000000000000c1c3186287fffffffffffffef75ce85897fffffffffffffe930e51675 <|
  consChunk 288 0x7ffffffffffffff900806f7780000000000000068c30d5347ffffffffffffff67f7f92f3 <|
  consChunk 288 0x800000000000000355a3f1ad7ffffffffffffffc73cc0b138000000000000006b176ab7d <|
  consChunk 288 0x7ffffffffffffffd484b74757ffffffffffffffd6835dd6f80000000000000034c5c5b85 <|
  consChunk 288 0x7fffffffffffffff31d2a46b80000000000000030d4082137ffffffffffffffffeb70306 <|
  consChunk 288 0x7fffffffffffffff9c1b4c978000000000000001d33e4c297ffffffffffffffe6b5518a9 <|
  consChunk 288 0x7ffffffffffffffea4a756227fffffffffffffff9636fb4d7ffffffffffffffe105d509a <|
  consChunk 288 0x80000000000000006a74500880000000000000005846ea477ffffffffffffffff31a6089 <|
  consChunk 288 0x8000000000000000444e0b9d800000000000000051b48be4800000000000000060ffdd8e <|
  consChunk 288 0x80000000000000000629383e8000000000000000310fa71b80000000000000003f83894d <|
  consChunk 288 0x800000000000000016e8428b8000000000000000207eb1cc80000000000000002afc5ca3 <|
  consChunk 288 0x8000000000000000000ad53180000000000000000fb9aa7a80000000000000000840a440 <|
  consChunk 288 0x8000000000000000036767df80000000000000000257d93d80000000000000000c4f7567 <|
  consChunk 288 0x800000000000000005ef3f0d8000000000000000000940ad8000000000000000066f80f2 <|
  consChunk 288 0x800000000000000001f1970e800000000000000001923a28800000000000000001d42bfd <|
  consChunk 288 0x800000000000000878ad7c638000000000000000015376488000000000000000007ccf2d <|
  0x800000000000006964c0a95a8000000000000ea5334406cc8000000000000001a7ab553e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1242` pass. -/
theorem node1242_first : firstCheck 1242 node1242 = true := by
  cega

/-- The fields `13` to `24` of the node `1242` pass. -/
theorem node1242_second : fieldsCheck 13 12 1242 node1242 = true := by
  cega

/-- The stored value of the node `1243`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1243 : ℕ :=
  consChunk 288 0x800000000000000e9e16326880000000000000506bfb45b17fffffffffffffb85f0e5de5 <|
  consChunk 288 0x800000000000000be6960b987fffffffffffffefbf5317fb7fffffffffffffe99697ef99 <|
  consChunk 288 0x7ffffffffffffff91f39554c80000000000000066efc4a1e7ffffffffffffff6a97a17e9 <|
  consChunk 288 0x800000000000000346faf1307ffffffffffffffc8332f641800000000000000693fd0a7e <|
  consChunk 288 0x7ffffffffffffffd541d6d7f7ffffffffffffffd73ea086c80000000000000033df747d2 <|
  consChunk 288 0x7fffffffffffffff352541318000000000000002ffb9f6af7ffffffffffffffffe89e64f <|
  consChunk 288 0x7fffffffffffffff9e0918aa8000000000000001cb4e35647ffffffffffffffe727990ca <|
  consChunk 288 0x7ffffffffffffffeaab280877fffffffffffffff983fa0167ffffffffffffffe18f03198 <|
  consChunk 288 0x80000000000000004ea48fbc800000000000000041e96d1b7ffffffffffffffff32fdc2c <|
  consChunk 288 0x800000000000000030cbffd580000000000000003ae12d66800000000000000046ea832e <|
  consChunk 288 0x8000000000000000043ba4a980000000000000002298b7f780000000000000002ce6aad8 <|
  consChunk 288 0x80000000000000000faddb7380000000000000001616c07e80000000000000001d46d8c6 <|
  consChunk 288 0x8000000000000000001144b180000000000000000aac303e80000000000000000588b259 <|
  consChunk 288 0x8000000000000000026fc84f8000000000000000017bf84b800000000000000008721673 <|
  consChunk 288 0x80000000000000000423abe380000000000000000013de8480000000000000000439b514 <|
  consChunk 288 0x8000000000000000014292c88000000000000000012fcc68800000000000000001279bc7 <|
  consChunk 288 0x8000000000000008528405e8800000000000000000d6fb4480000000000000000072b712 <|
  0x800000000000005cf52d739b8000000000000e821ba289628000000000000001a7a8a960

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1243` pass. -/
theorem node1243_first : firstCheck 1243 node1243 = true := by
  cega

/-- The fields `13` to `24` of the node `1243` pass. -/
theorem node1243_second : fieldsCheck 13 12 1243 node1243 = true := by
  cega

/-- The stored value of the node `1244`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1244 : ℕ :=
  consChunk 288 0x800000000000000e5e81a7cf800000000000004f047dac217fffffffffffffb99f0d821b <|
  consChunk 288 0x800000000000000bb2c257267ffffffffffffff0069c8a6f7fffffffffffffe9f97867db <|
  consChunk 288 0x7ffffffffffffff93cbbefae80000000000000065293811a7ffffffffffffff6d1f69a20 <|
  consChunk 288 0x800000000000000338e2052e7ffffffffffffffc91dde6b3800000000000000677a515e7 <|
  consChunk 288 0x7ffffffffffffffd5f63fb647ffffffffffffffd7f678b478000000000000003303d0c64 <|
  consChunk 288 0x7fffffffffffffff3828311d8000000000000002f2a5f3667ffffffffffffffffe37960a <|
  consChunk 288 0x7fffffffffffffffa00f6be18000000000000001c3bcde9c7ffffffffffffffe797dd0c4 <|
  consChunk 288 0x7ffffffffffffffeb092438d7fffffffffffffff9a5f3fe47ffffffffffffffe21380379 <|
  consChunk 288 0x800000000000000053066c5f80000000000000004b39ec7d7ffffffffffffffff329d7e6 <|
  consChunk 288 0x80000000000000002bd192198000000000000000374497a38000000000000000499efc95 <|
  consChunk 288 0x8000000000000000031c453580000000000000001b2e4ffe800000000000000024a976c6 <|
  consChunk 288 0x800000000000000009faceab80000000000000000ee5884a8000000000000000144dcd78 <|
  consChunk 288 0x8000000000000000003acebf800000000000000006b827008000000000000000036aab49 <|
  consChunk 288 0x80000000000000000237b1f0800000000000000000833283800000000000000005593094 <|
  consChunk 288 0x800000000000000002b7a7ae80000000000000000050619e800000000000000002209511 <|
  consChunk 288 0x80000000000000000078123c8000000000000000015c63dd8000000000000000005f420e <|
  consChunk 288 0x80000000000000082d18616c800000000000000000475bfe800000000000000000c1231c <|
  0x800000000000005ee9856c138000000000000e5f649f52dc8000000000000001a7a6ec63

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1244` pass. -/
theorem node1244_first : firstCheck 1244 node1244 = true := by
  cega

/-- The fields `13` to `24` of the node `1244` pass. -/
theorem node1244_second : fieldsCheck 13 12 1244 node1244 = true := by
  cega

/-- The stored value of the node `1245`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1245 : ℕ :=
  consChunk 288 0x800000000000000e20a3d840800000000000004da477449f7fffffffffffffbad862a6be <|
  consChunk 288 0x800000000000000b804f1dc07ffffffffffffff04c1c41907fffffffffffffea59ff7457 <|
  consChunk 288 0x7ffffffffffffff9595dc2c3800000000000000636d5e8547ffffffffffffff6f9523834 <|
  consChunk 288 0x80000000000000032b31fe9e7ffffffffffffffca008b79e80000000000000065c22c689 <|
  consChunk 288 0x7ffffffffffffffd6a4a6cb57ffffffffffffffd8aada78b800000000000000322f9c741 <|
  consChunk 288 0x7fffffffffffffff3afc57758000000000000002e5eab8c57ffffffffffffffffdd48310 <|
  consChunk 288 0x7fffffffffffffffa21c606b8000000000000001bc6cef247ffffffffffffffe8060b67f <|
  consChunk 288 0x7ffffffffffffffeb64df5667fffffffffffffff9c84a8647ffffffffffffffe2946358b <|
  consChunk 288 0x80000000000000007482f20880000000000000006cfd85277ffffffffffffffff31698f5 <|
  consChunk 288 0x800000000000000039cf236180000000000000004a35b9b38000000000000000675880e3 <|
  consChunk 288 0x800000000000000003b7ed1b8000000000000000212c2cde80000000000000002dddbe30 <|
  consChunk 288 0x80000000000000000a930983800000000000000010eedcdc8000000000000000178cc9c5 <|
  consChunk 288 0x800000000000000000656d378000000000000000072afd14800000000000000003a9d2f1 <|
  consChunk 288 0x800000000000000002f10ed38000000000000000003a622d8000000000000000059a650d <|
  consChunk 288 0x800000000000000002dc12ee8000000000000000008d47a0800000000000000001e07b8b <|
  consChunk 288 0x80000000000000000039534a800000000000000001f51a788000000000000000001f94bc <|
  consChunk 288 0x8000000000000008086673278000000000000000001a649380000000000000000128e105 <|
  0x8000000000000060d7788e498000000000000e3d06f600ba8000000000000001a7a6cff6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1245` pass. -/
theorem node1245_first : firstCheck 1245 node1245 = true := by
  cega

/-- The fields `13` to `24` of the node `1245` pass. -/
theorem node1245_second : fieldsCheck 13 12 1245 node1245 = true := by
  cega

/-- The stored value of the node `1246`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1246 : ℕ :=
  consChunk 288 0x800000000000000de3e17429800000000000004c4b2ea62d7fffffffffffffbc0bbfdab9 <|
  consChunk 288 0x800000000000000b4ec364ea7ffffffffffffff09055ffbb7fffffffffffffeab8ba9935 <|
  consChunk 288 0x7ffffffffffffff97582bfab80000000000000061b9ce39e7ffffffffffffff71ff98716 <|
  consChunk 288 0x80000000000000031dbda02e7ffffffffffffffcadf9c5708000000000000006411d25d5 <|
  consChunk 288 0x7ffffffffffffffd7503d3987ffffffffffffffd95bb3a19800000000000000315f0a089 <|
  consChunk 288 0x7fffffffffffffff3dc83cee8000000000000002d96a81e37ffffffffffffffffd7844ba <|
  consChunk 288 0x7fffffffffffffffa41b42b88000000000000001b53ba4707ffffffffffffffe8720cd73 <|
  consChunk 288 0x7ffffffffffffffebbee61277fffffffffffffff9e9b9dce7ffffffffffffffe312ef9c1 <|
  consChunk 288 0x800000000000000097c7ada480000000000000008c03c8497ffffffffffffffff306f03e <|
  consChunk 288 0x80000000000000004fa58c8f80000000000000006453e025800000000000000088303515 <|
  consChunk 288 0x8000000000000000058d4a4b80000000000000002fee054980000000000000004116eac8 <|
  consChunk 288 0x800000000000000010f54b0e80000000000000001aa9ce7a8000000000000000245df6f5 <|
  consChunk 288 0x8000000000000000006e2ab780000000000000000bb8c5458000000000000000061ab279 <|
  consChunk 288 0x800000000000000004092fe5800000000000000000de5b1c800000000000000008fb89fb <|
  consChunk 288 0x8000000000000000047114ac80000000000000000098ca3e800000000000000003b33ceb <|
  consChunk 288 0x800000000000000000ba61a68000000000000000027f758d8000000000000000009d96be <|
  consChunk 288 0x8000000000000007e46a38a880000000000000000073bc768000000000000000015487b8 <|
  0x8000000000000060cffe6deb8000000000000e1b04cf87ed8000000000000001a7a7f1bf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1246` pass. -/
theorem node1246_first : firstCheck 1246 node1246 = true := by
  cega

/-- The fields `13` to `24` of the node `1246` pass. -/
theorem node1246_second : fieldsCheck 13 12 1246 node1246 = true := by
  cega

/-- The stored value of the node `1247`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1247 : ℕ :=
  consChunk 288 0x800000000000000da7a965e3800000000000004af7f304977fffffffffffffbd39cbbfa6 <|
  consChunk 288 0x800000000000000b1dada62c7ffffffffffffff0d3c532927fffffffffffffeb162f62fe <|
  consChunk 288 0x7ffffffffffffff991883a68800000000000000600c3b7527ffffffffffffff746523531 <|
  consChunk 288 0x8000000000000003105afe8b7ffffffffffffffcbbf2dc1680000000000000062640c42c <|
  consChunk 288 0x7ffffffffffffffd7fc00b7f7ffffffffffffffda08f45f2800000000000000308e883f0 <|
  consChunk 288 0x7fffffffffffffff40afdaf08000000000000002cd098a987ffffffffffffffffd388af5 <|
  consChunk 288 0x7fffffffffffffffa5f902e78000000000000001ae084da37ffffffffffffffe8dbcce2c <|
  consChunk 288 0x7ffffffffffffffec17bef517fffffffffffffffa0914f247ffffffffffffffe39052ece <|
  consChunk 288 0x80000000000000009fafc68180000000000000008f11ee9b7ffffffffffffffff30a89dd <|
  consChunk 288 0x80000000000000005b8fe4ec8000000000000000701a7e4080000000000000009163fa77 <|
  consChunk 288 0x80000000000000000717ae6080000000000000003b78684180000000000000004e7e45d5 <|
  consChunk 288 0x800000000000000017d10b6b8000000000000000242ccb558000000000000000302b6c69 <|
  consChunk 288 0x8000000000000000004db7f1800000000000000010aee77a800000000000000008c16942 <|
  consChunk 288 0x8000000000000000049d01a1800000000000000001e957cf80000000000000000ca9e9ea <|
  consChunk 288 0x80000000000000000623beb480000000000000000069797d8000000000000000061d0d88 <|
  consChunk 288 0x8000000000000000019165f58000000000000000028b3bbe800000000000000001728bfb <|
  consChunk 288 0x8000000000000007c11fc83280000000000000000108a0a68000000000000000011edadd <|
  0x800000000000006494a8d5b88000000000000df95a4f34688000000000000001a7aaa308

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1247` pass. -/
theorem node1247_first : firstCheck 1247 node1247 = true := by
  cega

/-- The fields `13` to `24` of the node `1247` pass. -/
theorem node1247_second : fieldsCheck 13 12 1247 node1247 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

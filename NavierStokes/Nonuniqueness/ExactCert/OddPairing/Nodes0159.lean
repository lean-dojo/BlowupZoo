/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0147
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1272` to `1279` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1272` to `1279`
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

* `node1272` to `node1279`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1272_first`, `_second` to `node1279_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1272`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1272 : ℕ :=
  consChunk 288 0x8000000000000008de3bb1068000000000000030ba078fb57fffffffffffffd49983ea54 <|
  consChunk 288 0x80000000000000073834106f7ffffffffffffff624c5d85b7ffffffffffffff269961fe9 <|
  consChunk 288 0x7ffffffffffffffbd31e63898000000000000003e67469857ffffffffffffffa557058b1 <|
  consChunk 288 0x8000000000000001fd4220f77ffffffffffffffde18277818000000000000003fe1dffe8 <|
  consChunk 288 0x7ffffffffffffffe60868cc57ffffffffffffffe7515b39d8000000000000001f82fa1f8 <|
  consChunk 288 0x7fffffffffffffff843017858000000000000001d1b6fa927ffffffffffffffffe8791f8 <|
  consChunk 288 0x7fffffffffffffffc52ddfda8000000000000001170da1057fffffffffffffff0f453f0b <|
  consChunk 288 0x7fffffffffffffff311217567fffffffffffffffc1ab94757ffffffffffffffed8838f79 <|
  consChunk 288 0x8000000000000000796cca278000000000000000710d06927ffffffffffffffff7d3f080 <|
  consChunk 288 0x80000000000000003cba47f180000000000000004dd5a02480000000000000006be441f5 <|
  consChunk 288 0x800000000000000003e6ad808000000000000000230420068000000000000000306d1344 <|
  consChunk 288 0x80000000000000000b5437fd80000000000000001222ff3e8000000000000000193ba856 <|
  consChunk 288 0x80000000000000000066d962800000000000000007ac68d5800000000000000003f7a261 <|
  consChunk 288 0x8000000000000000030f02de8000000000000000004d7e34800000000000000005f3b8b2 <|
  consChunk 288 0x800000000000000002ffa5388000000000000000008f3aae80000000000000000212884e <|
  consChunk 288 0x8000000000000000004844b9800000000000000001ff3d468000000000000000002a38d9 <|
  consChunk 288 0x80000000000000050a7df2ce80000000000000000022808e80000000000000000129efbc <|
  0x8000000000000002822c97038000000000000b22d9bdbfea8000000000000000126dc61d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1272` pass. -/
theorem node1272_first : firstCheck 1272 node1272 = true := by
  cega

/-- The fields `13` to `24` of the node `1272` pass. -/
theorem node1272_second : fieldsCheck 13 12 1272 node1272 = true := by
  cega

/-- The stored value of the node `1273`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1273 : ℕ :=
  consChunk 288 0x8000000000000008ba4fd074800000000000002feb91dc747fffffffffffffd55152115c <|
  consChunk 288 0x80000000000000071ae999767ffffffffffffff64d4034247ffffffffffffff2a1e825c0 <|
  consChunk 288 0x7ffffffffffffffbe3a670468000000000000003d64519607ffffffffffffffa6c41df14 <|
  consChunk 288 0x8000000000000001f556818e7ffffffffffffffde99ebd8a8000000000000003ee365f71 <|
  consChunk 288 0x7ffffffffffffffe66c5d6ea7ffffffffffffffe7bb8723f8000000000000001f09320c4 <|
  consChunk 288 0x7fffffffffffffff85bb8dea8000000000000001ca50259d7ffffffffffffffffe3c7d27 <|
  consChunk 288 0x7fffffffffffffffc6718e4a800000000000000112ddaf237fffffffffffffff135321a8 <|
  consChunk 288 0x7fffffffffffffff3469273b7fffffffffffffffc2fed7667ffffffffffffffedd3152d5 <|
  consChunk 288 0x80000000000000009b23d10880000000000000008e561b587ffffffffffffffff7bb2848 <|
  consChunk 288 0x8000000000000000535953ff80000000000000006826e83880000000000000008c168f55 <|
  consChunk 288 0x800000000000000005e785818000000000000000330ac5e5800000000000000044d152b6 <|
  consChunk 288 0x80000000000000001294f7e980000000000000001d2158328000000000000000276bb50a <|
  consChunk 288 0x800000000000000000681a4f80000000000000000cee83b1800000000000000006c86756 <|
  consChunk 288 0x800000000000000004330c938000000000000000011cbc77800000000000000009ceb3e0 <|
  consChunk 288 0x800000000000000004cdcfa18000000000000000008f896f80000000000000000443d7f1 <|
  consChunk 288 0x800000000000000000ec102280000000000000000283c6c5800000000000000000cba66e <|
  consChunk 288 0x8000000000000004f4eafaff80000000000000000092ceaa800000000000000001474613 <|
  0x80000000000000027c65a3f98000000000000b09b8a1c30e8000000000000000124440ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1273` pass. -/
theorem node1273_first : firstCheck 1273 node1273 = true := by
  cega

/-- The fields `13` to `24` of the node `1273` pass. -/
theorem node1273_second : fieldsCheck 13 12 1273 node1273 = true := by
  cega

/-- The stored value of the node `1274`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1274 : ℕ :=
  consChunk 288 0x8000000000000008966c1d1a800000000000002f2041635f7fffffffffffffd6065f870b <|
  consChunk 288 0x8000000000000006fda9e0777ffffffffffffff67582bad57ffffffffffffff2d9c0eae5 <|
  consChunk 288 0x7ffffffffffffffbf44b8bbb8000000000000003c63a4df37ffffffffffffffa83184639 <|
  consChunk 288 0x8000000000000001ed604ceb7ffffffffffffffdf1e14ea08000000000000003de3d2f6c <|
  consChunk 288 0x7ffffffffffffffe6d1f47047ffffffffffffffe82394e288000000000000001e8dae0c1 <|
  consChunk 288 0x7fffffffffffffff876926a68000000000000001c2edd90b7ffffffffffffffffe0cb438 <|
  consChunk 288 0x7fffffffffffffffc79891a180000000000000010e9beafb7fffffffffffffff174b7b11 <|
  consChunk 288 0x7fffffffffffffff37b99e5a7fffffffffffffffc43537557ffffffffffffffee1dd8b09 <|
  consChunk 288 0x80000000000000009b4a516e80000000000000008b78d00e7ffffffffffffffff7b58187 <|
  consChunk 288 0x80000000000000005b9e819480000000000000006ec6a00880000000000000008f30ce88 <|
  consChunk 288 0x800000000000000007262aef80000000000000003c630f3880000000000000004ec6fb03 <|
  consChunk 288 0x8000000000000000186259fd8000000000000000255e3f1a8000000000000000311ee8d0 <|
  consChunk 288 0x800000000000000000434ece8000000000000000115855a38000000000000000092304bc <|
  consChunk 288 0x8000000000000000049c1cc9800000000000000002193dd380000000000000000cec844b <|
  consChunk 288 0x8000000000000000063bf5218000000000000000005a362d8000000000000000067d1a00 <|
  consChunk 288 0x800000000000000001b67b3980000000000000000277a96b800000000000000001970ebc <|
  consChunk 288 0x8000000000000004dfbcb6128000000000000000011c9feb800000000000000001022584 <|
  0x8000000000000002c18dc9ed8000000000000af0d04dde5e8000000000000000121b2d24

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1274` pass. -/
theorem node1274_first : firstCheck 1274 node1274 = true := by
  cega

/-- The fields `13` to `24` of the node `1274` pass. -/
theorem node1274_second : fieldsCheck 13 12 1274 node1274 = true := by
  cega

/-- The stored value of the node `1275`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1275 : ℕ :=
  consChunk 288 0x8000000000000008724474c6800000000000002e57b713ea7fffffffffffffd6b902a18c <|
  consChunk 288 0x8000000000000006e038a0f97ffffffffffffff69dce62337ffffffffffffff31167d301 <|
  consChunk 288 0x7ffffffffffffffc053ee0008000000000000003b64020b17ffffffffffffffa9a2919ff <|
  consChunk 288 0x8000000000000001e549cb0e7ffffffffffffffdfa6cf7188000000000000003ce065a32 <|
  consChunk 288 0x7ffffffffffffffe73ac4bd47ffffffffffffffe8897c6db8000000000000001e0e8b402 <|
  consChunk 288 0x7fffffffffffffff894bc97a8000000000000001bb819ca17ffffffffffffffffe034e87 <|
  consChunk 288 0x7fffffffffffffffc899280280000000000000010a36d6577fffffffffffffff1b2db002 <|
  consChunk 288 0x7fffffffffffffff3b082a4b7fffffffffffffffc544d52d7ffffffffffffffee6920fe3 <|
  consChunk 288 0x800000000000000079581ef980000000000000006a6f6cda7ffffffffffffffff7cb3deb <|
  consChunk 288 0x80000000000000004e82c4bb80000000000000005bfd8570800000000000000072486ae2 <|
  consChunk 288 0x80000000000000000699aee68000000000000000373940d6800000000000000045ee23a5 <|
  consChunk 288 0x800000000000000017eb5b63800000000000000024037f8980000000000000002e47cbd1 <|
  consChunk 288 0x800000000000000000167955800000000000000011416c0380000000000000000914b253 <|
  consChunk 288 0x800000000000000003f0f4228000000000000000027361d080000000000000000cb6f7de <|
  consChunk 288 0x8000000000000000061983f68000000000000000001ab26b800000000000000006e89a3a <|
  consChunk 288 0x80000000000000000200fab3800000000000000001e30776800000000000000001e546ca <|
  consChunk 288 0x8000000000000004caf11c148000000000000000014ea72d800000000000000000923894 <|
  0x8000000000000002e586e00f8000000000000ad82a77d6a5800000000000000011f289fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1275` pass. -/
theorem node1275_first : firstCheck 1275 node1275 = true := by
  cega

/-- The fields `13` to `24` of the node `1275` pass. -/
theorem node1275_second : fieldsCheck 13 12 1275 node1275 = true := by
  cega

/-- The stored value of the node `1276`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1276 : ℕ :=
  consChunk 288 0x80000000000000084dc1a7ec800000000000002d91c9a6bd7fffffffffffffd7695ebd62 <|
  consChunk 288 0x8000000000000006c28369a77ffffffffffffff6c637cdc17ffffffffffffff348f4d39b <|
  consChunk 288 0x7ffffffffffffffc168e8fb68000000000000003a64fc7cd7ffffffffffffffab184c645 <|
  consChunk 288 0x8000000000000001dd0cdd927ffffffffffffffe034b6ef68000000000000003bd846ff7 <|
  consChunk 288 0x7ffffffffffffffe7a74153d7ffffffffffffffe8ed442b68000000000000001d8b391f4 <|
  consChunk 288 0x7fffffffffffffff8b68ae858000000000000001b406f5677ffffffffffffffffe22f85f <|
  consChunk 288 0x7fffffffffffffffc970fb1a800000000000000105a95a987fffffffffffffff1ef9f41d <|
  consChunk 288 0x7fffffffffffffff3e566c1f7fffffffffffffffc62b40707ffffffffffffffeeb51f22d <|
  consChunk 288 0x80000000000000005085cdde800000000000000045be70737ffffffffffffffff7fe7ea2 <|
  consChunk 288 0x80000000000000003660b94780000000000000003ec47d2d80000000000000004c7fac42 <|
  consChunk 288 0x800000000000000004b0e2f3800000000000000027820ac1800000000000000031342fd4 <|
  consChunk 288 0x8000000000000000117a5b7280000000000000001a0d2d8a8000000000000000211784c2 <|
  consChunk 288 0x800000000000000000061fdf80000000000000000cac5e4b800000000000000006a21fbe <|
  consChunk 288 0x800000000000000002b910f6800000000000000001e081f48000000000000000094de50b <|
  consChunk 288 0x8000000000000000047bf50e80000000000000000004a07a80000000000000000529d544 <|
  consChunk 288 0x8000000000000000018d92b68000000000000000013d001e80000000000000000175c18f <|
  consChunk 288 0x8000000000000004b68630bf800000000000000000ffaa9480000000000000000051b348 <|
  0x8000000000000002752e772e8000000000000abfe2ca7dab800000000000000011ca55b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1276` pass. -/
theorem node1276_first : firstCheck 1276 node1276 = true := by
  cega

/-- The fields `13` to `24` of the node `1276` pass. -/
theorem node1276_second : fieldsCheck 13 12 1276 node1276 = true := by
  cega

/-- The stored value of the node `1277`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1277 : ℕ :=
  consChunk 288 0x800000000000000829050963800000000000002cce89b1b67fffffffffffffd81760f91e <|
  consChunk 288 0x8000000000000006a4a470c17ffffffffffffff6eea444397ffffffffffffff3804d0b7d <|
  consChunk 288 0x7ffffffffffffffc28237786800000000000000396708d4c7ffffffffffffffac91401a2 <|
  consChunk 288 0x8000000000000001d4b3f2927ffffffffffffffe0c6bc1e38000000000000003accad186 <|
  consChunk 288 0x7ffffffffffffffe816a66ab7ffffffffffffffe94f0177d8000000000000001d0491a70 <|
  consChunk 288 0x7fffffffffffffff8db6750e8000000000000001ac84142c7ffffffffffffffffe657b8b <|
  consChunk 288 0x7fffffffffffffffca258db2800000000000000100fba15e7fffffffffffffff22b15051 <|
  consChunk 288 0x7fffffffffffffff41a2b9aa7fffffffffffffffc6edeaf77ffffffffffffffef019022b <|
  consChunk 288 0x800000000000000041b3d3bf80000000000000003aef1caa7ffffffffffffffff84ae392 <|
  consChunk 288 0x80000000000000002697b92780000000000000002ea2f3ba80000000000000003c43d2d3 <|
  consChunk 288 0x800000000000000002f8d4cc800000000000000019d012988000000000000000213e110e <|
  consChunk 288 0x80000000000000000a3d1da380000000000000000f83b1478000000000000000143b6663 <|
  consChunk 288 0x8000000000000000001f8554800000000000000007489738800000000000000003c56b23 <|
  consChunk 288 0x800000000000000001ef3425800000000000000000d81d8b8000000000000000056f9642 <|
  consChunk 288 0x800000000000000002ae9ddc80000000000000000029c161800000000000000002aa1d09 <|
  consChunk 288 0x800000000000000000b9ab878000000000000000010b0ed3800000000000000000a365fa <|
  consChunk 288 0x8000000000000004a27a032a80000000000000000070309380000000000000000073fae3 <|
  0x80000000000000026dfede798000000000000aa7ea05804a800000000000000011a28ed9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1277` pass. -/
theorem node1277_first : firstCheck 1277 node1277 = true := by
  cega

/-- The fields `13` to `24` of the node `1277` pass. -/
theorem node1277_second : fieldsCheck 13 12 1277 node1277 = true := by
  cega

/-- The stored value of the node `1278`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1278 : ℕ :=
  consChunk 288 0x8000000000000008045fcee8800000000000002c0e3952427fffffffffffffd8c2c89127 <|
  consChunk 288 0x800000000000000686dbc7ab7ffffffffffffff716d0dac07ffffffffffffff3b72a4eef <|
  consChunk 288 0x7ffffffffffffffc39c6f93e800000000000000386b5bd667ffffffffffffffae09dc930 <|
  consChunk 288 0x8000000000000001cc57665d7ffffffffffffffe15a677f580000000000000039c08c5f7 <|
  consChunk 288 0x7ffffffffffffffe887299ec7ffffffffffffffe9aed5e8d8000000000000001c7ca3449 <|
  consChunk 288 0x7fffffffffffffff901f61448000000000000001a50836ee7ffffffffffffffffebd3283 <|
  consChunk 288 0x7fffffffffffffffcac2f7868000000000000000fc4111487fffffffffffffff26557ade <|
  consChunk 288 0x7fffffffffffffff44e8947e7fffffffffffffffc798e8f47ffffffffffffffef4dce699 <|
  consChunk 288 0x8000000000000000589b0d0e8000000000000000527e40fd7ffffffffffffffff8a691ff <|
  consChunk 288 0x80000000000000002bc15f3a8000000000000000387cdc2a80000000000000004e7eab16 <|
  consChunk 288 0x800000000000000002d7cbbe800000000000000019150f4a800000000000000022d44efa <|
  consChunk 288 0x80000000000000000809857d80000000000000000ceb9eb680000000000000001220f969 <|
  consChunk 288 0x8000000000000000004de30d8000000000000000056fc929800000000000000002d04e04 <|
  consChunk 288 0x80000000000000000234ecb380000000000000000031c53a8000000000000000043acaac <|
  consChunk 288 0x8000000000000000022427cd8000000000000000006b929980000000000000000170d386 <|
  consChunk 288 0x800000000000000000317a428000000000000000017451ef80000000000000000019e453 <|
  consChunk 288 0x80000000000000048ecaad77800000000000000000156ff5800000000000000000dbf141 <|
  0x80000000000000026c9596ec8000000000000a903286aad08000000000000000117b33f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1278` pass. -/
theorem node1278_first : firstCheck 1278 node1278 = true := by
  cega

/-- The fields `13` to `24` of the node `1278` pass. -/
theorem node1278_second : fieldsCheck 13 12 1278 node1278 = true := by
  cega

/-- The stored value of the node `1279`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1279 : ℕ :=
  consChunk 288 0x8000000000000007e0404493800000000000002b513960187fffffffffffffd96b38e9ca <|
  consChunk 288 0x8000000000000006698082b27ffffffffffffff73e622a2e7ffffffffffffff3ed2be644 <|
  consChunk 288 0x7ffffffffffffffc4b2f77d48000000000000003773a07cd7ffffffffffffffaf7d48834 <|
  consChunk 288 0x8000000000000001c417ef9a7ffffffffffffffe1ec687c380000000000000038b7ea0ea <|
  consChunk 288 0x7ffffffffffffffe8f661f607ffffffffffffffea0ce9ecd8000000000000001bf639159 <|
  consChunk 288 0x7fffffffffffffff92863b5280000000000000019da81dcb7fffffffffffffffff181020 <|
  consChunk 288 0x7fffffffffffffffcb593a9b8000000000000000f793e6ca7fffffffffffffff29e88a33 <|
  consChunk 288 0x7fffffffffffffff4821baef7fffffffffffffffc83c47787ffffffffffffffef98f8314 <|
  consChunk 288 0x80000000000000008231d8ce800000000000000078e857097ffffffffffffffff904657e <|
  consChunk 288 0x80000000000000004163df828000000000000000540447a680000000000000007402774d <|
  consChunk 288 0x8000000000000000046722c4800000000000000025b0fd568000000000000000346e3e8f <|
  consChunk 288 0x80000000000000000c9744018000000000000000144c0c9980000000000000001c695a42 <|
  consChunk 288 0x8000000000000000006b624880000000000000000896951880000000000000000485c0b0 <|
  consChunk 288 0x8000000000000000034e60d7800000000000000000746a18800000000000000006a104e3 <|
  consChunk 288 0x800000000000000003477a2f80000000000000000094451a80000000000000000279f7d4 <|
  consChunk 288 0x80000000000000000062f75d80000000000000000221843180000000000000000048f494 <|
  consChunk 288 0x80000000000000047b765489800000000000000000392f6180000000000000000133dbd4 <|
  0x80000000000000026a1c2b7b8000000000000a78b26e900d80000000000000001154438d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1279` pass. -/
theorem node1279_first : firstCheck 1279 node1279 = true := by
  cega

/-- The fields `13` to `24` of the node `1279` pass. -/
theorem node1279_second : fieldsCheck 13 12 1279 node1279 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

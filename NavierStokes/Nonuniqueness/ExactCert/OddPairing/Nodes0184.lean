/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0172
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1472` to `1479` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1472` to `1479`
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

* `node1472` to `node1479`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1472_first`, `_second` to `node1479_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1472`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1472 : ℕ :=
  consChunk 288 0x800000000000000067bbf49e80000000000000023a1fc6bb7ffffffffffffffe0430d972 <|
  consChunk 288 0x8000000000000000547cdd297fffffffffffffff8ca9a7667fffffffffffffff6107f739 <|
  consChunk 288 0x7fffffffffffffffcf2a309480000000000000002d9ea8147fffffffffffffffbda9e3f4 <|
  consChunk 288 0x800000000000000017473d697fffffffffffffffe730248080000000000000002eb85bab <|
  consChunk 288 0x7fffffffffffffffecfff3b97fffffffffffffffedf3fe948000000000000000170ed0a2 <|
  consChunk 288 0x7ffffffffffffffffa564f5c8000000000000000154909fc7fffffffffffffffffedfc80 <|
  consChunk 288 0x7ffffffffffffffffd506da080000000000000000cc47ac87ffffffffffffffff4ffc596 <|
  consChunk 288 0x7ffffffffffffffff68afda07ffffffffffffffffd292d077ffffffffffffffff27fbb10 <|
  consChunk 288 0x80000000000000003d7e13d98000000000000000398758767fffffffffffffffffa0f1aa <|
  consChunk 288 0x80000000000000001f1d8e818000000000000000278639f2800000000000000036b4ad6d <|
  consChunk 288 0x800000000000000001eaaf298000000000000000125b26c4800000000000000018e1dbc7 <|
  consChunk 288 0x800000000000000005dc30f580000000000000000935510180000000000000000c9b1a30 <|
  consChunk 288 0x800000000000000000349983800000000000000003f7a8a9800000000000000002009ce7 <|
  consChunk 288 0x8000000000000000018cc02f80000000000000000024cc818000000000000000030eefde <|
  consChunk 288 0x8000000000000000019334df800000000000000000491bbe8000000000000000010a833c <|
  consChunk 288 0x800000000000000000287e9780000000000000000101183180000000000000000012095a <|
  consChunk 288 0x80000000000000003afca3fd8000000000000000000ddbb88000000000000000009809f3 <|
  0x80000000000001e56960a1cb800000000000024eee2907128000000000000001a743e896

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1472` pass. -/
theorem node1472_first : firstCheck 1472 node1472 = true := by
  cega

/-- The fields `13` to `24` of the node `1472` pass. -/
theorem node1472_second : fieldsCheck 13 12 1472 node1472 = true := by
  cega

/-- The stored value of the node `1473`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1473 : ℕ :=
  consChunk 288 0x800000000000000066c2b1fd800000000000000232361f347ffffffffffffffe0b37076c <|
  consChunk 288 0x800000000000000053aebc6d7fffffffffffffff8de6f27f7fffffffffffffff62e246be <|
  consChunk 288 0x7fffffffffffffffcf83c06980000000000000002d150cf67fffffffffffffffbe3fc08a <|
  consChunk 288 0x8000000000000000171988247fffffffffffffffe749b04d80000000000000002e5b8fbf <|
  consChunk 288 0x7fffffffffffffffed16070d7fffffffffffffffee3b3c5a800000000000000016f1ee0a <|
  consChunk 288 0x7ffffffffffffffffa45d487800000000000000015136c2e7fffffffffffffffffd72ff5 <|
  consChunk 288 0x7ffffffffffffffffd6f10c680000000000000000cb6497a7ffffffffffffffff52bc0a5 <|
  consChunk 288 0x7ffffffffffffffff6a647337ffffffffffffffffd488fc97ffffffffffffffff2a0962c <|
  consChunk 288 0x800000000000000075d3050780000000000000006cedc8227fffffffffffffffff917e96 <|
  consChunk 288 0x80000000000000003ddf4d6c80000000000000004def62ee80000000000000006a0bcf3f <|
  consChunk 288 0x80000000000000000431799d8000000000000000251ceaa880000000000000003273a529 <|
  consChunk 288 0x80000000000000000cefadc4800000000000000014845e0c80000000000000001bf240b2 <|
  consChunk 288 0x80000000000000000056dd32800000000000000008f5ddf9800000000000000004b08fba <|
  consChunk 288 0x8000000000000000031b1449800000000000000000a479ab800000000000000006cde474 <|
  consChunk 288 0x8000000000000000035cb82d8000000000000000007806ba800000000000000002c91206 <|
  consChunk 288 0x8000000000000000008b9b9a800000000000000001e8e2a68000000000000000006f3ff2 <|
  consChunk 288 0x80000000000000003a1b8f7e8000000000000000004fe2ec800000000000000001064213 <|
  0x80000000000001e654979951800000000000024a7e98f1338000000000000001a74484fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1473` pass. -/
theorem node1473_first : firstCheck 1473 node1473 = true := by
  cega

/-- The fields `13` to `24` of the node `1473` pass. -/
theorem node1473_second : fieldsCheck 13 12 1473 node1473 = true := by
  cega

/-- The stored value of the node `1474`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1474 : ℕ :=
  consChunk 288 0x800000000000000065ad086f80000000000000022a49aec77ffffffffffffffe12419ec5 <|
  consChunk 288 0x800000000000000052ca38fa7fffffffffffffff8f3a6d267fffffffffffffff64d26136 <|
  consChunk 288 0x7fffffffffffffffcff1497580000000000000002c85895d7fffffffffffffffbee9f66d <|
  consChunk 288 0x800000000000000016e2f0c17fffffffffffffffe7720caa80000000000000002ded7399 <|
  consChunk 288 0x7fffffffffffffffed36d7237fffffffffffffffee80e0fd800000000000000016c89112 <|
  consChunk 288 0x7ffffffffffffffffa3df8fd800000000000000014d88ca77fffffffffffffffffc5e37c <|
  consChunk 288 0x7ffffffffffffffffd88b0ef80000000000000000ca0c5267ffffffffffffffff5569bb3 <|
  consChunk 288 0x7ffffffffffffffff6c308d77ffffffffffffffffd62eec17ffffffffffffffff2c5075d <|
  consChunk 288 0x80000000000000009c2dfe9580000000000000008e524e537fffffffffffffffff8600ae <|
  consChunk 288 0x8000000000000000578047a380000000000000006bc2899a80000000000000008ed98075 <|
  consChunk 288 0x80000000000000000672fc2e80000000000000003724ee9880000000000000004968bde8 <|
  consChunk 288 0x800000000000000014fab307800000000000000020decea780000000000000002bd2728c <|
  consChunk 288 0x800000000000000000598e4180000000000000000ed92db4800000000000000007d9f627 <|
  consChunk 288 0x80000000000000000466b6f080000000000000000189a27d80000000000000000b1630b5 <|
  consChunk 288 0x8000000000000000055f36f88000000000000000007a18828000000000000000053a1e72 <|
  consChunk 288 0x80000000000000000140a14780000000000000000280facd8000000000000000012164c7 <|
  consChunk 288 0x8000000000000000393dc10c800000000000000000c99b4c8000000000000000012a2aa0 <|
  0x80000000000001e839c79e6580000000000002460783ce878000000000000001a7509117

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1474` pass. -/
theorem node1474_first : firstCheck 1474 node1474 = true := by
  cega

/-- The fields `13` to `24` of the node `1474` pass. -/
theorem node1474_second : fieldsCheck 13 12 1474 node1474 = true := by
  cega

/-- The stored value of the node `1475`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1475 : ℕ :=
  consChunk 288 0x800000000000000064630fed8000000000000002224184737ffffffffffffffe1967b1b2 <|
  consChunk 288 0x800000000000000051bc5fa57fffffffffffffff90b822ce7fffffffffffffff66edf442 <|
  consChunk 288 0x7fffffffffffffffd082889f80000000000000002bea21387fffffffffffffffbfb95650 <|
  consChunk 288 0x8000000000000000169c79b77fffffffffffffffe7b4717b80000000000000002d601ab0 <|
  consChunk 288 0x7fffffffffffffffed6a94757fffffffffffffffeec490ac800000000000000016891c77 <|
  consChunk 288 0x7ffffffffffffffffa44e94380000000000000001493eb617fffffffffffffffffbdcdb2 <|
  consChunk 288 0x7ffffffffffffffffd9a064f80000000000000000c7e509e7ffffffffffffffff5800922 <|
  consChunk 288 0x7ffffffffffffffff6e2b62c7ffffffffffffffffd74f9a67ffffffffffffffff2f01acd <|
  consChunk 288 0x800000000000000090fd4d168000000000000000823b75347fffffffffffffffff813289 <|
  consChunk 288 0x800000000000000056e7b3e88000000000000000687297a8800000000000000086d3384a <|
  consChunk 288 0x800000000000000006d374448000000000000000399c06a980000000000000004adb38b9 <|
  consChunk 288 0x8000000000000000175e635c80000000000000002418db1c80000000000000002f28da57 <|
  consChunk 288 0x8000000000000000003a9021800000000000000010c8d239800000000000000008e269c3 <|
  consChunk 288 0x8000000000000000045ea5f5800000000000000002179ceb80000000000000000c616255 <|
  consChunk 288 0x800000000000000005f33b108000000000000000004db36a8000000000000000065b0922 <|
  consChunk 288 0x800000000000000001b2ac7d8000000000000000024c33e180000000000000000195cf08 <|
  consChunk 288 0x800000000000000038632c4780000000000000000116bb0e800000000000000000e640ff <|
  0x800000000000023604be14f780000000000002418e8682a28000000000000001a7642627

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1475` pass. -/
theorem node1475_first : firstCheck 1475 node1475 = true := by
  cega

/-- The fields `13` to `24` of the node `1475` pass. -/
theorem node1475_second : fieldsCheck 13 12 1475 node1475 = true := by
  cega

/-- The stored value of the node `1476`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1476 : ℕ :=
  consChunk 288 0x800000000000000062d9c08880000000000000021a11c6a47ffffffffffffffe20b40c54 <|
  consChunk 288 0x8000000000000000507c71a37fffffffffffffff926957957fffffffffffffff693f1752 <|
  consChunk 288 0x7fffffffffffffffd13eb54780000000000000002b400aa97fffffffffffffffc0b5a225 <|
  consChunk 288 0x80000000000000001642f3ca7fffffffffffffffe81601fb80000000000000002cad196b <|
  consChunk 288 0x7fffffffffffffffedb500b47fffffffffffffffef06268a8000000000000000162f226b <|
  consChunk 288 0x7ffffffffffffffffa5d776c8000000000000000144375277fffffffffffffffffc099a4 <|
  consChunk 288 0x7ffffffffffffffffda197c380000000000000000c4c55d37ffffffffffffffff5a7ea2f <|
  consChunk 288 0x7ffffffffffffffff705ff427ffffffffffffffffd7d30877ffffffffffffffff3233980 <|
  consChunk 288 0x80000000000000005d1c5e578000000000000000524b00d87fffffffffffffffff84519e <|
  consChunk 288 0x80000000000000003c58266d8000000000000000467914d880000000000000005840ce06 <|
  consChunk 288 0x800000000000000005010fb580000000000000002a5087818000000000000000356888db <|
  consChunk 288 0x8000000000000000121562af80000000000000001b77a2e3800000000000000023217103 <|
  consChunk 288 0x800000000000000000134c6b80000000000000000d234885800000000000000006ec1828 <|
  consChunk 288 0x80000000000000000306c50a800000000000000001d9175080000000000000000997b8ba <|
  consChunk 288 0x8000000000000000049af2e18000000000000000001727d18000000000000000053b6dfb <|
  consChunk 288 0x8000000000000000018357a58000000000000000017482b98000000000000000016c7019 <|
  consChunk 288 0x8000000000000000378bc507800000000000000000f7a125800000000000000000718b43 <|
  0x8000000000000215e24a4bdf800000000000023d26f488e38000000000000001a7711dd1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1476` pass. -/
theorem node1476_first : firstCheck 1476 node1476 = true := by
  cega

/-- The fields `13` to `24` of the node `1476` pass. -/
theorem node1476_second : fieldsCheck 13 12 1476 node1476 = true := by
  cega

/-- The stored value of the node `1477`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1477 : ℕ :=
  consChunk 288 0x800000000000000061152271800000000000000211bdfaf87ffffffffffffffe2823219b <|
  consChunk 288 0x80000000000000004f0da06e7fffffffffffffff944ab2ff7fffffffffffffff6bc24d7b <|
  consChunk 288 0x7fffffffffffffffd223127580000000000000002a883aea7fffffffffffffffc1dc0300 <|
  consChunk 288 0x800000000000000015d79fb77fffffffffffffffe894c73d80000000000000002bd6cba4 <|
  consChunk 288 0x7fffffffffffffffee14af907fffffffffffffffef45bcac800000000000000015bc4635 <|
  consChunk 288 0x7ffffffffffffffffa868b31800000000000000013e7ecd07fffffffffffffffffcd91cd <|
  consChunk 288 0x7ffffffffffffffffda0060380000000000000000c0bc9977ffffffffffffffff5ce5560 <|
  consChunk 288 0x7ffffffffffffffff72cada27ffffffffffffffffd7c306b7ffffffffffffffff35de1bb <|
  consChunk 288 0x80000000000000002aad02738000000000000000257124d87fffffffffffffffff8edf00 <|
  consChunk 288 0x80000000000000001d4c0d3880000000000000002163de0d800000000000000028f0c27f <|
  consChunk 288 0x800000000000000002781fb380000000000000001590868a80000000000000001a64bd45 <|
  consChunk 288 0x80000000000000000961292480000000000000000df59b258000000000000000118151b6 <|
  consChunk 288 0x80000000000000000003e0aa800000000000000006d84c198000000000000000038d65b4 <|
  consChunk 288 0x80000000000000000175973980000000000000000100a55f800000000000000004f834d6 <|
  consChunk 288 0x8000000000000000026abfd280000000000000000002f7da800000000000000002c37c81 <|
  consChunk 288 0x800000000000000000d871fa800000000000000000a90ae1800000000000000000c6d6e5 <|
  consChunk 288 0x800000000000000036b77f5880000000000000000085abd28000000000000000002aaf79 <|
  0x80000000000001e1ddc8726f8000000000000238e8af3d8b8000000000000001a7657c09

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1477` pass. -/
theorem node1477_first : firstCheck 1477 node1477 = true := by
  cega

/-- The fields `13` to `24` of the node `1477` pass. -/
theorem node1477_second : fieldsCheck 13 12 1477 node1477 = true := by
  cega

/-- The stored value of the node `1478`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1478 : ℕ :=
  consChunk 288 0x80000000000000005f27341980000000000000020957f2ec7ffffffffffffffe2fa419b5 <|
  consChunk 288 0x80000000000000004d7e2e607fffffffffffffff964d2b987fffffffffffffff6e677e57 <|
  consChunk 288 0x7fffffffffffffffd323ac60800000000000000029c721cd7fffffffffffffffc31fcf4b <|
  consChunk 288 0x8000000000000000155fd7e57fffffffffffffffe928379280000000000000002ae7b081 <|
  consChunk 288 0x7fffffffffffffffee8368f97fffffffffffffffef83a65880000000000000001537cab8 <|
  consChunk 288 0x7ffffffffffffffffabb6cde80000000000000001384b5fd7fffffffffffffffffe1cfe2 <|
  consChunk 288 0x7ffffffffffffffffd97e16e80000000000000000bc0e9697ffffffffffffffff5f3915d <|
  consChunk 288 0x7ffffffffffffffff755b3b67ffffffffffffffffd7489ea7ffffffffffffffff39dca95 <|
  consChunk 288 0x800000000000000022a36900800000000000000020154a307fffffffffffffffff9ec113 <|
  consChunk 288 0x800000000000000012e858408000000000000000174d4b7f80000000000000001f4dc708 <|
  consChunk 288 0x8000000000000000014b6ed180000000000000000c1de0af80000000000000000fb15ce9 <|
  consChunk 288 0x8000000000000000044f9b458000000000000000068d3713800000000000000008a6e4d8 <|
  consChunk 288 0x80000000000000000018d826800000000000000003025946800000000000000001845397 <|
  consChunk 288 0x800000000000000000f08cf98000000000000000003f2d1a800000000000000002429232 <|
  consChunk 288 0x8000000000000000012786e9800000000000000000217426800000000000000000f5d192 <|
  consChunk 288 0x8000000000000000003d02198000000000000000008eeae48000000000000000002c8b85 <|
  consChunk 288 0x800000000000000035e64f718000000000000000001e4f798000000000000000004aa754 <|
  0x80000000000001e70d7b3aa88000000000000234b51477a18000000000000001a7579e82

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1478` pass. -/
theorem node1478_first : firstCheck 1478 node1478 = true := by
  cega

/-- The fields `13` to `24` of the node `1478` pass. -/
theorem node1478_second : fieldsCheck 13 12 1478 node1478 = true := by
  cega

/-- The stored value of the node `1479`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1479 : ℕ :=
  consChunk 288 0x80000000000000005d2bcf24800000000000000200fba4fa7ffffffffffffffe371cbc82 <|
  consChunk 288 0x80000000000000004be42db87fffffffffffffff9859769b7fffffffffffffff7115a57c <|
  consChunk 288 0x7fffffffffffffffd42e117480000000000000002903a5907fffffffffffffffc46d6e1a <|
  consChunk 288 0x800000000000000014e3d84b7fffffffffffffffe9c32806800000000000000029f005f3 <|
  consChunk 288 0x7fffffffffffffffeef793897fffffffffffffffefc05dfc800000000000000014aceb28 <|
  consChunk 288 0x7ffffffffffffffffaf4d7cd8000000000000000131f0f0f7ffffffffffffffffff8e537 <|
  consChunk 288 0x7ffffffffffffffffd8d154280000000000000000b7244477ffffffffffffffff6180574 <|
  consChunk 288 0x7ffffffffffffffff77f6a7f7ffffffffffffffffd6a2c427ffffffffffffffff3df6974 <|
  consChunk 288 0x80000000000000004b3c1869800000000000000046478d3b7fffffffffffffffffb0bd9e <|
  consChunk 288 0x800000000000000025662d1d800000000000000030339d82800000000000000042e7c7fa <|
  consChunk 288 0x800000000000000002705ae0800000000000000015775b7080000000000000001dd228d8 <|
  consChunk 288 0x800000000000000006f3241380000000000000000b384a7380000000000000000fbf6df6 <|
  consChunk 288 0x80000000000000000040efa7800000000000000004b7c51c8000000000000000027691f7 <|
  consChunk 288 0x800000000000000001e171f8800000000000000000327d95800000000000000003a4aa1d <|
  consChunk 288 0x800000000000000001d3ccbd80000000000000000059736e800000000000000001490b52 <|
  consChunk 288 0x8000000000000000002f20888000000000000000013a0bdf8000000000000000001b9976 <|
  consChunk 288 0x8000000000000000351829b980000000000000000016322a800000000000000000b64aea <|
  0x80000000000001eb5b988557800000000000023081fa4eae8000000000000001a74f19b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1479` pass. -/
theorem node1479_first : firstCheck 1479 node1479 = true := by
  cega

/-- The fields `13` to `24` of the node `1479` pass. -/
theorem node1479_second : fieldsCheck 13 12 1479 node1479 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

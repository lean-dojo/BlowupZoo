/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0282
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2352` to `2359` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2352` to `2359`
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

* `node2352` to `node2359`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2352_first`, `_second` to `node2359_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2352`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2352 : ℕ :=
  consChunk 288 0x7fffffffffffffff7bca2f697fffffffffffffff0f730a2f800000000000000040fc8867 <|
  consChunk 288 0x7fffffffffffffffb9a16f7980000000000000004c2a26b180000000000000006d8bcbc7 <|
  consChunk 288 0x80000000000000002a5f786d7fffffffffffffffe9870f5a80000000000000002cdd07d6 <|
  consChunk 288 0x7ffffffffffffffff582dea18000000000000000197a53c97fffffffffffffffe39bf9fc <|
  consChunk 288 0x80000000000000001110db4580000000000000000c40a11e7ffffffffffffffff02eb298 <|
  consChunk 288 0x80000000000000000504b06d7ffffffffffffffff3541efa7ffffffffffffffffdd60fc6 <|
  consChunk 288 0x80000000000000000272e0887ffffffffffffffff61212438000000000000000090b171c <|
  consChunk 288 0x80000000000000000770f62380000000000000000151128c80000000000000000910eeb6 <|
  consChunk 288 0x8000000000024ec0b118560080000000001d8363a908e66a7fffffffffffffffffb9c2db <|
  consChunk 288 0x8000000000002b7e87c66112800000000000583a1250f358800000000000824f92902f70 <|
  consChunk 288 0x8000000000000682d8ebad228000000000000e86a672e3af8000000000002300b3b152a2 <|
  consChunk 288 0x8000000000000481bda989a080000000000005ff955e424f8000000000000cbc11a5e3c4 <|
  consChunk 288 0x8000000000000114719bad1e80000000000001d1e5c1cb7f80000000000000d7be4181f9 <|
  consChunk 288 0x800000000000012de128949f80000000000000084ecc423b800000000000020742f37678 <|
  consChunk 288 0x80000000000000b219f9cc6c8000000000000094cd709688800000000000002deddfb9d2 <|
  consChunk 288 0x8000000000000003c4d8c532800000000000009895f1393f800000000000000cdd5dbda1 <|
  consChunk 288 0x8000000000000000027b1f5b800000000000000067718b7e800000000000006442f45d5e <|
  0x8000000000005e3839a8a5d380000000000010ecf97a6b1580000000000000000bdc686b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2352` pass. -/
theorem node2352_first : firstCheck 2352 node2352 = true := by
  cega

/-- The fields `13` to `24` of the node `2352` pass. -/
theorem node2352_second : fieldsCheck 13 12 2352 node2352 = true := by
  cega

/-- The stored value of the node `2353`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2353 : ℕ :=
  consChunk 288 0x7fffffffffffffff7956d85b7fffffffffffffff0af038b28000000000000000423f7c04 <|
  consChunk 288 0x7fffffffffffffffb8594a3880000000000000004d8db02480000000000000006f91662f <|
  consChunk 288 0x80000000000000002b21055d7fffffffffffffffe91d546780000000000000002da99221 <|
  consChunk 288 0x7ffffffffffffffff5559f25800000000000000019ed30657fffffffffffffffe31d581f <|
  consChunk 288 0x8000000000000000115d4f9b80000000000000000c7d0cf27fffffffffffffffefe9f8bb <|
  consChunk 288 0x8000000000000000051795ee7ffffffffffffffff31a0f7a7ffffffffffffffffdc816a6 <|
  consChunk 288 0x80000000000000000281f7207ffffffffffffffff5e64b8880000000000000000937a81a <|
  consChunk 288 0x8000000000000000079431f68000000000000000015a83008000000000000000093a97c5 <|
  consChunk 288 0x80000000000257de9ed4aedf80000000001dba93db3b03477fffffffffffffffffb5f9d5 <|
  consChunk 288 0x8000000000002c3d4c4ec9a780000000000059c4dd602737800000000000848cc5cfad26 <|
  consChunk 288 0x800000000000069935c3b44d8000000000000ec48fed0933800000000000239b32ef3a07 <|
  consChunk 288 0x80000000000004944ae509ff8000000000000617d56703328000000000000cf1c345f555 <|
  consChunk 288 0x8000000000000119cbe5d87280000000000001d8eb1c675f80000000000000daefda0d8f <|
  consChunk 288 0x8000000000000132f2f6f8e880000000000000088fc6be38800000000000020f881c211f <|
  consChunk 288 0x80000000000000b4d8949cfd8000000000000097aa1fd525800000000000002e6dd387a7 <|
  consChunk 288 0x8000000000000003e414c398800000000000009b2a3e014c800000000000000d315676e6 <|
  consChunk 288 0x80000000000000000287657c80000000000000006ab7d8c580000000000000660be7e925 <|
  0x8000000000005e6d130a948d80000000000010ff75a68ab480000000000000000bec81bf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2353` pass. -/
theorem node2353_first : firstCheck 2353 node2353 = true := by
  cega

/-- The fields `13` to `24` of the node `2353` pass. -/
theorem node2353_second : fieldsCheck 13 12 2353 node2353 = true := by
  cega

/-- The stored value of the node `2354`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2354 : ℕ :=
  consChunk 288 0x7fffffffffffffff76cb91097fffffffffffffff064c6f0d80000000000000004395172e <|
  consChunk 288 0x7fffffffffffffffb700ffe280000000000000004f02674e800000000000000071abc5eb <|
  consChunk 288 0x80000000000000002beeaed27fffffffffffffffe8ae7aaa80000000000000002e82f5af <|
  consChunk 288 0x7ffffffffffffffff523a60680000000000000001a684a5d7fffffffffffffffe294c690 <|
  consChunk 288 0x800000000000000011afa8b180000000000000000cba46037fffffffffffffffef9eb318 <|
  consChunk 288 0x8000000000000000052e47f07ffffffffffffffff2dc812a7ffffffffffffffffdbbff98 <|
  consChunk 288 0x8000000000000000028f71357ffffffffffffffff5b6a02880000000000000000964cb4d <|
  consChunk 288 0x800000000000000007b8d631800000000000000001623a4980000000000000000966a6a2 <|
  consChunk 288 0x800000000002614cfeca2a2480000000001df226d50ae63e7fffffffffffffffffb3aaaa <|
  consChunk 288 0x8000000000002d0af98077d78000000000005b6805a362eb80000000000086eb38e5fb49 <|
  consChunk 288 0x80000000000006b0f916c08f8000000000000f0942081a4b800000000000244245ec8747 <|
  consChunk 288 0x80000000000004a94709df6e800000000000063389323a968000000000000d2d57fd9212 <|
  consChunk 288 0x800000000000011f3475dff880000000000001e1381c94f880000000000000dec37578e8 <|
  consChunk 288 0x80000000000001388ae121b38000000000000008c26a44678000000000000218fc503837 <|
  consChunk 288 0x80000000000000b80e7baab2800000000000009a8ddf5bd6800000000000002f2be74dfa <|
  consChunk 288 0x8000000000000003fafe1a52800000000000009dff93bfb3800000000000000d76aaae3b <|
  consChunk 288 0x80000000000000000293e11c80000000000000006cad0b8a8000000000000067f185eba7 <|
  0x8000000000005ea24de700f080000000000011121fd0ced380000000000000000bfc8ddd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2354` pass. -/
theorem node2354_first : firstCheck 2354 node2354 = true := by
  cega

/-- The fields `13` to `24` of the node `2354` pass. -/
theorem node2354_second : fieldsCheck 13 12 2354 node2354 = true := by
  cega

/-- The stored value of the node `2355`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2355 : ℕ :=
  consChunk 288 0x7fffffffffffffff7425ea177fffffffffffffff01850d45800000000000000044ff9a77 <|
  consChunk 288 0x7fffffffffffffffb596ab8e8000000000000000508a4c93800000000000000073dd1c6a <|
  consChunk 288 0x80000000000000002cca03c07fffffffffffffffe839e97280000000000000002f6adbd5 <|
  consChunk 288 0x7ffffffffffffffff4ec445680000000000000001aecbd117fffffffffffffffe200e744 <|
  consChunk 288 0x80000000000000001208b4d580000000000000000cf846487fffffffffffffffef4bf0c6 <|
  consChunk 288 0x8000000000000000054960387ffffffffffffffff29b023e7ffffffffffffffffdb225fc <|
  consChunk 288 0x8000000000000000029afdf67ffffffffffffffff582836c800000000000000009927b65 <|
  consChunk 288 0x800000000000000007df082280000000000000000167e6d780000000000000000995686f <|
  consChunk 288 0x8000000000026b13a945e30d80000000001e2a28227a87ee7fffffffffffffffffb318f1 <|
  consChunk 288 0x8000000000002de99f73f5758000000000005d2699e91e39800000000000896f3b6dd029 <|
  consChunk 288 0x80000000000006ca578a99e58000000000000f55b5e5b7f380000000000024f79f835e07 <|
  consChunk 288 0x80000000000004c10ca2a6e28000000000000653354d95458000000000000d6fa4bb43a5 <|
  consChunk 288 0x8000000000000124a9f9fbaf80000000000001eafe9abf6280000000000000e3515cc73b <|
  consChunk 288 0x800000000000013ebbe3b3568000000000000008e3a229df8000000000000223cc13929e <|
  consChunk 288 0x80000000000000bbcd62dca5800000000000009d77d082f5800000000000003031a1dd83 <|
  consChunk 288 0x800000000000000407dd9d4480000000000000a11ef91e7b800000000000000daa40da18 <|
  consChunk 288 0x800000000000000002a0930680000000000000006cf2df9e8000000000000069f7300891 <|
  0x8000000000005ed7c292204d8000000000001124e8f34e1a80000000000000000c0c9768

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2355` pass. -/
theorem node2355_first : firstCheck 2355 node2355 = true := by
  cega

/-- The fields `13` to `24` of the node `2355` pass. -/
theorem node2355_second : fieldsCheck 13 12 2355 node2355 = true := by
  cega

/-- The stored value of the node `2356`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2356 : ℕ :=
  consChunk 288 0x7fffffffffffffff7166cc207ffffffffffffffefc9adbca8000000000000000467e16a3 <|
  consChunk 288 0x7fffffffffffffffb41b0ec180000000000000005224949680000000000000007624976d <|
  consChunk 288 0x80000000000000002db25de67fffffffffffffffe7bfdc56800000000000000030609479 <|
  consChunk 288 0x7ffffffffffffffff4afc78280000000000000001b7a11637fffffffffffffffe1624e99 <|
  consChunk 288 0x800000000000000012681c9980000000000000000d3715277fffffffffffffffeef21935 <|
  consChunk 288 0x800000000000000005689a577ffffffffffffffff255c1ce7ffffffffffffffffdaa5e69 <|
  consChunk 288 0x800000000000000002a4c3897ffffffffffffffff54a31bf800000000000000009c0be26 <|
  consChunk 288 0x80000000000000000806b9208000000000000000016baeec800000000000000009c6bdc2 <|
  consChunk 288 0x800000000002752f77a8bbad80000000001e629d7f2e52707fffffffffffffffffb42623 <|
  consChunk 288 0x8000000000002ed873b4cee88000000000005eff5290d75a8000000000008c17457bd544 <|
  consChunk 288 0x80000000000006e541d52a538000000000000fa98355173980000000000025ba87306b9f <|
  consChunk 288 0x80000000000004db747e7c978000000000000676a4363ced8000000000000db84bfe868e <|
  consChunk 288 0x800000000000012a2d591b2980000000000001f62a3168c480000000000000e88f1649bf <|
  consChunk 288 0x80000000000001457e0301488000000000000008f4be8dd3800000000000022fe4435d11 <|
  consChunk 288 0x80000000000000c00da1bc2680000000000000a0687130b680000000000000317b2434e4 <|
  consChunk 288 0x80000000000000040b97a06280000000000000a4848d396a800000000000000dcd6a43d3 <|
  consChunk 288 0x800000000000000002ad7c0880000000000000006bc7f26c800000000000006c1b46e8ba <|
  0x8000000000005f0d388f2a528000000000001137bb971e8b80000000000000000c1cad65

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2356` pass. -/
theorem node2356_first : firstCheck 2356 node2356 = true := by
  cega

/-- The fields `13` to `24` of the node `2356` pass. -/
theorem node2356_second : fieldsCheck 13 12 2356 node2356 = true := by
  cega

/-- The stored value of the node `2357`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2357 : ℕ :=
  consChunk 288 0x7fffffffffffffff6e924bbb7ffffffffffffffef791df9c8000000000000000480c9751 <|
  consChunk 288 0x7fffffffffffffffb2916ee4800000000000000053cdcc968000000000000000787e881e <|
  consChunk 288 0x80000000000000002ea4fe8c7fffffffffffffffe7415885800000000000000031613476 <|
  consChunk 288 0x7ffffffffffffffff46f6c5a80000000000000001c0e52057fffffffffffffffe0bb6a38 <|
  consChunk 288 0x800000000000000012cc71a980000000000000000d76c6ea7fffffffffffffffee92dae4 <|
  consChunk 288 0x8000000000000000058adece7ffffffffffffffff20d87a47ffffffffffffffffda3fd8c <|
  consChunk 288 0x800000000000000002ad590c7ffffffffffffffff50ea687800000000000000009efa3fb <|
  consChunk 288 0x8000000000000000082fa9568000000000000000016e2a8d800000000000000009fa201f <|
  consChunk 288 0x8000000000027f92e152b06980000000001e9b859fb3f99c7fffffffffffffffffb65670 <|
  consChunk 288 0x8000000000002fd3f3a1bb6680000000000060eccbf390638000000000008edc3d7775c8 <|
  consChunk 288 0x8000000000000701670ee4888000000000001002f191f4f88000000000002687f83a8c53 <|
  consChunk 288 0x80000000000004f7db84e20f800000000000069cee33399f8000000000000e05ccaa0119 <|
  consChunk 288 0x800000000000012fc1a866e4800000000000020262ffb0e780000000000000ee50d410e1 <|
  consChunk 288 0x800000000000014cafa87d158000000000000008fb1625b9800000000000023cf4e2d05d <|
  consChunk 288 0x80000000000000c4af4d784580000000000000a3619fefd18000000000000032f77327c5 <|
  consChunk 288 0x80000000000000040964ca1c80000000000000a820430ecc800000000000000de58c2aff <|
  consChunk 288 0x800000000000000002ba9cf3800000000000000069e62b9d800000000000006e578bbd4b <|
  0x8000000000005f42a1b6b52d800000000000114a92e78a6b80000000000000000c2cd351

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2357` pass. -/
theorem node2357_first : firstCheck 2357 node2357 = true := by
  cega

/-- The fields `13` to `24` of the node `2357` pass. -/
theorem node2357_second : fieldsCheck 13 12 2357 node2357 = true := by
  cega

/-- The stored value of the node `2358`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2358 : ℕ :=
  consChunk 288 0x7fffffffffffffff6baec9437ffffffffffffffef2707660800000000000000049a4f946 <|
  consChunk 288 0x7fffffffffffffffb0fee3d980000000000000005580958a80000000000000007ae52cc9 <|
  consChunk 288 0x80000000000000002f9da2547fffffffffffffffe6bff55a8000000000000000326832ad <|
  consChunk 288 0x7ffffffffffffffff42d1cf680000000000000001ca674967fffffffffffffffe00ffef2 <|
  consChunk 288 0x800000000000000013337b8580000000000000000db779607fffffffffffffffee30d188 <|
  consChunk 288 0x800000000000000005ae7d137ffffffffffffffff1c38a347ffffffffffffffffd9dfb5a <|
  consChunk 288 0x800000000000000002b5a7977ffffffffffffffff4d1679680000000000000000a1f452b <|
  consChunk 288 0x80000000000000000859756480000000000000000170443a80000000000000000a2ebe4f <|
  consChunk 288 0x8000000000028a28caeeac3280000000001ed4d86c1f7ef07fffffffffffffffffb8ea42 <|
  consChunk 288 0x80000000000030d691f0db7a80000000000062e6972fea4280000000000091b2e0a677b8 <|
  consChunk 288 0x800000000000071e446a6720800000000000105f495f9cbe800000000000275b36a9ed5f <|
  consChunk 288 0x800000000000051540801cd380000000000006c4a30f3f848000000000000e55c9dde114 <|
  consChunk 288 0x80000000000001356b94aba4800000000000020f1ce4c66780000000000000f450eed524 <|
  consChunk 288 0x80000000000001541be8b2608000000000000008fe82dfaa800000000000024a7f897aba <|
  consChunk 288 0x80000000000000c97fd0ff1380000000000000a6663b3ff880000000000000348ac8b5c0 <|
  consChunk 288 0x800000000000000405d48be080000000000000abd8ddd476800000000000000dfab215e2 <|
  consChunk 288 0x800000000000000002c7f69d8000000000000000682438db8000000000000070a2529eb0 <|
  0x8000000000005f77fd285704800000000000115d6e85a29380000000000000000c3d0978

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2358` pass. -/
theorem node2358_first : firstCheck 2358 node2358 = true := by
  cega

/-- The fields `13` to `24` of the node `2358` pass. -/
theorem node2358_second : fieldsCheck 13 12 2358 node2358 = true := by
  cega

/-- The stored value of the node `2359`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2359 : ℕ :=
  consChunk 288 0x7fffffffffffffff68c38a737ffffffffffffffeed3de95380000000000000004b404042 <|
  consChunk 288 0x7fffffffffffffffaf693c1880000000000000005736cfa080000000000000007d51f3bc <|
  consChunk 288 0x800000000000000030976daa7fffffffffffffffe63d8397800000000000000033706388 <|
  consChunk 288 0x7ffffffffffffffff3eb071a80000000000000001d3f01f47fffffffffffffffdf645859 <|
  consChunk 288 0x8000000000000000139ab25780000000000000000df94e517fffffffffffffffedcef615 <|
  consChunk 288 0x800000000000000005d188717ffffffffffffffff1792b4c7ffffffffffffffffd972b73 <|
  consChunk 288 0x800000000000000002beb8877ffffffffffffffff494310f80000000000000000a4fbd43 <|
  consChunk 288 0x80000000000000000883ac338000000000000000017306d580000000000000000a63a9c0 <|
  consChunk 288 0x80000000000294d90762579a80000000001f0e88b474fb3b7fffffffffffffffffbb073d <|
  consChunk 288 0x80000000000031d9d78dd09f80000000000064e2f76a770e800000000000948e164e0d3f <|
  consChunk 288 0x800000000000073b40168f8780000000000010bb5f9ab6bb800000000000282ec5d15fae <|
  consChunk 288 0x800000000000053277256dc580000000000006ec1268d0228000000000000ea583fad0b4 <|
  consChunk 288 0x800000000000013b306358c4800000000000021bb28b569580000000000000fa3d3757aa <|
  consChunk 288 0x800000000000015b8500de1880000000000000090760c0ee8000000000000257f04ad8e0 <|
  consChunk 288 0x80000000000000ce43b6cf2a80000000000000a97976121e8000000000000036136f33fa <|
  consChunk 288 0x800000000000000405927c1c80000000000000af90dd14c6800000000000000e1597f7a6 <|
  consChunk 288 0x800000000000000002d589e28000000000000000671bf68c8000000000000072f05f4594 <|
  0x8000000000005fad53915d32800000000000117051a53f6a80000000000000000c4d4dbe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2359` pass. -/
theorem node2359_first : firstCheck 2359 node2359 = true := by
  cega

/-- The fields `13` to `24` of the node `2359` pass. -/
theorem node2359_second : fieldsCheck 13 12 2359 node2359 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

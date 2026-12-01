/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0182
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1552` to `1559` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1552` to `1559`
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

* `node1552` to `node1559`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1552_first`, `_second` to `node1559_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1552`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1552 : ℕ :=
  consChunk 288 0x80000000000000001e4c06678000000000000000a68300717fffffffffffffff6bafa7ae <|
  consChunk 288 0x800000000000000018b015a47fffffffffffffffde4d998c7fffffffffffffffd191768d <|
  consChunk 288 0x7ffffffffffffffff1bcbbaf80000000000000000d521a947fffffffffffffffec9b4f3e <|
  consChunk 288 0x800000000000000006cd4f917ffffffffffffffff8be3fc280000000000000000da6d295 <|
  consChunk 288 0x7ffffffffffffffffa71a3857ffffffffffffffffabafb2d800000000000000006be1c6a <|
  consChunk 288 0x7ffffffffffffffffe57a82b80000000000000000637d9bd7ffffffffffffffffffa2106 <|
  consChunk 288 0x7fffffffffffffffff37b3d1800000000000000003bc52367ffffffffffffffffcc9a8d0 <|
  consChunk 288 0x7ffffffffffffffffd3ccb677fffffffffffffffff2ce12a7ffffffffffffffffc0e9cbc <|
  consChunk 288 0x80000000000000002cb7df6880000000000000002a02b2787fffffffffffffffffe42a74 <|
  consChunk 288 0x800000000000000016ef7ab680000000000000001ce0e7d3800000000000000027dcb913 <|
  consChunk 288 0x80000000000000000165075980000000000000000dcf09d28000000000000000126afbda <|
  consChunk 288 0x8000000000000000046cc8fb800000000000000006d732b58000000000000000093cc22a <|
  consChunk 288 0x80000000000000000025ee27800000000000000003003de08000000000000000017dde07 <|
  consChunk 288 0x80000000000000000123285c8000000000000000001ddef68000000000000000024df264 <|
  consChunk 288 0x800000000000000001337beb80000000000000000034a51d800000000000000000caa9cd <|
  consChunk 288 0x80000000000000000022b647800000000000000000bafb978000000000000000000f5dc2 <|
  consChunk 288 0x8000000000000000113a71168000000000000000000b0bc68000000000000000006e7c65 <|
  0x80000000000000021759afa6800000000000013fcd36f94f8000000000000000020feb3b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1552` pass. -/
theorem node1552_first : firstCheck 1552 node1552 = true := by
  cega

/-- The fields `13` to `24` of the node `1552` pass. -/
theorem node1552_second : fieldsCheck 13 12 1552 node1552 = true := by
  cega

/-- The stored value of the node `1553`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1553 : ℕ :=
  consChunk 288 0x80000000000000001e22c0c88000000000000000a43490e57fffffffffffffff6dba2386 <|
  consChunk 288 0x8000000000000000188caf907fffffffffffffffde91d2267fffffffffffffffd203ef23 <|
  consChunk 288 0x7ffffffffffffffff1c0c74e80000000000000000d306fa57fffffffffffffffecb08338 <|
  consChunk 288 0x800000000000000006c9ba297ffffffffffffffff8b54fb380000000000000000d9efe88 <|
  consChunk 288 0x7ffffffffffffffffa6c2cd37ffffffffffffffffad198a5800000000000000006c39934 <|
  consChunk 288 0x7ffffffffffffffffe493f3c8000000000000000062dff587fffffffffffffffffed6e67 <|
  consChunk 288 0x7fffffffffffffffff462ac1800000000000000003c058bf7ffffffffffffffffcd7bd68 <|
  consChunk 288 0x7ffffffffffffffffd43114e7fffffffffffffffff3b9ad37ffffffffffffffffc143a71 <|
  consChunk 288 0x800000000000000066e19b8480000000000000005f3962947fffffffffffffffffdb4526 <|
  consChunk 288 0x80000000000000003630b1c880000000000000004426d90880000000000000005caa7fb1 <|
  consChunk 288 0x800000000000000003ab1c148000000000000000209de7e980000000000000002c3b483b <|
  consChunk 288 0x80000000000000000b62202f8000000000000000120565128000000000000000187d858a <|
  consChunk 288 0x8000000000000000004b83b4800000000000000007e436308000000000000000041f9c9a <|
  consChunk 288 0x800000000000000002b7d787800000000000000000924839800000000000000005fc969a <|
  consChunk 288 0x800000000000000002f666a5800000000000000000684b14800000000000000002754d11 <|
  consChunk 288 0x8000000000000000007ce0c9800000000000000001aab6568000000000000000006325a5 <|
  consChunk 288 0x800000000000000010f4c3af80000000000000000046be78800000000000000000e48db0 <|
  0x800000000000000214d7694f800000000000013d46c5aec08000000000000000020bbcd8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1553` pass. -/
theorem node1553_first : firstCheck 1553 node1553 = true := by
  cega

/-- The fields `13` to `24` of the node `1553` pass. -/
theorem node1553_second : fieldsCheck 13 12 1553 node1553 = true := by
  cega

/-- The stored value of the node `1554`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1554 : ℕ :=
  consChunk 288 0x80000000000000001de87d478000000000000000a1dd0b7b7fffffffffffffff6fcdb973 <|
  consChunk 288 0x8000000000000000185bddb47fffffffffffffffdee3c20d7fffffffffffffffd28481e7 <|
  consChunk 288 0x7ffffffffffffffff1d06d8280000000000000000d0ae9627fffffffffffffffecd1c622 <|
  consChunk 288 0x800000000000000006c0f6c67ffffffffffffffff8b4d20080000000000000000d8d07a6 <|
  consChunk 288 0x7ffffffffffffffffa6cda0b7ffffffffffffffffae79515800000000000000006c1ec1c <|
  consChunk 288 0x7ffffffffffffffffe3fa46a80000000000000000620f9b77fffffffffffffffffe3bd9b <|
  consChunk 288 0x7fffffffffffffffff51edd9800000000000000003c02da27ffffffffffffffffce55c33 <|
  consChunk 288 0x7ffffffffffffffffd4a49be7fffffffffffffffff479f4d7ffffffffffffffffc1bfe16 <|
  consChunk 288 0x80000000000000009761680d80000000000000008a21c59a7fffffffffffffffffd48b12 <|
  consChunk 288 0x80000000000000005455478e800000000000000068197ddc80000000000000008a4e7970 <|
  consChunk 288 0x8000000000000000062ec322800000000000000034e0842d80000000000000004696764d <|
  consChunk 288 0x800000000000000013fef73880000000000000001f67f870800000000000000029f4589c <|
  consChunk 288 0x80000000000000000058d31b80000000000000000e23c3988000000000000000077b3cd1 <|
  consChunk 288 0x8000000000000000043dffb38000000000000000016f98bd80000000000000000a911926 <|
  consChunk 288 0x8000000000000000051f25bc800000000000000000794402800000000000000004f15c7c <|
  consChunk 288 0x8000000000000000012b1e1d8000000000000000026d9cc58000000000000000010d3503 <|
  consChunk 288 0x800000000000000010b01ca7800000000000000000bb93a780000000000000000124c168 <|
  0x8000000000000002193936b9800000000000013ab50bd5ea8000000000000000020795c8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1554` pass. -/
theorem node1554_first : firstCheck 1554 node1554 = true := by
  cega

/-- The fields `13` to `24` of the node `1554` pass. -/
theorem node1554_second : fieldsCheck 13 12 1554 node1554 = true := by
  cega

/-- The stored value of the node `1555`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1555 : ℕ :=
  consChunk 288 0x80000000000000001d8ffa5980000000000000009f6ebb307fffffffffffffff71f71f84 <|
  consChunk 288 0x800000000000000018131e707fffffffffffffffdf4e83fd7fffffffffffffffd31f2df7 <|
  consChunk 288 0x7ffffffffffffffff1f46a0a80000000000000000cde386b7fffffffffffffffed086a7b <|
  consChunk 288 0x800000000000000006af22ad7ffffffffffffffff8c2fff680000000000000000d6934e8 <|
  consChunk 288 0x7ffffffffffffffffa7836537ffffffffffffffffafcbc9b800000000000000006b3bfac <|
  consChunk 288 0x7ffffffffffffffffe3e45d68000000000000000060e4a727fffffffffffffffffdf1ff0 <|
  consChunk 288 0x7fffffffffffffffff592981800000000000000003b8b3a57ffffffffffffffffcf259d7 <|
  consChunk 288 0x7ffffffffffffffffd5342d77fffffffffffffffff4f16bb7ffffffffffffffffc27978e <|
  consChunk 288 0x8000000000000000965962118000000000000000877a07f37fffffffffffffffffd1802d <|
  consChunk 288 0x80000000000000005895670e80000000000000006b2a308a80000000000000008b43d268 <|
  consChunk 288 0x800000000000000006dddb9a800000000000000039efcb9680000000000000004bd0e9ee <|
  consChunk 288 0x8000000000000000172dd52b800000000000000023fb60d180000000000000002f410469 <|
  consChunk 288 0x800000000000000000430b258000000000000000109b17a6800000000000000008cd4354 <|
  consChunk 288 0x80000000000000000474cffd800000000000000001ff816280000000000000000c46fffd <|
  consChunk 288 0x800000000000000005e73f2d80000000000000000059bde28000000000000000063332a8 <|
  consChunk 288 0x8000000000000000019e179880000000000000000263800a800000000000000001816f26 <|
  consChunk 288 0x8000000000000000106c784d800000000000000001093200800000000000000000fa7931 <|
  0x8000000000000002645d04ea80000000000001381bf99e668000000000000000020375fe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1555` pass. -/
theorem node1555_first : firstCheck 1555 node1555 = true := by
  cega

/-- The fields `13` to `24` of the node `1555` pass. -/
theorem node1555_second : fieldsCheck 13 12 1555 node1555 = true := by
  cega

/-- The stored value of the node `1556`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1556 : ℕ :=
  consChunk 288 0x80000000000000001d1319c880000000000000009ce32df77fffffffffffffff743c3e67 <|
  consChunk 288 0x800000000000000017ad98047fffffffffffffffdfd739a87fffffffffffffffd3d98583 <|
  consChunk 288 0x7ffffffffffffffff230c09b80000000000000000ca8d3027fffffffffffffffed58bdf6 <|
  consChunk 288 0x8000000000000000069276f87ffffffffffffffff8e2b5a580000000000000000d2ff5f4 <|
  consChunk 288 0x7ffffffffffffffffa9058af7ffffffffffffffffb10f914800000000000000006969e0f <|
  consChunk 288 0x7ffffffffffffffffe46b64c800000000000000005f4cb087fffffffffffffffffe0853e <|
  consChunk 288 0x7fffffffffffffffff5b09cd800000000000000003a87b047ffffffffffffffffcfea415 <|
  consChunk 288 0x7ffffffffffffffffd5e5d6f7fffffffffffffffff512a0e7ffffffffffffffffc37ceaa <|
  consChunk 288 0x80000000000000006463a3208000000000000000593982f67fffffffffffffffffd2d5e5 <|
  consChunk 288 0x80000000000000003f4543be80000000000000004aa42a7f80000000000000005e85c10c <|
  consChunk 288 0x8000000000000000052662da80000000000000002b80b0f9800000000000000037771549 <|
  consChunk 288 0x80000000000000001244ab6380000000000000001bec139c800000000000000023f64e9b <|
  consChunk 288 0x8000000000000000001c149580000000000000000d3aa667800000000000000006fbfe81 <|
  consChunk 288 0x8000000000000000032d1ec9800000000000000001cb0582800000000000000009b0008e <|
  consChunk 288 0x800000000000000004a6c2b08000000000000000002391078000000000000000052f9150 <|
  consChunk 288 0x800000000000000001769ce880000000000000000193ab6d8000000000000000015fd404 <|
  consChunk 288 0x80000000000000001029d2fd800000000000000000ef7e2680000000000000000087f228 <|
  0x8000000000000002457c94cb80000000000001358b0b7c27800000000000000001ff5d6e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1556` pass. -/
theorem node1556_first : firstCheck 1556 node1556 = true := by
  cega

/-- The fields `13` to `24` of the node `1556` pass. -/
theorem node1556_second : fieldsCheck 13 12 1556 node1556 = true := by
  cega

/-- The stored value of the node `1557`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1557 : ℕ :=
  consChunk 288 0x80000000000000001c74164780000000000000009a3c75a47fffffffffffffff769b0b92 <|
  consChunk 288 0x8000000000000000172d0df87fffffffffffffffe07c08637fffffffffffffffd4b19482 <|
  consChunk 288 0x7ffffffffffffffff283f1ad80000000000000000c6b42b47fffffffffffffffedc12fa5 <|
  consChunk 288 0x8000000000000000066ba2777ffffffffffffffff912e10880000000000000000ce297a0 <|
  consChunk 288 0x7ffffffffffffffffab47a237ffffffffffffffffb2456b08000000000000000066b6dc2 <|
  consChunk 288 0x7ffffffffffffffffe585d74800000000000000005d4e7107fffffffffffffffffe78c74 <|
  consChunk 288 0x7fffffffffffffffff57e46a800000000000000003900a467ffffffffffffffffd0a457e <|
  consChunk 288 0x7ffffffffffffffffd6b79e17fffffffffffffffff4e2da17ffffffffffffffffc4c5bad <|
  consChunk 288 0x80000000000000002a2a8ca280000000000000002507443b7fffffffffffffffffd847f7 <|
  consChunk 288 0x80000000000000001ce8b7bf800000000000000020f6dfec8000000000000000287b44fd <|
  consChunk 288 0x8000000000000000026f56ee80000000000000001536530980000000000000001a032f4e <|
  consChunk 288 0x800000000000000009396f5180000000000000000dc16bae80000000000000001144363a <|
  consChunk 288 0x80000000000000000003ddc5800000000000000006bb983f800000000000000003806b35 <|
  consChunk 288 0x80000000000000000170e768800000000000000000fc8be7800000000000000004e32834 <|
  consChunk 288 0x8000000000000000025f68ec800000000000000000030b82800000000000000002b83cab <|
  consChunk 288 0x800000000000000000d41ddc800000000000000000a7436b800000000000000000c39820 <|
  consChunk 288 0x80000000000000000fe82925800000000000000000836bed8000000000000000002a4ce3 <|
  0x8000000000000001fbde35b08000000000000133209e139d800000000000000001fb4c0b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1557` pass. -/
theorem node1557_first : firstCheck 1557 node1557 = true := by
  cega

/-- The fields `13` to `24` of the node `1557` pass. -/
theorem node1557_second : fieldsCheck 13 12 1557 node1557 = true := by
  cega

/-- The stored value of the node `1558`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1558 : ℕ :=
  consChunk 288 0x80000000000000001bbce57c800000000000000097848bf97fffffffffffffff790a208d <|
  consChunk 288 0x80000000000000001699640e7fffffffffffffffe1349d1c7fffffffffffffffd59e6cd5 <|
  consChunk 288 0x7ffffffffffffffff2e763f880000000000000000c27fdbe7fffffffffffffffee3abee5 <|
  consChunk 288 0x8000000000000000063d99c97ffffffffffffffff94ecd3b80000000000000000c86e7fb <|
  consChunk 288 0x7ffffffffffffffffae12c647ffffffffffffffffb3700fb800000000000000006363214 <|
  consChunk 288 0x7ffffffffffffffffe70a175800000000000000005b07e6d7ffffffffffffffffff29dd0 <|
  consChunk 288 0x7fffffffffffffffff51218880000000000000000371b92e7ffffffffffffffffd1562d4 <|
  consChunk 288 0x7ffffffffffffffffd7a01027fffffffffffffffff478a617ffffffffffffffffc63fb30 <|
  consChunk 288 0x8000000000000000171a5fdc80000000000000001563699d7fffffffffffffffffe0af09 <|
  consChunk 288 0x80000000000000000d6913f78000000000000000101007b880000000000000001526d9f8 <|
  consChunk 288 0x800000000000000000f2280a8000000000000000091e457180000000000000000b613777 <|
  consChunk 288 0x800000000000000003647d8880000000000000000504de088000000000000000066fdb85 <|
  consChunk 288 0x8000000000000000000e2eea800000000000000002654dd3800000000000000001315740 <|
  consChunk 288 0x800000000000000000a984f08000000000000000003d030f800000000000000001c70224 <|
  consChunk 288 0x800000000000000000e9e34180000000000000000012a6b7800000000000000000d0114f <|
  consChunk 288 0x8000000000000000003ae8b68000000000000000005ec0578000000000000000002cbb85 <|
  consChunk 288 0x80000000000000000fa7773b8000000000000000001db7928000000000000000002d5a67 <|
  0x8000000000000001fdf435118000000000000130c1acdd56800000000000000001f741c7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1558` pass. -/
theorem node1558_first : firstCheck 1558 node1558 = true := by
  cega

/-- The fields `13` to `24` of the node `1558` pass. -/
theorem node1558_second : fieldsCheck 13 12 1558 node1558 = true := by
  cega

/-- The stored value of the node `1559`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1559 : ℕ :=
  consChunk 288 0x80000000000000001afceff5800000000000000094cb02dd7fffffffffffffff7b7ae7ca <|
  consChunk 288 0x800000000000000015fecf887fffffffffffffffe1f414f07fffffffffffffffd6923305 <|
  consChunk 288 0x7ffffffffffffffff350e71980000000000000000be2d6597fffffffffffffffeeba95ee <|
  consChunk 288 0x8000000000000000060cea417ffffffffffffffff98f362180000000000000000c25e21a <|
  consChunk 288 0x7ffffffffffffffffb1122c67ffffffffffffffffb493935800000000000000005fd2014 <|
  consChunk 288 0x7ffffffffffffffffe8b7f2b8000000000000000058a77587fffffffffffffffffff47fb <|
  consChunk 288 0x7fffffffffffffffff48e9a280000000000000000351277f7ffffffffffffffffd2032d4 <|
  consChunk 288 0x7ffffffffffffffffd8906d57fffffffffffffffff3f6b697ffffffffffffffffc7cb844 <|
  consChunk 288 0x80000000000000003a7d028c800000000000000036cddaa17fffffffffffffffffea4422 <|
  consChunk 288 0x80000000000000001d32d2d48000000000000000258754d58000000000000000340e2ab1 <|
  consChunk 288 0x800000000000000001e69ab2800000000000000010e51acc8000000000000000175142e2 <|
  consChunk 288 0x80000000000000000579db01800000000000000008c950b680000000000000000c483552 <|
  consChunk 288 0x800000000000000000327940800000000000000003b863c1800000000000000001ee71cd <|
  consChunk 288 0x8000000000000000017750a780000000000000000028dc8e800000000000000002de366c <|
  consChunk 288 0x8000000000000000017247e08000000000000000004562e380000000000000000103ee56 <|
  consChunk 288 0x800000000000000000276b6c800000000000000000f41e1780000000000000000016a69e <|
  consChunk 288 0x80000000000000000f67b9c280000000000000000011cd438000000000000000008d9e39 <|
  0x8000000000000001ff834078800000000000012e60ac1e27800000000000000001f33e96

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1559` pass. -/
theorem node1559_first : firstCheck 1559 node1559 = true := by
  cega

/-- The fields `13` to `24` of the node `1559` pass. -/
theorem node1559_second : fieldsCheck 13 12 1559 node1559 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

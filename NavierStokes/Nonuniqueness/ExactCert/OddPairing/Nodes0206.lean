/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0194
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1648` to `1655` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1648` to `1655`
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

* `node1648` to `node1655`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1648_first`, `_second` to `node1655_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1648`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1648 : ℕ :=
  consChunk 288 0x800000000000000006330a0e800000000000000020b76ed97fffffffffffffffe2d880a1 <|
  consChunk 288 0x8000000000000000050d17a57ffffffffffffffff92eba127ffffffffffffffff6b03c72 <|
  consChunk 288 0x7ffffffffffffffffd064ff4800000000000000002aa8d607ffffffffffffffffc00b159 <|
  consChunk 288 0x8000000000000000016a1c297ffffffffffffffffe70a542800000000000000002d631ac <|
  consChunk 288 0x7ffffffffffffffffecfab137ffffffffffffffffefad19c800000000000000001704149 <|
  consChunk 288 0x7fffffffffffffffff98d3ee80000000000000000144977f7ffffffffffffffffff266f2 <|
  consChunk 288 0x7fffffffffffffffffe40172800000000000000000cd3f507fffffffffffffffff6109ce <|
  consChunk 288 0x7fffffffffffffffff7196297fffffffffffffffffe254897fffffffffffffffff31ba72 <|
  consChunk 288 0x80000000000000009ddd6b2280000000000000008f06be687ffffffffffffffffff1adec <|
  consChunk 288 0x80000000000000005a8d5fb580000000000000006eabee488000000000000000914f9e71 <|
  consChunk 288 0x800000000000000006dd7a62800000000000000039fb525a80000000000000004cb709d5 <|
  consChunk 288 0x800000000000000016a916418000000000000000236f359b80000000000000002eefb238 <|
  consChunk 288 0x80000000000000000050973e8000000000000000102743c980000000000000000892e91c <|
  consChunk 288 0x8000000000000000048edc15800000000000000001d1e96380000000000000000bff02bc <|
  consChunk 288 0x800000000000000005c6bfb88000000000000000006d0d51800000000000000005e0e873 <|
  consChunk 288 0x800000000000000001780d1c80000000000000000284aed58000000000000000015b66e6 <|
  consChunk 288 0x8000000000000000035a6c85800000000000000000f03c1c8000000000000000011a1c56 <|
  0x80000000000000023b19ba11800000000000008db4911114800000000000000000e94bcc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1648` pass. -/
theorem node1648_first : firstCheck 1648 node1648 = true := by
  cega

/-- The fields `13` to `24` of the node `1648` pass. -/
theorem node1648_second : fieldsCheck 13 12 1648 node1648 = true := by
  cega

/-- The stored value of the node `1649`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1649 : ℕ :=
  consChunk 288 0x800000000000000006188f0a8000000000000000202084d37fffffffffffffffe35f0860 <|
  consChunk 288 0x800000000000000004f77e5c7ffffffffffffffff94c821c7ffffffffffffffff6d9880b <|
  consChunk 288 0x7ffffffffffffffffd1291538000000000000000029eb2417ffffffffffffffffc118e80 <|
  consChunk 288 0x80000000000000000164377b7ffffffffffffffffe76b80a800000000000000002ca6f84 <|
  consChunk 288 0x7ffffffffffffffffed455617ffffffffffffffffeffa7178000000000000000016a9772 <|
  consChunk 288 0x7fffffffffffffffff9a08df8000000000000000013f22747ffffffffffffffffff242d6 <|
  consChunk 288 0x7fffffffffffffffffe4de11800000000000000000ca1fbf7fffffffffffffffff63fc14 <|
  consChunk 288 0x7fffffffffffffffff7407157fffffffffffffffffe33da87fffffffffffffffff352c3e <|
  consChunk 288 0x80000000000000007e7d63fb8000000000000000716001f87ffffffffffffffffff1a4b4 <|
  consChunk 288 0x80000000000000004c2b20a180000000000000005b6cb835800000000000000075ce5a6f <|
  consChunk 288 0x80000000000000000603b3ea8000000000000000329d538d800000000000000041b8bdaa <|
  consChunk 288 0x8000000000000000149dbed380000000000000001fdf6ace800000000000000029985712 <|
  consChunk 288 0x8000000000000000003170f780000000000000000ed5b449800000000000000007dccb5f <|
  consChunk 288 0x800000000000000003d49f35800000000000000001ded78e80000000000000000aed8254 <|
  consChunk 288 0x8000000000000000053ed484800000000000000000415d61800000000000000005a55ed5 <|
  consChunk 288 0x80000000000000000183d2bf800000000000000002005f058000000000000000016b4d15 <|
  consChunk 288 0x8000000000000000034aa9df800000000000000000f8d4c6800000000000000000c584bc <|
  0x8000000000000002447f96f9800000000000008c4aa06e45800000000000000000e7269a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1649` pass. -/
theorem node1649_first : firstCheck 1649 node1649 = true := by
  cega

/-- The fields `13` to `24` of the node `1649` pass. -/
theorem node1649_second : fieldsCheck 13 12 1649 node1649 = true := by
  cega

/-- The stored value of the node `1650`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1650 : ℕ :=
  consChunk 288 0x800000000000000005ed960280000000000000001f7acb377fffffffffffffffe3f37b44 <|
  consChunk 288 0x800000000000000004d4d73b7ffffffffffffffff977f6437ffffffffffffffff71169a0 <|
  consChunk 288 0x7ffffffffffffffffd29c9a98000000000000000028ed3747ffffffffffffffffc2e0a37 <|
  consChunk 288 0x800000000000000001596ff67ffffffffffffffffe84a5d7800000000000000002b50300 <|
  consChunk 288 0x7ffffffffffffffffedeba637fffffffffffffffff0424428000000000000000015e35fd <|
  consChunk 288 0x7fffffffffffffffff9f9cce8000000000000000013695827ffffffffffffffffff4c859 <|
  consChunk 288 0x7fffffffffffffffffe35db7800000000000000000c313787fffffffffffffffff66a978 <|
  consChunk 288 0x7fffffffffffffffff7773fa7fffffffffffffffffe1c5717fffffffffffffffff3ab5df <|
  consChunk 288 0x80000000000000003e1c2ab2800000000000000036fd799a7ffffffffffffffffff38c22 <|
  consChunk 288 0x8000000000000000283a310680000000000000002eea8f0480000000000000003ada6143 <|
  consChunk 288 0x8000000000000000034eb7ec80000000000000001c46b877800000000000000023906953 <|
  consChunk 288 0x80000000000000000c0233e680000000000000001232ab0280000000000000001738fdc9 <|
  consChunk 288 0x8000000000000000000dc475800000000000000008b8bf92800000000000000004948b9a <|
  consChunk 288 0x80000000000000000203b23e80000000000000000136ff5f8000000000000000065da0b5 <|
  consChunk 288 0x80000000000000000311d2ea80000000000000000010989a800000000000000003742874 <|
  consChunk 288 0x80000000000000000100a27e800000000000000000f8bc34800000000000000000ef3879 <|
  consChunk 288 0x8000000000000000033b291f800000000000000000a1dbc88000000000000000004d7692 <|
  0x8000000000000001e1667c29800000000000008af5d1680a800000000000000000e50551

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1650` pass. -/
theorem node1650_first : firstCheck 1650 node1650 = true := by
  cega

/-- The fields `13` to `24` of the node `1650` pass. -/
theorem node1650_second : fieldsCheck 13 12 1650 node1650 = true := by
  cega

/-- The stored value of the node `1651`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1651 : ℕ :=
  consChunk 288 0x800000000000000005b5d39b80000000000000001ec9faa37fffffffffffffffe49256f4 <|
  consChunk 288 0x800000000000000004a811187ffffffffffffffff9adfe2a7ffffffffffffffff7548e9f <|
  consChunk 288 0x7ffffffffffffffffd49858c8000000000000000027bdb517ffffffffffffffffc538a78 <|
  consChunk 288 0x8000000000000000014aded97ffffffffffffffffe98afaf80000000000000000298142e <|
  consChunk 288 0x7ffffffffffffffffeed942c7fffffffffffffffff0858ad8000000000000000014c9a5b <|
  consChunk 288 0x7fffffffffffffffffa898b98000000000000000012ba30c7ffffffffffffffffff9605a <|
  consChunk 288 0x7fffffffffffffffffe005b9800000000000000000b8f92e7fffffffffffffffff691f08 <|
  consChunk 288 0x7fffffffffffffffff7ba4287fffffffffffffffffde719c7fffffffffffffffff41df28 <|
  consChunk 288 0x80000000000000001151335b80000000000000000f8ecb6b7ffffffffffffffffff6f6f7 <|
  consChunk 288 0x80000000000000000c02058880000000000000000d7ab9618000000000000000109944a0 <|
  consChunk 288 0x800000000000000000f719388000000000000000091bc38580000000000000000acd6aed <|
  consChunk 288 0x800000000000000003d767f68000000000000000059108cd800000000000000006d9c26d <|
  consChunk 288 0x80000000000000000002d05a800000000000000002ca2f56800000000000000001682d07 <|
  consChunk 288 0x800000000000000000974d7580000000000000000063c49f8000000000000000020612fb <|
  consChunk 288 0x80000000000000000103fc8880000000000000000002a4f480000000000000000117688f <|
  consChunk 288 0x80000000000000000059484b8000000000000000004513a78000000000000000004cddb6 <|
  consChunk 288 0x8000000000000000032be95180000000000000000032c9f580000000000000000013b58d <|
  0x8000000000000001db7c2d968000000000000089c05194fd800000000000000000e2e7eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1651` pass. -/
theorem node1651_first : firstCheck 1651 node1651 = true := by
  cega

/-- The fields `13` to `24` of the node `1651` pass. -/
theorem node1651_second : fieldsCheck 13 12 1651 node1651 = true := by
  cega

/-- The stored value of the node `1652`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1652 : ℕ :=
  consChunk 288 0x80000000000000000577c8b180000000000000001e14a8ee7fffffffffffffffe5356f74 <|
  consChunk 288 0x8000000000000000047652427ffffffffffffffff9e92a1f7ffffffffffffffff79d1dbc <|
  consChunk 288 0x7ffffffffffffffffd6d79758000000000000000026766947ffffffffffffffffc7d7dbc <|
  consChunk 288 0x8000000000000000013a6fbc7ffffffffffffffffeafc634800000000000000002776c6b <|
  consChunk 288 0x7ffffffffffffffffefea73a7fffffffffffffffff0c5f13800000000000000001386245 <|
  consChunk 288 0x7fffffffffffffffffb34bf88000000000000000011f84217fffffffffffffffffff039b <|
  consChunk 288 0x7fffffffffffffffffdbbe7a800000000000000000ad57e67fffffffffffffffff6b730a <|
  consChunk 288 0x7fffffffffffffffff8033677fffffffffffffffffda2bb97fffffffffffffffff49d4e8 <|
  consChunk 288 0x80000000000000001c9342a680000000000000001b27c0817ffffffffffffffffffb25fc <|
  consChunk 288 0x80000000000000000e6997d9800000000000000012526f8d8000000000000000196f416d <|
  consChunk 288 0x800000000000000000e8b5cd8000000000000000089e31a480000000000000000b88c5fd <|
  consChunk 288 0x800000000000000002bf1a85800000000000000004446347800000000000000005dc17fc <|
  consChunk 288 0x800000000000000000197ccc800000000000000001dbed1f800000000000000000ee2c78 <|
  consChunk 288 0x800000000000000000b7b5da80000000000000000012173f8000000000000000016dfd62 <|
  consChunk 288 0x800000000000000000bf2d8180000000000000000022c6378000000000000000007c9578 <|
  consChunk 288 0x800000000000000000161236800000000000000000778c3280000000000000000009554b <|
  consChunk 288 0x8000000000000000031ce98380000000000000000006e7ca80000000000000000046bb91 <|
  0x8000000000000001de17770480000000000000888ad699b6800000000000000000e0ce63

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1652` pass. -/
theorem node1652_first : firstCheck 1652 node1652 = true := by
  cega

/-- The fields `13` to `24` of the node `1652` pass. -/
theorem node1652_second : fieldsCheck 13 12 1652 node1652 = true := by
  cega

/-- The stored value of the node `1653`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1653 : ℕ :=
  consChunk 288 0x8000000000000000053b4c3980000000000000001d62cc8a7fffffffffffffffe5d553ab <|
  consChunk 288 0x80000000000000000445d03b7ffffffffffffffffa22ebef7ffffffffffffffff7e407b0 <|
  consChunk 288 0x7ffffffffffffffffd9078bd8000000000000000025367827ffffffffffffffffca661bf <|
  consChunk 288 0x8000000000000000012a72267ffffffffffffffffec6398e800000000000000002579c91 <|
  consChunk 288 0x7fffffffffffffffff0f42d47fffffffffffffffff10576580000000000000000124b54e <|
  consChunk 288 0x7fffffffffffffffffbdad6680000000000000000113b21f8000000000000000000475d4 <|
  consChunk 288 0x7fffffffffffffffffd79f3c800000000000000000a2071a7fffffffffffffffff6dc008 <|
  consChunk 288 0x7fffffffffffffffff84a8867fffffffffffffffffd60cca7fffffffffffffffff51985e <|
  consChunk 288 0x800000000000000056461db080000000000000004fe9f8557fffffffffffffffffff32ed <|
  consChunk 288 0x80000000000000002d2ab78c8000000000000000392e01cb80000000000000004dc05fdd <|
  consChunk 288 0x8000000000000000032db62b80000000000000001af4af25800000000000000024e53a61 <|
  consChunk 288 0x800000000000000009896af180000000000000000f437038800000000000000014f8daa1 <|
  consChunk 288 0x8000000000000000003f122b800000000000000006a251c980000000000000000384bbdc <|
  consChunk 288 0x80000000000000000246ed45800000000000000000840725800000000000000005070a09 <|
  consChunk 288 0x800000000000000002755595800000000000000000566c958000000000000000021e8b5e <|
  consChunk 288 0x8000000000000000006cb5dd8000000000000000016526638000000000000000005b73d3 <|
  consChunk 288 0x8000000000000000030e28c6800000000000000000420c55800000000000000000bbb82b <|
  0x8000000000000001e06e62b780000000000000875028eb28800000000000000000deb8b3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1653` pass. -/
theorem node1653_first : firstCheck 1653 node1653 = true := by
  cega

/-- The fields `13` to `24` of the node `1653` pass. -/
theorem node1653_second : fieldsCheck 13 12 1653 node1653 = true := by
  cega

/-- The stored value of the node `1654`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1654 : ℕ :=
  consChunk 288 0x80000000000000000507d1e480000000000000001cbbfa7d7fffffffffffffffe66af1c3 <|
  consChunk 288 0x8000000000000000041c722a7ffffffffffffffffa5508197ffffffffffffffff82294f2 <|
  consChunk 288 0x7ffffffffffffffffdad98da80000000000000000241b8447ffffffffffffffffcc8f9a7 <|
  consChunk 288 0x8000000000000000011d17877ffffffffffffffffed888ec8000000000000000023cfbfd <|
  consChunk 288 0x7fffffffffffffffff1cd86e7fffffffffffffffff145fdb800000000000000001149359 <|
  consChunk 288 0x7fffffffffffffffffc5cde08000000000000000010993b1800000000000000000088b2c <|
  consChunk 288 0x7fffffffffffffffffd4b0d480000000000000000098c71a7fffffffffffffffff701f01 <|
  consChunk 288 0x7fffffffffffffffff8890067fffffffffffffffffd31f8b7fffffffffffffffff58373c <|
  consChunk 288 0x80000000000000008eab96d78000000000000000822c69df800000000000000000024316 <|
  consChunk 288 0x80000000000000004ebbb801800000000000000061db6f168000000000000000823c86f2 <|
  consChunk 288 0x800000000000000005e62146800000000000000030d579aa800000000000000041cf0aa0 <|
  consChunk 288 0x8000000000000000128d239580000000000000001d6a732d800000000000000027aa7e87 <|
  consChunk 288 0x800000000000000000549ccf80000000000000000d2234438000000000000000070516a3 <|
  consChunk 288 0x800000000000000003f9ce648000000000000000015a9004800000000000000009d1a910 <|
  consChunk 288 0x800000000000000004b87c55800000000000000000730df4800000000000000004a11b51 <|
  consChunk 288 0x80000000000000000114640c800000000000000002494458800000000000000000fec3a8 <|
  consChunk 288 0x800000000000000002ffa62a800000000000000000b3224480000000000000000111e4b3 <|
  0x800000000000000201a9daec80000000000000860e5490bd800000000000000000dca6d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1654` pass. -/
theorem node1654_first : firstCheck 1654 node1654 = true := by
  cega

/-- The fields `13` to `24` of the node `1654` pass. -/
theorem node1654_second : fieldsCheck 13 12 1654 node1654 = true := by
  cega

/-- The stored value of the node `1655`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1655 : ℕ :=
  consChunk 288 0x800000000000000004e2ce6380000000000000001c25c1c97fffffffffffffffe6f11f29 <|
  consChunk 288 0x800000000000000003fe8aad7ffffffffffffffffa7aee3d7ffffffffffffffff853d91a <|
  consChunk 288 0x7ffffffffffffffffdc140e780000000000000000233b4797ffffffffffffffffce16f60 <|
  consChunk 288 0x80000000000000000113fa117ffffffffffffffffee423f58000000000000000022ab8b7 <|
  consChunk 288 0x7fffffffffffffffff2588df7fffffffffffffffff188e818000000000000000010a2eed <|
  consChunk 288 0x7fffffffffffffffffca4313800000000000000001022f698000000000000000000a68e1 <|
  consChunk 288 0x7fffffffffffffffffd3b49180000000000000000092e0527fffffffffffffffff72a218 <|
  consChunk 288 0x7fffffffffffffffff8b950b7fffffffffffffffffd226f07fffffffffffffffff5cfffc <|
  consChunk 288 0x80000000000000009734a3668000000000000000886fb99580000000000000000003b674 <|
  consChunk 288 0x8000000000000000575e40b480000000000000006ac1b02280000000000000008b8cc336 <|
  consChunk 288 0x800000000000000006d3429f80000000000000003825ec4680000000000000004a5edd57 <|
  consChunk 288 0x80000000000000001654def38000000000000000230644e380000000000000002e80202a <|
  consChunk 288 0x80000000000000000048595580000000000000000ffaea3a8000000000000000088a2f6f <|
  consChunk 288 0x800000000000000004690757800000000000000001e43e4f80000000000000000bd71156 <|
  consChunk 288 0x800000000000000005a9347580000000000000000061165d800000000000000005f0d0e5 <|
  consChunk 288 0x800000000000000001822c2b8000000000000000026792bc8000000000000000016c329a <|
  consChunk 288 0x800000000000000002f160c2800000000000000000fcbc8a80000000000000000102246f <|
  0x80000000000000024890b35b8000000000000084c58e3c67800000000000000000da98c1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1655` pass. -/
theorem node1655_first : firstCheck 1655 node1655 = true := by
  cega

/-- The fields `13` to `24` of the node `1655` pass. -/
theorem node1655_second : fieldsCheck 13 12 1655 node1655 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0451
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3704` to `3711` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3704` to `3711`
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

* `node3704` to `node3711`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3704_first`, `_second` to `node3711_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3704`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3704 : ℕ :=
  consChunk 288 0x800000000000005f6713ee4080000000000000288bb0f9367ffffffffffffffd18efffb4 <|
  consChunk 288 0x800000000000006221d62de37fffffffffffff8c186083f37fffffffffffff89a36a55a8 <|
  consChunk 288 0x7fffffffffffffcc3b3c333280000000000000169417df717fffffffffffffb7bf3d385e <|
  consChunk 288 0x800000000000001103b01d027fffffffffffffe8da0abe87800000000000002493cfcf10 <|
  consChunk 288 0x7fffffffffffffed27c540c27ffffffffffffffdc24b9e708000000000000010538951ec <|
  consChunk 288 0x7ffffffffffffffda0e2048a800000000000001a3ad6ae46800000000000000b8b6b8bc7 <|
  consChunk 288 0x7ffffffffffffffa712b1f8d800000000000000d9d9ef19a7fffffffffffffe6801b61ac <|
  consChunk 288 0x7ffffffffffffffab0d63db68000000000000000ed528b277ffffffffffffff275ce6836 <|
  consChunk 288 0x80000005cf4e04454f7a14cb80000005bf39f213f7feba187ffffffffffffffc7f9a8056 <|
  consChunk 288 0x80000001a59661e349dc3ebd80000002b4ee03d37320f95e80000004883d9ff0f9c46321 <|
  consChunk 288 0x800000000e0e5916baa35e598000000084917a21e3bcc8bf80000000fff77329b451a506 <|
  consChunk 288 0x8000000019b854485c960f6f800000002d1fbf4db2d34608800000004e73b0057dcbc63c <|
  consChunk 288 0x8000000008766605f5aa7bac800000001135a0aa89a4975180000000088cd34efde57dc0 <|
  consChunk 288 0x800000000dadc8373c6f20858000000000829f5b43110ebf800000001036714f9f6f6f8b <|
  consChunk 288 0x8000000004f375c575b4dcc88000000005b40aeb3e9d188880000000022fd5f6aad3340a <|
  consChunk 288 0x800000000020d4c4aba20d7680000000043a5485aedceee980000000004399638053bd2b <|
  consChunk 288 0x8000000000000000246bb7fc80000000001e82b453b25b9c8000000001eca26ec31dfb83 <|
  0x80000000000abd2c810a24ef80000000000abcf948a504d5800000000000000002be1090

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3704` pass. -/
theorem node3704_first : firstCheck 3704 node3704 = true := by
  cega

/-- The fields `13` to `24` of the node `3704` pass. -/
theorem node3704_second : fieldsCheck 13 12 3704 node3704 = true := by
  cega

/-- The stored value of the node `3705`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3705 : ℕ :=
  consChunk 288 0x80000000000000546c2cca8d800000000000001bf801d4eb8000000000000009a942da58 <|
  consChunk 288 0x800000000000005d570440847fffffffffffff92684028a77fffffffffffff91f3fab39f <|
  consChunk 288 0x7fffffffffffffced96f049f8000000000000015795f461d7fffffffffffffbb229b3f9c <|
  consChunk 288 0x8000000000000010241462cc7fffffffffffffea663938be8000000000000022909fd393 <|
  consChunk 288 0x7fffffffffffffee6c1674a97ffffffffffffffed8cd840a800000000000000f0c24a9f6 <|
  consChunk 288 0x7ffffffffffffffe1cb1facd80000000000000191320b47a800000000000000b4c52108b <|
  consChunk 288 0x7ffffffffffffffa6430b1e0800000000000000cecb8fbd17fffffffffffffe70ddb7b72 <|
  consChunk 288 0x7ffffffffffffffb07e8ecb58000000000000000dc60e3287ffffffffffffff2f6a6d67f <|
  consChunk 288 0x80000005cccc75a71b90277a80000005bc6f69307d56b6cf7ffffffffffffffc7d1fa170 <|
  consChunk 288 0x80000001a61ced8b9d87ed8780000002b4ddb9404d7ca7738000000486ef8da7b7370335 <|
  consChunk 288 0x800000000e1954f38f86e85f8000000084f8e15f5e09216c80000001009c24a9e09c49e9 <|
  consChunk 288 0x80000000199fb0eca7fb48cb800000002d13ddb477f0a4c7800000004e97a6746d72ea11 <|
  consChunk 288 0x80000000087308835e24011a800000001122501a95f1ea558000000008829a511b811c50 <|
  consChunk 288 0x800000000db3fc10017ffbd2800000000081fa76262edf6580000000102f2f7b42a4e6e6 <|
  consChunk 288 0x80000000050108e9a83160058000000005ba8e292b6dcafe800000000233ae1ee06c5347 <|
  consChunk 288 0x80000000002037b3b9231435800000000446383c4d5c7b30800000000043a1c4790dc874 <|
  consChunk 288 0x8000000000000000245105ff80000000001e2efa5bee789a8000000001edbfe65dc435ce <|
  0x80000000000ab78356d207c680000000000ab74dd8be0609800000000000000002bb4619

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3705` pass. -/
theorem node3705_first : firstCheck 3705 node3705 = true := by
  cega

/-- The fields `13` to `24` of the node `3705` pass. -/
theorem node3705_second : fieldsCheck 13 12 3705 node3705 = true := by
  cega

/-- The stored value of the node `3706`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3706 : ℕ :=
  consChunk 288 0x800000000000004978c29f7f800000000000000f705823df80000000000000162bc8f408 <|
  consChunk 288 0x80000000000000588aedd3017fffffffffffff98b8252f417fffffffffffff9a41b4b376 <|
  consChunk 288 0x7fffffffffffffd17794e57980000000000000145e6112477fffffffffffffbe8720afe4 <|
  consChunk 288 0x800000000000000f45a1f0917fffffffffffffebf074a15e80000000000000208ebc55f2 <|
  consChunk 288 0x7fffffffffffffefaf5b87e97fffffffffffffffeebe0e0e800000000000000dc6aab4ba <|
  consChunk 288 0x7ffffffffffffffe9856251d8000000000000017ead3c736800000000000000b0c600d05 <|
  consChunk 288 0x7ffffffffffffffa56c61c0e800000000000000c3a85f9e27fffffffffffffe79cdda0c3 <|
  consChunk 288 0x7ffffffffffffffb5ebc40bb8000000000000000ca10ad237ffffffffffffff378ba6055 <|
  consChunk 288 0x80000005ca46936692c019b780000005b9a1b71a0c60b3117ffffffffffffffc7c18d41b <|
  consChunk 288 0x80000001a6a02f09cbb6521180000002b4c891c3933b54fa80000004859bf83ee4746e31 <|
  consChunk 288 0x800000000e246a3558073bd7800000008560b3612b53ca7b80000001013f9cd3f2643a63 <|
  consChunk 288 0x800000001987579556d8c3cf800000002d08de9fc8a33a47800000004ebcb83a3b9bac9b <|
  consChunk 288 0x80000000086fad58a8b9c09880000000110ea0b7166f69c78000000008785f91b662adca <|
  consChunk 288 0x800000000db9a450159667f5800000000081616019771376800000001027330547e5013e <|
  consChunk 288 0x80000000050e8ace294724148000000005c0f779b1ae42d5800000000237541e94b8c459 <|
  consChunk 288 0x80000000001f9858114e50d480000000045269e4da1c0a67800000000043acc9aa8aa300 <|
  consChunk 288 0x80000000000000002436fa4980000000001dd202db5d35f18000000001ef26d386def6a8 <|
  0x80000000000ab1d378c4938480000000000ab19bbbf0b217800000000000000002b87670

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3706` pass. -/
theorem node3706_first : firstCheck 3706 node3706 = true := by
  cega

/-- The fields `13` to `24` of the node `3706` pass. -/
theorem node3706_second : fieldsCheck 13 12 3706 node3706 = true := by
  cega

/-- The stored value of the node `3707`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3707 : ℕ :=
  consChunk 288 0x800000000000003e8ccdc7da8000000000000002f4a951d78000000000000022a08e0703 <|
  consChunk 288 0x8000000000000053bd85e9817fffffffffffff9f0816b7327fffffffffffffa28c9df5c1 <|
  consChunk 288 0x7fffffffffffffd415cb6a3a800000000000001343144e9b7fffffffffffffc1ece232ba <|
  consChunk 288 0x800000000000000e684dfefb7fffffffffffffed78d2ca3d800000000000001e8e06c92b <|
  consChunk 288 0x7ffffffffffffff0f18fe6fa80000000000000010419619c800000000000000c8313e197 <|
  consChunk 288 0x7fffffffffffffff13c3ed2a8000000000000016c1f86292800000000000000acb946ef7 <|
  consChunk 288 0x7ffffffffffffffa48f2ba41800000000000000b870da93a7fffffffffffffe82d25286e <|
  consChunk 288 0x7ffffffffffffffbb56746248000000000000000b660c4b37ffffffffffffff3fc14ee02 <|
  consChunk 288 0x80000005c7bce764c6a23c7d80000005b6d15df17cffbd4f7ffffffffffffffc7c913300 <|
  consChunk 288 0x80000001a72052d13f5df93380000002b4aed7a17a2f47f280000004844355ae22fd3471 <|
  consChunk 288 0x800000000e2f9ab823736ceb8000000085c8ffaf54d636898000000101e1f5bcd43472b0 <|
  consChunk 288 0x80000000196f53beb612fe80800000002cfecf4e021066ca800000004ee2f36665786253 <|
  consChunk 288 0x80000000086c545d98cd4fe28000000010fa9ced18dfdc8380000000086e28040dbfa6d1 <|
  consChunk 288 0x800000000dbec154b564892a800000000080d3f99279812f80000000101e8297f65aaf5d <|
  consChunk 288 0x80000000051bf7cdbba7c2938000000005c7461ef25bfcfa80000000023ac73322b61cf2 <|
  consChunk 288 0x80000000001ef73893272a9c80000000045ee78419d5abda800000000043baa572b1feb4 <|
  consChunk 288 0x8000000000000000241d8eb980000000001d6be1b6fa35598000000001f0d7ae9de4174e <|
  0x80000000000aac1d5a57ee5a80000000000aabe365a8706a800000000000000002b5a1ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3707` pass. -/
theorem node3707_first : firstCheck 3707 node3707 = true := by
  cega

/-- The fields `13` to `24` of the node `3707` pass. -/
theorem node3707_second : fieldsCheck 13 12 3707 node3707 = true := by
  cega

/-- The stored value of the node `3708`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3708 : ℕ :=
  consChunk 288 0x8000000000000033a886aa857ffffffffffffff6852e7942800000000000002f075cc400 <|
  consChunk 288 0x800000000000004eeeeac7287fffffffffffffa557ebc1f17fffffffffffffaad485759c <|
  consChunk 288 0x7fffffffffffffd6b40fd30a8000000000000012277ca63c7fffffffffffffc553d00eeb <|
  consChunk 288 0x800000000000000d8c1a25f47fffffffffffffeeff54f751800000000000001c8e7b8e9e <|
  consChunk 288 0x7ffffffffffffff232a06451800000000000000218d840e5800000000000000b41693e4a <|
  consChunk 288 0x7fffffffffffffff8ee79235800000000000001598a1c393800000000000000a89eaea9d <|
  consChunk 288 0x7ffffffffffffffa3ac0ca13800000000000000ad26300e87fffffffffffffe8beb147c5 <|
  consChunk 288 0x7ffffffffffffffc0bfa1bba8000000000000000a153daa77ffffffffffffff480b8c1ca <|
  consChunk 288 0x80000005c52fd695694b07c780000005b3febbfd01bb06fc7ffffffffffffffc7e90b470 <|
  consChunk 288 0x80000001a79d78a14be2e6f480000002b490c1c118b679118000000482e5fd493dd197af <|
  consChunk 288 0x800000000e3ae7c3aba45107800000008631d09b92554b2c80000001028340e339c2ab09 <|
  consChunk 288 0x800000001957af15667e06b0800000002cf5ba47b20bff89800000004f0a623b0fdb291f <|
  consChunk 288 0x800000000868fd707f105c438000000010e64df057710e42800000000863f7f1101fa9d6 <|
  consChunk 288 0x800000000dc3532ef087de07800000000080522f038aa2a7800000001015240384883596 <|
  consChunk 288 0x8000000005294be541fa4ea28000000005cd7961eb86793d80000000023e065ab3aad9a3 <|
  consChunk 288 0x80000000001e54e82ff0c3c180000000046baed4a07fbecf800000000043cb87c1e0f743 <|
  consChunk 288 0x80000000000000002404bd5280000000001cfcbff6de62078000000001f2d2d9dddede97 <|
  0x80000000000aa66151f6d56480000000000aa6252c454703800000000000000002b2c7e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3708` pass. -/
theorem node3708_first : firstCheck 3708 node3708 = true := by
  cega

/-- The fields `13` to `24` of the node `3708` pass. -/
theorem node3708_second : fieldsCheck 13 12 3708 node3708 = true := by
  cega

/-- The stored value of the node `3709`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3709 : ℕ :=
  consChunk 288 0x8000000000000028cc62ed6e7fffffffffffffea22615299800000000000003b5fc1caa3 <|
  consChunk 288 0x800000000000004a1f6450e27fffffffffffffaba74d1a5c7fffffffffffffb31905d1c6 <|
  consChunk 288 0x7fffffffffffffd9524015fa80000000000000110ba9fa3b7fffffffffffffc8bbb76c66 <|
  consChunk 288 0x800000000000000cb11407f77ffffffffffffff083e87316800000000000001a90312a5c <|
  consChunk 288 0x7ffffffffffffff3726ba9fc80000000000000032cf052dc800000000000000a01c4028b <|
  consChunk 288 0x800000000000000009a45a3b80000000000000146eed75e0800000000000000a475bec4f <|
  consChunk 288 0x7ffffffffffffffa2c3d8197800000000000000a1ca3d73b7fffffffffffffe9517d6686 <|
  consChunk 288 0x7ffffffffffffffc627e445380000000000000008af087667ffffffffffffff5069ede2c <|
  consChunk 288 0x80000005c29f8d5d80789bd580000005b129f90b52bbafdd7ffffffffffffffc821c1481 <|
  consChunk 288 0x80000001a817ab5ce0659d6c80000002b46e6826410442fa80000004818416d26a1fb244 <|
  consChunk 288 0x800000000e4651a05dd356a380000000869b279c920b1b028000000103238151581e65f8 <|
  consChunk 288 0x800000001940706b3719e7c1800000002ceda5ac331d537b800000004f33089b68995fab <|
  consChunk 288 0x800000000865a87bb7bbd46e8000000010d1baf688bad1b9800000000859d29580c2a00c <|
  consChunk 288 0x800000000dc7594fce7a5d0680000000007fdc05284407d680000000100b1b9550255a52 <|
  consChunk 288 0x800000000536827441a7fb248000000005d39095b27243b18000000002411022c5da6b90 <|
  consChunk 288 0x80000000001db20934b7a60a800000000478bd283d11f66c800000000043dfa2618ddf84 <|
  consChunk 288 0x800000000000000023ec803a80000000001c84dfcf04d6b88000000001f51897a1a2b45f <|
  0x80000000000aa09f8565011a80000000000aa06135803afe800000000000000002afe928

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3709` pass. -/
theorem node3709_first : firstCheck 3709 node3709 = true := by
  cega

/-- The fields `13` to `24` of the node `3709` pass. -/
theorem node3709_second : fieldsCheck 13 12 3709 node3709 = true := by
  cega

/-- The stored value of the node `3710`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3710 : ℕ :=
  consChunk 288 0x800000000000001df9056e4e7fffffffffffffddcceb2db38000000000000047a91c0ce9 <|
  consChunk 288 0x80000000000000454f597dda7fffffffffffffb1f5c132b37fffffffffffffbb5992e382 <|
  consChunk 288 0x7fffffffffffffdbf0229949800000000000000fefb55b087fffffffffffffcc244b1bef <|
  consChunk 288 0x800000000000000bd752532b7ffffffffffffff2066b81c880000000000000189351d6c1 <|
  consChunk 288 0x7ffffffffffffff4b0c5d7c480000000000000044055140d8000000000000008c4497d15 <|
  consChunk 288 0x800000000000000083d6b60180000000000000134500a2b2800000000000000a03dd4db9 <|
  consChunk 288 0x7ffffffffffffffa1d789f86800000000000000965f652107fffffffffffffe9e5823dbd <|
  consChunk 288 0x7ffffffffffffffcb8f8450480000000000000007340b95f7ffffffffffffff58db93498 <|
  consChunk 288 0x80000005c00bf8563211afb580000005ae52ffc52fd4fc807ffffffffffffffc87354564 <|
  consChunk 288 0x80000001a88edd75d57ed64d80000002b447bf33d28bddcd80000004801d93fac8a93bf2 <|
  consChunk 288 0x800000000e51d762e113f8a8800000008704fb8fd8151f528000000103c2a8e3e5a5e7ae <|
  consChunk 288 0x8000000019299b471d86e49c800000002ce6926dc93e3772800000004f5ce2d509454955 <|
  consChunk 288 0x8000000008625577e4a5ce348000000010bce8e64d0efc4e80000000084fb9f9e7eda2b4 <|
  consChunk 288 0x800000000dcad260bad7eeec80000000007f719fc91f74218000000010006bd0c3c2c56e <|
  consChunk 288 0x800000000543961cdf10703c8000000005d98b19457d536b800000000243e294562d20fb <|
  consChunk 288 0x80000000001d0f4d8b51378b8000000004860f56aeef703b800000000043f72bec608abf <|
  consChunk 288 0x800000000000000023d4d1b580000000001c049d96a444608000000001f7a904e9f95cd0 <|
  0x80000000000a9ad7dc7e0ffe80000000000a9a97692a3b24800000000000000002ad0595

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3710` pass. -/
theorem node3710_first : firstCheck 3710 node3710 = true := by
  cega

/-- The fields `13` to `24` of the node `3710` pass. -/
theorem node3710_second : fieldsCheck 13 12 3710 node3710 = true := by
  cega

/-- The stored value of the node `3711`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3711 : ℕ :=
  consChunk 288 0x80000000000000132f2482927fffffffffffffd18589ae798000000000000053e2b70822 <|
  consChunk 288 0x80000000000000407f3f24707fffffffffffffb842bf61137fffffffffffffc3958faa8b <|
  consChunk 288 0x7fffffffffffffde8d72ed5e800000000000000ed3bc0efe7fffffffffffffcf8d31f7c7 <|
  consChunk 288 0x800000000000000afeefc0207ffffffffffffff386b59dca80000000000000169810df1d <|
  consChunk 288 0x7ffffffffffffff5ed7e844a800000000000000552f93bb5800000000000000789244614 <|
  consChunk 288 0x8000000000000000fd57e28c80000000000000121b03b6858000000000000009bf63a7e1 <|
  consChunk 288 0x7ffffffffffffffa0e838b618000000000000008ae84ae907fffffffffffffea7ab7828e <|
  consChunk 288 0x7ffffffffffffffd0f6a32f280000000000000005a509f017ffffffffffffff615f622ee <|
  consChunk 288 0x80000005bd74cb1a7f5c32db80000005ab79847228f210a37ffffffffffffffc8ddc4c02 <|
  consChunk 288 0x80000001a902eac19bc49deb80000002b41c9acfcdd620b5800000047eb235cfae32bc86 <|
  consChunk 288 0x800000000e5d76fa37bc37eb80000000876f3949c60957408000000104609959274531c1 <|
  consChunk 288 0x80000000191330288fc269cd800000002ce07ca8bd0a556b800000004f87e60b2143fe7d <|
  consChunk 288 0x80000000085f046a643400918000000010a7da8b0c20fcff800000000845af0cdee22582 <|
  consChunk 288 0x800000000dcdbc51b42e4c2080000000007f13415289816b800000000ff51599cc2f08cf <|
  consChunk 288 0x80000000055080cbe2cbdd9c8000000005df68579469fdba8000000002467b42dc813d4d <|
  consChunk 288 0x80000000001c6d73df4b88bd800000000493a1bdb8f1af7e8000000000441260f064af00 <|
  consChunk 288 0x800000000000000023bdac2880000000001b7c6d7823c9828000000001fa84193151c723 <|
  0x80000000000a950a089cdc4c80000000000a94c778937923800000000000000002aa1d40

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3711` pass. -/
theorem node3711_first : firstCheck 3711 node3711 = true := by
  cega

/-- The fields `13` to `24` of the node `3711` pass. -/
theorem node3711_second : fieldsCheck 13 12 3711 node3711 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

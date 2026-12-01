/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0655
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5336` to `5343` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5336` to `5343`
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

* `node5336` to `node5343`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5336_first`, `_second` to `node5343_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5336`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5336 : ℕ :=
  consChunk 288 0x80000000000000049c39481b8000000000000012e28da9d37fffffffffffffd6e3f79aae <|
  consChunk 288 0x80000000000000030c9d3d0f7ffffffffffffffb54fd50107ffffffffffffffa5ca58324 <|
  consChunk 288 0x7ffffffffffffffe468ce12c80000000000000022642f5737ffffffffffffffd7e8d1c84 <|
  consChunk 288 0x8000000000000000e93fc7197fffffffffffffff1ff626dc8000000000000001d9c1405d <|
  consChunk 288 0x7fffffffffffffff4c939b377fffffffffffffff502351f28000000000000000e4f4bdd8 <|
  consChunk 288 0x7fffffffffffffffc8d480dd8000000000000000d2b20c97800000000000000001b27ee0 <|
  consChunk 288 0x7fffffffffffffffdff7f3ef80000000000000007bff438f7fffffffffffffff99ffbb6f <|
  consChunk 288 0x7fffffffffffffffa6f5b5b67fffffffffffffffe6220a507fffffffffffffff7a9bab00 <|
  consChunk 288 0x800000000006e4f26f217c57800000000107f0a0791d8f217ffffffffffffffffa5831f1 <|
  consChunk 288 0x800000000000052f95fe664d8000000000003524c7483fc880000000000031ca277bc742 <|
  consChunk 288 0x8000000000001414fcf29a6b80000000000001884e8e7a4b8000000000000aba78e67397 <|
  consChunk 288 0x800000000000016c29a137a5800000000000004ca798ae4280000000000005709a65d518 <|
  consChunk 288 0x8000000000000018c1b5bb1c80000000000000101134eeeb80000000000000068c7c330a <|
  consChunk 288 0x800000000000000c5d3e6f7680000000000000025c3b784d800000000000004e7af2801d <|
  consChunk 288 0x800000000000000c6dd688ad800000000000002e6e092bd780000000000000021c236b59 <|
  consChunk 288 0x80000000000000059df3e4a48000000000000006a77c0412800000000000000d10781a11 <|
  consChunk 288 0x80000000000000024da6f0c88000000000000002f73711fe80000000000000162cabd910 <|
  0x800000000000aba47580f4da800000000000401c1f468fb38000000000000000313f49cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5336` pass. -/
theorem node5336_first : firstCheck 5336 node5336 = true := by
  cega

/-- The fields `13` to `24` of the node `5336` pass. -/
theorem node5336_second : fieldsCheck 13 12 5336 node5336 = true := by
  cega

/-- The stored value of the node `5337`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5337 : ℕ :=
  consChunk 288 0x800000000000000489b209fc800000000000001292ee9f347fffffffffffffd775301a46 <|
  consChunk 288 0x8000000000000002ff91b20e7ffffffffffffffb682bce857ffffffffffffffa746c21f1 <|
  consChunk 288 0x7ffffffffffffffe4e282c3580000000000000021dcd99ce7ffffffffffffffd893e0dc3 <|
  consChunk 288 0x8000000000000000e55835af7fffffffffffffff23efa6ab8000000000000001d1deee9c <|
  consChunk 288 0x7fffffffffffffff4fb4b2e67fffffffffffffff52de80178000000000000000e1055a27 <|
  consChunk 288 0x7fffffffffffffffc9edbda78000000000000000cf3c72d7800000000000000001d47399 <|
  consChunk 288 0x7fffffffffffffffe0515b3d800000000000000079d815b27fffffffffffffff9b97eae8 <|
  consChunk 288 0x7fffffffffffffffa86a42dd7fffffffffffffffe66ad36d7fffffffffffffff7ccdfa17 <|
  consChunk 288 0x800000000006d71c91b302a2800000000106417e2697cf7f7ffffffffffffffffa88ae36 <|
  consChunk 288 0x800000000000052c0c1fa9258000000000003495d3dec77180000000000031a44e734158 <|
  consChunk 288 0x80000000000013f964331f6b80000000000001823d160e638000000000000a98b9d1044f <|
  consChunk 288 0x8000000000000167f991a55b800000000000004c51b6235480000000000005616965309c <|
  consChunk 288 0x80000000000000183f9ba7c8800000000000000fdd4d165b80000000000000068113f284 <|
  consChunk 288 0x800000000000000c2058e57c80000000000000025c99fcbb800000000000004d6c5c2854 <|
  consChunk 288 0x800000000000000c3e287952800000000000002dcbe59bdd80000000000000021b29e493 <|
  consChunk 288 0x80000000000000058c6291bd800000000000000685e538f3800000000000000d08efbfe4 <|
  consChunk 288 0x800000000000000244644b588000000000000002ef2a73258000000000000015dda5a81f <|
  0x800000000000ab544ed7a0f08000000000003fd8baf171128000000000000000310c379f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5337` pass. -/
theorem node5337_first : firstCheck 5337 node5337 = true := by
  cega

/-- The fields `13` to `24` of the node `5337` pass. -/
theorem node5337_second : fieldsCheck 13 12 5337 node5337 = true := by
  cega

/-- The stored value of the node `5338`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5338 : ℕ :=
  consChunk 288 0x8000000000000004782a32bc80000000000000124567c25c7fffffffffffffd803a9a509 <|
  consChunk 288 0x8000000000000002f34cdde97ffffffffffffffb7a72e7e57ffffffffffffffa8b29de17 <|
  consChunk 288 0x7ffffffffffffffe552b48c2800000000000000215a738457ffffffffffffffd9342c820 <|
  consChunk 288 0x8000000000000000e1b63f807fffffffffffffff27829e8a8000000000000001ca8686c3 <|
  consChunk 288 0x7fffffffffffffff528a459e7fffffffffffffff559120838000000000000000dd6eea56 <|
  consChunk 288 0x7fffffffffffffffcad38fee8000000000000000cbf78639800000000000000001d930a7 <|
  consChunk 288 0x7fffffffffffffffe0c2a5fd800000000000000077e45bb87fffffffffffffff9d2bf1ef <|
  consChunk 288 0x7fffffffffffffffa9ce20267fffffffffffffffe6cbad077fffffffffffffff7edfe9a0 <|
  consChunk 288 0x800000000006c9523dfe4e9480000000010495cb183a2d617ffffffffffffffffaa37c44 <|
  consChunk 288 0x8000000000000528c0bc16d38000000000003404fa39ce6f80000000000031805bad801c <|
  consChunk 288 0x80000000000013de578327c3800000000000017bad6b729f8000000000000a75e50ab3ad <|
  consChunk 288 0x80000000000001637cc7d6a8800000000000004becf42fde800000000000055180d0586e <|
  consChunk 288 0x8000000000000017c0cf90bf800000000000000f984e4785800000000000000670059b04 <|
  consChunk 288 0x800000000000000bdd589d6680000000000000025b930e3b800000000000004c4052ed50 <|
  consChunk 288 0x800000000000000c0552b15f800000000000002d2cc3993f800000000000000214a1f615 <|
  consChunk 288 0x80000000000000057cedc01d80000000000000066137521d800000000000000cfe34c0b6 <|
  consChunk 288 0x80000000000000023b49589a8000000000000002e850e8c380000000000000158d0e6d09 <|
  0x800000000000ab045b0701248000000000003f95b3483feb800000000000000030d96d4c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5338` pass. -/
theorem node5338_first : firstCheck 5338 node5338 = true := by
  cega

/-- The fields `13` to `24` of the node `5338` pass. -/
theorem node5338_second : fieldsCheck 13 12 5338 node5338 = true := by
  cega

/-- The stored value of the node `5339`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5339 : ℕ :=
  consChunk 288 0x800000000000000467a8be808000000000000011f9fc25a27fffffffffffffd88f648a69 <|
  consChunk 288 0x8000000000000002e7d45a6d7ffffffffffffffb8bcd00367ffffffffffffffaa0d88e7e <|
  consChunk 288 0x7ffffffffffffffe5b919e3380000000000000020dd1801e7ffffffffffffffd9c9629de <|
  consChunk 288 0x8000000000000000de5bbdd67fffffffffffffff2aabac418000000000000001c3bc6cb9 <|
  consChunk 288 0x7fffffffffffffff5511d1167fffffffffffffff583b76798000000000000000da3498d4 <|
  consChunk 288 0x7fffffffffffffffcb83fe798000000000000000c8e4933d800000000000000001bfb470 <|
  consChunk 288 0x7fffffffffffffffe14cc54280000000000000007625ea917fffffffffffffff9ebbf867 <|
  consChunk 288 0x7fffffffffffffffab20ca6c7fffffffffffffffe745a13b7fffffffffffffff80d08e24 <|
  consChunk 288 0x800000000006bb8fbed6a0dc800000000102ed970a8e4d2c7ffffffffffffffffaa7c2cd <|
  consChunk 288 0x8000000000000525af63494f8000000000003371866c3ef0800000000000315e79f62aad <|
  consChunk 288 0x80000000000013c3eae2ce1080000000000001747fda6b398000000000000a51a8d507e2 <|
  consChunk 288 0x800000000000015ea0c26adf800000000000004b738f66d18000000000000540b1eb0422 <|
  consChunk 288 0x800000000000001745b83727800000000000000f3dcae662800000000000000657cd44e4 <|
  consChunk 288 0x800000000000000b92c81c54800000000000000258edc2ed800000000000004aefa9ef4b <|
  consChunk 288 0x800000000000000bc11c9ba1800000000000002c9136a5918000000000000002074d05aa <|
  consChunk 288 0x8000000000000005700fd6b1800000000000000638efbdd7800000000000000cefac0936 <|
  consChunk 288 0x800000000000000232555ea28000000000000002e2df964d80000000000000153a9ca3d9 <|
  0x800000000000aab4c6e4e3d58000000000003f5325179891800000000000000030a6d38a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5339` pass. -/
theorem node5339_first : firstCheck 5339 node5339 = true := by
  cega

/-- The fields `13` to `24` of the node `5339` pass. -/
theorem node5339_second : fieldsCheck 13 12 5339 node5339 = true := by
  cega

/-- The stored value of the node `5340`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5340 : ℕ :=
  consChunk 288 0x8000000000000004580b2d398000000000000011b0847d647fffffffffffffd918888229 <|
  consChunk 288 0x8000000000000002dd0ce09e7ffffffffffffffb9c57401d7ffffffffffffffab5977867 <|
  consChunk 288 0x7ffffffffffffffe6172022780000000000000020643ceef7ffffffffffffffda5504687 <|
  consChunk 288 0x8000000000000000db3e65057fffffffffffffff2d7b0ffc8000000000000001bd6cdd77 <|
  consChunk 288 0x7fffffffffffffff575720047fffffffffffffff5add13148000000000000000d748ddb0 <|
  consChunk 288 0x7fffffffffffffffcc07d2578000000000000000c5fd129e8000000000000000018d822b <|
  consChunk 288 0x7fffffffffffffffe1eae52c80000000000000007494d3ba7fffffffffffffffa0478b93 <|
  consChunk 288 0x7fffffffffffffffac642fe97fffffffffffffffe7d3ec857fffffffffffffff82a44d3a <|
  consChunk 288 0x800000000006add7173e551980000000010148d409c207bd7ffffffffffffffffa99743c <|
  consChunk 288 0x8000000000000522d024f58080000000000032dbcac71cb0800000000000313e6492fb4a <|
  consChunk 288 0x80000000000013aa16d3884f800000000000016cc4a4c43e8000000000000a2c28336844 <|
  consChunk 288 0x80000000000001596f4c7ec3800000000000004ae9f3eee2800000000000052f13901092 <|
  consChunk 288 0x8000000000000016ce694c82800000000000000ed10a14e1800000000000000639f1896c <|
  consChunk 288 0x800000000000000b4189858d8000000000000002554d9c5a80000000000000497e4be5a7 <|
  consChunk 288 0x800000000000000b72ea8a2c800000000000002bf97925038000000000000001f4aabfbc <|
  consChunk 288 0x800000000000000566230b2f80000000000000060d91584e800000000000000cddf77026 <|
  consChunk 288 0x80000000000000022987a7428000000000000002df07b6898000000000000014e69e5895 <|
  0x800000000000aa6567fe633f8000000000003f10f2d41021800000000000000030747fcb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5340` pass. -/
theorem node5340_first : firstCheck 5340 node5340 = true := by
  cega

/-- The fields `13` to `24` of the node `5340` pass. -/
theorem node5340_second : fieldsCheck 13 12 5340 node5340 = true := by
  cega

/-- The stored value of the node `5341`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5341 : ℕ :=
  consChunk 288 0x8000000000000004490d3734800000000000001168b6c0437fffffffffffffd99f5d5a24 <|
  consChunk 288 0x8000000000000002d2c061357ffffffffffffffbac4b24ad7ffffffffffffffac9a47a56 <|
  consChunk 288 0x7ffffffffffffffe66f9907e8000000000000001feed0f737ffffffffffffffdada1008c <|
  consChunk 288 0x8000000000000000d84a15037fffffffffffffff3010f9f88000000000000001b7706272 <|
  consChunk 288 0x7fffffffffffffff59719c267fffffffffffffff5d74fb188000000000000000d490914c <|
  consChunk 288 0x7fffffffffffffffcc7092668000000000000000c3341da58000000000000000014d5c65 <|
  consChunk 288 0x7fffffffffffffffe2938c0d8000000000000000732132eb7fffffffffffffffa1cdbfd7 <|
  consChunk 288 0x7fffffffffffffffad9c43c77fffffffffffffffe86d19757fffffffffffffff8463e1f0 <|
  consChunk 288 0x800000000006a02f500272d88000000000ffa75876ffcaa37ffffffffffffffffa806564 <|
  consChunk 288 0x80000000000005200c0b22218000000000003244f8584c8c800000000000311f628b512c <|
  consChunk 288 0x8000000000001390b94371028000000000000164af2aeecb8000000000000a05e5b22dad <|
  consChunk 288 0x8000000000000154085456fb800000000000004a582a29d8800000000000051cf4b2c6e0 <|
  consChunk 288 0x80000000000000165a97c02c800000000000000e59b2f6428000000000000006194df838 <|
  consChunk 288 0x800000000000000aebf47eef800000000000000251bc10738000000000000047f8525350 <|
  consChunk 288 0x800000000000000b1e8236fd800000000000002b6556789d8000000000000001dfa68523 <|
  consChunk 288 0x80000000000000055f0f6f038000000000000005e02d69d7800000000000000cca911c2a <|
  consChunk 288 0x800000000000000220df7ff58000000000000002dcc04287800000000000001491c616af <|
  0x800000000000aa161dfa55a28000000000003ecf05f44fb1800000000000000030428248

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5341` pass. -/
theorem node5341_first : firstCheck 5341 node5341 = true := by
  cega

/-- The fields `13` to `24` of the node `5341` pass. -/
theorem node5341_second : fieldsCheck 13 12 5341 node5341 = true := by
  cega

/-- The stored value of the node `5342`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5342 : ℕ :=
  consChunk 288 0x80000000000000043a57b19f8000000000000011223533407fffffffffffffda243cc9ff <|
  consChunk 288 0x8000000000000002c8a9d0197ffffffffffffffbbbf207877ffffffffffffffadd4eb2a7 <|
  consChunk 288 0x7ffffffffffffffe6c61c6aa8000000000000001f7b765257ffffffffffffffdb5c591e7 <|
  consChunk 288 0x8000000000000000d565410d7fffffffffffffff329674ae8000000000000001b194766d <|
  consChunk 288 0x7fffffffffffffff5b7f27b57fffffffffffffff6001ea498000000000000000d1e8e538 <|
  consChunk 288 0x7fffffffffffffffccd4a2f88000000000000000c0793da28000000000000000010ce235 <|
  consChunk 288 0x7fffffffffffffffe33ab645800000000000000071b6ad557fffffffffffffffa34d6be4 <|
  consChunk 288 0x7fffffffffffffffaece236d7fffffffffffffffe9051bbf7fffffffffffffff861a752c <|
  consChunk 288 0x80000000000692a2c2fcc7a98000000000fe08e7064057097ffffffffffffffffa6690e1 <|
  consChunk 288 0x800000000000051d3a74894f80000000000031aed03621178000000000003100675fa8f0 <|
  consChunk 288 0x80000000000013779c64d06e800000000000015c83c6c71d80000000000009df9dab042d <|
  consChunk 288 0x800000000000014e973a9f658000000000000049c3125db0800000000000050ac42e9745 <|
  consChunk 288 0x8000000000000015e9b5e27c800000000000000ddf8f4add8000000000000005f81b800b <|
  consChunk 288 0x800000000000000a94ee41c680000000000000024ef52afe80000000000000466d741e81 <|
  consChunk 288 0x800000000000000ac85af1b5800000000000002ad44896968000000000000001cac7c888 <|
  consChunk 288 0x800000000000000559f0e5fa8000000000000005b20e75a4800000000000000cb716a257 <|
  consChunk 288 0x8000000000000002185c39d28000000000000002db8629ea80000000000000143d131ace <|
  0x800000000000a9c6e299bace8000000000003e8d5944c5dc80000000000000003010ddbb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5342` pass. -/
theorem node5342_first : firstCheck 5342 node5342 = true := by
  cega

/-- The fields `13` to `24` of the node `5342` pass. -/
theorem node5342_second : fieldsCheck 13 12 5342 node5342 = true := by
  cega

/-- The stored value of the node `5343`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5343 : ℕ :=
  consChunk 288 0x80000000000000042b9355988000000000000010dca18ac27fffffffffffffdaa7809169 <|
  consChunk 288 0x8000000000000002be8405417ffffffffffffffbcb9563357ffffffffffffffaf0e597e2 <|
  consChunk 288 0x7ffffffffffffffe71e413ce8000000000000001f08cd42f7ffffffffffffffdbdfb55e4 <|
  consChunk 288 0x8000000000000000d27674847fffffffffffffff35347db88000000000000001aba670e4 <|
  consChunk 288 0x7fffffffffffffff5d9da2857fffffffffffffff6282a5588000000000000000cf2ef034 <|
  consChunk 288 0x7fffffffffffffffcd4a65988000000000000000bdbbf6fe800000000000000000d9966c <|
  consChunk 288 0x7fffffffffffffffe3d4773880000000000000007040dbd07fffffffffffffffa4c57043 <|
  consChunk 288 0x7fffffffffffffffaffefe1d7fffffffffffffffe98ff3447fffffffffffffff87d3361d <|
  consChunk 288 0x800000000006853ccb1727138000000000fc6d3aec93c2df7ffffffffffffffffa55e9ae <|
  consChunk 288 0x800000000000051a2d80e25d800000000000311b44f7844c80000000000030e0577a507b <|
  consChunk 288 0x800000000000135e8288bfac8000000000000154895a72df80000000000009ba1e3f804b <|
  consChunk 288 0x800000000000014948ad51ae80000000000000492ad417f280000000000004f8f8154b3d <|
  consChunk 288 0x80000000000000157b2644ea800000000000000d6855fc2d8000000000000005d735653c <|
  consChunk 288 0x800000000000000a3f77354c80000000000000024d02cf568000000000000044ed3ee8e2 <|
  consChunk 288 0x800000000000000a748235c1800000000000002a45b2d33c8000000000000001b73c3625 <|
  consChunk 288 0x800000000000000555185273800000000000000584a7679b800000000000000ca4bbf238 <|
  consChunk 288 0x80000000000000020ffd297f8000000000000002da57b0fe8000000000000013e9ca38ca <|
  0x800000000000a977b38697168000000000003e4beb6d2ccb80000000000000002fdf9203

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5343` pass. -/
theorem node5343_first : firstCheck 5343 node5343 = true := by
  cega

/-- The fields `13` to `24` of the node `5343` pass. -/
theorem node5343_second : fieldsCheck 13 12 5343 node5343 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

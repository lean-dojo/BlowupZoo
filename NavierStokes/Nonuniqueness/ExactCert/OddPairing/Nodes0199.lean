/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0187
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1592` to `1599` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1592` to `1599`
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

* `node1592` to `node1599`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1592_first`, `_second` to `node1599_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1592`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1592 : ℕ :=
  consChunk 288 0x80000000000000000fc7ff6d800000000000000056b5ca647fffffffffffffffb2c3e88f <|
  consChunk 288 0x80000000000000000cdd585c7fffffffffffffffee71c5587fffffffffffffffe7d100a8 <|
  consChunk 288 0x7ffffffffffffffff891e6c3800000000000000006efa9c47ffffffffffffffff5e3c87c <|
  consChunk 288 0x8000000000000000038b77ba7ffffffffffffffffc36e56b8000000000000000071d4654 <|
  consChunk 288 0x7ffffffffffffffffd1a25c67ffffffffffffffffd41b299800000000000000003844100 <|
  consChunk 288 0x7fffffffffffffffff224bf68000000000000000033d50907ffffffffffffffffffc7b38 <|
  consChunk 288 0x7fffffffffffffffff98194d800000000000000001f306857ffffffffffffffffe53e1c2 <|
  consChunk 288 0x7ffffffffffffffffe8f9ca87fffffffffffffffff92bf4e7ffffffffffffffffdf2416f <|
  consChunk 288 0x8000000000000000261ed519800000000000000023ebb0cf7ffffffffffffffffff154f9 <|
  consChunk 288 0x800000000000000013b3dbc1800000000000000018aec2808000000000000000220592b8 <|
  consChunk 288 0x800000000000000001306e9f80000000000000000bff3c1480000000000000000fdb90d7 <|
  consChunk 288 0x800000000000000003da0dd9800000000000000005e68462800000000000000007e7fc69 <|
  consChunk 288 0x8000000000000000002032918000000000000000029d4b0a80000000000000000149e60f <|
  consChunk 288 0x800000000000000000f981538000000000000000001af54480000000000000000200ebd5 <|
  consChunk 288 0x8000000000000000010d1af18000000000000000002ca5bb800000000000000000b1014e <|
  consChunk 288 0x800000000000000000202b4d8000000000000000009f72208000000000000000000e2e12 <|
  consChunk 288 0x800000000000000008f89fd380000000000000000009de808000000000000000005e2e89 <|
  0x8000000000000205700d1fd280000000000000e72d69e9008000000000000001a61617d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1592` pass. -/
theorem node1592_first : firstCheck 1592 node1592 = true := by
  cega

/-- The fields `13` to `24` of the node `1592` pass. -/
theorem node1592_second : fieldsCheck 13 12 1592 node1592 = true := by
  cega

/-- The stored value of the node `1593`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1593 : ℕ :=
  consChunk 288 0x80000000000000000fbfa9d380000000000000005580ade57fffffffffffffffb3d4be46 <|
  consChunk 288 0x80000000000000000cd53f0e7fffffffffffffffee8b3adc7fffffffffffffffe802e08d <|
  consChunk 288 0x7ffffffffffffffff88ab1e9800000000000000006e0c2c87ffffffffffffffff5e56272 <|
  consChunk 288 0x8000000000000000038db5617ffffffffffffffffc2b4b97800000000000000007214cac <|
  consChunk 288 0x7ffffffffffffffffd1242937ffffffffffffffffd4e511f8000000000000000038d00cb <|
  consChunk 288 0x7fffffffffffffffff16b1a48000000000000000033a99027ffffffffffffffffff346ee <|
  consChunk 288 0x7fffffffffffffffffa20241800000000000000001f894ef7ffffffffffffffffe5bc8a2 <|
  consChunk 288 0x7ffffffffffffffffe922ef37fffffffffffffffff9ccfc27ffffffffffffffffdf38563 <|
  consChunk 288 0x8000000000000000608fe2058000000000000000596827827fffffffffffffffffead1f8 <|
  consChunk 288 0x8000000000000000330a893a800000000000000040183acd8000000000000000570caa0b <|
  consChunk 288 0x8000000000000000037690a680000000000000001ed2b5d7800000000000000029b816ae <|
  consChunk 288 0x80000000000000000acc04a98000000000000000111191898000000000000000172708a8 <|
  consChunk 288 0x800000000000000000463ff08000000000000000077e52ee800000000000000003e9ec70 <|
  consChunk 288 0x8000000000000000028f39b58000000000000000008dccc5800000000000000005adc6e0 <|
  consChunk 288 0x800000000000000002cf679e80000000000000000060f82f800000000000000002590c60 <|
  consChunk 288 0x800000000000000000791f748000000000000000019055fd80000000000000000060a298 <|
  consChunk 288 0x800000000000000008d26ca980000000000000000044aaa2800000000000000000d5677b <|
  0x800000000000020453cf62b380000000000000e542eef2038000000000000001a610e29a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1593` pass. -/
theorem node1593_first : firstCheck 1593 node1593 = true := by
  cega

/-- The fields `13` to `24` of the node `1593` pass. -/
theorem node1593_second : fieldsCheck 13 12 1593 node1593 = true := by
  cega

/-- The stored value of the node `1594`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1594 : ℕ :=
  consChunk 288 0x80000000000000000faa79178000000000000000544321867fffffffffffffffb4edd2b7 <|
  consChunk 288 0x80000000000000000cc2fd327fffffffffffffffeeaf286d7fffffffffffffffe83fa567 <|
  consChunk 288 0x7ffffffffffffffff88c3108800000000000000006cedf8a7ffffffffffffffff5f01513 <|
  consChunk 288 0x8000000000000000038c0fbb7ffffffffffffffffc25fe818000000000000000071db46f <|
  consChunk 288 0x7ffffffffffffffffd0ef4d87ffffffffffffffffd5a87d88000000000000000039065e6 <|
  consChunk 288 0x7fffffffffffffffff0ea659800000000000000003357a847fffffffffffffffffec4915 <|
  consChunk 288 0x7fffffffffffffffffa9f06a800000000000000001fb016d7ffffffffffffffffe63624d <|
  consChunk 288 0x7ffffffffffffffffe957cc97fffffffffffffffffa4e40d7ffffffffffffffffdf66996 <|
  consChunk 288 0x800000000000000094dfa53a800000000000000087e139017fffffffffffffffffe5e7da <|
  consChunk 288 0x800000000000000052e2ce92800000000000000066596ca180000000000000008802c848 <|
  consChunk 288 0x8000000000000000061349a8800000000000000033ed8a1f8000000000000000455c4aee <|
  consChunk 288 0x800000000000000013a0d2dd80000000000000001ed90d1780000000000000002938a6a9 <|
  consChunk 288 0x80000000000000000057835e80000000000000000de16bbf80000000000000000758da60 <|
  consChunk 288 0x8000000000000000042b6eb780000000000000000168582680000000000000000a5f9258 <|
  consChunk 288 0x80000000000000000506d3de800000000000000000777e13800000000000000004d9af30 <|
  consChunk 288 0x80000000000000000124f53680000000000000000263498280000000000000000107cd09 <|
  consChunk 288 0x800000000000000008accdd1800000000000000000b7c606800000000000000001202dc0 <|
  0x800000000000020b1b912b1780000000000000e34bf06e588000000000000001a6291cba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1594` pass. -/
theorem node1594_first : firstCheck 1594 node1594 = true := by
  cega

/-- The fields `13` to `24` of the node `1594` pass. -/
theorem node1594_second : fieldsCheck 13 12 1594 node1594 = true := by
  cega

/-- The stored value of the node `1595`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1595 : ℕ :=
  consChunk 288 0x80000000000000000f7ee778800000000000000052f352ac7fffffffffffffffb61843bd <|
  consChunk 288 0x80000000000000000c9f06df7fffffffffffffffeee587877fffffffffffffffe88fec05 <|
  consChunk 288 0x7ffffffffffffffff89caa5f800000000000000006b79fc37ffffffffffffffff60a927b <|
  consChunk 288 0x80000000000000000383bbb37ffffffffffffffffc2b76ae8000000000000000070cf16c <|
  consChunk 288 0x7ffffffffffffffffd1380237ffffffffffffffffd66315f8000000000000000038a9b68 <|
  consChunk 288 0x7fffffffffffffffff0ca12a8000000000000000032c2a947fffffffffffffffffe8fe4f <|
  consChunk 288 0x7fffffffffffffffffae938d800000000000000001f80f527ffffffffffffffffe6a8fa6 <|
  consChunk 288 0x7ffffffffffffffffe9a1a507fffffffffffffffffa9a8fd7ffffffffffffffffdfc2418 <|
  consChunk 288 0x8000000000000000980f865e800000000000000089284ac77fffffffffffffffffe3ad59 <|
  consChunk 288 0x800000000000000059102c8280000000000000006bff6b6780000000000000008ca9c147 <|
  consChunk 288 0x800000000000000006dfcbf7800000000000000039f8330a80000000000000004c0f4bc8 <|
  consChunk 288 0x800000000000000017153f71800000000000000023e6a46080000000000000002f3d418c <|
  consChunk 288 0x80000000000000000045eae480000000000000001085b438800000000000000008c356fa <|
  consChunk 288 0x8000000000000000047b3d8d800000000000000001f6838d80000000000000000c39df82 <|
  consChunk 288 0x800000000000000005e0ef3b8000000000000000005dd60f8000000000000000062378f8 <|
  consChunk 288 0x8000000000000000019649908000000000000000026af37880000000000000000179e64c <|
  consChunk 288 0x80000000000000000887c132800000000000000001043a62800000000000000001013ab0 <|
  0x800000000000022ae1e1917f80000000000000e14bdd10668000000000000001a65914b3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1595` pass. -/
theorem node1595_first : firstCheck 1595 node1595 = true := by
  cega

/-- The fields `13` to `24` of the node `1595` pass. -/
theorem node1595_second : fieldsCheck 13 12 1595 node1595 = true := by
  cega

/-- The stored value of the node `1596`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1596 : ℕ :=
  consChunk 288 0x80000000000000000f38a7a28000000000000000518cbe937fffffffffffffffb75835af <|
  consChunk 288 0x80000000000000000c65f2d87fffffffffffffffef31f3a77fffffffffffffffe8f79e1e <|
  consChunk 288 0x7ffffffffffffffff8bef13780000000000000000699eeed7ffffffffffffffff637e17f <|
  consChunk 288 0x8000000000000000037378d27ffffffffffffffffc3db766800000000000000006ec81d6 <|
  consChunk 288 0x7ffffffffffffffffd215cfe7ffffffffffffffffd713dd180000000000000000379e62b <|
  consChunk 288 0x7fffffffffffffffff11bdd18000000000000000031dda207fffffffffffffffffea0fdf <|
  consChunk 288 0x7fffffffffffffffffaf5613800000000000000001eebbe17ffffffffffffffffe71439e <|
  consChunk 288 0x7ffffffffffffffffea04b757fffffffffffffffffaa86ea7ffffffffffffffffe054157 <|
  consChunk 288 0x8000000000000000674ab8b880000000000000005c013c5a7fffffffffffffffffe49f7e <|
  consChunk 288 0x8000000000000000405662cd80000000000000004c3b9a48800000000000000060fb569d <|
  consChunk 288 0x800000000000000005320fa380000000000000002bdc383c8000000000000000382bfcc0 <|
  consChunk 288 0x80000000000000001246ead780000000000000001c038edf80000000000000002431c500 <|
  consChunk 288 0x8000000000000000001ff37a80000000000000000d373a48800000000000000006fbce57 <|
  consChunk 288 0x8000000000000000033b2cc6800000000000000001c2b783800000000000000009b0e7b0 <|
  consChunk 288 0x800000000000000004a73df8800000000000000000290ed280000000000000000524b50a <|
  consChunk 288 0x8000000000000000016f4193800000000000000001a0280180000000000000000158a3bc <|
  consChunk 288 0x8000000000000000086344bf800000000000000000eada748000000000000000009194da <|
  0x800000000000021d91ac281d80000000000000df50cb663f8000000000000001a686c112

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1596` pass. -/
theorem node1596_first : firstCheck 1596 node1596 = true := by
  cega

/-- The fields `13` to `24` of the node `1596` pass. -/
theorem node1596_second : fieldsCheck 13 12 1596 node1596 = true := by
  cega

/-- The stored value of the node `1597`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1597 : ℕ :=
  consChunk 288 0x80000000000000000ed97c738000000000000000501111b57fffffffffffffffb8ac0684 <|
  consChunk 288 0x80000000000000000c19259c7fffffffffffffffef92f5907fffffffffffffffe9752e5b <|
  consChunk 288 0x7ffffffffffffffff8f1d829800000000000000006763a567ffffffffffffffff676c5cc <|
  consChunk 288 0x8000000000000000035bcfff7ffffffffffffffffc5be9a6800000000000000006bd6c22 <|
  consChunk 288 0x7ffffffffffffffffd37ef1c7ffffffffffffffffd7bb6008000000000000000035efbc3 <|
  consChunk 288 0x7fffffffffffffffff1d84fa8000000000000000030ade117fffffffffffffffffef327d <|
  consChunk 288 0x7fffffffffffffffffac7a5a800000000000000001df711a7ffffffffffffffffe7785d3 <|
  consChunk 288 0x7ffffffffffffffffea7f69d7fffffffffffffffffa7bf7f7ffffffffffffffffe118894 <|
  consChunk 288 0x80000000000000002a4e0a7e80000000000000002537abf37fffffffffffffffffe88917 <|
  consChunk 288 0x80000000000000001cc517b6800000000000000020e6930f8000000000000000288b01b5 <|
  consChunk 288 0x800000000000000002697383800000000000000014fd13d9800000000000000019d12e3b <|
  consChunk 288 0x800000000000000009173cf680000000000000000d950f47800000000000000011150aa6 <|
  consChunk 288 0x80000000000000000004c09c800000000000000006a1675c80000000000000000373ba3b <|
  consChunk 288 0x8000000000000000016f4e86800000000000000000f6d33b800000000000000004d0f7dc <|
  consChunk 288 0x800000000000000002564c6f800000000000000000045bd4800000000000000002ab6c80 <|
  consChunk 288 0x800000000000000000cef715800000000000000000a81eb2800000000000000000bef477 <|
  consChunk 288 0x8000000000000000083f56748000000000000000008058378000000000000000002c1ed3 <|
  0x80000000000001f6cd195ded80000000000000dd7a366e708000000000000001a675ee98

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1597` pass. -/
theorem node1597_first : firstCheck 1597 node1597 = true := by
  cega

/-- The fields `13` to `24` of the node `1597` pass. -/
theorem node1597_second : fieldsCheck 13 12 1597 node1597 = true := by
  cega

/-- The stored value of the node `1598`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1598 : ℕ :=
  consChunk 288 0x80000000000000000e68bcff80000000000000004e87aca17fffffffffffffffba0cc485 <|
  consChunk 288 0x80000000000000000bbe6f4e7ffffffffffffffff0026ad37fffffffffffffffea0206a6 <|
  consChunk 288 0x7ffffffffffffffff93083a38000000000000000064e52c27ffffffffffffffff6c216e6 <|
  consChunk 288 0x8000000000000000033eee257ffffffffffffffffc8296f380000000000000000683f6ea <|
  consChunk 288 0x7ffffffffffffffffd54b01a7ffffffffffffffffd85b9448000000000000000033cd0ae <|
  consChunk 288 0x7fffffffffffffffff2e0ccd800000000000000002f497ed7ffffffffffffffffff73aac <|
  consChunk 288 0x7fffffffffffffffffa708d3800000000000000001cbe8a37ffffffffffffffffe7d70a0 <|
  consChunk 288 0x7ffffffffffffffffeb0abc47fffffffffffffffffa25bed7ffffffffffffffffe200b8d <|
  consChunk 288 0x800000000000000012d5b8ab8000000000000000117625e67fffffffffffffffffee912f <|
  consChunk 288 0x80000000000000000b499b2680000000000000000d51a8a78000000000000000115d3fce <|
  consChunk 288 0x800000000000000000ce3dea800000000000000007e6c1fd800000000000000009adf003 <|
  consChunk 288 0x800000000000000002fe0d618000000000000000045eac2080000000000000000586c55b <|
  consChunk 288 0x8000000000000000000a91ca8000000000000000021f656f8000000000000000010cba41 <|
  consChunk 288 0x8000000000000000008e29bb80000000000000000039beb580000000000000000191198e <|
  consChunk 288 0x800000000000000000cf14fd8000000000000000000dab2e800000000000000000bc735e <|
  consChunk 288 0x80000000000000000037fc748000000000000000004d09a28000000000000000002ad1ac <|
  consChunk 288 0x8000000000000000081bf4518000000000000000001c3404800000000000000000232a19 <|
  0x80000000000001f7eb5ede9680000000000000dbb152bfa08000000000000001a650d69f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1598` pass. -/
theorem node1598_first : firstCheck 1598 node1598 = true := by
  cega

/-- The fields `13` to `24` of the node `1598` pass. -/
theorem node1598_second : fieldsCheck 13 12 1598 node1598 = true := by
  cega

/-- The stored value of the node `1599`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1599 : ℕ :=
  consChunk 288 0x80000000000000000df1a53c80000000000000004cfbee957fffffffffffffffbb6fc987 <|
  consChunk 288 0x80000000000000000b5eb6167ffffffffffffffff076ee897fffffffffffffffea940bca <|
  consChunk 288 0x7ffffffffffffffff97387268000000000000000062501897ffffffffffffffff711ef3c <|
  consChunk 288 0x8000000000000000032024787ffffffffffffffffcac749780000000000000000646adc8 <|
  consChunk 288 0x7ffffffffffffffffd73c3c17ffffffffffffffffd8f767480000000000000000317ead3 <|
  consChunk 288 0x7fffffffffffffffff40692d800000000000000002dd24b3800000000000000000006148 <|
  consChunk 288 0x7fffffffffffffffffa09374800000000000000001b6c6837ffffffffffffffffe832b2f <|
  consChunk 288 0x7ffffffffffffffffeb9be447fffffffffffffffff9bf0397ffffffffffffffffe2f5d2f <|
  consChunk 288 0x800000000000000033cca1458000000000000000309fc3587ffffffffffffffffff56cc3 <|
  consChunk 288 0x800000000000000019f364f68000000000000000214a1c4380000000000000002e234449 <|
  consChunk 288 0x800000000000000001b10b4480000000000000000f18227c800000000000000014c09241 <|
  consChunk 288 0x800000000000000004e824e9800000000000000007d86fab80000000000000000aeffb81 <|
  consChunk 288 0x8000000000000000002c885380000000000000000356404f800000000000000001ba6bb3 <|
  consChunk 288 0x8000000000000000014d581e80000000000000000025fefa80000000000000000291ad2d <|
  consChunk 288 0x8000000000000000014c63b78000000000000000003d2643800000000000000000ea7b9d <|
  consChunk 288 0x80000000000000000024fd25800000000000000000d82e1a80000000000000000015792b <|
  consChunk 288 0x800000000000000007f91c5b800000000000000000109eb98000000000000000007d1655 <|
  0x80000000000001f8ebd5265880000000000000d9e5f9d9008000000000000001a6363f03

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1599` pass. -/
theorem node1599_first : firstCheck 1599 node1599 = true := by
  cega

/-- The fields `13` to `24` of the node `1599` pass. -/
theorem node1599_second : fieldsCheck 13 12 1599 node1599 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

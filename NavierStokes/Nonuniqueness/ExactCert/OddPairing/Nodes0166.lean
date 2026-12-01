/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0154
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1328` to `1335` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1328` to `1335`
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

* `node1328` to `node1335`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1328_first`, `_second` to `node1335_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1328`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1328 : ℕ :=
  consChunk 288 0x800000000000000395404ca88000000000000013a2fc6e3f7fffffffffffffee826968bb <|
  consChunk 288 0x8000000000000002eab819127ffffffffffffffc05472d537ffffffffffffffa84690ef1 <|
  consChunk 288 0x7ffffffffffffffe4f970a6e800000000000000192d97b8c7ffffffffffffffdb5a90d43 <|
  consChunk 288 0x8000000000000000cdf7566a7fffffffffffffff241a9f0080000000000000019d622c33 <|
  consChunk 288 0x7fffffffffffffff57a497d77fffffffffffffff60ff5f1a8000000000000000cc447ad1 <|
  consChunk 288 0x7fffffffffffffffcd5dfe548000000000000000bc1f823a7ffffffffffffffffef23b0d <|
  consChunk 288 0x7fffffffffffffffe8b7ef1c8000000000000000711924927fffffffffffffff9f16a9c7 <|
  consChunk 288 0x7fffffffffffffffac7be73c7fffffffffffffffe75159317fffffffffffffff889eacca <|
  consChunk 288 0x80000000000000008d9df91680000000000000007e7165517ffffffffffffffffc5fb172 <|
  consChunk 288 0x80000000000000005707c012800000000000000067a7c76a8000000000000000843f0ad2 <|
  consChunk 288 0x800000000000000006fbb31180000000000000003ae02a9f80000000000000004bc0c87d <|
  consChunk 288 0x80000000000000001869771a8000000000000000255c05038000000000000000307ffec6 <|
  consChunk 288 0x8000000000000000002f9454800000000000000011902709800000000000000009453c10 <|
  consChunk 288 0x8000000000000000045fa9888000000000000000024bba1e80000000000000000cf0a850 <|
  consChunk 288 0x800000000000000006372d2d8000000000000000003e1224800000000000000006c84923 <|
  consChunk 288 0x800000000000000001de99328000000000000000023bdff4800000000000000001c0d94e <|
  consChunk 288 0x800000000000000207c1a71980000000000000000135358f800000000000000000cfc1ab <|
  0x80000000000000caba30fadd80000000000006f1d9c5ae1a8000000000000001a7a326fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1328` pass. -/
theorem node1328_first : firstCheck 1328 node1328 = true := by
  cega

/-- The fields `13` to `24` of the node `1328` pass. -/
theorem node1328_second : fieldsCheck 13 12 1328 node1328 = true := by
  cega

/-- The stored value of the node `1329`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1329 : ℕ :=
  consChunk 288 0x800000000000000386f128ed800000000000001354ae34017fffffffffffffeec82ec603 <|
  consChunk 288 0x8000000000000002df12793c7ffffffffffffffc152968ab7ffffffffffffffa9a48a84d <|
  consChunk 288 0x7ffffffffffffffe56583be880000000000000018c9283587ffffffffffffffdbece28db <|
  consChunk 288 0x8000000000000000cabf48507fffffffffffffff278adeae800000000000000196ef4819 <|
  consChunk 288 0x7fffffffffffffff5a462e7f7fffffffffffffff6378f6388000000000000000c9145c64 <|
  consChunk 288 0x7fffffffffffffffce29b0d68000000000000000b9305a5f7ffffffffffffffffef874f6 <|
  consChunk 288 0x7fffffffffffffffe9130c2080000000000000006f5521857fffffffffffffffa098a78f <|
  consChunk 288 0x7fffffffffffffffadc8b5527fffffffffffffffe7b2738a7fffffffffffffff8a7b48c9 <|
  consChunk 288 0x80000000000000005fd8866c800000000000000053ebc6e67ffffffffffffffffc6f3592 <|
  consChunk 288 0x80000000000000004007f48d80000000000000004a1017dc80000000000000005b54a449 <|
  consChunk 288 0x80000000000000000571ce5d80000000000000002ddf506380000000000000003960561c <|
  consChunk 288 0x8000000000000000140bb79380000000000000001e34907f8000000000000000266abb8c <|
  consChunk 288 0x8000000000000000000b060b80000000000000000e968648800000000000000007abcda1 <|
  consChunk 288 0x80000000000000000335980080000000000000000222396680000000000000000aa52ff5 <|
  consChunk 288 0x8000000000000000051b479b8000000000000000000b1c41800000000000000005e9aef6 <|
  consChunk 288 0x800000000000000001bfff738000000000000000017c41c1800000000000000001a73863 <|
  consChunk 288 0x8000000000000001ffa90e23800000000000000001207ba48000000000000000006542b2 <|
  0x80000000000000bfc90670a180000000000006e380a508c78000000000000001a7a62b89

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1329` pass. -/
theorem node1329_first : firstCheck 1329 node1329 = true := by
  cega

/-- The fields `13` to `24` of the node `1329` pass. -/
theorem node1329_second : fieldsCheck 13 12 1329 node1329 = true := by
  cega

/-- The stored value of the node `1330`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1330 : ℕ :=
  consChunk 288 0x8000000000000003782d7472800000000000001306f64de47fffffffffffffef0d75664e <|
  consChunk 288 0x8000000000000002d311dee87ffffffffffffffc255cd51a7ffffffffffffffab06b71ca <|
  consChunk 288 0x7ffffffffffffffe5d71c4bf80000000000000018639efe87ffffffffffffffdc8493155 <|
  consChunk 288 0x8000000000000000c760f9207fffffffffffffff2b402cf9800000000000000190308d35 <|
  consChunk 288 0x7fffffffffffffff5d1992d67fffffffffffffff65e526168000000000000000c5aa75f9 <|
  consChunk 288 0x7fffffffffffffffcf1fed8e8000000000000000b62c378c7fffffffffffffffff1a6017 <|
  consChunk 288 0x7fffffffffffffffe95412c080000000000000006d6eefb07fffffffffffffffa211bb5b <|
  consChunk 288 0x7fffffffffffffffaf1a7fb77fffffffffffffffe7f92fa47fffffffffffffff8c66aef6 <|
  consChunk 288 0x80000000000000003af2c10b800000000000000033c321b47ffffffffffffffffc92dfea <|
  consChunk 288 0x8000000000000000270b1a1380000000000000002d2e2585800000000000000037e482be <|
  consChunk 288 0x80000000000000000342ff0f80000000000000001c1cf624800000000000000022ea756b <|
  consChunk 288 0x80000000000000000c189a1d8000000000000000121b903b800000000000000016ef906d <|
  consChunk 288 0x80000000000000000009dd48800000000000000008c9fbfe8000000000000000049325c3 <|
  consChunk 288 0x800000000000000001f3242f8000000000000000014013268000000000000000066b39a3 <|
  consChunk 288 0x8000000000000000031e13c58000000000000000000adfb98000000000000000038228b8 <|
  consChunk 288 0x8000000000000000010ca119800000000000000000ea074e800000000000000000f762c8 <|
  consChunk 288 0x8000000000000001f7b2bd6e800000000000000000a7a654800000000000000000442bd4 <|
  0x80000000000000acf2b3f36880000000000006d5646aad928000000000000001a7a2bd3e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1330` pass. -/
theorem node1330_first : firstCheck 1330 node1330 = true := by
  cega

/-- The fields `13` to `24` of the node `1330` pass. -/
theorem node1330_second : fieldsCheck 13 12 1330 node1330 = true := by
  cega

/-- The stored value of the node `1331`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1331 : ℕ :=
  consChunk 288 0x800000000000000369207af48000000000000012b9fb0ebc7fffffffffffffef5218173c <|
  consChunk 288 0x8000000000000002c6d8871f7ffffffffffffffc35bd8d207ffffffffffffffac6ab8a53 <|
  consChunk 288 0x7ffffffffffffffe64c695af80000000000000017fda293f7ffffffffffffffdd1fbb6d3 <|
  consChunk 288 0x8000000000000000c3e96b357fffffffffffffff2f25a1458000000000000001893f3572 <|
  consChunk 288 0x7fffffffffffffff600f972b7fffffffffffffff6844f06e8000000000000000c2184c69 <|
  consChunk 288 0x7fffffffffffffffd0352acc8000000000000000b31b3ed37fffffffffffffffff50c368 <|
  consChunk 288 0x7fffffffffffffffe98169f380000000000000006b70d5aa7fffffffffffffffa382bb3c <|
  consChunk 288 0x7fffffffffffffffb06edd7c7fffffffffffffffe82bece57fffffffffffffff8e5b5c8d <|
  consChunk 288 0x80000000000000003cacc813800000000000000037e09ba27ffffffffffffffffcc57cd6 <|
  consChunk 288 0x8000000000000000202e39ca8000000000000000284fdf8180000000000000003684ff78 <|
  consChunk 288 0x80000000000000000236ccb8800000000000000013dcc87980000000000000001a76f2fb <|
  consChunk 288 0x800000000000000006fb608b80000000000000000adca16f80000000000000000ea1a0fc <|
  consChunk 288 0x8000000000000000002cf7b7800000000000000004da43888000000000000000027e2e96 <|
  consChunk 288 0x8000000000000000019c5db48000000000000000005dc190800000000000000003acefac <|
  consChunk 288 0x800000000000000001d992638000000000000000003d50d480000000000000000185aa34 <|
  consChunk 288 0x800000000000000000563845800000000000000000faf15480000000000000000040fc48 <|
  consChunk 288 0x8000000000000001efde16fd8000000000000000002d90b5800000000000000000865b7e <|
  0x80000000000000ae788d9b8880000000000006c76ce1919c8000000000000001a79e840a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1331` pass. -/
theorem node1331_first : firstCheck 1331 node1331 = true := by
  cega

/-- The fields `13` to `24` of the node `1331` pass. -/
theorem node1331_second : fieldsCheck 13 12 1331 node1331 = true := by
  cega

/-- The stored value of the node `1332`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1332 : ℕ :=
  consChunk 288 0x80000000000000035a1188df80000000000000126dffd13e7fffffffffffffef95d6f6f4 <|
  consChunk 288 0x8000000000000002ba9ede3e7ffffffffffffffc46102cd87ffffffffffffffadcc9aa18 <|
  consChunk 288 0x7ffffffffffffffe6c2735d880000000000000017984a09a7ffffffffffffffddbb38f04 <|
  consChunk 288 0x8000000000000000c06dc3fd7fffffffffffffff33192b1980000000000000018244d0eb <|
  consChunk 288 0x7fffffffffffffff630f73a67fffffffffffffff6a99c6b48000000000000000be7aaf04 <|
  consChunk 288 0x7fffffffffffffffd156a3ea8000000000000000b00add397fffffffffffffffff90129d <|
  consChunk 288 0x7fffffffffffffffe9a54cbe8000000000000000696bb1127fffffffffffffffa4ecdd3f <|
  consChunk 288 0x7fffffffffffffffb1c1b5267fffffffffffffffe854eaf57fffffffffffffff90503799 <|
  consChunk 288 0x80000000000000006345f02c80000000000000005c97a6e87ffffffffffffffffcfea589 <|
  consChunk 288 0x800000000000000030c5f54f80000000000000003f2c30c2800000000000000058040b4a <|
  consChunk 288 0x8000000000000000032769c980000000000000001ba0b1d9800000000000000026af9ae7 <|
  consChunk 288 0x800000000000000008ce2baa80000000000000000e4cde8a800000000000000014372553 <|
  consChunk 288 0x800000000000000000579c85800000000000000005f170b48000000000000000031b86bd <|
  consChunk 288 0x8000000000000000027517bf800000000000000000339b1a8000000000000000049e37a7 <|
  consChunk 288 0x80000000000000000250eb52800000000000000000791225800000000000000001905896 <|
  consChunk 288 0x80000000000000000030bb868000000000000000019fb9fb80000000000000000018c6d4 <|
  consChunk 288 0x8000000000000001e82a7ff280000000000000000015f24e800000000000000000f4cb91 <|
  0x80000000000000af9ea36c0b80000000000006b98f6d2cf98000000000000001a79bff24

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1332` pass. -/
theorem node1332_first : firstCheck 1332 node1332 = true := by
  cega

/-- The fields `13` to `24` of the node `1332` pass. -/
theorem node1332_second : fieldsCheck 13 12 1332 node1332 = true := by
  cega

/-- The stored value of the node `1333`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1333 : ℕ :=
  consChunk 288 0x80000000000000034b53f6b480000000000000122354d08a7fffffffffffffefd866aff8 <|
  consChunk 288 0x8000000000000002aea6de2e7ffffffffffffffc560f2d8d7ffffffffffffffaf27b73cb <|
  consChunk 288 0x7ffffffffffffffe735c55e68000000000000001734ddce27ffffffffffffffde5360b9c <|
  consChunk 288 0x8000000000000000bd0695957fffffffffffffff36f322c580000000000000017b720058 <|
  consChunk 288 0x7fffffffffffffff65fc47c07fffffffffffffff6ce5433f8000000000000000baf34fb0 <|
  consChunk 288 0x7fffffffffffffffd26e7fc88000000000000000ad0ac5707fffffffffffffffffcaf969 <|
  consChunk 288 0x7fffffffffffffffe9cb8ac780000000000000006773371e7fffffffffffffffa6517989 <|
  consChunk 288 0x7fffffffffffffffb30e29bd7fffffffffffffffe880093f7fffffffffffffff923a98b0 <|
  consChunk 288 0x80000000000000008ee5039d800000000000000083a1d0e57ffffffffffffffffd349a42 <|
  consChunk 288 0x80000000000000004b0255f880000000000000005ed53263800000000000000080b863f5 <|
  consChunk 288 0x8000000000000000054e309d80000000000000002cd923f480000000000000003d5d2031 <|
  consChunk 288 0x80000000000000000fff2e9480000000000000001983fe0a800000000000000023079a1d <|
  consChunk 288 0x80000000000000000066f2cf80000000000000000b1d3bea800000000000000005e4ba70 <|
  consChunk 288 0x800000000000000003c952e3800000000000000000e2ca9d8000000000000000086f6ab8 <|
  consChunk 288 0x8000000000000000041cb33f8000000000000000008d45428000000000000000039501ba <|
  consChunk 288 0x800000000000000000b945df800000000000000002507be38000000000000000009ebb6d <|
  consChunk 288 0x8000000000000001e0976074800000000000000000739fcb800000000000000001349e55 <|
  0x80000000000000b08e1151a380000000000006abc82e0de98000000000000001a79c16ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1333` pass. -/
theorem node1333_first : firstCheck 1333 node1333 = true := by
  cega

/-- The fields `13` to `24` of the node `1333` pass. -/
theorem node1333_second : fieldsCheck 13 12 1333 node1333 = true := by
  cega

/-- The stored value of the node `1334`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1334 : ℕ :=
  consChunk 288 0x80000000000000033d34d1038000000000000011da4474fb7ffffffffffffff01981f53f <|
  consChunk 288 0x8000000000000002a32d879f7ffffffffffffffc657a43a37ffffffffffffffb077bf92e <|
  consChunk 288 0x7ffffffffffffffe7a32f09380000000000000016d48ea437ffffffffffffffdee4ce15b <|
  consChunk 288 0x8000000000000000b9ca7b067fffffffffffffff3a8ef563800000000000000174f3c846 <|
  consChunk 288 0x7fffffffffffffff68bb6b8b7fffffffffffffff6f28da618000000000000000b7a16272 <|
  consChunk 288 0x7fffffffffffffffd368939f8000000000000000aa297a517ffffffffffffffffff540ac <|
  consChunk 288 0x7fffffffffffffffe9fef90180000000000000006599a4ad7fffffffffffffffa7b1c5dd <|
  consChunk 288 0x7fffffffffffffffb44faeef7fffffffffffffffe8b834247fffffffffffffff9410a379 <|
  consChunk 288 0x80000000000000009ba3a70180000000000000008cdfd2e97ffffffffffffffffd5e60da <|
  consChunk 288 0x80000000000000005940b28e80000000000000006d3670c180000000000000008f214825 <|
  consChunk 288 0x800000000000000006e612758000000000000000394aa79480000000000000004bc8cadf <|
  consChunk 288 0x8000000000000000169cc0c18000000000000000234098cd80000000000000002edd97e4 <|
  consChunk 288 0x8000000000000000004e6ea88000000000000000101790dc8000000000000000088d232f <|
  consChunk 288 0x80000000000000000480aa11800000000000000001da83e280000000000000000bf8ee64 <|
  consChunk 288 0x800000000000000005c085108000000000000000006969ef800000000000000005e8ca73 <|
  consChunk 288 0x8000000000000000017ea9a98000000000000000027bce01800000000000000001642354 <|
  consChunk 288 0x8000000000000001d924239b800000000000000000f94942800000000000000001115eba <|
  0x80000000000000c3d2ea6572800000000000069e16cd42438000000000000001a79ed8f7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1334` pass. -/
theorem node1334_first : firstCheck 1334 node1334 = true := by
  cega

/-- The fields `13` to `24` of the node `1334` pass. -/
theorem node1334_second : fieldsCheck 13 12 1334 node1334 = true := by
  cega

/-- The stored value of the node `1335`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1335 : ℕ :=
  consChunk 288 0x80000000000000032fea18e88000000000000011930225817ffffffffffffff058f97287 <|
  consChunk 288 0x8000000000000002985d9dfa7ffffffffffffffc742468597ffffffffffffffb1b9adc30 <|
  consChunk 288 0x7ffffffffffffffe8087565e800000000000000167832adc7ffffffffffffffdf6d1f230 <|
  consChunk 288 0x8000000000000000b6c932c77fffffffffffffff3dd30a2d80000000000000016ee9cecf <|
  consChunk 288 0x7fffffffffffffff6b3a31917fffffffffffffff7165947e8000000000000000b49adecf <|
  consChunk 288 0x7fffffffffffffffd436b9918000000000000000a7712662800000000000000000066cbe <|
  consChunk 288 0x7fffffffffffffffea4720bb800000000000000063ebcdb67fffffffffffffffa90e9951 <|
  consChunk 288 0x7fffffffffffffffb583084d7fffffffffffffffe9050ef07fffffffffffffff95cb6b89 <|
  consChunk 288 0x80000000000000007ef9b55b800000000000000070aac5087ffffffffffffffffd75b1bf <|
  consChunk 288 0x80000000000000004fcc4f5c80000000000000005e7847518000000000000000775c6057 <|
  consChunk 288 0x8000000000000000069f5229800000000000000036bec0c9800000000000000046195169 <|
  consChunk 288 0x8000000000000000173826f080000000000000002382ad7d80000000000000002dfd0545 <|
  consChunk 288 0x800000000000000000220590800000000000000010c9f4a3800000000000000008e5a35b <|
  consChunk 288 0x8000000000000000040459088000000000000000024f37c780000000000000000c530bba <|
  consChunk 288 0x800000000000000005e3c2898000000000000000002ac66d800000000000000006a242e2 <|
  consChunk 288 0x800000000000000001deb0bf800000000000000001fde238800000000000000001c6c077 <|
  consChunk 288 0x8000000000000001d1d03762800000000000000001391a3b800000000000000000a7dc70 <|
  0x80000000000000d5f5f2efbd800000000000069083751a528000000000000001a7a22ed1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1335` pass. -/
theorem node1335_first : firstCheck 1335 node1335 = true := by
  cega

/-- The fields `13` to `24` of the node `1335` pass. -/
theorem node1335_second : fieldsCheck 13 12 1335 node1335 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

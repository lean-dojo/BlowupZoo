/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0218
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1840` to `1847` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1840` to `1847`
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

* `node1840` to `node1847`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1840_first`, `_second` to `node1847_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1840`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1840 : ℕ :=
  consChunk 288 0x800000000000000000074cef8000000000000000003e8b397fffffffffffffffffc8851d <|
  consChunk 288 0x800000000000000000064c1b7ffffffffffffffffff648847ffffffffffffffffff194dc <|
  consChunk 288 0x7ffffffffffffffffffd8419800000000000000000041cb07ffffffffffffffffffb45d5 <|
  consChunk 288 0x80000000000000000001577f7fffffffffffffffffff359580000000000000000002c1d9 <|
  consChunk 288 0x7fffffffffffffffffff53f17ffffffffffffffffffdce2180000000000000000000e321 <|
  consChunk 288 0x800000000000000000008e50800000000000000000019d1080000000000000000000bd52 <|
  consChunk 288 0x7fffffffffffffffffff05588000000000000000000078f67ffffffffffffffffffea492 <|
  consChunk 288 0x7fffffffffffffffffff2bb57fffffffffffffffffff0c917fffffffffffffffffff0943 <|
  consChunk 288 0x800000000000000060f3e3c38000000000000000596032ec800000000000000000008604 <|
  consChunk 288 0x80000000000000003504c96880000000000000004227b0cd8000000000000000585fbbf9 <|
  consChunk 288 0x800000000000000003f4b65a8000000000000000209e806e80000000000000002c264072 <|
  consChunk 288 0x80000000000000000c4756198000000000000000138ac90280000000000000001a76bbf0 <|
  consChunk 288 0x8000000000000000003b824b800000000000000008ad3114800000000000000004a4c2eb <|
  consChunk 288 0x800000000000000002adab72800000000000000000ddf3f38000000000000000067f77d5 <|
  consChunk 288 0x8000000000000000032022d080000000000000000051110f800000000000000003065eb0 <|
  consChunk 288 0x800000000000000000b09bf18000000000000000018e6087800000000000000000a232cd <|
  consChunk 288 0x8000000000000000000700e180000000000000000072ca02800000000000000000bdd9b7 <|
  0x8000000000000001b737b36c800000000000000da1ec7501800000000000000000153dce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1840` pass. -/
theorem node1840_first : firstCheck 1840 node1840 = true := by
  cega

/-- The fields `13` to `24` of the node `1840` pass. -/
theorem node1840_second : fieldsCheck 13 12 1840 node1840 = true := by
  cega

/-- The stored value of the node `1841`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1841 : ℕ :=
  consChunk 288 0x8000000000000000000538fa8000000000000000003a70467fffffffffffffffffcc3d83 <|
  consChunk 288 0x80000000000000000004a30f7ffffffffffffffffff825c97ffffffffffffffffff3bcd5 <|
  consChunk 288 0x7ffffffffffffffffffecd288000000000000000000382e67ffffffffffffffffffcb658 <|
  consChunk 288 0x80000000000000000000c2eb800000000000000000001613800000000000000000019a56 <|
  consChunk 288 0x7ffffffffffffffffffff8c67ffffffffffffffffffddb448000000000000000000020b0 <|
  consChunk 288 0x80000000000000000001014a8000000000000000000136ff80000000000000000000ff01 <|
  consChunk 288 0x7ffffffffffffffffffece5280000000000000000000080b7ffffffffffffffffffeab45 <|
  consChunk 288 0x7fffffffffffffffffff4fa37ffffffffffffffffffed4fc7fffffffffffffffffff4d31 <|
  consChunk 288 0x8000000000000000950de07a8000000000000000876f831580000000000000000000b644 <|
  consChunk 288 0x800000000000000053d0dd8a8000000000000000678f144f800000000000000088bc928d <|
  consChunk 288 0x8000000000000000066de2d28000000000000000349dd85f8000000000000000469e41af <|
  consChunk 288 0x80000000000000001476b44a80000000000000002066ecf680000000000000002b7687d7 <|
  consChunk 288 0x80000000000000000050765880000000000000000e9278b2800000000000000007d0c56b <|
  consChunk 288 0x8000000000000000043c7cca8000000000000000019d7a3d80000000000000000ad9179c <|
  consChunk 288 0x8000000000000000052ed12f8000000000000000006cfe4a80000000000000000549468b <|
  consChunk 288 0x80000000000000000146aa6e80000000000000000261283480000000000000000133b7c8 <|
  consChunk 288 0x80000000000000000006c080800000000000000000d768d68000000000000000010f5552 <|
  0x8000000000000001fa39a13b800000000000000d6fd7151c80000000000000000014dc02

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1841` pass. -/
theorem node1841_first : firstCheck 1841 node1841 = true := by
  cega

/-- The fields `13` to `24` of the node `1841` pass. -/
theorem node1841_second : fieldsCheck 13 12 1841 node1841 = true := by
  cega

/-- The stored value of the node `1842`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1842 : ℕ :=
  consChunk 288 0x80000000000000000004aa8980000000000000000037f1997fffffffffffffffffce7517 <|
  consChunk 288 0x800000000000000000042e567ffffffffffffffffff8bc957ffffffffffffffffff483dd <|
  consChunk 288 0x7fffffffffffffffffff1637800000000000000000034a667ffffffffffffffffffd15be <|
  consChunk 288 0x80000000000000000000a0ca8000000000000000000040af8000000000000000000154d8 <|
  consChunk 288 0x8000000000000000000018d37ffffffffffffffffffdedb17ffffffffffffffffffffa05 <|
  consChunk 288 0x80000000000000000001101f800000000000000000011a2c800000000000000000010415 <|
  consChunk 288 0x7ffffffffffffffffffecca97ffffffffffffffffffff20d7ffffffffffffffffffeb675 <|
  consChunk 288 0x7fffffffffffffffffff5bc57ffffffffffffffffffed31f7fffffffffffffffffff5fb8 <|
  consChunk 288 0x80000000000000008fc590dc80000000000000008185457180000000000000000000ba78 <|
  consChunk 288 0x800000000000000052e73fd580000000000000006572fe35800000000000000084a20ffc <|
  consChunk 288 0x8000000000000000067cae8f8000000000000000351ac4128000000000000000468af39a <|
  consChunk 288 0x8000000000000000152388698000000000000000213e169580000000000000002c31de78 <|
  consChunk 288 0x80000000000000000044c83480000000000000000f2243328000000000000000081b2580 <|
  consChunk 288 0x800000000000000004301a74800000000000000001cb319980000000000000000b36b8db <|
  consChunk 288 0x8000000000000000055950ef8000000000000000005c68b9800000000000000005a250b1 <|
  consChunk 288 0x8000000000000000016c1b4180000000000000000248fb7b800000000000000001596c07 <|
  consChunk 288 0x800000000000000000068215800000000000000000efdc72800000000000000000f544ae <|
  0x8000000000000002227b5f17800000000000000d346d24e5800000000000000000147b6d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1842` pass. -/
theorem node1842_first : firstCheck 1842 node1842 = true := by
  cega

/-- The fields `13` to `24` of the node `1842` pass. -/
theorem node1842_second : fieldsCheck 13 12 1842 node1842 = true := by
  cega

/-- The stored value of the node `1843`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1843 : ℕ :=
  consChunk 288 0x800000000000000000059a8b8000000000000000003708167fffffffffffffffffcf331c <|
  consChunk 288 0x80000000000000000004e8697ffffffffffffffffff812bf7ffffffffffffffffff3f023 <|
  consChunk 288 0x7ffffffffffffffffffe63f18000000000000000000371837ffffffffffffffffffc68e1 <|
  consChunk 288 0x80000000000000000000eef27fffffffffffffffffffb8b080000000000000000001ed60 <|
  consChunk 288 0x7fffffffffffffffffffb6797ffffffffffffffffffe0555800000000000000000006c62 <|
  consChunk 288 0x80000000000000000000bc9f80000000000000000001454380000000000000000000cdb7 <|
  consChunk 288 0x7ffffffffffffffffffeff5d8000000000000000000035637ffffffffffffffffffec60c <|
  consChunk 288 0x7fffffffffffffffffff50867fffffffffffffffffff05fe7fffffffffffffffffff41b6 <|
  consChunk 288 0x80000000000000005581b94980000000000000004c919d32800000000000000000009367 <|
  consChunk 288 0x8000000000000000331c905680000000000000003d9eaf4580000000000000004f80281e <|
  consChunk 288 0x80000000000000000414b4c4800000000000000021c379dd80000000000000002c0f2e2d <|
  consChunk 288 0x80000000000000000dc6fddc80000000000000001566d2e280000000000000001c12c004 <|
  consChunk 288 0x8000000000000000002210c6800000000000000009eb7130800000000000000005486950 <|
  consChunk 288 0x80000000000000000293831980000000000000000141ec0f8000000000000000074f06be <|
  consChunk 288 0x8000000000000000037efe5b8000000000000000002cf64d800000000000000003c9b60e <|
  consChunk 288 0x80000000000000000102cfc580000000000000000159ff4e800000000000000000f496c0 <|
  consChunk 288 0x800000000000000000064593800000000000000000a81b408000000000000000008547a1 <|
  0x8000000000000001dc9d1804800000000000000cf2175b35800000000000000000141c0a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1843` pass. -/
theorem node1843_first : firstCheck 1843 node1843 = true := by
  cega

/-- The fields `13` to `24` of the node `1843` pass. -/
theorem node1843_second : fieldsCheck 13 12 1843 node1843 = true := by
  cega

/-- The stored value of the node `1844`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1844 : ℕ :=
  consChunk 288 0x80000000000000000007b0758000000000000000003759817fffffffffffffffffcecc6f <|
  consChunk 288 0x800000000000000000068b457ffffffffffffffffff6723c7ffffffffffffffffff25144 <|
  consChunk 288 0x7ffffffffffffffffffcf0ad80000000000000000003e2517ffffffffffffffffffaedc9 <|
  consChunk 288 0x8000000000000000000193437ffffffffffffffffffea793800000000000000000033088 <|
  consChunk 288 0x7ffffffffffffffffffeeffd7ffffffffffffffffffe20db80000000000000000001544e <|
  consChunk 288 0x800000000000000000001daf80000000000000000001a7a28000000000000000000069d9 <|
  consChunk 288 0x7fffffffffffffffffff5a2580000000000000000000bd547ffffffffffffffffffed8ee <|
  consChunk 288 0x7fffffffffffffffffff33457fffffffffffffffffff613e7ffffffffffffffffffefe62 <|
  consChunk 288 0x8000000000000000167ac93e8000000000000000146c20d0800000000000000000004b28 <|
  consChunk 288 0x80000000000000000eda4f42800000000000000011147fc8800000000000000015562f05 <|
  consChunk 288 0x80000000000000000132bb0780000000000000000aba55b780000000000000000d300463 <|
  consChunk 288 0x800000000000000004849ab5800000000000000006b902ce80000000000000000874917f <|
  consChunk 288 0x80000000000000000004e2368000000000000000034724f9800000000000000001b158d9 <|
  consChunk 288 0x800000000000000000bd1300800000000000000000740fa4800000000000000002634c09 <|
  consChunk 288 0x8000000000000000012c35c580000000000000000005bb71800000000000000001491a03 <|
  consChunk 288 0x80000000000000000063256c8000000000000000005a0413800000000000000000593785 <|
  consChunk 288 0x800000000000000000060aec8000000000000000003baef58000000000000000001c132a <|
  0x8000000000000001a6407e34800000000000000cc0ce5a8580000000000000000013bdda

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1844` pass. -/
theorem node1844_first : firstCheck 1844 node1844 = true := by
  cega

/-- The fields `13` to `24` of the node `1844` pass. -/
theorem node1844_second : fieldsCheck 13 12 1844 node1844 = true := by
  cega

/-- The stored value of the node `1845`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1845 : ℕ :=
  consChunk 288 0x8000000000000000000a5844800000000000000000384ed87fffffffffffffffffcdce85 <|
  consChunk 288 0x80000000000000000008a1d37ffffffffffffffffff456b77ffffffffffffffffff02c7f <|
  consChunk 288 0x7ffffffffffffffffffb1dee80000000000000000004781b7ffffffffffffffffff90c45 <|
  consChunk 288 0x8000000000000000000262247ffffffffffffffffffd52b980000000000000000004c850 <|
  consChunk 288 0x7ffffffffffffffffffdf8027ffffffffffffffffffe3e07800000000000000000027668 <|
  consChunk 288 0x7fffffffffffffffffff599980000000000000000002257b7fffffffffffffffffffefb7 <|
  consChunk 288 0x7fffffffffffffffffffc8858000000000000000000167367ffffffffffffffffffeed43 <|
  consChunk 288 0x7fffffffffffffffffff0d017fffffffffffffffffffd0437ffffffffffffffffffea87e <|
  consChunk 288 0x800000000000000006f40fdd800000000000000007a7fea97ffffffffffffffffffff297 <|
  consChunk 288 0x8000000000000000044dde03800000000000000004cf47c780000000000000000665a9f6 <|
  consChunk 288 0x80000000000000000038f92f8000000000000000033d8a6f800000000000000003a2f5b0 <|
  consChunk 288 0x8000000000000000011618918000000000000000016b0dca8000000000000000019cad4b <|
  consChunk 288 0x8000000000000000000546ee800000000000000000bfc39380000000000000000052577f <|
  consChunk 288 0x80000000000000000033d1b18000000000000000000cd8038000000000000000008e1f7e <|
  consChunk 288 0x800000000000000000523bb18000000000000000000713c780000000000000000035d1f7 <|
  consChunk 288 0x80000000000000000012a24b8000000000000000001d58e1800000000000000000087378 <|
  consChunk 288 0x80000000000000000005d2158000000000000000000473468000000000000000001104d0 <|
  0x8000000000000001ae9f6d90800000000000000ca66ab3b98000000000000000001360d8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1845` pass. -/
theorem node1845_first : firstCheck 1845 node1845 = true := by
  cega

/-- The fields `13` to `24` of the node `1845` pass. -/
theorem node1845_second : fieldsCheck 13 12 1845 node1845 = true := by
  cega

/-- The stored value of the node `1846`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1846 : ℕ :=
  consChunk 288 0x8000000000000000000ce49b80000000000000000039370d7fffffffffffffffffccdee5 <|
  consChunk 288 0x8000000000000000000aa2e17ffffffffffffffffff251187fffffffffffffffffee1e06 <|
  consChunk 288 0x7ffffffffffffffffff95de78000000000000000000507d97ffffffffffffffffff73df9 <|
  consChunk 288 0x80000000000000000003288e7ffffffffffffffffffc0b69800000000000000000064feb <|
  consChunk 288 0x7ffffffffffffffffffd09dd7ffffffffffffffffffe5a39800000000000000000038d19 <|
  consChunk 288 0x7ffffffffffffffffffe9d3b800000000000000000029e3d7fffffffffffffffffff7a83 <|
  consChunk 288 0x800000000000000000003281800000000000000000020a667fffffffffffffffffff00e0 <|
  consChunk 288 0x7ffffffffffffffffffee847800000000000000000003ae67ffffffffffffffffffe5607 <|
  consChunk 288 0x80000000000000003416e4fd8000000000000000312092457fffffffffffffffffff9d79 <|
  consChunk 288 0x80000000000000001c76d1b880000000000000002337240d80000000000000002f59f683 <|
  consChunk 288 0x800000000000000001f76fad800000000000000011ba42d28000000000000000178c494f <|
  consChunk 288 0x80000000000000000666bae2800000000000000009f8c7e280000000000000000d4967b9 <|
  consChunk 288 0x80000000000000000022fa0a8000000000000000047b2568800000000000000002535376 <|
  consChunk 288 0x8000000000000000016c56bb80000000000000000062a37d8000000000000000035e1276 <|
  consChunk 288 0x800000000000000001ab81a080000000000000000030016b80000000000000000177a304 <|
  consChunk 288 0x800000000000000000554c68800000000000000000d7870080000000000000000045b8ac <|
  consChunk 288 0x800000000000000000059b00800000000000000000304b468000000000000000006e0bbe <|
  0x8000000000000001af9349c2800000000000000c7cb305ed800000000000000000130505

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1846` pass. -/
theorem node1846_first : firstCheck 1846 node1846 = true := by
  cega

/-- The fields `13` to `24` of the node `1846` pass. -/
theorem node1846_second : fieldsCheck 13 12 1846 node1846 = true := by
  cega

/-- The stored value of the node `1847`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1847 : ℕ :=
  consChunk 288 0x8000000000000000000eb518800000000000000000396e1b7fffffffffffffffffcc96a4 <|
  consChunk 288 0x8000000000000000000c0f7c7ffffffffffffffffff0e77a7fffffffffffffffffecb673 <|
  consChunk 288 0x7ffffffffffffffffff81a3e8000000000000000000569b07ffffffffffffffffff5f37b <|
  consChunk 288 0x80000000000000000003b7557ffffffffffffffffffb1cd6800000000000000000076a12 <|
  consChunk 288 0x7ffffffffffffffffffc5c717ffffffffffffffffffe73008000000000000000000457f6 <|
  consChunk 288 0x7ffffffffffffffffffe121780000000000000000002f3c47fffffffffffffffffff235d <|
  consChunk 288 0x8000000000000000000081ef8000000000000000000281497fffffffffffffffffff11c6 <|
  consChunk 288 0x7ffffffffffffffffffecedc800000000000000000008ad47ffffffffffffffffffe1b56 <|
  consChunk 288 0x8000000000000000790229fc80000000000000006ef244377fffffffffffffffffff5e19 <|
  consChunk 288 0x800000000000000043a8f8878000000000000000537ab02680000000000000006ec01c6f <|
  consChunk 288 0x800000000000000004ffca3280000000000000002a70965c800000000000000038b7eec9 <|
  consChunk 288 0x8000000000000000102585b480000000000000001969f02c800000000000000021eef38c <|
  consChunk 288 0x800000000000000000459d7980000000000000000b713d47800000000000000006121ac4 <|
  consChunk 288 0x80000000000000000367d1ac8000000000000000012f62ba8000000000000000088a2900 <|
  consChunk 288 0x80000000000000000420496a8000000000000000005ef889800000000000000004086976 <|
  consChunk 288 0x800000000000000000f52716800000000000000001f07624800000000000000000dee74e <|
  consChunk 288 0x8000000000000000000565a38000000000000000009b2e49800000000000000000e74900 <|
  0x8000000000000001dcb7a0fc800000000000000c3fad60e580000000000000000012aa5c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1847` pass. -/
theorem node1847_first : firstCheck 1847 node1847 = true := by
  cega

/-- The fields `13` to `24` of the node `1847` pass. -/
theorem node1847_second : fieldsCheck 13 12 1847 node1847 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

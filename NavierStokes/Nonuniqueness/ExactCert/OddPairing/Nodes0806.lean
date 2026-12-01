/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0794
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6448` to `6455` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6448` to `6455`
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

* `node6448` to `node6455`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6448_first`, `_second` to `node6455_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6448`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6448 : ℕ :=
  consChunk 288 0x7ffffffffffffffded852d277ffffffffffffffc2195fc3b80000000000000009b36f237 <|
  consChunk 288 0x7ffffffffffffffee1e5cbf78000000000000001326836058000000000000001be05c7c0 <|
  consChunk 288 0x8000000000000000ac5ff2127fffffffffffffffa64815d58000000000000000b52a490d <|
  consChunk 288 0x7fffffffffffffffd5586ab6800000000000000067a354767fffffffffffffff8d947c54 <|
  consChunk 288 0x8000000000000000457fca778000000000000000318e0e757fffffffffffffffc05df19e <|
  consChunk 288 0x8000000000000000141ef90f7fffffffffffffffccd2b8567ffffffffffffffff76b753a <|
  consChunk 288 0x800000000000000009dc82737fffffffffffffffd788054a800000000000000024976a60 <|
  consChunk 288 0x80000000000000001e4559c28000000000000000054f1c8380000000000000002489bfc8 <|
  consChunk 288 0x8000000000073e962e79c2008000000000005e3fdeba4ae57ffffffffffffffffeeedb06 <|
  consChunk 288 0x800000000000a8428013b10d8000000000015fc0eab45aa6800000000001dc115cd3fc7c <|
  consChunk 288 0x8000000000000ebafe631e928000000000003adf5f08a9868000000000008dd2e5df62fe <|
  consChunk 288 0x8000000000001248c110c81a80000000000017b78746936d800000000000335b5be071cf <|
  consChunk 288 0x800000000000045dfb8c1c0b800000000000074e23d9863080000000000003626efe864a <|
  consChunk 288 0x80000000000004bfdf033d5b800000000000001e7c3eada58000000000000844029da3a0 <|
  consChunk 288 0x80000000000002d4c24c309480000000000002588a9f0be480000000000000b9d52a7e4c <|
  consChunk 288 0x800000000000000da9ba8c908000000000000266367e795d800000000000002a18d20e09 <|
  consChunk 288 0x80000000000000000a401c74800000000000000088061b2380000000000001974b0da903 <|
  0x8000000000004b78975a49998000000000000a29a1fb002c8000000000000000282ceb77

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6448` pass. -/
theorem node6448_first : firstCheck 6448 node6448 = true := by
  cega

/-- The fields `13` to `24` of the node `6448` pass. -/
theorem node6448_second : fieldsCheck 13 12 6448 node6448 = true := by
  cega

/-- The stored value of the node `6449`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6449 : ℕ :=
  consChunk 288 0x7ffffffffffffffde50b79317ffffffffffffffc11a2f06280000000000000009de8fa12 <|
  consChunk 288 0x7ffffffffffffffedd5c3b84800000000000000137419bdc8000000000000001c524f688 <|
  consChunk 288 0x8000000000000000af1384947fffffffffffffffa4d74d748000000000000000b7fd85d2 <|
  consChunk 288 0x7fffffffffffffffd4b1b06080000000000000006940557e7fffffffffffffff8bd08c3b <|
  consChunk 288 0x80000000000000004694810b8000000000000000325d5bf97fffffffffffffffbf6713ae <|
  consChunk 288 0x80000000000000001466ed577fffffffffffffffcc057e007ffffffffffffffff7415ebf <|
  consChunk 288 0x80000000000000000a0c0cce7fffffffffffffffd6e7fedf8000000000000000253025a7 <|
  consChunk 288 0x80000000000000001ec17d6f8000000000000000056afcef8000000000000000251c3846 <|
  consChunk 288 0x8000000000075c02c32c7b058000000000005feaa2e603ed7ffffffffffffffffee5d7d7 <|
  consChunk 288 0x800000000000aada1f536b14800000000001653d76c4af0f800000000001e387f573d94f <|
  consChunk 288 0x8000000000000ef5f59cecd58000000000003bc18fd5df978000000000009000f9f8bd20 <|
  consChunk 288 0x800000000000128e038d0cf180000000000018108f0d25968000000000003420d730bc04 <|
  consChunk 288 0x8000000000000470428ce42e8000000000000768c92ce82b800000000000036ec1d8759c <|
  consChunk 288 0x80000000000004d23a233449800000000000001f2b8e277c8000000000000863258d6c01 <|
  consChunk 288 0x80000000000002df4190de7f8000000000000262597feaf280000000000000bc18efe753 <|
  consChunk 288 0x800000000000000dfecdafea800000000000026f82f53963800000000000002afb279ae3 <|
  consChunk 288 0x80000000000000000a6bead180000000000000008f1e0891800000000000019da9755947 <|
  0x8000000000004bc74e59e4a78000000000000a3ede333cf68000000000000000282e664c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6449` pass. -/
theorem node6449_first : firstCheck 6449 node6449 = true := by
  cega

/-- The fields `13` to `24` of the node `6449` pass. -/
theorem node6449_second : fieldsCheck 13 12 6449 node6449 = true := by
  cega

/-- The stored value of the node `6450`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6450 : ℕ :=
  consChunk 288 0x7ffffffffffffffddc569f0c7ffffffffffffffc015839928000000000000000a0c0a717 <|
  consChunk 288 0x7ffffffffffffffed8abd41b80000000000000013c441a348000000000000001cc77a153 <|
  consChunk 288 0x8000000000000000b1e366097fffffffffffffffa35a338e8000000000000000baee9768 <|
  consChunk 288 0x7fffffffffffffffd400601780000000000000006af0580c7fffffffffffffff89f601b6 <|
  consChunk 288 0x800000000000000047b6bfa78000000000000000332f40c17fffffffffffffffbe61930c <|
  consChunk 288 0x800000000000000014b70dc57fffffffffffffffcb301a327ffffffffffffffff71b03da <|
  consChunk 288 0x80000000000000000a3878767fffffffffffffffd63f217e800000000000000025cabcfb <|
  consChunk 288 0x80000000000000001f411fb280000000000000000583690e800000000000000025b44dc1 <|
  consChunk 288 0x8000000000077a3c734fdbd080000000000061b20cca8d587ffffffffffffffffedfddd0 <|
  consChunk 288 0x800000000000ad9340b8e5008000000000016af385ce5356800000000001eb4a676bd303 <|
  consChunk 288 0x8000000000000f33e266e3ee8000000000003cb2e192d9b0800000000000924be31e2675 <|
  consChunk 288 0x80000000000012d8b0511d8080000000000018711c8dfd6180000000000034f3924716c6 <|
  consChunk 288 0x8000000000000482bb7f11a0800000000000078634be68f9800000000000037c72c8a6f3 <|
  consChunk 288 0x80000000000004e5c024ac60800000000000001fbea326298000000000000884e60c138d <|
  consChunk 288 0x80000000000002eac5c0c603800000000000026c41fc4c4280000000000000bee110d79b <|
  consChunk 288 0x800000000000000e42cd0dd3800000000000027960baa6df800000000000002bc12bc026 <|
  consChunk 288 0x80000000000000000a9864578000000000000000936eeba280000000000001a44af96ee5 <|
  0x8000000000004c1671c586d68000000000000a544efc3fb88000000000000000282fa323

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6450` pass. -/
theorem node6450_first : firstCheck 6450 node6450 = true := by
  cega

/-- The fields `13` to `24` of the node `6450` pass. -/
theorem node6450_second : fieldsCheck 13 12 6450 node6450 = true := by
  cega

/-- The stored value of the node `6451`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6451 : ℕ :=
  consChunk 288 0x7ffffffffffffffdd36235db7ffffffffffffffbf0b0ee928000000000000000a3c1e141 <|
  consChunk 288 0x7ffffffffffffffed3d12c6e800000000000000141734a4b8000000000000001d401c366 <|
  consChunk 288 0x8000000000000000b4d2612e7fffffffffffffffa1cfb50a8000000000000000be007694 <|
  consChunk 288 0x7fffffffffffffffd343436280000000000000006cb5579e7fffffffffffffff88026ccf <|
  consChunk 288 0x800000000000000048e7f72f80000000000000003403b4a07fffffffffffffffbd4bc311 <|
  consChunk 288 0x800000000000000015106ad67fffffffffffffffca51c1617ffffffffffffffff6f90568 <|
  consChunk 288 0x80000000000000000a61370d7fffffffffffffffd58c7254800000000000000026672848 <|
  consChunk 288 0x80000000000000001fc4832180000000000000000597d116800000000000000026528a44 <|
  consChunk 288 0x80000000000799539353dc05800000000000639857e1377a7ffffffffffffffffedd64fb <|
  consChunk 288 0x800000000000b0719d545aa580000000000170e8fee3f794800000000001f3604f117a93 <|
  consChunk 288 0x8000000000000f7516a8cf418000000000003db5289e746280000000000094b6dac1cfb7 <|
  consChunk 288 0x800000000000132973cb7cd780000000000018da2283828780000000000035d52509e939 <|
  consChunk 288 0x80000000000004956463b49d80000000000007a6c37d0225800000000000038bae8cc369 <|
  consChunk 288 0x80000000000004fa9469299680000000000000203074c5d480000000000008a997cf1ef7 <|
  consChunk 288 0x80000000000002f76feb035b800000000000027642cab72780000000000000c23fee4eb1 <|
  consChunk 288 0x800000000000000e72b3386f8000000000000283e0d23873800000000000002c65ef5113 <|
  consChunk 288 0x80000000000000000ac58b73800000000000000094593d1a80000000000001ab36265854 <|
  0x8000000000004c65f99afd1a8000000000000a69f2f0d0b180000000000000002830a9db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6451` pass. -/
theorem node6451_first : firstCheck 6451 node6451 = true := by
  cega

/-- The fields `13` to `24` of the node `6451` pass. -/
theorem node6451_second : fieldsCheck 13 12 6451 node6451 = true := by
  cega

/-- The stored value of the node `6452`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6452 : ℕ :=
  consChunk 288 0x7ffffffffffffffdca3092007ffffffffffffffbdfaf06018000000000000000a6ea23c6 <|
  consChunk 288 0x7ffffffffffffffecece33da800000000000000146cd22058000000000000001dbc14351 <|
  consChunk 288 0x8000000000000000b7decc0a7fffffffffffffffa0386a6b8000000000000000c1315ecd <|
  consChunk 288 0x7fffffffffffffffd27b207680000000000000006e8e22d97fffffffffffffff85f74ad4 <|
  consChunk 288 0x80000000000000004a274780800000000000000034dacaeb7fffffffffffffffbc26add8 <|
  consChunk 288 0x8000000000000000157254867fffffffffffffffc96aec697ffffffffffffffff6daf451 <|
  consChunk 288 0x80000000000000000a86aa637fffffffffffffffd4d08c7a800000000000000027057648 <|
  consChunk 288 0x8000000000000000204b81f0800000000000000005a89732800000000000000026f69ceb <|
  consChunk 288 0x800000000007b940d8ebc146800000000000659ac85dd2cc7ffffffffffffffffede1ef4 <|
  consChunk 288 0x800000000000b37320a2832d800000000001771aba1ee6fa800000000001fbc59055154d <|
  consChunk 288 0x8000000000000fb962c069408000000000003ec75aa51c5a800000000000974011001030 <|
  consChunk 288 0x800000000000137fe9f79dcd800000000000194b136450d880000000000036c4a4275ea1 <|
  consChunk 288 0x80000000000004a83fafba3380000000000007ca3f9a8330800000000000039c595d2588 <|
  consChunk 288 0x8000000000000510a27ff6448000000000000020841733d980000000000008d10950f9f6 <|
  consChunk 288 0x80000000000003052c0222ad80000000000002805d51ea4a80000000000000c62ae5d5e1 <|
  consChunk 288 0x800000000000000e906693b8800000000000028ef972ae3b800000000000002cecb11d51 <|
  consChunk 288 0x80000000000000000af3629d8000000000000000923c411080000000000001b2670ededb <|
  0x8000000000004cb5adebc7898000000000000a7fb941739b80000000000000002831bd01

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6452` pass. -/
theorem node6452_first : firstCheck 6452 node6452 = true := by
  cega

/-- The fields `13` to `24` of the node `6452` pass. -/
theorem node6452_second : fieldsCheck 13 12 6452 node6452 = true := by
  cega

/-- The stored value of the node `6453`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6453 : ℕ :=
  consChunk 288 0x7ffffffffffffffdc0ca45d97ffffffffffffffbce5ad6e78000000000000000aa30fa16 <|
  consChunk 288 0x7ffffffffffffffec9a9ce8480000000000000014c4a5d2a8000000000000001e3ae645e <|
  consChunk 288 0x8000000000000000bb02daf97fffffffffffffff9e9678d58000000000000000c47b261f <|
  consChunk 288 0x7fffffffffffffffd1aa94d98000000000000000707696377fffffffffffffff83d9bdac <|
  consChunk 288 0x80000000000000004b71aa4f800000000000000035b4b0fa7fffffffffffffffbaf5e23a <|
  consChunk 288 0x800000000000000015da7a8e7fffffffffffffffc87d40ee7ffffffffffffffff6bf6528 <|
  consChunk 288 0x80000000000000000aaa135a7fffffffffffffffd40d8383800000000000000027a5cb50 <|
  consChunk 288 0x800000000000000020d595fc800000000000000005b6fe138000000000000000279f69c1 <|
  consChunk 288 0x800000000007d9e6ec8c08ec80000000000067b23b72f7087ffffffffffffffffee104dd <|
  consChunk 288 0x800000000000b6904ec977f38000000000017d7d1f8651ba800000000002046b282be78a <|
  consChunk 288 0x80000000000010001e8c4bdf8000000000003fe5bfe3c5c680000000000099e104cc9e32 <|
  consChunk 288 0x80000000000013dab03761d880000000000019c1fab5903580000000000037becc3d4b7f <|
  consChunk 288 0x80000000000004bb5414489c80000000000007efe9d953d780000000000003ae13c5ece3 <|
  consChunk 288 0x8000000000000527a20b211d8000000000000020c40428c080000000000008fa8ca02954 <|
  consChunk 288 0x8000000000000313b469c5cf800000000000028a9593a0fe80000000000000ca7be3aa29 <|
  consChunk 288 0x800000000000000ea23e68d0800000000000029a87f9456a800000000000002d60257583 <|
  consChunk 288 0x80000000000000000b21ec5680000000000000008e4c306e80000000000001b9d02fe9e1 <|
  0x8000000000004d0579507b578000000000000a959b88c0de80000000000000002832f593

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6453` pass. -/
theorem node6453_first : firstCheck 6453 node6453 = true := by
  cega

/-- The fields `13` to `24` of the node `6453` pass. -/
theorem node6453_second : fieldsCheck 13 12 6453 node6453 = true := by
  cega

/-- The stored value of the node `6454`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6454 : ℕ :=
  consChunk 288 0x7ffffffffffffffdb73c40447ffffffffffffffbbcc12f3c8000000000000000ad89cdad <|
  consChunk 288 0x7ffffffffffffffec46e5844800000000000000151e00f328000000000000001ebbd77dd <|
  consChunk 288 0x8000000000000000be35de0e7fffffffffffffff9ced1b238000000000000000c7d48e61 <|
  consChunk 288 0x7fffffffffffffffd0d5879f800000000000000072687dcd7fffffffffffffff81b17490 <|
  consChunk 288 0x80000000000000004cc297f480000000000000003691a6e57fffffffffffffffb9beb2fe <|
  consChunk 288 0x8000000000000000164568d97fffffffffffffffc78b37197ffffffffffffffff6a43bab <|
  consChunk 288 0x80000000000000000acd4f687fffffffffffffffd34672ab800000000000000028485b57 <|
  consChunk 288 0x80000000000000002161f62d800000000000000005c4e5d68000000000000000284b4697 <|
  consChunk 288 0x800000000007fb18c1f0274f80000000000069d49a757ea97ffffffffffffffffee48e32 <|
  consChunk 288 0x800000000000b9bdce60b5e580000000000183fe91cafb8c8000000000020d3a4f6bb2ba <|
  consChunk 288 0x80000000000010484c0deda9800000000000410ab32b5ac18000000000009c8fd9ccb01a <|
  consChunk 288 0x8000000000001437ac21c8d18000000000001a3be060870180000000000038beaa714fa0 <|
  consChunk 288 0x80000000000004ceab47bc0380000000000008169ede90f780000000000003c04d30675c <|
  consChunk 288 0x800000000000053f25649fbc8000000000000020ff822982800000000000092519ecdf2b <|
  consChunk 288 0x80000000000003229fa1ed5d8000000000000294f16e0b6280000000000000cef82f6e87 <|
  consChunk 288 0x800000000000000eb15c5cfb80000000000002a657ee9417800000000000002dcfe96028 <|
  consChunk 288 0x80000000000000000b512b2e80000000000000008a18f94e80000000000001c15d3fbd5e <|
  0x8000000000004d55582259c98000000000000aab9941a6e48000000000000000283455a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6454` pass. -/
theorem node6454_first : firstCheck 6454 node6454 = true := by
  cega

/-- The fields `13` to `24` of the node `6454` pass. -/
theorem node6454_second : fieldsCheck 13 12 6454 node6454 = true := by
  cega

/-- The stored value of the node `6455`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6455 : ℕ :=
  consChunk 288 0x7ffffffffffffffdad94ed317ffffffffffffffbaaf0663b8000000000000000b0e6a47d <|
  consChunk 288 0x7ffffffffffffffebf275dc58000000000000001578209dd8000000000000001f3e17425 <|
  consChunk 288 0x8000000000000000c16e26b27fffffffffffffff9b3febe68000000000000000cb33498a <|
  consChunk 288 0x7fffffffffffffffd00050bf8000000000000000745cef1f7fffffffffffffff7f870059 <|
  consChunk 288 0x80000000000000004e1503c580000000000000003771f40d7fffffffffffffffb8870f5c <|
  consChunk 288 0x800000000000000016af46377fffffffffffffffc6978f797ffffffffffffffff6871e71 <|
  consChunk 288 0x80000000000000000af2728c7fffffffffffffffd27ed019800000000000000028ed607e <|
  consChunk 288 0x800000000000000021efc324800000000000000005d46522800000000000000028f85832 <|
  consChunk 288 0x8000000000081ca376094cb98000000000006bf6f14fa1c37ffffffffffffffffee70506 <|
  consChunk 288 0x800000000000bceece51bd258000000000018a8b306d270b8000000000021619575bdb1c <|
  consChunk 288 0x8000000000001090cd560eaa800000000000422fcff8cf498000000000009f416e116410 <|
  consChunk 288 0x80000000000014947bc0c78c8000000000001ab5665038f780000000000039bea5c5cb9c <|
  consChunk 288 0x80000000000004e250119030800000000000083d131c174980000000000003d26181cbe4 <|
  consChunk 288 0x8000000000000556b07e9ca08000000000000021470d682f800000000000094f8658e2c8 <|
  consChunk 288 0x8000000000000331760444d5800000000000029f775d627580000000000000d35bfefba1 <|
  consChunk 288 0x800000000000000ec7781f6a80000000000002b22de6737a800000000000002e4cee1228 <|
  consChunk 288 0x80000000000000000b8121bf8000000000000000870df36380000000000001c8f76334ee <|
  0x8000000000004da553c59f318000000000000ac1b4c3c81780000000000000002835d43e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6455` pass. -/
theorem node6455_first : firstCheck 6455 node6455 = true := by
  cega

/-- The fields `13` to `24` of the node `6455` pass. -/
theorem node6455_second : fieldsCheck 13 12 6455 node6455 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

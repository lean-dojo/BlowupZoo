/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0732
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5952` to `5959` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5952` to `5959`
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

* `node5952` to `node5959`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5952_first`, `_second` to `node5959_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5952`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5952 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffb55f7fffffffffffffffffff7d3c7ffffffffffffffffffd34d7 <|
  consChunk 288 0x7fffffffffffffffffffaf138000000000000000000042a2800000000000000000005d44 <|
  consChunk 288 0x800000000000000000004a067ffffffffffffffffffff7438000000000000000000042e0 <|
  consChunk 288 0x7fffffffffffffffffffe29c8000000000000000000032377fffffffffffffffffffc750 <|
  consChunk 288 0x8000000000000000000023d07ffffffffffffffffffffb887fffffffffffffffffffd771 <|
  consChunk 288 0x800000000000000000001c867fffffffffffffffffffee27800000000000000000001250 <|
  consChunk 288 0x7fffffffffffffffffffeeec7fffffffffffffffffffe8717ffffffffffffffffffffd7d <|
  consChunk 288 0x8000000000000000000005d47ffffffffffffffffffff0a8800000000000000000000c8e <|
  consChunk 288 0x80000000000005847f5987de80000000000106bfe44ed9fa800000000000000000000d1c <|
  consChunk 288 0x800000000000000b348ddc85800000000000001a3d699e458000000000000054714465bf <|
  consChunk 288 0x800000000000001764dee83a80000000000000003510813e80000000000000036a071172 <|
  consChunk 288 0x80000000000000007b144dc68000000000000000cee7c2e280000000000000023b1aa5af <|
  consChunk 288 0x80000000000000000068622d80000000000000001a9cfcd3800000000000000012c9973d <|
  consChunk 288 0x800000000000000007073655800000000000000005b0ccb880000000000000001024c2ba <|
  consChunk 288 0x80000000000000000460de7680000000000000000e97eac58000000000000000053c61cf <|
  consChunk 288 0x80000000000000000533f17d800000000000000003894e91800000000000000012e46bb4 <|
  consChunk 288 0x800000000000000000000a3280000000000000000375460a80000000000000000560b9d2 <|
  0x8000000000002665985391c380000000000002e1d45b593180000000000000000097f37b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5952` pass. -/
theorem node5952_first : firstCheck 5952 node5952 = true := by
  cega

/-- The fields `13` to `24` of the node `5952` pass. -/
theorem node5952_second : fieldsCheck 13 12 5952 node5952 = true := by
  cega

/-- The stored value of the node `5953`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5953 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffe4c57fffffffffffffffffffab567ffffffffffffffffffd2525 <|
  consChunk 288 0x7fffffffffffffffffffd539800000000000000000001b31800000000000000000003253 <|
  consChunk 288 0x8000000000000000000029ca80000000000000000000028880000000000000000000212f <|
  consChunk 288 0x7ffffffffffffffffffff0e1800000000000000000001b557fffffffffffffffffffe363 <|
  consChunk 288 0x8000000000000000000013247ffffffffffffffffffffc867fffffffffffffffffffeaef <|
  consChunk 288 0x800000000000000000000fc87ffffffffffffffffffff729800000000000000000000a83 <|
  consChunk 288 0x7ffffffffffffffffffff5da7ffffffffffffffffffff3d07ffffffffffffffffffffe3d <|
  consChunk 288 0x8000000000000000000002ef7ffffffffffffffffffff78f800000000000000000000673 <|
  consChunk 288 0x800000000000055d28f47442800000000000ff5f3cd851c5800000000000000000000774 <|
  consChunk 288 0x800000000000000ab5a5dfbe80000000000000196396889a8000000000000051b68a2e8a <|
  consChunk 288 0x8000000000000016b58a1cad80000000000000001d31941a80000000000000033790d0ca <|
  consChunk 288 0x80000000000000006fa2e98f8000000000000000b8f772e480000000000000021b0f9887 <|
  consChunk 288 0x8000000000000000004389c1800000000000000013175b9680000000000000000e890fc4 <|
  consChunk 288 0x800000000000000004e3abb3800000000000000004df1abb80000000000000000b1a6283 <|
  consChunk 288 0x800000000000000001f8e8a580000000000000000e0022f2800000000000000002ac15a8 <|
  consChunk 288 0x8000000000000000046da4cb8000000000000000025cf5a5800000000000000011f07a04 <|
  consChunk 288 0x80000000000000000000095c800000000000000002f099ec800000000000000004ceb50c <|
  0x800000000000261ff37cbdd880000000000002d762f82816800000000000000000940be4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5953` pass. -/
theorem node5953_first : firstCheck 5953 node5953 = true := by
  cega

/-- The fields `13` to `24` of the node `5953` pass. -/
theorem node5953_second : fieldsCheck 13 12 5953 node5953 = true := by
  cega

/-- The stored value of the node `5954`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5954 : ℕ :=
  consChunk 288 0x800000000000000000001f197fffffffffffffffffffe4d67ffffffffffffffffffd094e <|
  consChunk 288 0x8000000000000000000003fc7fffffffffffffffffffea997ffffffffffffffffffffd84 <|
  consChunk 288 0x80000000000000000000026e80000000000000000000108d7ffffffffffffffffffff7da <|
  consChunk 288 0x8000000000000000000002547fffffffffffffffffffff5f8000000000000000000005ca <|
  consChunk 288 0x7ffffffffffffffffffffec37ffffffffffffffffffffdaa8000000000000000000002c9 <|
  consChunk 288 0x80000000000000000000003f800000000000000000000237800000000000000000000109 <|
  consChunk 288 0x7ffffffffffffffffffffe438000000000000000000001bc7fffffffffffffffffffff1d <|
  consChunk 288 0x7fffffffffffffffffffff5f7ffffffffffffffffffffff57ffffffffffffffffffffef6 <|
  consChunk 288 0x8000000000000536d732ba7d800000000000f820046d33b2800000000000000000000092 <|
  consChunk 288 0x800000000000000a44c5f8c48000000000000018a6b6d687800000000000004f171b8a84 <|
  consChunk 288 0x800000000000001608e05e0280000000000000000ed8e05b8000000000000003142c5349 <|
  consChunk 288 0x800000000000000067f8973a8000000000000000a8095310800000000000000203fb4364 <|
  consChunk 288 0x8000000000000000003330b380000000000000000dd456b180000000000000000b7d6ec1 <|
  consChunk 288 0x80000000000000000387a65780000000000000000447db50800000000000000007ec92ff <|
  consChunk 288 0x8000000000000000006a428a80000000000000000d85e473800000000000000000e04a2c <|
  consChunk 288 0x800000000000000003c8f62d800000000000000001aa407c8000000000000000112f5e0c <|
  consChunk 288 0x800000000000000000000894800000000000000002830c2e80000000000000000480509a <|
  0x80000000000025daa63ea67380000000000002cd11833b72800000000000000000902c53

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5954` pass. -/
theorem node5954_first : firstCheck 5954 node5954 = true := by
  cega

/-- The fields `13` to `24` of the node `5954` pass. -/
theorem node5954_second : fieldsCheck 13 12 5954 node5954 = true := by
  cega

/-- The stored value of the node `5955`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5955 : ℕ :=
  consChunk 288 0x800000000000000000005685800000000000000000001b9e7ffffffffffffffffffcee8e <|
  consChunk 288 0x80000000000000000000306b7fffffffffffffffffffbc687fffffffffffffffffffcb4d <|
  consChunk 288 0x7fffffffffffffffffffdd0b800000000000000000001de57fffffffffffffffffffd092 <|
  consChunk 288 0x8000000000000000000012e57fffffffffffffffffffe4cf80000000000000000000267b <|
  consChunk 288 0x7fffffffffffffffffffeb677ffffffffffffffffffffebf800000000000000000001974 <|
  consChunk 288 0x7ffffffffffffffffffff17e800000000000000000000cb97ffffffffffffffffffff80b <|
  consChunk 288 0x80000000000000000000063e800000000000000000000ef67ffffffffffffffffffffff0 <|
  consChunk 288 0x7ffffffffffffffffffffbfb8000000000000000000007ee7ffffffffffffffffffff7d7 <|
  consChunk 288 0x800000000000051186211ba4800000000000f10427f008dc7ffffffffffffffffffffa08 <|
  consChunk 288 0x8000000000000009f7d4c948800000000000001818dd20e5800000000000004cbac40ff5 <|
  consChunk 288 0x800000000000001561e8311e800000000000000016315dc280000000000000030e9dc874 <|
  consChunk 288 0x800000000000000068dd05f68000000000000000a4a5d5008000000000000001ff68ffa2 <|
  consChunk 288 0x800000000000000000435f8b80000000000000000e9b299f80000000000000000bb43f56 <|
  consChunk 288 0x800000000000000003ee02bc8000000000000000045eff6580000000000000000940a056 <|
  consChunk 288 0x800000000000000000fd8de980000000000000000d3996cf80000000000000000148e569 <|
  consChunk 288 0x800000000000000003aa4768800000000000000001f3d8c9800000000000000010f3badd <|
  consChunk 288 0x8000000000000000000007da8000000000000000026fbcdd800000000000000004a2bf18 <|
  0x800000000000259531443c1180000000000002c2cd3b23378000000000000000008c5904

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5955` pass. -/
theorem node5955_first : firstCheck 5955 node5955 = true := by
  cega

/-- The fields `13` to `24` of the node `5955` pass. -/
theorem node5955_second : fieldsCheck 13 12 5955 node5955 = true := by
  cega

/-- The stored value of the node `5956`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5956 : ℕ :=
  consChunk 288 0x800000000000000000007efb80000000000000000000435e7ffffffffffffffffffce086 <|
  consChunk 288 0x8000000000000000000050fd7fffffffffffffffffff9ab37fffffffffffffffffffa68b <|
  consChunk 288 0x7fffffffffffffffffffc1908000000000000000000027917fffffffffffffffffffb3cc <|
  consChunk 288 0x800000000000000000001f097fffffffffffffffffffd14b800000000000000000003e76 <|
  consChunk 288 0x7fffffffffffffffffffdd2e7fffffffffffffffffffff95800000000000000000002a19 <|
  consChunk 288 0x7fffffffffffffffffffe6a18000000000000000000014697ffffffffffffffffffff16b <|
  consChunk 288 0x800000000000000000000c228000000000000000000018ab800000000000000000000092 <|
  consChunk 288 0x7ffffffffffffffffffff982800000000000000000000dcc7ffffffffffffffffffff29f <|
  consChunk 288 0x80000000000004ecf54c8440800000000000ea0ba0a342f97ffffffffffffffffffff535 <|
  consChunk 288 0x8000000000000009c802f5058000000000000017a88b53e3800000000000004a99fb4c4d <|
  consChunk 288 0x8000000000000014c14885f280000000000000002d85fd0f80000000000000031d886901 <|
  consChunk 288 0x8000000000000000701ade7f8000000000000000ac353b29800000000000000207f4aa43 <|
  consChunk 288 0x80000000000000000065487580000000000000001437625280000000000000000e8bb1b7 <|
  consChunk 288 0x8000000000000000059ec4ec80000000000000000509b3ec80000000000000000e068ec9 <|
  consChunk 288 0x80000000000000000338b55580000000000000000d07140d800000000000000003843c8c <|
  consChunk 288 0x80000000000000000406f0b0800000000000000002eca46d8000000000000000112585c4 <|
  consChunk 288 0x80000000000000000000072d800000000000000002af33748000000000000000050750f8 <|
  0x800000000000254e8013723480000000000002b86df528f3800000000000000000889a3d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5956` pass. -/
theorem node5956_first : firstCheck 5956 node5956 = true := by
  cega

/-- The fields `13` to `24` of the node `5956` pass. -/
theorem node5956_second : fieldsCheck 13 12 5956 node5956 = true := by
  cega

/-- The stored value of the node `5957`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5957 : ℕ :=
  consChunk 288 0x8000000000000000000090af8000000000000000000054237ffffffffffffffffffce6d4 <|
  consChunk 288 0x800000000000000000005f877fffffffffffffffffff8bfc7fffffffffffffffffff9644 <|
  consChunk 288 0x7fffffffffffffffffffb51d800000000000000000002b9f7fffffffffffffffffffa701 <|
  consChunk 288 0x8000000000000000000024767fffffffffffffffffffc87a800000000000000000004932 <|
  consChunk 288 0x7fffffffffffffffffffd6c4800000000000000000000010800000000000000000003197 <|
  consChunk 288 0x7fffffffffffffffffffe1ae8000000000000000000017d37fffffffffffffffffffee63 <|
  consChunk 288 0x800000000000000000000edb800000000000000000001d088000000000000000000000e9 <|
  consChunk 288 0x7ffffffffffffffffffff86b80000000000000000000107c7ffffffffffffffffffff04a <|
  consChunk 288 0x80000000000004c8c1345595800000000000e3347f5441397ffffffffffffffffffff2fd <|
  consChunk 288 0x80000000000000099926f59e80000000000000172c0c1cbc800000000000004889f6352a <|
  consChunk 288 0x8000000000000014258d692c800000000000000041d4fd948000000000000003262ee0a9 <|
  consChunk 288 0x8000000000000000761ed6798000000000000000b372cddc80000000000000020d1bdcca <|
  consChunk 288 0x8000000000000000007b87d080000000000000001985ad7280000000000000001142d4d2 <|
  consChunk 288 0x8000000000000000071548a3800000000000000005b0e66e8000000000000000124e9198 <|
  consChunk 288 0x80000000000000000543bec880000000000000000cc690de800000000000000005b19871 <|
  consChunk 288 0x800000000000000004711242800000000000000003b8c63c8000000000000000114f777e <|
  consChunk 288 0x80000000000000000000068c800000000000000002f770fc800000000000000005480997 <|
  0x80000000000025067f7a14d280000000000002adf1f0090c80000000000000000084f071

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5957` pass. -/
theorem node5957_first : firstCheck 5957 node5957 = true := by
  cega

/-- The fields `13` to `24` of the node `5957` pass. -/
theorem node5957_second : fieldsCheck 13 12 5957 node5957 = true := by
  cega

/-- The stored value of the node `5958`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5958 : ℕ :=
  consChunk 288 0x800000000000000000008974800000000000000000004bb57ffffffffffffffffffd03cb <|
  consChunk 288 0x800000000000000000005a517fffffffffffffffffff92197fffffffffffffffffff9c70 <|
  consChunk 288 0x7fffffffffffffffffffb9228000000000000000000029837fffffffffffffffffffabb9 <|
  consChunk 288 0x8000000000000000000022897fffffffffffffffffffcb62800000000000000000004569 <|
  consChunk 288 0x7fffffffffffffffffffd8e9800000000000000000000026800000000000000000002f0c <|
  consChunk 288 0x7fffffffffffffffffffe33580000000000000000000168c7fffffffffffffffffffef48 <|
  consChunk 288 0x800000000000000000000e1c800000000000000000001b898000000000000000000000ee <|
  consChunk 288 0x7ffffffffffffffffffff8d8800000000000000000000fad7ffffffffffffffffffff120 <|
  consChunk 288 0x80000000000004a4996a8e8f800000000000dc7b75edbd727ffffffffffffffffffff3a0 <|
  consChunk 288 0x8000000000000009523bf3ba8000000000000016813b19a28000000000000046641c88b1 <|
  consChunk 288 0x80000000000000138ce2f96380000000000000004259d88f800000000000000311ad9583 <|
  consChunk 288 0x8000000000000000740aad5e8000000000000000afefa1848000000000000002005193dd <|
  consChunk 288 0x8000000000000000007263d3800000000000000019b94dda80000000000000001145bd89 <|
  consChunk 288 0x800000000000000007027ed4800000000000000005ba9f938000000000000000127da2d4 <|
  consChunk 288 0x8000000000000000056d524b80000000000000000c5d9646800000000000000005fe24ce <|
  consChunk 288 0x8000000000000000047465f0800000000000000003a3a36c800000000000000010fa401a <|
  consChunk 288 0x8000000000000000000005f7800000000000000002fa4fd080000000000000000519fd62 <|
  0x80000000000024bd4a5d5ab280000000000002a35e22340f800000000000000000815a6e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5958` pass. -/
theorem node5958_first : firstCheck 5958 node5958 = true := by
  cega

/-- The fields `13` to `24` of the node `5958` pass. -/
theorem node5958_second : fieldsCheck 13 12 5958 node5958 = true := by
  cega

/-- The stored value of the node `5959`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5959 : ℕ :=
  consChunk 288 0x800000000000000000006cb1800000000000000000002d8c7ffffffffffffffffffd346b <|
  consChunk 288 0x8000000000000000000044087fffffffffffffffffffaa357fffffffffffffffffffb601 <|
  consChunk 288 0x7fffffffffffffffffffcb638000000000000000000022117fffffffffffffffffffbf96 <|
  consChunk 288 0x800000000000000000001a417fffffffffffffffffffd86c800000000000000000003510 <|
  consChunk 288 0x7fffffffffffffffffffe2737fffffffffffffffffffffe28000000000000000000023d3 <|
  consChunk 288 0x7fffffffffffffffffffea578000000000000000000011397ffffffffffffffffffff394 <|
  consChunk 288 0x800000000000000000000a5d8000000000000000000014f98000000000000000000000aa <|
  consChunk 288 0x7ffffffffffffffffffffa94800000000000000000000bd97ffffffffffffffffffff4b1 <|
  consChunk 288 0x80000000000004806caf3a20800000000000d5dca8f749357ffffffffffffffffffff6bd <|
  consChunk 288 0x8000000000000008f29580018000000000000015a81cc1cb800000000000004427892c59 <|
  consChunk 288 0x8000000000000012f6bdde6780000000000000002e49f5ba8000000000000002df609ab6 <|
  consChunk 288 0x80000000000000006944ff218000000000000000a0c4b7358000000000000001e0aca5d1 <|
  consChunk 288 0x8000000000000000005014e18000000000000000145421b880000000000000000e4ff036 <|
  consChunk 288 0x8000000000000000056190aa80000000000000000506f1a980000000000000000e3fcaf9 <|
  consChunk 288 0x8000000000000000038f378080000000000000000bd4dfd5800000000000000004255aa8 <|
  consChunk 288 0x800000000000000003f72c6c800000000000000002b4ee768000000000000000100b89f8 <|
  consChunk 288 0x80000000000000000000056d800000000000000002a68b3a8000000000000000048a0891 <|
  0x800000000000247331caa3798000000000000298bee35dfb8000000000000000007dd60b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5959` pass. -/
theorem node5959_first : firstCheck 5959 node5959 = true := by
  cega

/-- The fields `13` to `24` of the node `5959` pass. -/
theorem node5959_second : fieldsCheck 13 12 5959 node5959 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

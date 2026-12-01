/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0201
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1704` to `1711` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1704` to `1711`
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

* `node1704` to `node1711`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1704_first`, `_second` to `node1711_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1704`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1704 : ℕ :=
  consChunk 288 0x8000000000000000020ce26780000000000000000ad2f9b47ffffffffffffffff65ae1a4 <|
  consChunk 288 0x800000000000000001ac617b7ffffffffffffffffdbe13667ffffffffffffffffceb3dd5 <|
  consChunk 288 0x7fffffffffffffffff042d54800000000000000000e19f077ffffffffffffffffeac7522 <|
  consChunk 288 0x80000000000000000077e16a7fffffffffffffffff7b65c0800000000000000000f088c8 <|
  consChunk 288 0x7fffffffffffffffff9afdb17fffffffffffffffffa9a5268000000000000000007a4024 <|
  consChunk 288 0x7fffffffffffffffffddb8a28000000000000000006b70b57ffffffffffffffffffb727c <|
  consChunk 288 0x7ffffffffffffffffff6c8f88000000000000000004441f27fffffffffffffffffcb6d5a <|
  consChunk 288 0x7fffffffffffffffffd0d8947ffffffffffffffffff664507fffffffffffffffffbbc8c7 <|
  consChunk 288 0x800000000000000019c5d9dc800000000000000016d928e77ffffffffffffffffffb47f6 <|
  consChunk 288 0x800000000000000011b5c33680000000000000001417d4b1800000000000000018bbfd46 <|
  consChunk 288 0x80000000000000000177131880000000000000000d1d3e4380000000000000000fea8aa5 <|
  consChunk 288 0x800000000000000005a2807180000000000000000854cf6180000000000000000a65139f <|
  consChunk 288 0x8000000000000000000304738000000000000000041af8138000000000000000021db389 <|
  consChunk 288 0x800000000000000000e118a180000000000000000097416e800000000000000002fac081 <|
  consChunk 288 0x800000000000000001764d5280000000000000000002abda800000000000000001a3a5ad <|
  consChunk 288 0x8000000000000000008172dd80000000000000000066885880000000000000000074daad <|
  consChunk 288 0x8000000000000000011c06c88000000000000000004e0aad8000000000000000001b481f <|
  0x80000000000001e1b4dab2c28000000000000051f214ef478000000000000001a3cbf2f7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1704` pass. -/
theorem node1704_first : firstCheck 1704 node1704 = true := by
  cega

/-- The fields `13` to `24` of the node `1704` pass. -/
theorem node1704_second : fieldsCheck 13 12 1704 node1704 = true := by
  cega

/-- The stored value of the node `1705`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1705 : ℕ :=
  consChunk 288 0x800000000000000001edfdcf80000000000000000a8495707ffffffffffffffff6a1a231 <|
  consChunk 288 0x80000000000000000193ab917ffffffffffffffffddacec17ffffffffffffffffd0db076 <|
  consChunk 288 0x7fffffffffffffffff169326800000000000000000d7f2c27ffffffffffffffffec183e0 <|
  consChunk 288 0x8000000000000000006f82637fffffffffffffffff8780f7800000000000000000dfed7d <|
  consChunk 288 0x7fffffffffffffffffa3ea507fffffffffffffffffab26028000000000000000006fb4fb <|
  consChunk 288 0x7fffffffffffffffffe397488000000000000000006573737ffffffffffffffffffeab7a <|
  consChunk 288 0x7ffffffffffffffffff438048000000000000000003e2b867fffffffffffffffffcc4604 <|
  consChunk 288 0x7fffffffffffffffffd309927ffffffffffffffffff3d2237fffffffffffffffffbfbce2 <|
  consChunk 288 0x80000000000000000d954d5580000000000000000d25c0ae7ffffffffffffffffffda7c4 <|
  consChunk 288 0x80000000000000000769b6fb800000000000000009021d4680000000000000000c3f7a29 <|
  consChunk 288 0x800000000000000000781c2b800000000000000004ee0c458000000000000000061c2439 <|
  consChunk 288 0x800000000000000001a7897280000000000000000265817780000000000000000317d7a5 <|
  consChunk 288 0x8000000000000000000b28b680000000000000000123729b8000000000000000008a9205 <|
  consChunk 288 0x8000000000000000005ceb0e80000000000000000012925a800000000000000000db4cfb <|
  consChunk 288 0x80000000000000000076df7b8000000000000000000edba280000000000000000053cd2d <|
  consChunk 288 0x80000000000000000016e02680000000000000000038a8e78000000000000000000c3833 <|
  consChunk 288 0x80000000000000000116111e80000000000000000007d0678000000000000000001ff3fe <|
  0x80000000000001e32bbe5c5c800000000000005129bb57c98000000000000001a3622d69

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1705` pass. -/
theorem node1705_first : firstCheck 1705 node1705 = true := by
  cega

/-- The fields `13` to `24` of the node `1705` pass. -/
theorem node1705_second : fieldsCheck 13 12 1705 node1705 = true := by
  cega

/-- The stored value of the node `1706`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1706 : ℕ :=
  consChunk 288 0x800000000000000001ceba2180000000000000000a36a30d7ffffffffffffffff6e7f978 <|
  consChunk 288 0x8000000000000000017aaa917ffffffffffffffffdf7cd347ffffffffffffffffd305e00 <|
  consChunk 288 0x7fffffffffffffffff293feb800000000000000000ce36d47ffffffffffffffffed6d9be <|
  consChunk 288 0x8000000000000000006705c87fffffffffffffffff93d3c5800000000000000000cf1340 <|
  consChunk 288 0x7fffffffffffffffffacff5d7fffffffffffffffffac9c3e80000000000000000064f9d8 <|
  consChunk 288 0x7fffffffffffffffffe998508000000000000000005f652a80000000000000000001f967 <|
  consChunk 288 0x7ffffffffffffffffff1930c80000000000000000037f8cd7fffffffffffffffffcd17f2 <|
  consChunk 288 0x7fffffffffffffffffd53f697ffffffffffffffffff12b367fffffffffffffffffc3bd43 <|
  consChunk 288 0x80000000000000003ace8ecc800000000000000036ed2ae08000000000000000000017bb <|
  consChunk 288 0x80000000000000001e70ba8f800000000000000026a5bf8f800000000000000034d83ea7 <|
  consChunk 288 0x8000000000000000021960dd80000000000000001215672d800000000000000018b9bd17 <|
  consChunk 288 0x800000000000000006407a76800000000000000009fc246d80000000000000000dc27efb <|
  consChunk 288 0x8000000000000000002d3abd80000000000000000452e94a80000000000000000246a296 <|
  consChunk 288 0x800000000000000001882d038000000000000000004cc35880000000000000000349e540 <|
  consChunk 288 0x800000000000000001a0206a8000000000000000003df6cb80000000000000000154ab84 <|
  consChunk 288 0x80000000000000000041a30e800000000000000000f41aca8000000000000000003391e2 <|
  consChunk 288 0x8000000000000000011037648000000000000000002595ae800000000000000000841ac4 <|
  0x80000000000001e4e8a1c56580000000000000505e2df85e8000000000000001a3100928

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1706` pass. -/
theorem node1706_first : firstCheck 1706 node1706 = true := by
  cega

/-- The fields `13` to `24` of the node `1706` pass. -/
theorem node1706_second : fieldsCheck 13 12 1706 node1706 = true := by
  cega

/-- The stored value of the node `1707`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1707 : ℕ :=
  consChunk 288 0x800000000000000001b3a39f800000000000000009edc32e7ffffffffffffffff72995cd <|
  consChunk 288 0x80000000000000000164f8757ffffffffffffffffe1141427ffffffffffffffffd4f2d63 <|
  consChunk 288 0x7fffffffffffffffff3933cb800000000000000000c58c737ffffffffffffffffee944cc <|
  consChunk 288 0x8000000000000000005fc2557fffffffffffffffff9e3b35800000000000000000c09ffb <|
  consChunk 288 0x7fffffffffffffffffb4ada47fffffffffffffffffae1a1f8000000000000000005be30f <|
  consChunk 288 0x7fffffffffffffffffee8dba8000000000000000005a20af80000000000000000004a54b <|
  consChunk 288 0x7fffffffffffffffffef7b9c80000000000000000032bb327fffffffffffffffffcdf23b <|
  consChunk 288 0x7fffffffffffffffffd733857fffffffffffffffffef12347fffffffffffffffffc7361d <|
  consChunk 288 0x80000000000000007be727e7800000000000000071801c8f80000000000000000002128f <|
  consChunk 288 0x80000000000000004391da9f8000000000000000545b28bf800000000000000070cc1202 <|
  consChunk 288 0x800000000000000005015fff8000000000000000298568cb80000000000000003833685e <|
  consChunk 288 0x80000000000000000f8f90b9800000000000000018bfc04e800000000000000021850ae4 <|
  consChunk 288 0x8000000000000000004d244f80000000000000000afb5fe2800000000000000005de470d <|
  consChunk 288 0x800000000000000003697b1580000000000000000114a9d28000000000000000083b4e1e <|
  consChunk 288 0x800000000000000003f748f18000000000000000006922ff800000000000000003ce4444 <|
  consChunk 288 0x800000000000000000dcf43b800000000000000001fd4074800000000000000000c9a69c <|
  consChunk 288 0x8000000000000000010a79288000000000000000008e7678800000000000000000f4a129 <|
  0x80000000000001f8d0692554800000000000004f8bbabb538000000000000001a2e99a3e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1707` pass. -/
theorem node1707_first : firstCheck 1707 node1707 = true := by
  cega

/-- The fields `13` to `24` of the node `1707` pass. -/
theorem node1707_second : fieldsCheck 13 12 1707 node1707 = true := by
  cega

/-- The stored value of the node `1708`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1708 : ℕ :=
  consChunk 288 0x800000000000000001a05100800000000000000009ad9dd27ffffffffffffffff7630fcb <|
  consChunk 288 0x800000000000000001556cf67ffffffffffffffffe242a8c7ffffffffffffffffd66e204 <|
  consChunk 288 0x7fffffffffffffffff441112800000000000000000bed81e7ffffffffffffffffef63f56 <|
  consChunk 288 0x8000000000000000005ac61c7fffffffffffffffffa507b9800000000000000000b6aae1 <|
  consChunk 288 0x7fffffffffffffffffb9ba1b7fffffffffffffffffafae0d80000000000000000055e267 <|
  consChunk 288 0x7ffffffffffffffffff189428000000000000000005652b5800000000000000000061f1a <|
  consChunk 288 0x7fffffffffffffffffee70ed8000000000000000002f4a967fffffffffffffffffcee0b7 <|
  consChunk 288 0x7fffffffffffffffffd8ae147fffffffffffffffffee07577fffffffffffffffffc9b2bf <|
  consChunk 288 0x80000000000000009b120f8a80000000000000008c74579d800000000000000000032f14 <|
  consChunk 288 0x8000000000000000580f7d0280000000000000006c54bc3d80000000000000008e8a586e <|
  consChunk 288 0x800000000000000006c9a5c0800000000000000037cd979880000000000000004a77808b <|
  consChunk 288 0x800000000000000015dcb0a880000000000000002276438380000000000000002e07f780 <|
  consChunk 288 0x80000000000000000050995980000000000000000f977f7280000000000000000857e22c <|
  consChunk 288 0x800000000000000004728d9b800000000000000001c49d6680000000000000000b966a05 <|
  consChunk 288 0x8000000000000000058b1b908000000000000000006ccfe2800000000000000005b38662 <|
  consChunk 288 0x80000000000000000167c6dd80000000000000000278f46a800000000000000001521e4d <|
  consChunk 288 0x80000000000000000104d5f8800000000000000000ebb0f3800000000000000001148cb6 <|
  0x8000000000000215cd99c503800000000000004eb17a4ecd8000000000000001a2f4f12d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1708` pass. -/
theorem node1708_first : firstCheck 1708 node1708 = true := by
  cega

/-- The fields `13` to `24` of the node `1708` pass. -/
theorem node1708_second : fieldsCheck 13 12 1708 node1708 = true := by
  cega

/-- The stored value of the node `1709`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1709 : ℕ :=
  consChunk 288 0x80000000000000000196a186800000000000000009781bfb7ffffffffffffffff792a2e5 <|
  consChunk 288 0x8000000000000000014d83ef7ffffffffffffffffe2ef80e7ffffffffffffffffd75cac0 <|
  consChunk 288 0x7fffffffffffffffff489bfd800000000000000000ba91547ffffffffffffffffefc782b <|
  consChunk 288 0x800000000000000000589d877fffffffffffffffffa75838800000000000000000b24b79 <|
  consChunk 288 0x7fffffffffffffffffbb805d7fffffffffffffffffb15f9280000000000000000053b911 <|
  consChunk 288 0x7ffffffffffffffffff20e9f80000000000000000054554d800000000000000000061c17 <|
  consChunk 288 0x7fffffffffffffffffeeb5188000000000000000002e17c17fffffffffffffffffcfe987 <|
  consChunk 288 0x7fffffffffffffffffd991d17fffffffffffffffffee4d637fffffffffffffffffcaf631 <|
  consChunk 288 0x80000000000000007e95c66d8000000000000000718a45f3800000000000000000033671 <|
  consChunk 288 0x80000000000000004b02099a80000000000000005ac95b908000000000000000758663d6 <|
  consChunk 288 0x800000000000000005f96f7f800000000000000031267918800000000000000040744487 <|
  consChunk 288 0x800000000000000013f4fb4180000000000000001f1bc58f800000000000000028f7441e <|
  consChunk 288 0x80000000000000000034b46f80000000000000000e599be9800000000000000007a88400 <|
  consChunk 288 0x800000000000000003c8ab07800000000000000001cb5fb880000000000000000a9666a4 <|
  consChunk 288 0x8000000000000000050e843d80000000000000000045ef7980000000000000000573f6dc <|
  consChunk 288 0x8000000000000000016f8338800000000000000002011ef88000000000000000015c4fbf <|
  consChunk 288 0x800000000000000000ff4d64800000000000000000f0513b800000000000000000c98d13 <|
  0x800000000000021b2c1428a0800000000000004dd22720a38000000000000001a324f17b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1709` pass. -/
theorem node1709_first : firstCheck 1709 node1709 = true := by
  cega

/-- The fields `13` to `24` of the node `1709` pass. -/
theorem node1709_second : fieldsCheck 13 12 1709 node1709 = true := by
  cega

/-- The stored value of the node `1710`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1710 : ℕ :=
  consChunk 288 0x800000000000000001965e538000000000000000094d06547ffffffffffffffff7b8875a <|
  consChunk 288 0x8000000000000000014d12527ffffffffffffffffe31d75b7ffffffffffffffffd7c17a0 <|
  consChunk 288 0x7fffffffffffffffff46f90b800000000000000000b8aaf37ffffffffffffffffefc1538 <|
  consChunk 288 0x8000000000000000005937a77fffffffffffffffffa54676800000000000000000b36271 <|
  consChunk 288 0x7fffffffffffffffffba13197fffffffffffffffffb32de780000000000000000055518d <|
  consChunk 288 0x7ffffffffffffffffff02c08800000000000000000541e2580000000000000000004a583 <|
  consChunk 288 0x7ffffffffffffffffff0400f8000000000000000002f16237fffffffffffffffffd10be4 <|
  consChunk 288 0x7fffffffffffffffffd9e1d27fffffffffffffffffefdc797fffffffffffffffffcb0741 <|
  consChunk 288 0x80000000000000003e02804d800000000000000037052282800000000000000000022ee9 <|
  consChunk 288 0x80000000000000002748c75c80000000000000002e4587b580000000000000003a75facc <|
  consChunk 288 0x8000000000000000033c84a380000000000000001b288a0180000000000000002285859e <|
  consChunk 288 0x80000000000000000b74b4c08000000000000000117f517a80000000000000001687cdd8 <|
  consChunk 288 0x8000000000000000001058548000000000000000084ef970800000000000000004635faf <|
  consChunk 288 0x800000000000000001f90af680000000000000000123fd75800000000000000006137e27 <|
  consChunk 288 0x800000000000000002eb5825800000000000000000147613800000000000000003462865 <|
  consChunk 288 0x800000000000000000ee9af7800000000000000000f8e309800000000000000000e03e97 <|
  consChunk 288 0x800000000000000000f9defa80000000000000000098b50280000000000000000051a4c9 <|
  0x80000000000001ea94e5e18b800000000000004cfff38e778000000000000001a317b818

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1710` pass. -/
theorem node1710_first : firstCheck 1710 node1710 = true := by
  cega

/-- The fields `13` to `24` of the node `1710` pass. -/
theorem node1710_second : fieldsCheck 13 12 1710 node1710 = true := by
  cega

/-- The stored value of the node `1711`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1711 : ℕ :=
  consChunk 288 0x8000000000000000019d51788000000000000000092a1bd27ffffffffffffffff7d6dc08 <|
  consChunk 288 0x8000000000000000015258567ffffffffffffffffe2ea17b7ffffffffffffffffd7bc577 <|
  consChunk 288 0x7fffffffffffffffff409db2800000000000000000b898cc7ffffffffffffffffef6a372 <|
  consChunk 288 0x8000000000000000005bed2b7fffffffffffffffff9fdc36800000000000000000b8a6e7 <|
  consChunk 288 0x7fffffffffffffffffb6342b7fffffffffffffffffb5105080000000000000000059c8d1 <|
  consChunk 288 0x7fffffffffffffffffec742f8000000000000000005542d98000000000000000000214db <|
  consChunk 288 0x7ffffffffffffffffff2c2f580000000000000000031c12c7fffffffffffffffffd2407a <|
  consChunk 288 0x7fffffffffffffffffd9c02e7ffffffffffffffffff2656b7fffffffffffffffffca2d9e <|
  consChunk 288 0x80000000000000000eca9dd280000000000000000d55790d800000000000000000005939 <|
  consChunk 288 0x80000000000000000a9140a080000000000000000badf67780000000000000000e423253 <|
  consChunk 288 0x800000000000000000d5cd1d8000000000000000082afaab8000000000000000098dd2ba <|
  consChunk 288 0x8000000000000000037195c3800000000000000004f07c35800000000000000005ff342f <|
  consChunk 288 0x80000000000000000001632b800000000000000002807dfa80000000000000000140033d <|
  consChunk 288 0x80000000000000000084601280000000000000000059b3c7800000000000000001cfcc36 <|
  consChunk 288 0x800000000000000000ea833a800000000000000000011749800000000000000000fa43b6 <|
  consChunk 288 0x80000000000000000050e48f8000000000000000003afa13800000000000000000450da0 <|
  consChunk 288 0x800000000000000000f48a4c8000000000000000002d7944800000000000000000101cce <|
  0x80000000000001ef4a105158800000000000004c4b0891d48000000000000001a2728eed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1711` pass. -/
theorem node1711_first : firstCheck 1711 node1711 = true := by
  cega

/-- The fields `13` to `24` of the node `1711` pass. -/
theorem node1711_second : fieldsCheck 13 12 1711 node1711 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0740
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6016` to `6023` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6016` to `6023`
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

* `node6016` to `node6023`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6016_first`, `_second` to `node6023_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6016`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6016 : ℕ :=
  consChunk 288 0x8000000000000000000004b97ffffffffffffffffffffe647fffffffffffffffffffd842 <|
  consChunk 288 0x80000000000000000000022d7ffffffffffffffffffffce77ffffffffffffffffffffdb3 <|
  consChunk 288 0x7ffffffffffffffffffffe1e8000000000000000000001847ffffffffffffffffffffe07 <|
  consChunk 288 0x8000000000000000000000e57ffffffffffffffffffffec88000000000000000000001d9 <|
  consChunk 288 0x7fffffffffffffffffffff107ffffffffffffffffffffff5800000000000000000000126 <|
  consChunk 288 0x7fffffffffffffffffffff4980000000000000000000009f7fffffffffffffffffffffa0 <|
  consChunk 288 0x80000000000000000000004c8000000000000000000000a37ffffffffffffffffffffffb <|
  consChunk 288 0x7fffffffffffffffffffffc68000000000000000000000547fffffffffffffffffffff8b <|
  consChunk 288 0x8000000000000011c19745ae800000000000033ef3665a647fffffffffffffffffffffb0 <|
  consChunk 288 0x8000000000000000554f645880000000000000008fbc1c258000000000000001604db5a7 <|
  consChunk 288 0x80000000000000004e64491c80000000000000001e3a31448000000000000000336afa85 <|
  consChunk 288 0x80000000000000000ce34cf08000000000000000155a569e800000000000000020747563 <|
  consChunk 288 0x8000000000000000003440ac8000000000000000087b46bb800000000000000004bd2d68 <|
  consChunk 288 0x8000000000000000029a1646800000000000000000efa1da80000000000000000644dad8 <|
  consChunk 288 0x800000000000000002e7499e800000000000000000750e4580000000000000000302bf3d <|
  consChunk 288 0x800000000000000000b7354a8000000000000000017ea5bb800000000000000000dcfe73 <|
  consChunk 288 0x80000000000000000000000380000000000000000084e3de800000000000000000b91c59 <|
  0x8000000000000cb4ec4728e38000000000000050ab067ff1800000000000000000b2ee48

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6016` pass. -/
theorem node6016_first : firstCheck 6016 node6016 = true := by
  cega

/-- The fields `13` to `24` of the node `6016` pass. -/
theorem node6016_second : fieldsCheck 13 12 6016 node6016 = true := by
  cega

/-- The stored value of the node `6017`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6017 : ℕ :=
  consChunk 288 0x8000000000000000000004117ffffffffffffffffffffee57fffffffffffffffffffdf43 <|
  consChunk 288 0x8000000000000000000001ef7ffffffffffffffffffffd4d7ffffffffffffffffffffdf0 <|
  consChunk 288 0x7ffffffffffffffffffffe5180000000000000000000014c7ffffffffffffffffffffe42 <|
  consChunk 288 0x8000000000000000000000cb7ffffffffffffffffffffeea8000000000000000000001a1 <|
  consChunk 288 0x7fffffffffffffffffffff2a7ffffffffffffffffffffff9800000000000000000000105 <|
  consChunk 288 0x7fffffffffffffffffffff5d80000000000000000000008c7fffffffffffffffffffffa9 <|
  consChunk 288 0x8000000000000000000000468000000000000000000000917ffffffffffffffffffffffd <|
  consChunk 288 0x7fffffffffffffffffffffce80000000000000000000004c7fffffffffffffffffffff9a <|
  consChunk 288 0x800000000000000d6ede1d83800000000000026eaeaaf2fe7fffffffffffffffffffffb8 <|
  consChunk 288 0x80000000000000005975ad69800000000000000089d14be5800000000000000136af5f96 <|
  consChunk 288 0x80000000000000003ceabab08000000000000000248ccd80800000000000000039da008d <|
  consChunk 288 0x80000000000000000e64d8d180000000000000001832e7108000000000000000234e05c9 <|
  consChunk 288 0x8000000000000000004c2e1e800000000000000009bce472800000000000000005659b67 <|
  consChunk 288 0x80000000000000000334c004800000000000000000eb7cfd8000000000000000073cad38 <|
  consChunk 288 0x8000000000000000036679788000000000000000008b39fa8000000000000000034d4ae2 <|
  consChunk 288 0x800000000000000000b53bab800000000000000001e96223800000000000000000c874ce <|
  consChunk 288 0x800000000000000000000002800000000000000000834146800000000000000000f67c0d <|
  0x8000000000000bd7d30885ff8000000000000046122f4128800000000000000000c53a7b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6017` pass. -/
theorem node6017_first : firstCheck 6017 node6017 = true := by
  cega

/-- The fields `13` to `24` of the node `6017` pass. -/
theorem node6017_second : fieldsCheck 13 12 6017 node6017 = true := by
  cega

/-- The stored value of the node `6018`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6018 : ℕ :=
  consChunk 288 0x80000000000000000000028c7ffffffffffffffffffffe717fffffffffffffffffffe6d6 <|
  consChunk 288 0x80000000000000000000010f7ffffffffffffffffffffe637ffffffffffffffffffffef1 <|
  consChunk 288 0x7fffffffffffffffffffff038000000000000000000000e57fffffffffffffffffffff07 <|
  consChunk 288 0x80000000000000000000007c7fffffffffffffffffffff608000000000000000000000fe <|
  consChunk 288 0x7fffffffffffffffffffff8380000000000000000000000280000000000000000000009c <|
  consChunk 288 0x7fffffffffffffffffffff9a8000000000000000000000517fffffffffffffffffffffc7 <|
  consChunk 288 0x80000000000000000000002f800000000000000000000053800000000000000000000007 <|
  consChunk 288 0x7fffffffffffffffffffffe98000000000000000000000317fffffffffffffffffffffc6 <|
  consChunk 288 0x80000000000000099c6c7fde80000000000001baf5392f637fffffffffffffffffffffce <|
  consChunk 288 0x80000000000000004a715f5480000000000000006ed6a2278000000000000000f0ae9262 <|
  consChunk 288 0x80000000000000002c3de69580000000000000001fede02e8000000000000000315cbd5b <|
  consChunk 288 0x80000000000000000c3eb233800000000000000014aa832f80000000000000001db7bea8 <|
  consChunk 288 0x800000000000000000462a738000000000000000085bc9958000000000000000049c1a35 <|
  consChunk 288 0x800000000000000002cfe4df800000000000000000be00ba80000000000000000638d911 <|
  consChunk 288 0x800000000000000002f0deba8000000000000000007949a4800000000000000002c91c2e <|
  consChunk 288 0x800000000000000000935824800000000000000001b226478000000000000000009c67b1 <|
  consChunk 288 0x8000000000000000000000028000000000000000006a2df5800000000000000000dd88db <|
  0x8000000000000aea9ebcb1df800000000000003b87285f46800000000000000000dd2c63

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6018` pass. -/
theorem node6018_first : firstCheck 6018 node6018 = true := by
  cega

/-- The fields `13` to `24` of the node `6018` pass. -/
theorem node6018_second : fieldsCheck 13 12 6018 node6018 = true := by
  cega

/-- The stored value of the node `6019`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6019 : ℕ :=
  consChunk 288 0x8000000000000000000000de7ffffffffffffffffffffdb77fffffffffffffffffffedf3 <|
  consChunk 288 0x8000000000000000000000097fffffffffffffffffffff9d80000000000000000000001f <|
  consChunk 288 0x7fffffffffffffffffffffd68000000000000000000000757fffffffffffffffffffffee <|
  consChunk 288 0x80000000000000000000001f7fffffffffffffffffffffef80000000000000000000003e <|
  consChunk 288 0x7fffffffffffffffffffffed80000000000000000000000980000000000000000000001f <|
  consChunk 288 0x7fffffffffffffffffffffe580000000000000000000000d7fffffffffffffffffffffed <|
  consChunk 288 0x80000000000000000000001080000000000000000000000a800000000000000000000010 <|
  consChunk 288 0x8000000000000000000000068000000000000000000000107ffffffffffffffffffffff8 <|
  consChunk 288 0x8000000000000006615f9c9b80000000000001279c0ceebf7fffffffffffffffffffffeb <|
  consChunk 288 0x80000000000000002c45bc73800000000000000043483150800000000000000096ab336a <|
  consChunk 288 0x80000000000000001d18ca0a8000000000000000126b831280000000000000001cc75432 <|
  consChunk 288 0x8000000000000000072ccfc680000000000000000c0eb57e800000000000000011620478 <|
  consChunk 288 0x80000000000000000026e5d4800000000000000004e15eba800000000000000002adfda0 <|
  consChunk 288 0x8000000000000000019aeda780000000000000000072b7828000000000000000039ea58e <|
  consChunk 288 0x800000000000000001b6cea680000000000000000045f91b800000000000000001a3e777 <|
  consChunk 288 0x8000000000000000005a9e32800000000000000000f5a04c800000000000000000608efd <|
  consChunk 288 0x800000000000000000000002800000000000000000403a988000000000000000007c6b81 <|
  0x80000000000009edaee551e280000000000000313ab91d7b800000000000000000fe18a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6019` pass. -/
theorem node6019_first : firstCheck 6019 node6019 = true := by
  cega

/-- The fields `13` to `24` of the node `6019` pass. -/
theorem node6019_second : fieldsCheck 13 12 6019 node6019 = true := by
  cega

/-- The stored value of the node `6020`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6020 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffffe47ffffffffffffffffffffd947ffffffffffffffffffff380 <|
  consChunk 288 0x7fffffffffffffffffffff718000000000000000000000568000000000000000000000c0 <|
  consChunk 288 0x80000000000000000000005780000000000000000000002a800000000000000000000078 <|
  consChunk 288 0x7fffffffffffffffffffffe280000000000000000000004a7fffffffffffffffffffffc4 <|
  consChunk 288 0x8000000000000000000000318000000000000000000000067fffffffffffffffffffffcd <|
  consChunk 288 0x80000000000000000000001a7fffffffffffffffffffffe680000000000000000000000c <|
  consChunk 288 0x7ffffffffffffffffffffff57fffffffffffffffffffffdc80000000000000000000000c <|
  consChunk 288 0x8000000000000000000000127ffffffffffffffffffffff4800000000000000000000012 <|
  consChunk 288 0x8000000000000003e539f33180000000000000b67fa8c6fb800000000000000000000003 <|
  consChunk 288 0x80000000000000001225d5df80000000000000001e9d297280000000000000004b09bec8 <|
  consChunk 288 0x800000000000000011288d06800000000000000006e7c64e80000000000000000b33bc05 <|
  consChunk 288 0x8000000000000000030d0908800000000000000004d4db108000000000000000071202c8 <|
  consChunk 288 0x800000000000000000080b6b8000000000000000020998bd80000000000000000118054c <|
  consChunk 288 0x8000000000000000008a1d6b80000000000000000040dc758000000000000000017ce7e3 <|
  consChunk 288 0x800000000000000000b4c32580000000000000000014e4f1800000000000000000c11e83 <|
  consChunk 288 0x80000000000000000035aabf80000000000000000049950e8000000000000000003a9431 <|
  consChunk 288 0x80000000000000000000000280000000000000000022f5b5800000000000000000204ecd <|
  0x80000000000008ea18b2c7e98000000000000027a310722c8000000000000000012bff6a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6020` pass. -/
theorem node6020_first : firstCheck 6020 node6020 = true := by
  cega

/-- The fields `13` to `24` of the node `6020` pass. -/
theorem node6020_second : fieldsCheck 13 12 6020 node6020 = true := by
  cega

/-- The stored value of the node `6021`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6021 : ℕ :=
  consChunk 288 0x8000000000000000000000167ffffffffffffffffffffe827ffffffffffffffffffff6eb <|
  consChunk 288 0x7fffffffffffffffffffff9e80000000000000000000003080000000000000000000006d <|
  consChunk 288 0x80000000000000000000004580000000000000000000001e80000000000000000000005d <|
  consChunk 288 0x7fffffffffffffffffffffe18000000000000000000000437fffffffffffffffffffffc8 <|
  consChunk 288 0x80000000000000000000002e7ffffffffffffffffffffff67fffffffffffffffffffffcd <|
  consChunk 288 0x8000000000000000000000227ffffffffffffffffffffff1800000000000000000000019 <|
  consChunk 288 0x7fffffffffffffffffffffe77fffffffffffffffffffffde7ffffffffffffffffffffff8 <|
  consChunk 288 0x8000000000000000000000027fffffffffffffffffffffe7800000000000000000000006 <|
  consChunk 288 0x80000000000000023fb783a780000000000000668758d8a480000000000000000000000e <|
  consChunk 288 0x80000000000000000ebb598c800000000000000017a837a380000000000000002e81ec5d <|
  consChunk 288 0x800000000000000009c9d5728000000000000000080738da80000000000000000b667c58 <|
  consChunk 288 0x800000000000000003a215bf800000000000000005451966800000000000000007529b60 <|
  consChunk 288 0x800000000000000000031e518000000000000000027cf30f8000000000000000014b280d <|
  consChunk 288 0x8000000000000000008cb93d8000000000000000005cb7bf800000000000000001d4539b <|
  consChunk 288 0x800000000000000000e0a287800000000000000000094921800000000000000000fc698e <|
  consChunk 288 0x8000000000000000004ccba58000000000000000004162918000000000000000004de07f <|
  consChunk 288 0x8000000000000000000000028000000000000000002e75cb80000000000000000015935e <|
  0x80000000000007f8d417897a800000000000001faf006078800000000000000001666b3c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6021` pass. -/
theorem node6021_first : firstCheck 6021 node6021 = true := by
  cega

/-- The fields `13` to `24` of the node `6021` pass. -/
theorem node6021_second : fieldsCheck 13 12 6021 node6021 = true := by
  cega

/-- The stored value of the node `6022`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6022 : ℕ :=
  consChunk 288 0x8000000000000000000001398000000000000000000000417ffffffffffffffffffff87d <|
  consChunk 288 0x80000000000000000000006a7fffffffffffffffffffff567fffffffffffffffffffff57 <|
  consChunk 288 0x7fffffffffffffffffffffb98000000000000000000000467fffffffffffffffffffffb9 <|
  consChunk 288 0x8000000000000000000000127fffffffffffffffffffffec800000000000000000000035 <|
  consChunk 288 0x7fffffffffffffffffffffef7fffffffffffffffffffffdc800000000000000000000011 <|
  consChunk 288 0x800000000000000000000004800000000000000000000024800000000000000000000015 <|
  consChunk 288 0x7fffffffffffffffffffffe680000000000000000000000a7fffffffffffffffffffffda <|
  consChunk 288 0x7fffffffffffffffffffffdd7fffffffffffffffffffffe97fffffffffffffffffffffda <|
  consChunk 288 0x80000000000000015bdaa9a7800000000000003379af366980000000000000000000000d <|
  consChunk 288 0x8000000000000000241a8ca8800000000000000030862fe68000000000000000444b7c59 <|
  consChunk 288 0x800000000000000006d40303800000000000000016d33bf180000000000000001ed3de76 <|
  consChunk 288 0x80000000000000000933bff780000000000000000df31861800000000000000012e359fd <|
  consChunk 288 0x8000000000000000001c6867800000000000000006710f3e80000000000000000364d7a1 <|
  consChunk 288 0x800000000000000001be3d47800000000000000000c51a64800000000000000004cd556e <|
  consChunk 288 0x8000000000000000024e4eed80000000000000000028ef2b800000000000000002616d94 <|
  consChunk 288 0x8000000000000000009f0f64800000000000000000f05f98800000000000000000984555 <|
  consChunk 288 0x80000000000000000000000280000000000000000062caa580000000000000000067ab01 <|
  0x800000000000070be01470c18000000000000018bce1ee7b800000000000000001ba473a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6022` pass. -/
theorem node6022_first : firstCheck 6022 node6022 = true := by
  cega

/-- The fields `13` to `24` of the node `6022` pass. -/
theorem node6022_second : fieldsCheck 13 12 6022 node6022 = true := by
  cega

/-- The stored value of the node `6023`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6023 : ℕ :=
  consChunk 288 0x80000000000000000000027c8000000000000000000001fd7ffffffffffffffffffff935 <|
  consChunk 288 0x80000000000000000000014b7ffffffffffffffffffffe617ffffffffffffffffffffe2b <|
  consChunk 288 0x7fffffffffffffffffffff1780000000000000000000007b7fffffffffffffffffffff01 <|
  consChunk 288 0x80000000000000000000004e7fffffffffffffffffffff868000000000000000000000b7 <|
  consChunk 288 0x7fffffffffffffffffffffa67fffffffffffffffffffffc5800000000000000000000063 <|
  consChunk 288 0x7fffffffffffffffffffffdc80000000000000000000005c80000000000000000000000b <|
  consChunk 288 0x7fffffffffffffffffffffeb80000000000000000000003d7fffffffffffffffffffffbe <|
  consChunk 288 0x7fffffffffffffffffffffb87ffffffffffffffffffffff17fffffffffffffffffffffac <|
  consChunk 288 0x8000000000000000f77eb1478000000000000016c8507e0e800000000000000000000007 <|
  consChunk 288 0x800000000000000041079d15800000000000000053412bdb80000000000000006d961162 <|
  consChunk 288 0x80000000000000000675cd238000000000000000291e4f36800000000000000037694624 <|
  consChunk 288 0x80000000000000000ffb9698800000000000000018caa4ea8000000000000000216f1a96 <|
  consChunk 288 0x8000000000000000003f5a5480000000000000000b401dfe800000000000000005f764f0 <|
  consChunk 288 0x80000000000000000342e63e8000000000000000013af938800000000000000008699722 <|
  consChunk 288 0x80000000000000000409ef72800000000000000000573abf800000000000000004096d9d <|
  consChunk 288 0x800000000000000000fbb024800000000000000001d438f7800000000000000000ec1ed3 <|
  consChunk 288 0x8000000000000000000000028000000000000000009f651f800000000000000000d6178d <|
  0x800000000000061b1bf8e9b180000000000000128e1e360e8000000000000000023f7945

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6023` pass. -/
theorem node6023_first : firstCheck 6023 node6023 = true := by
  cega

/-- The fields `13` to `24` of the node `6023` pass. -/
theorem node6023_second : fieldsCheck 13 12 6023 node6023 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

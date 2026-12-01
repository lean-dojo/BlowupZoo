/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0230
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1936` to `1943` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1936` to `1943`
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

* `node1936` to `node1943`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1936_first`, `_second` to `node1943_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1936`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1936 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff9b317fffffffffffffffffffe8998000000000000000000019c8 <|
  consChunk 288 0x7fffffffffffffffffffb431800000000000000000004c15800000000000000000004eb6 <|
  consChunk 288 0x8000000000000000000045e17fffffffffffffffffffe974800000000000000000004244 <|
  consChunk 288 0x7fffffffffffffffffffe1fd80000000000000000000305f7fffffffffffffffffffc4eb <|
  consChunk 288 0x8000000000000000000023547ffffffffffffffffffffb737fffffffffffffffffffd6c3 <|
  consChunk 288 0x800000000000000000001cac7fffffffffffffffffffedcf8000000000000000000011f2 <|
  consChunk 288 0x7fffffffffffffffffffefad7fffffffffffffffffffe85f7ffffffffffffffffffffcd0 <|
  consChunk 288 0x8000000000000000000005717ffffffffffffffffffff04c800000000000000000000cca <|
  consChunk 288 0x80000000000000006ebe4a19800000000000000063cfe98b800000000000000000000d67 <|
  consChunk 288 0x8000000000000000407987ec80000000000000004e957f65800000000000000066482289 <|
  consChunk 288 0x800000000000000005128902800000000000000029a44620800000000000000037163086 <|
  consChunk 288 0x800000000000000010b8821880000000000000001a37d09d800000000000000022b719aa <|
  consChunk 288 0x800000000000000000323da980000000000000000bfeb11d8000000000000000066b3c62 <|
  consChunk 288 0x8000000000000000034181be800000000000000001749582800000000000000008df4f9c <|
  consChunk 288 0x8000000000000000043aed9780000000000000000043393d80000000000000000481b77b <|
  consChunk 288 0x80000000000000000127f77b800000000000000001c15daa800000000000000001195278 <|
  consChunk 288 0x800000000000000000000a32800000000000000000c28baf800000000000000000b7bce6 <|
  0x8000000000000001eed5cbca80000000000000020f838b0b80000000000000000001b1c9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1936` pass. -/
theorem node1936_first : firstCheck 1936 node1936 = true := by
  cega

/-- The fields `13` to `24` of the node `1936` pass. -/
theorem node1936_second : fieldsCheck 13 12 1936 node1936 = true := by
  cega

/-- The stored value of the node `1937`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1937 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffcb748000000000000000000013237ffffffffffffffffffff18e <|
  consChunk 288 0x7fffffffffffffffffffda2b800000000000000000002454800000000000000000002441 <|
  consChunk 288 0x8000000000000000000025c97ffffffffffffffffffff52e800000000000000000002099 <|
  consChunk 288 0x7ffffffffffffffffffff04680000000000000000000198c7fffffffffffffffffffe112 <|
  consChunk 288 0x8000000000000000000012ad7ffffffffffffffffffffc727fffffffffffffffffffea47 <|
  consChunk 288 0x800000000000000000000fee7ffffffffffffffffffff6d4800000000000000000000a28 <|
  consChunk 288 0x7ffffffffffffffffffff6957ffffffffffffffffffff3bf7ffffffffffffffffffffd96 <|
  consChunk 288 0x80000000000000000000028f7ffffffffffffffffffff7368000000000000000000006ae <|
  consChunk 288 0x80000000000000002a66b4fe800000000000000027f69b568000000000000000000007bd <|
  consChunk 288 0x800000000000000019f80f5880000000000000001ee81cc380000000000000002783b91e <|
  consChunk 288 0x80000000000000000210bf3b8000000000000000119590bd800000000000000016934168 <|
  consChunk 288 0x8000000000000000073ec6fb80000000000000000b1c0af280000000000000000e61c586 <|
  consChunk 288 0x8000000000000000000f16448000000000000000053a55bf800000000000000002c266fe <|
  consChunk 288 0x8000000000000000014ddcd1800000000000000000ae75cf800000000000000003d6fb10 <|
  consChunk 288 0x800000000000000001d99e3c800000000000000000138d2d800000000000000002034750 <|
  consChunk 288 0x8000000000000000008ef27c800000000000000000aaab118000000000000000008518ed <|
  consChunk 288 0x80000000000000000000095c8000000000000000005a45168000000000000000003ebdd0 <|
  0x800000000000000176d8445f800000000000000204e4934a80000000000000000001a083

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1937` pass. -/
theorem node1937_first : firstCheck 1937 node1937 = true := by
  cega

/-- The fields `13` to `24` of the node `1937` pass. -/
theorem node1937_second : fieldsCheck 13 12 1937 node1937 = true := by
  cega

/-- The stored value of the node `1938`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1938 : ℕ :=
  consChunk 288 0x80000000000000000000069a80000000000000000000494a7fffffffffffffffffffbe92 <|
  consChunk 288 0x8000000000000000000008c57ffffffffffffffffffff3707fffffffffffffffffffefe5 <|
  consChunk 288 0x7ffffffffffffffffffffe8d8000000000000000000003a27ffffffffffffffffffff748 <|
  consChunk 288 0x8000000000000000000001bf7ffffffffffffffffffffda580000000000000000000038c <|
  consChunk 288 0x7ffffffffffffffffffffe4f7ffffffffffffffffffffd97800000000000000000000226 <|
  consChunk 288 0x8000000000000000000000638000000000000000000001e58000000000000000000000b0 <|
  consChunk 288 0x7ffffffffffffffffffffef88000000000000000000001ab7ffffffffffffffffffffe7b <|
  consChunk 288 0x7fffffffffffffffffffff027fffffffffffffffffffff9f7fffffffffffffffffffff2f <|
  consChunk 288 0x80000000000000000420ddf6800000000000000007d30ed18000000000000000000000d8 <|
  consChunk 288 0x8000000000000000035228e480000000000000000359bb42800000000000000004080cb4 <|
  consChunk 288 0x800000000000000000354509800000000000000002dce7fb8000000000000000030ad28e <|
  consChunk 288 0x8000000000000000012631758000000000000000017fd47e800000000000000001a2bb26 <|
  consChunk 288 0x80000000000000000000a847800000000000000000d38dab80000000000000000060d53d <|
  consChunk 288 0x80000000000000000027c1f78000000000000000001b8f20800000000000000000988ec6 <|
  consChunk 288 0x800000000000000000532174800000000000000000007b828000000000000000004d589e <|
  consChunk 288 0x8000000000000000001cee83800000000000000000108f9a80000000000000000014f75b <|
  consChunk 288 0x8000000000000000000008948000000000000000000c8709800000000000000000054f79 <|
  0x80000000000000018110a98780000000000000020eb3b4fd800000000000000000018fb7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1938` pass. -/
theorem node1938_first : firstCheck 1938 node1938 = true := by
  cega

/-- The fields `13` to `24` of the node `1938` pass. -/
theorem node1938_second : fieldsCheck 13 12 1938 node1938 = true := by
  cega

/-- The stored value of the node `1939`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1939 : ℕ :=
  consChunk 288 0x800000000000000000003ecd800000000000000000007ceb7fffffffffffffffffff8e0b <|
  consChunk 288 0x80000000000000000000350f7fffffffffffffffffffc4f77fffffffffffffffffffbe1b <|
  consChunk 288 0x7fffffffffffffffffffd9488000000000000000000011627fffffffffffffffffffd003 <|
  consChunk 288 0x8000000000000000000012557fffffffffffffffffffe322800000000000000000002451 <|
  consChunk 288 0x7fffffffffffffffffffeaf67ffffffffffffffffffffeac8000000000000000000018d7 <|
  consChunk 288 0x7ffffffffffffffffffff1a0800000000000000000000c697ffffffffffffffffffff7b4 <|
  consChunk 288 0x8000000000000000000006ee800000000000000000000ee67fffffffffffffffffffff54 <|
  consChunk 288 0x7ffffffffffffffffffffba280000000000000000000079b7ffffffffffffffffffff80e <|
  consChunk 288 0x80000000000000001bac331480000000000000001e0a47d17ffffffffffffffffffffa4c <|
  consChunk 288 0x80000000000000000f67b5c0800000000000000012cdd25b800000000000000019489663 <|
  consChunk 288 0x8000000000000000010820f8800000000000000009cdf41480000000000000000cc62c3f <|
  consChunk 288 0x80000000000000000385cdc98000000000000000056145408000000000000000070805a5 <|
  consChunk 288 0x80000000000000000012e01080000000000000000276bd25800000000000000001410c32 <|
  consChunk 288 0x800000000000000000c3d05180000000000000000035b608800000000000000001d8f376 <|
  consChunk 288 0x800000000000000000ee80b880000000000000000019ce31800000000000000000cc0107 <|
  consChunk 288 0x800000000000000000312d9780000000000000000072f15b80000000000000000025cf96 <|
  consChunk 288 0x8000000000000000000007da8000000000000000001975c58000000000000000003b5cd7 <|
  0x80000000000000018517f07180000000000000021e3aef2c800000000000000000017f63

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1939` pass. -/
theorem node1939_first : firstCheck 1939 node1939 = true := by
  cega

/-- The fields `13` to `24` of the node `1939` pass. -/
theorem node1939_second : fieldsCheck 13 12 1939 node1939 = true := by
  cega

/-- The stored value of the node `1940`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1940 : ℕ :=
  consChunk 288 0x8000000000000000000067fe80000000000000000000a1b47fffffffffffffffffff6b7a <|
  consChunk 288 0x80000000000000000000557e7fffffffffffffffffffa2fd7fffffffffffffffffff99be <|
  consChunk 288 0x7fffffffffffffffffffbde9800000000000000000001b717fffffffffffffffffffb341 <|
  consChunk 288 0x800000000000000000001e7e7fffffffffffffffffffcfaa800000000000000000003c5e <|
  consChunk 288 0x7fffffffffffffffffffdcc07fffffffffffffffffffff83800000000000000000002982 <|
  consChunk 288 0x7fffffffffffffffffffe6c280000000000000000000141c7ffffffffffffffffffff117 <|
  consChunk 288 0x800000000000000000000ccc80000000000000000000189d7ffffffffffffffffffffffa <|
  consChunk 288 0x7ffffffffffffffffffff92b800000000000000000000d7d7ffffffffffffffffffff2d4 <|
  consChunk 288 0x80000000000000005deb6a338000000000000000587f9b4c7ffffffffffffffffffff577 <|
  consChunk 288 0x8000000000000000347a3db6800000000000000040bfa2958000000000000000560699c2 <|
  consChunk 288 0x800000000000000003dd0e29800000000000000020dc280280000000000000002bf003a8 <|
  consChunk 288 0x80000000000000000c77d590800000000000000013a0665580000000000000001a313041 <|
  consChunk 288 0x80000000000000000036cce2800000000000000008d4d0a3800000000000000004ae7e35 <|
  consChunk 288 0x800000000000000002a3e63e800000000000000000e7fe9380000000000000000697c3cd <|
  consChunk 288 0x8000000000000000033010fd8000000000000000004aca1880000000000000000319c28b <|
  consChunk 288 0x800000000000000000bbe20a80000000000000000181edba800000000000000000aa1ef6 <|
  consChunk 288 0x80000000000000000000072d800000000000000000768872800000000000000000b50b4e <|
  0x8000000000000001a180ffa680000000000000021288bb8f800000000000000000016f88

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1940` pass. -/
theorem node1940_first : firstCheck 1940 node1940 = true := by
  cega

/-- The fields `13` to `24` of the node `1940` pass. -/
theorem node1940_second : fieldsCheck 13 12 1940 node1940 = true := by
  cega

/-- The stored value of the node `1941`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1941 : ℕ :=
  consChunk 288 0x800000000000000000007a6580000000000000000000afaa7fffffffffffffffffff5e4d <|
  consChunk 288 0x8000000000000000000063e87fffffffffffffffffff94057fffffffffffffffffff89d7 <|
  consChunk 288 0x7fffffffffffffffffffb191800000000000000000001fdc7fffffffffffffffffffa678 <|
  consChunk 288 0x8000000000000000000023f07fffffffffffffffffffc6e480000000000000000000472c <|
  consChunk 288 0x7fffffffffffffffffffd6597fffffffffffffffffffffff800000000000000000003105 <|
  consChunk 288 0x7fffffffffffffffffffe1cd8000000000000000000017897fffffffffffffffffffee11 <|
  consChunk 288 0x800000000000000000000f81800000000000000000001cfb800000000000000000000056 <|
  consChunk 288 0x7ffffffffffffffffffff81680000000000000000000102f7ffffffffffffffffffff07e <|
  consChunk 288 0x80000000000000009497bfe38000000000000000874a0d967ffffffffffffffffffff33c <|
  consChunk 288 0x8000000000000000542af07b80000000000000006789ae408000000000000000887b2ba4 <|
  consChunk 288 0x800000000000000006616b7b80000000000000003525911e80000000000000004700d8f0 <|
  consChunk 288 0x800000000000000014a7b7788000000000000000208fe63c80000000000000002b68c627 <|
  consChunk 288 0x8000000000000000004ee92580000000000000000eb5d77e800000000000000007d9d835 <|
  consChunk 288 0x8000000000000000043ea82c8000000000000000019ffda380000000000000000af173bb <|
  consChunk 288 0x8000000000000000053ea2348000000000000000006b37c380000000000000000552ea03 <|
  consChunk 288 0x8000000000000000014b1e9e8000000000000000025f756a800000000000000001352aa3 <|
  consChunk 288 0x80000000000000000000068c800000000000000000d746048000000000000000010eb309 <|
  0x8000000000000001e41e0e418000000000000002544c3efc800000000000000000016023

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1941` pass. -/
theorem node1941_first : firstCheck 1941 node1941 = true := by
  cega

/-- The fields `13` to `24` of the node `1941` pass. -/
theorem node1941_second : fieldsCheck 13 12 1941 node1941 = true := by
  cega

/-- The stored value of the node `1942`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1942 : ℕ :=
  consChunk 288 0x8000000000000000000073d580000000000000000000a48b7fffffffffffffffffff689a <|
  consChunk 288 0x800000000000000000005e927fffffffffffffffffff99e37fffffffffffffffffff905f <|
  consChunk 288 0x7fffffffffffffffffffb5b0800000000000000000001e1a7fffffffffffffffffffab33 <|
  consChunk 288 0x8000000000000000000022077fffffffffffffffffffc9d7800000000000000000004373 <|
  consChunk 288 0x7fffffffffffffffffffd87f800000000000000000000015800000000000000000002e80 <|
  consChunk 288 0x7fffffffffffffffffffe3538000000000000000000016457fffffffffffffffffffeef8 <|
  consChunk 288 0x800000000000000000000ebd800000000000000000001b7d80000000000000000000005f <|
  consChunk 288 0x7ffffffffffffffffffff886800000000000000000000f637ffffffffffffffffffff151 <|
  consChunk 288 0x800000000000000092dad3f48000000000000000841fcb3e7ffffffffffffffffffff3dd <|
  consChunk 288 0x8000000000000000546f66438000000000000000675598488000000000000000873f9c69 <|
  consChunk 288 0x800000000000000006851444800000000000000035f6851a800000000000000047b940e2 <|
  consChunk 288 0x8000000000000000155830f08000000000000000218ddfee80000000000000002c8daf65 <|
  consChunk 288 0x80000000000000000047614580000000000000000f42e41b800000000000000008283939 <|
  consChunk 288 0x80000000000000000442c065800000000000000001c62ff080000000000000000b517172 <|
  consChunk 288 0x800000000000000005684ff58000000000000000006073c7800000000000000005a328c8 <|
  consChunk 288 0x80000000000000000168836880000000000000000255c984800000000000000001546c66 <|
  consChunk 288 0x8000000000000000000005f7800000000000000000ec2b08800000000000000000fec037 <|
  0x80000000000000021401bfa580000000000000027f2c0ee4800000000000000000015134

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1942` pass. -/
theorem node1942_first : firstCheck 1942 node1942 = true := by
  cega

/-- The fields `13` to `24` of the node `1942` pass. -/
theorem node1942_second : fieldsCheck 13 12 1942 node1942 = true := by
  cega

/-- The stored value of the node `1943`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1943 : ℕ :=
  consChunk 288 0x8000000000000000000057b68000000000000000000083c47fffffffffffffffffff8721 <|
  consChunk 288 0x80000000000000000000482a7fffffffffffffffffffb1c37fffffffffffffffffffaa4a <|
  consChunk 288 0x7fffffffffffffffffffc80a8000000000000000000016ff7fffffffffffffffffffbf13 <|
  consChunk 288 0x8000000000000000000019c37fffffffffffffffffffd6ed800000000000000000003329 <|
  consChunk 288 0x7fffffffffffffffffffe20c7fffffffffffffffffffffd280000000000000000000234b <|
  consChunk 288 0x7fffffffffffffffffffea738000000000000000000010f47ffffffffffffffffffff346 <|
  consChunk 288 0x800000000000000000000af98000000000000000000014ed800000000000000000000020 <|
  consChunk 288 0x7ffffffffffffffffffffa44800000000000000000000b927ffffffffffffffffffff4e1 <|
  consChunk 288 0x80000000000000005a200d60800000000000000051c096b47ffffffffffffffffffff6f8 <|
  consChunk 288 0x800000000000000034f6136c80000000000000004041fd7c8000000000000000534e10c5 <|
  consChunk 288 0x8000000000000000042bf3aa8000000000000000228359a080000000000000002d68ca30 <|
  consChunk 288 0x80000000000000000decef78800000000000000015bfb1ac80000000000000001cad4b08 <|
  consChunk 288 0x80000000000000000026613b80000000000000000a000e4180000000000000000556f506 <|
  consChunk 288 0x800000000000000002abf3b48000000000000000013a7353800000000000000007633f02 <|
  consChunk 288 0x800000000000000003871e5880000000000000000033551a800000000000000003c64ccf <|
  consChunk 288 0x800000000000000000fa93038000000000000000016cbf87800000000000000000eda927 <|
  consChunk 288 0x80000000000000000000056d800000000000000000a3f5838000000000000000009226a8 <|
  0x8000000000000001d2990a168000000000000002399137e18000000000000000000142b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1943` pass. -/
theorem node1943_first : firstCheck 1943 node1943 = true := by
  cega

/-- The fields `13` to `24` of the node `1943` pass. -/
theorem node1943_second : fieldsCheck 13 12 1943 node1943 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

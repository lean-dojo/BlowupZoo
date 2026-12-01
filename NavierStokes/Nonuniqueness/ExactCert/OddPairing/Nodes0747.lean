/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0735
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5976` to `5983` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5976` to `5983`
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

* `node5976` to `node5983`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5976_first`, `_second` to `node5983_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5976`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5976 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffee807fffffffffffffffffffb4417ffffffffffffffffffeb3da <|
  consChunk 288 0x7fffffffffffffffffffe6828000000000000000000013898000000000000000000020f3 <|
  consChunk 288 0x80000000000000000000161b7fffffffffffffffffffff40800000000000000000001458 <|
  consChunk 288 0x7ffffffffffffffffffff781800000000000000000000eb87fffffffffffffffffffefdb <|
  consChunk 288 0x800000000000000000000a5a7fffffffffffffffffffff607ffffffffffffffffffff47d <|
  consChunk 288 0x8000000000000000000007cd7ffffffffffffffffffffaa2800000000000000000000503 <|
  consChunk 288 0x7ffffffffffffffffffffb557ffffffffffffffffffff93a7fffffffffffffffffffffce <|
  consChunk 288 0x8000000000000000000001ef7ffffffffffffffffffffbfe8000000000000000000003b3 <|
  consChunk 288 0x800000000000027127c5c72d80000000000074401189be1a800000000000000000000371 <|
  consChunk 288 0x80000000000000050879984f800000000000000bb731814f80000000000000257e9a1067 <|
  consChunk 288 0x800000000000000a5b76b038800000000000000022c8da9f800000000000000193160242 <|
  consChunk 288 0x80000000000000003a625dc4800000000000000061f47b0b800000000000000105d2711f <|
  consChunk 288 0x8000000000000000004d288080000000000000000e6b641b800000000000000009c77b51 <|
  consChunk 288 0x8000000000000000042000b4800000000000000002aeba2f80000000000000000931d96e <|
  consChunk 288 0x800000000000000002e90029800000000000000006a21d5380000000000000000320c872 <|
  consChunk 288 0x8000000000000000026b8092800000000000000002354f858000000000000000087816a1 <|
  consChunk 288 0x8000000000000000000000d18000000000000000019dd959800000000000000002be4b4f <|
  0x8000000000001f485f10a80980000000000001e9618f38c58000000000000000004a2acb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5976` pass. -/
theorem node5976_first : firstCheck 5976 node5976 = true := by
  cega

/-- The fields `13` to `24` of the node `5976` pass. -/
theorem node5976_second : fieldsCheck 13 12 5976 node5976 = true := by
  cega

/-- The stored value of the node `5977`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5977 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffe7d37fffffffffffffffffffaebf7ffffffffffffffffffec636 <|
  consChunk 288 0x7fffffffffffffffffffe18f800000000000000000001909800000000000000000002681 <|
  consChunk 288 0x800000000000000000001a1f7ffffffffffffffffffffd758000000000000000000018d4 <|
  consChunk 288 0x7ffffffffffffffffffff5a88000000000000000000011a37fffffffffffffffffffec2a <|
  consChunk 288 0x800000000000000000000c7f7fffffffffffffffffffff4f7ffffffffffffffffffff1f2 <|
  consChunk 288 0x8000000000000000000009687ffffffffffffffffffff9708000000000000000000005f6 <|
  consChunk 288 0x7ffffffffffffffffffffa817ffffffffffffffffffff7bd7fffffffffffffffffffffbd <|
  consChunk 288 0x8000000000000000000002527ffffffffffffffffffffb20800000000000000000000480 <|
  consChunk 288 0x8000000000000256e9d62c0e8000000000006f6247d3d4c1800000000000000000000424 <|
  consChunk 288 0x8000000000000004f9614a2c800000000000000b5b15281f800000000000002432c08b41 <|
  consChunk 288 0x8000000000000009f14914f8800000000000000036ed3c4a80000000000000019cce3cd5 <|
  consChunk 288 0x80000000000000004034b74980000000000000006c8ab76280000000000000010b8bd741 <|
  consChunk 288 0x80000000000000000065391a80000000000000001448131280000000000000000cdd8a4e <|
  consChunk 288 0x800000000000000005b6a0488000000000000000034ad79c80000000000000000d5e53f4 <|
  consChunk 288 0x80000000000000000502a13180000000000000000680aae3800000000000000005633f3f <|
  consChunk 288 0x800000000000000002f394ac8000000000000000031104b18000000000000000089dcd9a <|
  consChunk 288 0x8000000000000000000000b8800000000000000001f7ff0e800000000000000002fdf8e5 <|
  0x8000000000001ef577bd8bf180000000000001df49b695f780000000000000000047a558

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5977` pass. -/
theorem node5977_first : firstCheck 5977 node5977 = true := by
  cega

/-- The fields `13` to `24` of the node `5977` pass. -/
theorem node5977_second : fieldsCheck 13 12 5977 node5977 = true := by
  cega

/-- The stored value of the node `5978`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5978 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffe9a97fffffffffffffffffffb1f67ffffffffffffffffffed030 <|
  consChunk 288 0x7fffffffffffffffffffe35b800000000000000000001767800000000000000000002462 <|
  consChunk 288 0x8000000000000000000018867ffffffffffffffffffffdca800000000000000000001754 <|
  consChunk 288 0x7ffffffffffffffffffff65380000000000000000000108f7fffffffffffffffffffed6e <|
  consChunk 288 0x800000000000000000000bb87fffffffffffffffffffff5f7ffffffffffffffffffff2d5 <|
  consChunk 288 0x8000000000000000000008cc7ffffffffffffffffffff9d8800000000000000000000592 <|
  consChunk 288 0x7ffffffffffffffffffffadc7ffffffffffffffffffff8407fffffffffffffffffffffc8 <|
  consChunk 288 0x8000000000000000000002317ffffffffffffffffffffb73800000000000000000000439 <|
  consChunk 288 0x800000000000023d3aca9d468000000000006a9c5a987b168000000000000000000003dd <|
  consChunk 288 0x8000000000000004c95626e4800000000000000ae3ca4eb58000000000000022af01773a <|
  consChunk 288 0x80000000000000098508982e8000000000000000392fcf8a80000000000000019062657e <|
  consChunk 288 0x80000000000000003f97314e80000000000000006b463f7a800000000000000103e3cbab <|
  consChunk 288 0x8000000000000000005dec7780000000000000001512390f80000000000000000d302890 <|
  consChunk 288 0x800000000000000005c4bb808000000000000000036c086580000000000000000df47d7b <|
  consChunk 288 0x8000000000000000055a8428800000000000000006351b32800000000000000005def8c3 <|
  consChunk 288 0x8000000000000000030e992c8000000000000000030c31c0800000000000000008732fa8 <|
  consChunk 288 0x8000000000000000000000a180000000000000000208c1ec800000000000000002dc0391 <|
  0x8000000000001ea171a915e680000000000001d52a4a8c33800000000000000000453059

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5978` pass. -/
theorem node5978_first : firstCheck 5978 node5978 = true := by
  cega

/-- The fields `13` to `24` of the node `5978` pass. -/
theorem node5978_second : fieldsCheck 13 12 5978 node5978 = true := by
  cega

/-- The stored value of the node `5979`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5979 : ℕ :=
  consChunk 288 0x7ffffffffffffffffffff28c7fffffffffffffffffffbc5f7ffffffffffffffffffed2fe <|
  consChunk 288 0x7fffffffffffffffffffeab9800000000000000000000fe2800000000000000000001bec <|
  consChunk 288 0x80000000000000000000124c7fffffffffffffffffffffe08000000000000000000010e3 <|
  consChunk 288 0x7ffffffffffffffffffff90f800000000000000000000c2f7ffffffffffffffffffff2ca <|
  consChunk 288 0x8000000000000000000008897fffffffffffffffffffff8b7ffffffffffffffffffff68b <|
  consChunk 288 0x8000000000000000000006607ffffffffffffffffffffb93800000000000000000000415 <|
  consChunk 288 0x7ffffffffffffffffffffc2f7ffffffffffffffffffffa697fffffffffffffffffffffe9 <|
  consChunk 288 0x8000000000000000000001a27ffffffffffffffffffffcc080000000000000000000030d <|
  consChunk 288 0x80000000000002242c01a8fb80000000000065f21150c2d98000000000000000000002c9 <|
  consChunk 288 0x800000000000000476ead9e7800000000000000a4fddc7148000000000000020f403aa6d <|
  consChunk 288 0x800000000000000916e92796800000000000000027c23e2280000000000000016bd38909 <|
  consChunk 288 0x80000000000000003780be2980000000000000005cb83c9c8000000000000000ed1765e5 <|
  consChunk 288 0x8000000000000000003ca887800000000000000010033f5e80000000000000000a56b1bc <|
  consChunk 288 0x800000000000000004344440800000000000000002e7f27b80000000000000000a6731c0 <|
  consChunk 288 0x800000000000000003af8765800000000000000005c7728180000000000000000432a81d <|
  consChunk 288 0x8000000000000000029ae29480000000000000000225b6ff800000000000000007d65819 <|
  consChunk 288 0x80000000000000000000008c800000000000000001b9f3fd800000000000000002621aa1 <|
  0x8000000000001e4c131504e380000000000001cafe06606280000000000000000042cb4e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5979` pass. -/
theorem node5979_first : firstCheck 5979 node5979 = true := by
  cega

/-- The fields `13` to `24` of the node `5979` pass. -/
theorem node5979_second : fieldsCheck 13 12 5979 node5979 = true := by
  cega

/-- The stored value of the node `5980`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5980 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffffac7fffffffffffffffffffcb167ffffffffffffffffffed128 <|
  consChunk 288 0x7ffffffffffffffffffff56b8000000000000000000004d3800000000000000000000fa7 <|
  consChunk 288 0x80000000000000000000094f80000000000000000000030580000000000000000000077d <|
  consChunk 288 0x7ffffffffffffffffffffd068000000000000000000005d77ffffffffffffffffffffa99 <|
  consChunk 288 0x8000000000000000000003eb7fffffffffffffffffffffc57ffffffffffffffffffffbf1 <|
  consChunk 288 0x8000000000000000000002de7ffffffffffffffffffffe198000000000000000000001f1 <|
  consChunk 288 0x7ffffffffffffffffffffe157ffffffffffffffffffffd8f800000000000000000000016 <|
  consChunk 288 0x8000000000000000000000d07ffffffffffffffffffffea2800000000000000000000158 <|
  consChunk 288 0x800000000000020bebdc7357800000000000616701e95f0780000000000000000000013c <|
  consChunk 288 0x80000000000000041b4b7e028000000000000009bbe3dbf3800000000000001f2e891a7b <|
  consChunk 288 0x8000000000000008a981e41180000000000000001122fc90800000000000000142897bf0 <|
  consChunk 288 0x80000000000000002d5661dc800000000000000049edf27e8000000000000000d2d827e2 <|
  consChunk 288 0x8000000000000000001c16c8800000000000000009098228800000000000000006724806 <|
  consChunk 288 0x8000000000000000023e3721800000000000000002209a088000000000000000059bab29 <|
  consChunk 288 0x8000000000000000016572cd8000000000000000055c8186800000000000000001bd57b1 <|
  consChunk 288 0x800000000000000001e759428000000000000000011361108000000000000000070d2831 <|
  consChunk 288 0x80000000000000000000007a80000000000000000140e984800000000000000001e5323e <|
  0x8000000000001df5474b07ef80000000000001c0c3e25a5080000000000000000040773e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5980` pass. -/
theorem node5980_first : firstCheck 5980 node5980 = true := by
  cega

/-- The fields `13` to `24` of the node `5980` pass. -/
theorem node5980_second : fieldsCheck 13 12 5980 node5980 = true := by
  cega

/-- The stored value of the node `5981`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5981 : ℕ :=
  consChunk 288 0x800000000000000000000d9c7fffffffffffffffffffda987ffffffffffffffffffecde2 <|
  consChunk 288 0x8000000000000000000000bd7ffffffffffffffffffff9178000000000000000000002ac <|
  consChunk 288 0x7fffffffffffffffffffffd18000000000000000000006607ffffffffffffffffffffd88 <|
  consChunk 288 0x8000000000000000000001377fffffffffffffffffffff238000000000000000000002dc <|
  consChunk 288 0x7fffffffffffffffffffff088000000000000000000000008000000000000000000001a7 <|
  consChunk 288 0x7fffffffffffffffffffff2a8000000000000000000000c57fffffffffffffffffffffb0 <|
  consChunk 288 0x8000000000000000000000158000000000000000000000e4800000000000000000000044 <|
  consChunk 288 0x7ffffffffffffffffffffff280000000000000000000009e7fffffffffffffffffffff88 <|
  consChunk 288 0x80000000000001f4a17566c28000000000005cfdaad8924a7fffffffffffffffffffff98 <|
  consChunk 288 0x8000000000000003d62ee3d380000000000000094a1d0a7a800000000000001d95418379 <|
  consChunk 288 0x800000000000000840216d1a8000000000000000081c7a7680000000000000012d0662d6 <|
  consChunk 288 0x80000000000000002867394480000000000000003f181bde8000000000000000c4794375 <|
  consChunk 288 0x8000000000000000001633558000000000000000058f0fbe800000000000000004708155 <|
  consChunk 288 0x8000000000000000016a09df800000000000000001b25194800000000000000003827929 <|
  consChunk 288 0x8000000000000000005f40b480000000000000000517c4708000000000000000007d9124 <|
  consChunk 288 0x800000000000000001732749800000000000000000acc9cf80000000000000000689c03d <|
  consChunk 288 0x800000000000000000000069800000000000000000f3214a800000000000000001bf0e4a <|
  0x8000000000001d9eb59191fb80000000000001b6ade50e178000000000000000003e2c49

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5981` pass. -/
theorem node5981_first : firstCheck 5981 node5981 = true := by
  cega

/-- The fields `13` to `24` of the node `5981` pass. -/
theorem node5981_second : fieldsCheck 13 12 5981 node5981 = true := by
  cega

/-- The stored value of the node `5982`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5982 : ℕ :=
  consChunk 288 0x8000000000000000000019227fffffffffffffffffffe7977ffffffffffffffffffecc45 <|
  consChunk 288 0x800000000000000000000a227fffffffffffffffffffef5f7ffffffffffffffffffff7e2 <|
  consChunk 288 0x7ffffffffffffffffffff7ee8000000000000000000009247ffffffffffffffffffff546 <|
  consChunk 288 0x8000000000000000000004b17ffffffffffffffffffff9928000000000000000000009b7 <|
  consChunk 288 0x7ffffffffffffffffffffafb800000000000000000000032800000000000000000000664 <|
  consChunk 288 0x7ffffffffffffffffffffc168000000000000000000002fc7ffffffffffffffffffffdd1 <|
  consChunk 288 0x8000000000000000000001be8000000000000000000003a780000000000000000000006b <|
  consChunk 288 0x7fffffffffffffffffffff398000000000000000000002447ffffffffffffffffffffe08 <|
  consChunk 288 0x80000000000001de44bfddc480000000000058b6c91506f27ffffffffffffffffffffe3c <|
  consChunk 288 0x8000000000000003b4e2bbf3800000000000000904d8985b800000000000001c3fb2cc13 <|
  consChunk 288 0x8000000000000007dcab89c08000000000000000144c93488000000000000001344dec62 <|
  consChunk 288 0x80000000000000002bd4a2bc800000000000000041be930f8000000000000000c8102c02 <|
  consChunk 288 0x8000000000000000002ef3a58000000000000000081313e6800000000000000005ac5a41 <|
  consChunk 288 0x8000000000000000024ef17a800000000000000001f2157e800000000000000005d7e23e <|
  consChunk 288 0x8000000000000000017388c0800000000000000004fe69a980000000000000000170fc21 <|
  consChunk 288 0x8000000000000000018757238000000000000000013b81ac8000000000000000068a00a6 <|
  consChunk 288 0x80000000000000000000005a80000000000000000101833180000000000000000203952e <|
  0x8000000000001d46de05f9a480000000000001ac90ac0c7d8000000000000000003bf251

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5982` pass. -/
theorem node5982_first : firstCheck 5982 node5982 = true := by
  cega

/-- The fields `13` to `24` of the node `5982` pass. -/
theorem node5982_second : fieldsCheck 13 12 5982 node5982 = true := by
  cega

/-- The stored value of the node `5983`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5983 : ℕ :=
  consChunk 288 0x800000000000000000001ff37fffffffffffffffffffefc27ffffffffffffffffffece9b <|
  consChunk 288 0x800000000000000000000fcd7fffffffffffffffffffe9957ffffffffffffffffffff157 <|
  consChunk 288 0x7ffffffffffffffffffff327800000000000000000000ac07ffffffffffffffffffff051 <|
  consChunk 288 0x8000000000000000000006c97ffffffffffffffffffff636800000000000000000000dd7 <|
  consChunk 288 0x7ffffffffffffffffffff88980000000000000000000005380000000000000000000093e <|
  consChunk 288 0x7ffffffffffffffffffffa3a8000000000000000000004507ffffffffffffffffffffcae <|
  consChunk 288 0x8000000000000000000002c1800000000000000000000551800000000000000000000083 <|
  consChunk 288 0x7ffffffffffffffffffffecb8000000000000000000003427ffffffffffffffffffffd21 <|
  consChunk 288 0x80000000000001c89595b4fe80000000000054912522448f7ffffffffffffffffffffd68 <|
  consChunk 288 0x8000000000000003a8a372a58000000000000008d4316622800000000000001b1703db9a <|
  consChunk 288 0x80000000000000077e9d62b180000000000000002be1dcd0800000000000000149fac956 <|
  consChunk 288 0x800000000000000033e899bb80000000000000004c7910158000000000000000d52392f9 <|
  consChunk 288 0x80000000000000000051114880000000000000000e2d3a71800000000000000008dc49c9 <|
  consChunk 288 0x8000000000000000041b7c4f800000000000000002a6905380000000000000000ab520a0 <|
  consChunk 288 0x800000000000000003be983a800000000000000004f3475a800000000000000003c85c57 <|
  consChunk 288 0x800000000000000001fd931d800000000000000002405ef1800000000000000006e18ee5 <|
  consChunk 288 0x80000000000000000000004e800000000000000001520f218000000000000000026f709c <|
  0x8000000000001ceca14806e380000000000001a24bda023280000000000000000039ceee

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5983` pass. -/
theorem node5983_first : firstCheck 5983 node5983 = true := by
  cega

/-- The fields `13` to `24` of the node `5983` pass. -/
theorem node5983_second : fieldsCheck 13 12 5983 node5983 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

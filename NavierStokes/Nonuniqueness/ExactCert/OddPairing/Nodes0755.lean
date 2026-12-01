/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0743
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6040` to `6047` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6040` to `6047`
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

* `node6040` to `node6047`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6040_first`, `_second` to `node6047_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6040`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6040 : ℕ :=
  consChunk 288 0x7ffffffffffffffffffffe1c7ffffffffffffffffffffe418000000000000000000001d4 <|
  consChunk 288 0x7ffffffffffffffffffffe518000000000000000000001c08000000000000000000001ba <|
  consChunk 288 0x80000000000000000000013d7fffffffffffffffffffff968000000000000000000001a2 <|
  consChunk 288 0x7fffffffffffffffffffff6580000000000000000000010d7ffffffffffffffffffffecc <|
  consChunk 288 0x8000000000000000000000c27ffffffffffffffffffffff37fffffffffffffffffffff1b <|
  consChunk 288 0x80000000000000000000008d7fffffffffffffffffffff9f800000000000000000000055 <|
  consChunk 288 0x7fffffffffffffffffffffb57fffffffffffffffffffff727ffffffffffffffffffffff8 <|
  consChunk 288 0x8000000000000000000000207fffffffffffffffffffffaa80000000000000000000003d <|
  consChunk 288 0x80000000000000001b13499a80000000000000005229c107800000000000000000000038 <|
  consChunk 288 0x80000000000000001173f5ff800000000000000013f21d4c8000000000000000194c8aa2 <|
  consChunk 288 0x80000000000000000150b94c80000000000000000c6caa2180000000000000000f4791fd <|
  consChunk 288 0x80000000000000000519ce808000000000000000079784e88000000000000000095e75c7 <|
  consChunk 288 0x80000000000000000009d91a800000000000000003b3a43d800000000000000001e246f8 <|
  consChunk 288 0x800000000000000000ddb7378000000000000000007c2ecb800000000000000002b23ac8 <|
  consChunk 288 0x80000000000000000155740a8000000000000000000bff088000000000000000016a0827 <|
  consChunk 288 0x8000000000000000006be8b08000000000000000006d76b78000000000000000005f1454 <|
  consChunk 288 0x8000000000000000000000038000000000000000003ddaad80000000000000000027cd35 <|
  0x80000000000001fec741a35d8000000000000001db8886228000000000000000223b2589

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6040` pass. -/
theorem node6040_first : firstCheck 6040 node6040 = true := by
  cega

/-- The fields `13` to `24` of the node `6040` pass. -/
theorem node6040_second : fieldsCheck 13 12 6040 node6040 = true := by
  cega

/-- The stored value of the node `6041`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6041 : ℕ :=
  consChunk 288 0x7ffffffffffffffffffffd9a7ffffffffffffffffffffdbc800000000000000000000260 <|
  consChunk 288 0x7ffffffffffffffffffffdf180000000000000000000022780000000000000000000022c <|
  consChunk 288 0x80000000000000000000018a7fffffffffffffffffffff788000000000000000000001f5 <|
  consChunk 288 0x7fffffffffffffffffffff448000000000000000000001427ffffffffffffffffffffe89 <|
  consChunk 288 0x8000000000000000000000e97ffffffffffffffffffffff47ffffffffffffffffffffeee <|
  consChunk 288 0x8000000000000000000000a97fffffffffffffffffffff88800000000000000000000065 <|
  consChunk 288 0x7fffffffffffffffffffffa87fffffffffffffffffffff587ffffffffffffffffffffff9 <|
  consChunk 288 0x80000000000000000000002a7fffffffffffffffffffff9c80000000000000000000004e <|
  consChunk 288 0x800000000000000027a0fec38000000000000000539ef21e800000000000000000000043 <|
  consChunk 288 0x8000000000000000195ccb9480000000000000001d306f89800000000000000023da425a <|
  consChunk 288 0x8000000000000000021abf608000000000000000124db368800000000000000016c60739 <|
  consChunk 288 0x800000000000000007fa09cf80000000000000000bf7fc9580000000000000000f0b63a5 <|
  consChunk 288 0x800000000000000000043c7e800000000000000005d17c128000000000000000030b05b0 <|
  consChunk 288 0x8000000000000000014364b8800000000000000000d9f02b8000000000000000043ace18 <|
  consChunk 288 0x800000000000000002085c2f80000000000000000003d9538000000000000000025a7bf9 <|
  consChunk 288 0x800000000000000000b457f08000000000000000009341b9800000000000000000a90558 <|
  consChunk 288 0x800000000000000000000003800000000000000000703343800000000000000000264142 <|
  0x800000000000022a38a06ec580000000000000025670a0e180000000000000001b1b007f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6041` pass. -/
theorem node6041_first : firstCheck 6041 node6041 = true := by
  cega

/-- The fields `13` to `24` of the node `6041` pass. -/
theorem node6041_second : fieldsCheck 13 12 6041 node6041 = true := by
  cega

/-- The stored value of the node `6042`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6042 : ℕ :=
  consChunk 288 0x7ffffffffffffffffffffd547ffffffffffffffffffffd718000000000000000000002a8 <|
  consChunk 288 0x7ffffffffffffffffffffdbd80000000000000000000025f80000000000000000000026a <|
  consChunk 288 0x8000000000000000000001b57fffffffffffffffffffff67800000000000000000000222 <|
  consChunk 288 0x7fffffffffffffffffffff318000000000000000000001607ffffffffffffffffffffe64 <|
  consChunk 288 0x8000000000000000000000fe7ffffffffffffffffffffff47ffffffffffffffffffffed5 <|
  consChunk 288 0x8000000000000000000000b87fffffffffffffffffffff7b80000000000000000000006d <|
  consChunk 288 0x7fffffffffffffffffffffa07fffffffffffffffffffff497ffffffffffffffffffffffa <|
  consChunk 288 0x80000000000000000000002e7fffffffffffffffffffff95800000000000000000000056 <|
  consChunk 288 0x80000000000000005a8169fa80000000000000006609f66280000000000000000000004a <|
  consChunk 288 0x80000000000000003486f66c80000000000000003f6a77a2800000000000000050e70d0b <|
  consChunk 288 0x8000000000000000043c9332800000000000000022f57cd180000000000000002db2b7a3 <|
  consChunk 288 0x80000000000000000e841ec380000000000000001671108980000000000000001d61ff37 <|
  consChunk 288 0x8000000000000000001c858e80000000000000000a730d17800000000000000005929f19 <|
  consChunk 288 0x800000000000000002a295cd8000000000000000015d5fb6800000000000000007b2aadd <|
  consChunk 288 0x800000000000000003a81fda800000000000000000254f328000000000000000040baf93 <|
  consChunk 288 0x80000000000000000117c7c58000000000000000015850ab8000000000000000010ab49b <|
  consChunk 288 0x800000000000000000000003800000000000000000b629ce8000000000000000007c703a <|
  0x8000000000000236df6a1ebf800000000000000271f5977e800000000000000019c9a14b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6042` pass. -/
theorem node6042_first : firstCheck 6042 node6042 = true := by
  cega

/-- The fields `13` to `24` of the node `6042` pass. -/
theorem node6042_second : fieldsCheck 13 12 6042 node6042 = true := by
  cega

/-- The stored value of the node `6043`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6043 : ℕ :=
  consChunk 288 0x7ffffffffffffffffffffd6c7ffffffffffffffffffffd84800000000000000000000286 <|
  consChunk 288 0x7ffffffffffffffffffffdcc80000000000000000000024e800000000000000000000257 <|
  consChunk 288 0x8000000000000000000001ac7fffffffffffffffffffff6b800000000000000000000214 <|
  consChunk 288 0x7fffffffffffffffffffff358000000000000000000001597ffffffffffffffffffffe6d <|
  consChunk 288 0x8000000000000000000000fa7ffffffffffffffffffffff27ffffffffffffffffffffeda <|
  consChunk 288 0x8000000000000000000000b67fffffffffffffffffffff7f80000000000000000000006d <|
  consChunk 288 0x7fffffffffffffffffffffa07fffffffffffffffffffff4d7ffffffffffffffffffffff7 <|
  consChunk 288 0x80000000000000000000002b7fffffffffffffffffffff95800000000000000000000053 <|
  consChunk 288 0x80000000000000008d237d5e80000000000000007bd4df7580000000000000000000004a <|
  consChunk 288 0x80000000000000004d8ba1db80000000000000005ff5d25c80000000000000007d46a2fc <|
  consChunk 288 0x8000000000000000061288f180000000000000003121494e800000000000000042060894 <|
  consChunk 288 0x8000000000000000138cc86680000000000000001ec5afb88000000000000000293ae34a <|
  consChunk 288 0x8000000000000000003e682980000000000000000dec93408000000000000000077bc547 <|
  consChunk 288 0x800000000000000003e604d78000000000000000019ea59880000000000000000a5c0456 <|
  consChunk 288 0x800000000000000004e8bc33800000000000000000549d8080000000000000000528264d <|
  consChunk 288 0x80000000000000000146356a80000000000000000220872b8000000000000000013710ea <|
  consChunk 288 0x800000000000000000000003800000000000000000d96d76800000000000000000e4ca9b <|
  0x800000000000020a3c11db21800000000000000212cdcbba80000000000000001e3a4ced

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6043` pass. -/
theorem node6043_first : firstCheck 6043 node6043 = true := by
  cega

/-- The fields `13` to `24` of the node `6043` pass. -/
theorem node6043_second : fieldsCheck 13 12 6043 node6043 = true := by
  cega

/-- The stored value of the node `6044`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6044 : ℕ :=
  consChunk 288 0x7ffffffffffffffffffffdd77ffffffffffffffffffffdea800000000000000000000204 <|
  consChunk 288 0x7ffffffffffffffffffffe1a8000000000000000000001f88000000000000000000001fa <|
  consChunk 288 0x80000000000000000000016f7fffffffffffffffffffff828000000000000000000001d0 <|
  consChunk 288 0x7fffffffffffffffffffff5080000000000000000000012f7ffffffffffffffffffffea2 <|
  consChunk 288 0x8000000000000000000000db7ffffffffffffffffffffff07ffffffffffffffffffffefe <|
  consChunk 288 0x8000000000000000000000a17fffffffffffffffffffff93800000000000000000000063 <|
  consChunk 288 0x7fffffffffffffffffffffa97fffffffffffffffffffff627ffffffffffffffffffffff3 <|
  consChunk 288 0x8000000000000000000000227fffffffffffffffffffff9e800000000000000000000044 <|
  consChunk 288 0x800000000000000096c4a0c780000000000000007fc50b5b800000000000000000000043 <|
  consChunk 288 0x80000000000000004f464fa2800000000000000063c9e1428000000000000000843360e4 <|
  consChunk 288 0x800000000000000006161fab80000000000000003087cee280000000000000004280ec4d <|
  consChunk 288 0x800000000000000012ac994e80000000000000001dc47453800000000000000028919acc <|
  consChunk 288 0x8000000000000000004da5c480000000000000000d2d8fac8000000000000000071cc582 <|
  consChunk 288 0x800000000000000003fc1c758000000000000000015f3fa8800000000000000009e29937 <|
  consChunk 288 0x800000000000000004ae0e158000000000000000006a9804800000000000000004b09cb8 <|
  consChunk 288 0x800000000000000001109ed480000000000000000244988d80000000000000000102b8ab <|
  consChunk 288 0x800000000000000000000003800000000000000000b95fc380000000000000000108cd8e <|
  0x80000000000001e7771a89cf8000000000000001c8cf2e46800000000000000022dda1f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6044` pass. -/
theorem node6044_first : firstCheck 6044 node6044 = true := by
  cega

/-- The fields `13` to `24` of the node `6044` pass. -/
theorem node6044_second : fieldsCheck 13 12 6044 node6044 = true := by
  cega

/-- The stored value of the node `6045`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6045 : ℕ :=
  consChunk 288 0x7ffffffffffffffffffffe7a7ffffffffffffffffffffe81800000000000000000000142 <|
  consChunk 288 0x7ffffffffffffffffffffe9880000000000000000000017180000000000000000000016b <|
  consChunk 288 0x8000000000000000000001097fffffffffffffffffffffa980000000000000000000015f <|
  consChunk 288 0x7fffffffffffffffffffff7d8000000000000000000000e77ffffffffffffffffffffefd <|
  consChunk 288 0x8000000000000000000000a67ffffffffffffffffffffff07fffffffffffffffffffff3c <|
  consChunk 288 0x80000000000000000000007a7fffffffffffffffffffffb180000000000000000000004c <|
  consChunk 288 0x7fffffffffffffffffffffbc7fffffffffffffffffffff877ffffffffffffffffffffff3 <|
  consChunk 288 0x8000000000000000000000167fffffffffffffffffffffb280000000000000000000002f <|
  consChunk 288 0x80000000000000006e41983c8000000000000000690252bb800000000000000000000033 <|
  consChunk 288 0x800000000000000036be64cf8000000000000000463bfb1680000000000000005e29d5d9 <|
  consChunk 288 0x8000000000000000042984028000000000000000206168d480000000000000002d54cb87 <|
  consChunk 288 0x80000000000000000c0f81ed80000000000000001379891f80000000000000001b12d234 <|
  consChunk 288 0x8000000000000000003d7bcb8000000000000000086abbc6800000000000000004905528 <|
  consChunk 288 0x800000000000000002bef5cb800000000000000000c374618000000000000000065fef64 <|
  consChunk 288 0x8000000000000000030281a1800000000000000000550367800000000000000002dd653a <|
  consChunk 288 0x80000000000000000094d5168000000000000000019ea4dc8000000000000000008c6132 <|
  consChunk 288 0x80000000000000000000000380000000000000000068db35800000000000000000c8d753 <|
  0x80000000000001d158414bb780000000000000019fbb11f2800000000000000025f8c0db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6045` pass. -/
theorem node6045_first : firstCheck 6045 node6045 = true := by
  cega

/-- The fields `13` to `24` of the node `6045` pass. -/
theorem node6045_second : fieldsCheck 13 12 6045 node6045 = true := by
  cega

/-- The stored value of the node `6046`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6046 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffff497fffffffffffffffffffff3e800000000000000000000053 <|
  consChunk 288 0x7fffffffffffffffffffff438000000000000000000000bd8000000000000000000000b0 <|
  consChunk 288 0x8000000000000000000000787fffffffffffffffffffffdf8000000000000000000000c4 <|
  consChunk 288 0x7fffffffffffffffffffffc080000000000000000000007d7fffffffffffffffffffff7f <|
  consChunk 288 0x8000000000000000000000597ffffffffffffffffffffff77fffffffffffffffffffff97 <|
  consChunk 288 0x80000000000000000000003e7fffffffffffffffffffffda800000000000000000000026 <|
  consChunk 288 0x7fffffffffffffffffffffdd7fffffffffffffffffffffbc7ffffffffffffffffffffff8 <|
  consChunk 288 0x80000000000000000000000a7fffffffffffffffffffffd4800000000000000000000014 <|
  consChunk 288 0x8000000000000000329d0c078000000000000000463065d3800000000000000000000018 <|
  consChunk 288 0x80000000000000001689a93680000000000000001dd6a33e800000000000000028507f32 <|
  consChunk 288 0x800000000000000001c4064e80000000000000000cc39e0780000000000000001279461b <|
  consChunk 288 0x800000000000000004a249a38000000000000000079f9b6b80000000000000000af5b5e1 <|
  consChunk 288 0x8000000000000000001b5a1c8000000000000000032fadbc800000000000000001bf8d8b <|
  consChunk 288 0x8000000000000000011fe8a08000000000000000003e41b780000000000000000271edb8 <|
  consChunk 288 0x80000000000000000123b32e80000000000000000025b77c80000000000000000109a791 <|
  consChunk 288 0x8000000000000000002d00ab800000000000000000aedace8000000000000000002b35af <|
  consChunk 288 0x800000000000000000000003800000000000000000239fbb8000000000000000005766ca <|
  0x80000000000001de8dafd33e8000000000000001af273fbe80000000000000002436e934

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6046` pass. -/
theorem node6046_first : firstCheck 6046 node6046 = true := by
  cega

/-- The fields `13` to `24` of the node `6046` pass. -/
theorem node6046_second : fieldsCheck 13 12 6046 node6046 = true := by
  cega

/-- The stored value of the node `6047`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6047 : ℕ :=
  consChunk 288 0x8000000000000000000000598000000000000000000000347fffffffffffffffffffff26 <|
  consChunk 288 0x80000000000000000000002b7fffffffffffffffffffffcb7fffffffffffffffffffffb7 <|
  consChunk 288 0x7fffffffffffffffffffffb08000000000000000000000287fffffffffffffffffffffef <|
  consChunk 288 0x80000000000000000000001e7fffffffffffffffffffffea800000000000000000000034 <|
  consChunk 288 0x7fffffffffffffffffffffed800000000000000000000004800000000000000000000017 <|
  consChunk 288 0x7fffffffffffffffffffffe88000000000000000000000117fffffffffffffffffffffef <|
  consChunk 288 0x800000000000000000000010800000000000000000000007800000000000000000000004 <|
  consChunk 288 0x7ffffffffffffffffffffffc8000000000000000000000067ffffffffffffffffffffff1 <|
  consChunk 288 0x80000000000000001251bffe8000000000000000336e35f57ffffffffffffffffffffff0 <|
  consChunk 288 0x8000000000000000083488b780000000000000000a90b3ff80000000000000000d6919e1 <|
  consChunk 288 0x800000000000000000cc13698000000000000000053640cd8000000000000000072acd37 <|
  consChunk 288 0x8000000000000000024128648000000000000000039e1a6e800000000000000005030198 <|
  consChunk 288 0x80000000000000000003f858800000000000000001a09fea800000000000000000e6f61b <|
  consChunk 288 0x8000000000000000006a1fc380000000000000000039d60a80000000000000000133a592 <|
  consChunk 288 0x8000000000000000008c8d8c800000000000000000040647800000000000000000a86099 <|
  consChunk 288 0x8000000000000000002b4066800000000000000000360cab8000000000000000002ca61a <|
  consChunk 288 0x80000000000000000000000480000000000000000020bf86800000000000000000107828 <|
  0x80000000000001d5ef40c2df8000000000000001a5f45d118000000000000000247fcb0e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6047` pass. -/
theorem node6047_first : firstCheck 6047 node6047 = true := by
  cega

/-- The fields `13` to `24` of the node `6047` pass. -/
theorem node6047_second : fieldsCheck 13 12 6047 node6047 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

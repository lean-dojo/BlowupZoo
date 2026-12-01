/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0741
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6024` to `6031` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6024` to `6031`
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

* `node6024` to `node6031`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6024_first`, `_second` to `node6031_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6024`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6024 : ℕ :=
  consChunk 288 0x8000000000000000000003008000000000000000000002d17ffffffffffffffffffffa2d <|
  consChunk 288 0x8000000000000000000001ad7ffffffffffffffffffffdfb7ffffffffffffffffffffda9 <|
  consChunk 288 0x7ffffffffffffffffffffed180000000000000000000008e7ffffffffffffffffffffeb2 <|
  consChunk 288 0x8000000000000000000000687fffffffffffffffffffff598000000000000000000000ef <|
  consChunk 288 0x7fffffffffffffffffffff867fffffffffffffffffffffbc800000000000000000000086 <|
  consChunk 288 0x7fffffffffffffffffffffca800000000000000000000074800000000000000000000005 <|
  consChunk 288 0x7fffffffffffffffffffffee8000000000000000000000547fffffffffffffffffffffb3 <|
  consChunk 288 0x7fffffffffffffffffffffa97ffffffffffffffffffffff57fffffffffffffffffffff98 <|
  consChunk 288 0x8000000000000000c2d594d080000000000000090f4d964b800000000000000000000004 <|
  consChunk 288 0x80000000000000004e33ac9480000000000000006278e697800000000000000080a8c0ef <|
  consChunk 288 0x8000000000000000064fc75e800000000000000031483fed8000000000000000424f58f3 <|
  consChunk 288 0x800000000000000012f949bd80000000000000001daa4fe1800000000000000027dc6448 <|
  consChunk 288 0x8000000000000000004f60f480000000000000000d6541bf8000000000000000071d1ae4 <|
  consChunk 288 0x800000000000000003f1faa88000000000000000016dc80180000000000000000a038aa6 <|
  consChunk 288 0x800000000000000004cf52698000000000000000006c71cd800000000000000004c50d95 <|
  consChunk 288 0x800000000000000001242c308000000000000000023b785e8000000000000000010fb9bb <|
  consChunk 288 0x800000000000000000000002800000000000000000ba22968000000000000000010832e7 <|
  0x800000000000052345d47975800000000000000d1d021e59800000000000000003277ffd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6024` pass. -/
theorem node6024_first : firstCheck 6024 node6024 = true := by
  cega

/-- The fields `13` to `24` of the node `6024` pass. -/
theorem node6024_second : fieldsCheck 13 12 6024 node6024 = true := by
  cega

/-- The stored value of the node `6025`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6025 : ℕ :=
  consChunk 288 0x8000000000000000000002628000000000000000000002617ffffffffffffffffffffbf3 <|
  consChunk 288 0x80000000000000000000014f7ffffffffffffffffffffe6b7ffffffffffffffffffffe1f <|
  consChunk 288 0x7fffffffffffffffffffff1480000000000000000000006d7fffffffffffffffffffff01 <|
  consChunk 288 0x80000000000000000000004d7fffffffffffffffffffff848000000000000000000000b4 <|
  consChunk 288 0x7fffffffffffffffffffffa67fffffffffffffffffffffc5800000000000000000000062 <|
  consChunk 288 0x7fffffffffffffffffffffdc80000000000000000000005c80000000000000000000000a <|
  consChunk 288 0x7fffffffffffffffffffffec80000000000000000000003d7fffffffffffffffffffffbe <|
  consChunk 288 0x7fffffffffffffffffffffb87ffffffffffffffffffffff07fffffffffffffffffffffac <|
  consChunk 288 0x8000000000000000898dca8b8000000000000003b29f7a5e800000000000000000000007 <|
  consChunk 288 0x800000000000000040be5bec80000000000000005099170b800000000000000069168cbd <|
  consChunk 288 0x800000000000000004f73bd98000000000000000291b91e9800000000000000036f0f74f <|
  consChunk 288 0x80000000000000000fe7c4db800000000000000018d691ae8000000000000000211f5569 <|
  consChunk 288 0x8000000000000000003f5a9580000000000000000b4522ee800000000000000005f8cb70 <|
  consChunk 288 0x80000000000000000343cd05800000000000000001398098800000000000000008674600 <|
  consChunk 288 0x8000000000000000040ac6a18000000000000000005624548000000000000000040a6a2b <|
  consChunk 288 0x800000000000000000fc2593800000000000000001d4cab0800000000000000000e9480c <|
  consChunk 288 0x8000000000000000000000028000000000000000009fc661800000000000000000d56124 <|
  0x800000000000041ef878755d800000000000000867c86ae8800000000000000004f65fa0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6025` pass. -/
theorem node6025_first : firstCheck 6025 node6025 = true := by
  cega

/-- The fields `13` to `24` of the node `6025` pass. -/
theorem node6025_second : fieldsCheck 13 12 6025 node6025 = true := by
  cega

/-- The stored value of the node `6026`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6026 : ℕ :=
  consChunk 288 0x8000000000000000000001038000000000000000000001157ffffffffffffffffffffe45 <|
  consChunk 288 0x8000000000000000000000727fffffffffffffffffffff6a7fffffffffffffffffffff3b <|
  consChunk 288 0x7fffffffffffffffffffffb280000000000000000000002a7fffffffffffffffffffffb9 <|
  consChunk 288 0x8000000000000000000000107fffffffffffffffffffffe9800000000000000000000030 <|
  consChunk 288 0x7fffffffffffffffffffffef7fffffffffffffffffffffdc80000000000000000000000f <|
  consChunk 288 0x800000000000000000000005800000000000000000000023800000000000000000000015 <|
  consChunk 288 0x7fffffffffffffffffffffe780000000000000000000000a7fffffffffffffffffffffd9 <|
  consChunk 288 0x7fffffffffffffffffffffdd7fffffffffffffffffffffe87fffffffffffffffffffffdb <|
  consChunk 288 0x8000000000000000472e1c578000000000000001fb671e8d80000000000000000000000e <|
  consChunk 288 0x800000000000000022c89fc680000000000000002a83d15c800000000000000036cd1f6e <|
  consChunk 288 0x800000000000000002b56333800000000000000016ce6b3980000000000000001de272a9 <|
  consChunk 288 0x8000000000000000090eddb580000000000000000df4f06080000000000000001246086c <|
  consChunk 288 0x8000000000000000001c5f7380000000000000000676fa1d80000000000000000366ac23 <|
  consChunk 288 0x800000000000000001bf56bd800000000000000000c2fe99800000000000000004c9a697 <|
  consChunk 288 0x8000000000000000024f89ee8000000000000000002615ff80000000000000000262ed88 <|
  consChunk 288 0x8000000000000000009f7cfd800000000000000000f1025680000000000000000092fa64 <|
  consChunk 288 0x800000000000000000000002800000000000000000630d6d800000000000000000663c4a <|
  0x800000000000030266b34797800000000000000470b1e0e8800000000000000009a01200

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6026` pass. -/
theorem node6026_first : firstCheck 6026 node6026 = true := by
  cega

/-- The fields `13` to `24` of the node `6026` pass. -/
theorem node6026_second : fieldsCheck 13 12 6026 node6026 = true := by
  cega

/-- The stored value of the node `6027`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6027 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffffbf7fffffffffffffffffffffda800000000000000000000045 <|
  consChunk 288 0x7fffffffffffffffffffffad800000000000000000000051800000000000000000000040 <|
  consChunk 288 0x8000000000000000000000397ffffffffffffffffffffff180000000000000000000005c <|
  consChunk 288 0x7fffffffffffffffffffffde80000000000000000000003f7fffffffffffffffffffffbf <|
  consChunk 288 0x80000000000000000000002d7ffffffffffffffffffffff57fffffffffffffffffffffca <|
  consChunk 288 0x8000000000000000000000237ffffffffffffffffffffff0800000000000000000000018 <|
  consChunk 288 0x7fffffffffffffffffffffe97fffffffffffffffffffffde7ffffffffffffffffffffff6 <|
  consChunk 288 0x8000000000000000000000017fffffffffffffffffffffe5800000000000000000000007 <|
  consChunk 288 0x800000000000000018797f5c80000000000000015d2be3e9800000000000000000000010 <|
  consChunk 288 0x80000000000000000b0edc5280000000000000000cdfafa080000000000000000fd44f66 <|
  consChunk 288 0x800000000000000000f53f5c80000000000000000801bed1800000000000000009eff839 <|
  consChunk 288 0x8000000000000000036ec09f800000000000000005182d8780000000000000000663151d <|
  consChunk 288 0x80000000000000000002fe188000000000000000027d53cd8000000000000000014af7de <|
  consChunk 288 0x8000000000000000008ccffa8000000000000000005af305800000000000000001d0958b <|
  consChunk 288 0x800000000000000000e196e9800000000000000000036e0c800000000000000000fd962b <|
  consChunk 288 0x8000000000000000004c3ff6800000000000000000415511800000000000000000465ced <|
  consChunk 288 0x8000000000000000000000028000000000000000002dce65800000000000000000135dee <|
  0x80000000000002a36288072080000000000000037b274c1680000000000000000cbe3786

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6027` pass. -/
theorem node6027_first : firstCheck 6027 node6027 = true := by
  cega

/-- The fields `13` to `24` of the node `6027` pass. -/
theorem node6027_second : fieldsCheck 13 12 6027 node6027 = true := by
  cega

/-- The stored value of the node `6028`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6028 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffff677fffffffffffffffffffff8b80000000000000000000011d <|
  consChunk 288 0x7fffffffffffffffffffff8880000000000000000000008480000000000000000000007e <|
  consChunk 288 0x8000000000000000000000457fffffffffffffffffffffe8800000000000000000000077 <|
  consChunk 288 0x7fffffffffffffffffffffdf8000000000000000000000427fffffffffffffffffffffb8 <|
  consChunk 288 0x80000000000000000000002f8000000000000000000000067fffffffffffffffffffffc9 <|
  consChunk 288 0x80000000000000000000001b7fffffffffffffffffffffe580000000000000000000000b <|
  consChunk 288 0x7ffffffffffffffffffffff97fffffffffffffffffffffdb800000000000000000000009 <|
  consChunk 288 0x8000000000000000000000107ffffffffffffffffffffff2800000000000000000000014 <|
  consChunk 288 0x80000000000000001738ce8c8000000000000000f857dad7800000000000000000000005 <|
  consChunk 288 0x80000000000000000a8688bb80000000000000000ce03f2d800000000000000010b30f29 <|
  consChunk 288 0x800000000000000000e2ca45800000000000000006e3967080000000000000000911072b <|
  consChunk 288 0x800000000000000002c96fc180000000000000000451b2d1800000000000000005b78dae <|
  consChunk 288 0x80000000000000000007c7e2800000000000000001fe722b80000000000000000111c076 <|
  consChunk 288 0x80000000000000000087dc238000000000000000003fadfb80000000000000000179e6f9 <|
  consChunk 288 0x800000000000000000b4e8c18000000000000000000a632e800000000000000000c104ca <|
  consChunk 288 0x80000000000000000032eb59800000000000000000483272800000000000000000302ee3 <|
  consChunk 288 0x800000000000000000000002800000000000000000209c7b8000000000000000001d23bc <|
  0x800000000000026b85f822ca8000000000000002ee02697780000000000000000fdabe62

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6028` pass. -/
theorem node6028_first : firstCheck 6028 node6028 = true := by
  cega

/-- The fields `13` to `24` of the node `6028` pass. -/
theorem node6028_second : fieldsCheck 13 12 6028 node6028 = true := by
  cega

/-- The stored value of the node `6029`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6029 : ℕ :=
  consChunk 288 0x80000000000000000000003680000000000000000000006880000000000000000000008b <|
  consChunk 288 0x8000000000000000000000297fffffffffffffffffffffda7fffffffffffffffffffffc2 <|
  consChunk 288 0x7fffffffffffffffffffffbc80000000000000000000001c7fffffffffffffffffffffeb <|
  consChunk 288 0x80000000000000000000001b7fffffffffffffffffffffe480000000000000000000002e <|
  consChunk 288 0x7fffffffffffffffffffffea80000000000000000000000980000000000000000000001a <|
  consChunk 288 0x7fffffffffffffffffffffe680000000000000000000000b7fffffffffffffffffffffeb <|
  consChunk 288 0x80000000000000000000001580000000000000000000000a80000000000000000000000b <|
  consChunk 288 0x80000000000000000000000480000000000000000000000d7ffffffffffffffffffffff9 <|
  consChunk 288 0x80000000000000003e26161d8000000000000000c3a61a037fffffffffffffffffffffed <|
  consChunk 288 0x80000000000000001f293262800000000000000027a7467c8000000000000000358d7e71 <|
  consChunk 288 0x8000000000000000025fab918000000000000000126a19b2800000000000000019a7fefc <|
  consChunk 288 0x800000000000000006cf18db80000000000000000b1719cd80000000000000000f6591d7 <|
  consChunk 288 0x800000000000000000267969800000000000000004c79e3b8000000000000000029d136b <|
  consChunk 288 0x800000000000000001955b4e8000000000000000007134af8000000000000000039bf68b <|
  consChunk 288 0x800000000000000001b6076c80000000000000000034fd02800000000000000001a1dd14 <|
  consChunk 288 0x80000000000000000054875b800000000000000000f2a882800000000000000000513b69 <|
  consChunk 288 0x8000000000000000000000028000000000000000003bb56980000000000000000077e269 <|
  0x800000000000029887d9724e800000000000000357bceb3f80000000000000000e9e27a7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6029` pass. -/
theorem node6029_first : firstCheck 6029 node6029 = true := by
  cega

/-- The fields `13` to `24` of the node `6029` pass. -/
theorem node6029_second : fieldsCheck 13 12 6029 node6029 = true := by
  cega

/-- The stored value of the node `6030`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6030 : ℕ :=
  consChunk 288 0x8000000000000000000001b38000000000000000000001f57fffffffffffffffffffff0b <|
  consChunk 288 0x80000000000000000000013b7ffffffffffffffffffffeb17ffffffffffffffffffffe76 <|
  consChunk 288 0x7ffffffffffffffffffffee08000000000000000000000727fffffffffffffffffffff01 <|
  consChunk 288 0x8000000000000000000000787fffffffffffffffffffff518000000000000000000000ea <|
  consChunk 288 0x7fffffffffffffffffffff7f800000000000000000000001800000000000000000000097 <|
  consChunk 288 0x7fffffffffffffffffffff9b80000000000000000000004e7fffffffffffffffffffffc3 <|
  consChunk 288 0x800000000000000000000035800000000000000000000053800000000000000000000001 <|
  consChunk 288 0x7fffffffffffffffffffffe580000000000000000000002f7fffffffffffffffffffffc8 <|
  consChunk 288 0x80000000000000006ab8f4d48000000000000000d5e5c7077fffffffffffffffffffffd1 <|
  consChunk 288 0x8000000000000000369e1a3d800000000000000045b762d380000000000000005e809bc8 <|
  consChunk 288 0x80000000000000000420921080000000000000001fee520d80000000000000002cc0fc48 <|
  consChunk 288 0x80000000000000000bb3a2b9800000000000000013315d9480000000000000001ac1b33f <|
  consChunk 288 0x8000000000000000004596648000000000000000083464768000000000000000047db961 <|
  consChunk 288 0x800000000000000002c6d02f800000000000000000ba5e32800000000000000006348b0c <|
  consChunk 288 0x800000000000000002ef868a8000000000000000006004ec800000000000000002c52513 <|
  consChunk 288 0x800000000000000000895b63800000000000000001adcec580000000000000000084bc4b <|
  consChunk 288 0x8000000000000000000000028000000000000000006375e9800000000000000000d6eab0 <|
  0x80000000000002eab1bc770e80000000000000043ad875b980000000000000000c28a0eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6030` pass. -/
theorem node6030_first : firstCheck 6030 node6030 = true := by
  cega

/-- The fields `13` to `24` of the node `6030` pass. -/
theorem node6030_second : fieldsCheck 13 12 6030 node6030 = true := by
  cega

/-- The stored value of the node `6031`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6031 : ℕ :=
  consChunk 288 0x8000000000000000000003038000000000000000000003507ffffffffffffffffffffd8c <|
  consChunk 288 0x8000000000000000000002277ffffffffffffffffffffdad7ffffffffffffffffffffd53 <|
  consChunk 288 0x7ffffffffffffffffffffe248000000000000000000000bd7ffffffffffffffffffffe39 <|
  consChunk 288 0x8000000000000000000000c57ffffffffffffffffffffed580000000000000000000018a <|
  consChunk 288 0x7fffffffffffffffffffff247ffffffffffffffffffffff88000000000000000000000ff <|
  consChunk 288 0x7fffffffffffffffffffff5d8000000000000000000000897fffffffffffffffffffffa5 <|
  consChunk 288 0x80000000000000000000004e8000000000000000000000917ffffffffffffffffffffff6 <|
  consChunk 288 0x7fffffffffffffffffffffc98000000000000000000000487fffffffffffffffffffff9c <|
  consChunk 288 0x80000000000000007934100e800000000000000115c605a67fffffffffffffffffffffbb <|
  consChunk 288 0x80000000000000003e21fdde80000000000000004f23aaff80000000000000006aedd892 <|
  consChunk 288 0x800000000000000004c9c29c800000000000000024896b7e80000000000000003318396d <|
  consChunk 288 0x80000000000000000d911b278000000000000000163d557280000000000000001eed02cb <|
  consChunk 288 0x8000000000000000004b77df8000000000000000098c3a1b8000000000000000053ac862 <|
  consChunk 288 0x80000000000000000328e306800000000000000000e3cc7a800000000000000007335cd0 <|
  consChunk 288 0x8000000000000000036533d8800000000000000000680acc800000000000000003484399 <|
  consChunk 288 0x800000000000000000a7bcdb800000000000000001e42c89800000000000000000a42c48 <|
  consChunk 288 0x8000000000000000000000028000000000000000007ab9a4800000000000000000ecbdc6 <|
  0x80000000000002fab17e885d80000000000000046a64336a80000000000000000c39d18d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6031` pass. -/
theorem node6031_first : firstCheck 6031 node6031 = true := by
  cega

/-- The fields `13` to `24` of the node `6031` pass. -/
theorem node6031_second : fieldsCheck 13 12 6031 node6031 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

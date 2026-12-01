/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0209
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1768` to `1775` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1768` to `1775`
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

* `node1768` to `node1775`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1768_first`, `_second` to `node1775_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1768`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1768 : ℕ :=
  consChunk 288 0x800000000000000000852c658000000000000000027b88e87ffffffffffffffffdc8eb5d <|
  consChunk 288 0x8000000000000000006cb00b7fffffffffffffffff71364a7fffffffffffffffff41537c <|
  consChunk 288 0x7fffffffffffffffffbd482280000000000000000036428e7fffffffffffffffffa85de6 <|
  consChunk 288 0x8000000000000000001f90967fffffffffffffffffda990d8000000000000000003f2f22 <|
  consChunk 288 0x7fffffffffffffffffe3c6ae7fffffffffffffffffecfa2580000000000000000021f480 <|
  consChunk 288 0x7ffffffffffffffffff41e7c8000000000000000001b0abf7ffffffffffffffffffc6bcd <|
  consChunk 288 0x80000000000000000000323c8000000000000000001330b67ffffffffffffffffff477bd <|
  consChunk 288 0x7ffffffffffffffffff47ae98000000000000000000034b87fffffffffffffffffeebfe2 <|
  consChunk 288 0x80000000000000009d8705a680000000000000008ec20b017ffffffffffffffffffd217e <|
  consChunk 288 0x80000000000000005a0ca4f580000000000000006e44aac7800000000000000090eb9793 <|
  consChunk 288 0x800000000000000006d4edc58000000000000000396d4d3480000000000000004c358b65 <|
  consChunk 288 0x8000000000000000166bb70580000000000000002327457f80000000000000002ea77cd2 <|
  consChunk 288 0x800000000000000000511f4680000000000000000ffb7187800000000000000008800460 <|
  consChunk 288 0x800000000000000004892434800000000000000001cb39dc80000000000000000bdf9c9b <|
  consChunk 288 0x800000000000000005b51f438000000000000000006de595800000000000000005cfdf80 <|
  consChunk 288 0x80000000000000000170db5b800000000000000002834e24800000000000000001562f61 <|
  consChunk 288 0x8000000000000000003f809c800000000000000000ecf4bc8000000000000000011a99ea <|
  0x800000000000021261c83b9280000000000000276521746180000000000000019d69d384

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1768` pass. -/
theorem node1768_first : firstCheck 1768 node1768 = true := by
  cega

/-- The fields `13` to `24` of the node `1768` pass. -/
theorem node1768_second : fieldsCheck 13 12 1768 node1768 = true := by
  cega

/-- The stored value of the node `1769`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1769 : ℕ :=
  consChunk 288 0x80000000000000000081cd3c8000000000000000026b3e617ffffffffffffffffdd77d2f <|
  consChunk 288 0x80000000000000000069f2a97fffffffffffffffff74d4057fffffffffffffffff462b42 <|
  consChunk 288 0x7fffffffffffffffffbef6b880000000000000000034e11b7fffffffffffffffffaa8fed <|
  consChunk 288 0x8000000000000000001ec4087fffffffffffffffffdb86718000000000000000003d99eb <|
  consChunk 288 0x7fffffffffffffffffe479f07fffffffffffffffffed7839800000000000000000211d7c <|
  consChunk 288 0x7ffffffffffffffffff4681e8000000000000000001a5b967ffffffffffffffffffc81ca <|
  consChunk 288 0x8000000000000000000032a280000000000000000012b7ae7ffffffffffffffffff4c408 <|
  consChunk 288 0x7ffffffffffffffffff4c57b8000000000000000000035fb7fffffffffffffffffef2f6c <|
  consChunk 288 0x800000000000000081e9d357800000000000000074baca7f7ffffffffffffffffffd3286 <|
  consChunk 288 0x80000000000000004cc6d6ad80000000000000005cd98fa0800000000000000078759048 <|
  consChunk 288 0x800000000000000005fe4bcb8000000000000000324145dd800000000000000041d04897 <|
  consChunk 288 0x80000000000000001434cf6b80000000000000001f6c1c1e800000000000000029440773 <|
  consChunk 288 0x80000000000000000038429080000000000000000e803930800000000000000007b44b16 <|
  consChunk 288 0x800000000000000003dd6cf0800000000000000001c48a1d80000000000000000ab5db92 <|
  consChunk 288 0x800000000000000005231c148000000000000000004b28ee8000000000000000057281d5 <|
  consChunk 288 0x8000000000000000016c91778000000000000000020f83fa800000000000000001559f2f <|
  consChunk 288 0x8000000000000000003ddd8d800000000000000000eacfab800000000000000000d4fdeb <|
  0x8000000000000214b264f2e18000000000000026c456781880000000000000019eab3b8a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1769` pass. -/
theorem node1769_first : firstCheck 1769 node1769 = true := by
  cega

/-- The fields `13` to `24` of the node `1769` pass. -/
theorem node1769_second : fieldsCheck 13 12 1769 node1769 = true := by
  cega

/-- The stored value of the node `1770`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1770 : ℕ :=
  consChunk 288 0x8000000000000000007a04a080000000000000000256bc0b7ffffffffffffffffdea0271 <|
  consChunk 288 0x80000000000000000063b76d7fffffffffffffffff7c1da57fffffffffffffffff4ef2e0 <|
  consChunk 288 0x7fffffffffffffffffc390c5800000000000000000326a1d7fffffffffffffffffafdc20 <|
  consChunk 288 0x8000000000000000001caa097fffffffffffffffffde89a0800000000000000000397142 <|
  consChunk 288 0x7fffffffffffffffffe6b2b17fffffffffffffffffede1cb8000000000000000001e7d93 <|
  consChunk 288 0x7ffffffffffffffffff5d9b280000000000000000018d8747ffffffffffffffffffd4b81 <|
  consChunk 288 0x7fffffffffffffffffff93f98000000000000000001133cc7ffffffffffffffffff5000b <|
  consChunk 288 0x7ffffffffffffffffff554327fffffffffffffffffff97087ffffffffffffffffff02e41 <|
  consChunk 288 0x80000000000000003f5965528000000000000000387346557ffffffffffffffffffdc668 <|
  consChunk 288 0x8000000000000000278d378c80000000000000002ec51b3f80000000000000003b7b5567 <|
  consChunk 288 0x8000000000000000032e8cd280000000000000001b1545978000000000000000228c8645 <|
  consChunk 288 0x80000000000000000b41c90c80000000000000001134c5788000000000000000162df1f9 <|
  consChunk 288 0x80000000000000000013a3a480000000000000000823b1458000000000000000044a05ad <|
  consChunk 288 0x800000000000000001fbe5bc80000000000000000114a34b800000000000000005f74913 <|
  consChunk 288 0x800000000000000002dff61080000000000000000019284c80000000000000000328dbf6 <|
  consChunk 288 0x800000000000000000e2eed5800000000000000000ff2242800000000000000000d3650f <|
  consChunk 288 0x8000000000000000003c43c28000000000000000008fa3088000000000000000005983ef <|
  0x80000000000001e09c0a306c80000000000000262cbfd73d80000000000000019f9ff2db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1770` pass. -/
theorem node1770_first : firstCheck 1770 node1770 = true := by
  cega

/-- The fields `13` to `24` of the node `1770` pass. -/
theorem node1770_second : fieldsCheck 13 12 1770 node1770 = true := by
  cega

/-- The stored value of the node `1771`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1771 : ℕ :=
  consChunk 288 0x8000000000000000006f02c58000000000000000023f35497ffffffffffffffffdff5a15 <|
  consChunk 288 0x8000000000000000005aeef47fffffffffffffffff86152a7fffffffffffffffff5a9928 <|
  consChunk 288 0x7fffffffffffffffffca4d9c8000000000000000002f28d07fffffffffffffffffb76d2d <|
  consChunk 288 0x800000000000000000199c717fffffffffffffffffe313c78000000000000000003365ee <|
  consChunk 288 0x7fffffffffffffffffea08c07fffffffffffffffffee3b998000000000000000001a8ed9 <|
  consChunk 288 0x7ffffffffffffffffff8245780000000000000000016ba7f7ffffffffffffffffffe98e4 <|
  consChunk 288 0x7ffffffffffffffffffe809c8000000000000000000eec5c7ffffffffffffffffff52fb5 <|
  consChunk 288 0x7ffffffffffffffffff614ab7ffffffffffffffffffe82717ffffffffffffffffff195d9 <|
  consChunk 288 0x80000000000000000c5736fe80000000000000000b4528767ffffffffffffffffffeba5d <|
  consChunk 288 0x800000000000000008c68605800000000000000009bc024080000000000000000be7ea1f <|
  consChunk 288 0x800000000000000000b557cc800000000000000006c78c25800000000000000007f0b8b9 <|
  consChunk 288 0x800000000000000002df20b080000000000000000420fb968000000000000000050b287b <|
  consChunk 288 0x80000000000000000001527e8000000000000000021667128000000000000000010c7c0a <|
  consChunk 288 0x8000000000000000006e44d08000000000000000004baf5180000000000000000182e3e6 <|
  consChunk 288 0x800000000000000000c3144680000000000000000000e0db800000000000000000d1eaff <|
  consChunk 288 0x8000000000000000004422a78000000000000000003123bc8000000000000000003a59be <|
  consChunk 288 0x8000000000000000003ab30f8000000000000000002671d58000000000000000000d0119 <|
  0x80000000000001d1579788718000000000000025bba4166680000000000000019f009541

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1771` pass. -/
theorem node1771_first : firstCheck 1771 node1771 = true := by
  cega

/-- The fields `13` to `24` of the node `1771` pass. -/
theorem node1771_second : fieldsCheck 13 12 1771 node1771 = true := by
  cega

/-- The stored value of the node `1772`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1772 : ℕ :=
  consChunk 288 0x80000000000000000062a5d3800000000000000002268f7f7ffffffffffffffffe15bd7e <|
  consChunk 288 0x8000000000000000005113a57fffffffffffffffff912b0d7fffffffffffffffff676fe1 <|
  consChunk 288 0x7fffffffffffffffffd1f1f28000000000000000002b93be7fffffffffffffffffbff382 <|
  consChunk 288 0x8000000000000000001628337fffffffffffffffffe8446e8000000000000000002c8e06 <|
  consChunk 288 0x7fffffffffffffffffedd84c7fffffffffffffffffee8d0f800000000000000000161160 <|
  consChunk 288 0x7ffffffffffffffffffacc1c800000000000000000145b91800000000000000000001eb0 <|
  consChunk 288 0x7ffffffffffffffffffd3af18000000000000000000c51827ffffffffffffffffff55928 <|
  consChunk 288 0x7ffffffffffffffffff6e9e97ffffffffffffffffffd3b057ffffffffffffffffff32994 <|
  consChunk 288 0x80000000000000001288b23e8000000000000000120e67f27fffffffffffffffffffd7bd <|
  consChunk 288 0x8000000000000000097f086880000000000000000bf5ed00800000000000000010905ed5 <|
  consChunk 288 0x8000000000000000009ad0d1800000000000000005d054da800000000000000007a409bb <|
  consChunk 288 0x800000000000000001df2b8e800000000000000002dc72d1800000000000000003e2e262 <|
  consChunk 288 0x8000000000000000001049eb80000000000000000145611a800000000000000000a13487 <|
  consChunk 288 0x80000000000000000078ad5d8000000000000000000e5059800000000000000000f8eae6 <|
  consChunk 288 0x8000000000000000008365d8800000000000000000161ddf80000000000000000056f729 <|
  consChunk 288 0x800000000000000000118f738000000000000000004da2088000000000000000000806bc <|
  consChunk 288 0x800000000000000000392b4b80000000000000000005c2dc8000000000000000002d80e0 <|
  0x80000000000001d35c77c1fa800000000000002552ad6e5080000000000000019e102ba4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1772` pass. -/
theorem node1772_first : firstCheck 1772 node1772 = true := by
  cega

/-- The fields `13` to `24` of the node `1772` pass. -/
theorem node1772_second : fieldsCheck 13 12 1772 node1772 = true := by
  cega

/-- The stored value of the node `1773`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1773 : ℕ :=
  consChunk 288 0x800000000000000000570de88000000000000000020ef4137ffffffffffffffffe2b276c <|
  consChunk 288 0x80000000000000000047d4367fffffffffffffffff9b98817fffffffffffffffff738d0a <|
  consChunk 288 0x7fffffffffffffffffd917118000000000000000002831ef7fffffffffffffffffc7f11b <|
  consChunk 288 0x80000000000000000012ed887fffffffffffffffffed1c2c800000000000000000262623 <|
  consChunk 288 0x7ffffffffffffffffff166eb7fffffffffffffffffeede9f80000000000000000011dfd5 <|
  consChunk 288 0x7ffffffffffffffffffd43f88000000000000000001221e8800000000000000000018765 <|
  consChunk 288 0x7ffffffffffffffffffc0e6b80000000000000000009e2ea7ffffffffffffffffff58358 <|
  consChunk 288 0x7ffffffffffffffffff7b2e47ffffffffffffffffffc0cb77ffffffffffffffffff4a46a <|
  consChunk 288 0x80000000000000004c78beb5800000000000000046e2832380000000000000000000e055 <|
  consChunk 288 0x800000000000000028d2b19d800000000000000033548837800000000000000045459cdf <|
  consChunk 288 0x800000000000000002f2f46f800000000000000018bb07d5800000000000000021a262bb <|
  consChunk 288 0x800000000000000008fe580780000000000000000e57533680000000000000001390a494 <|
  consChunk 288 0x8000000000000000003424888000000000000000064d2a428000000000000000035a4fd8 <|
  consChunk 288 0x8000000000000000020f2f4d8000000000000000008dee71800000000000000004bf9622 <|
  consChunk 288 0x8000000000000000024ec0c7800000000000000000473e9680000000000000000218be05 <|
  consChunk 288 0x800000000000000000734ce88000000000000000013ba39b8000000000000000006522ad <|
  consChunk 288 0x80000000000000000037ac4c800000000000000000483b138000000000000000009f6678 <|
  0x80000000000001d5f30dcc5e8000000000000024e5b65de580000000000000019d5471e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1773` pass. -/
theorem node1773_first : firstCheck 1773 node1773 = true := by
  cega

/-- The fields `13` to `24` of the node `1773` pass. -/
theorem node1773_second : fieldsCheck 13 12 1773 node1773 = true := by
  cega

/-- The stored value of the node `1774`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1774 : ℕ :=
  consChunk 288 0x8000000000000000004e25a4800000000000000001fa569f7ffffffffffffffffe3dc5d3 <|
  consChunk 288 0x80000000000000000040b51c7fffffffffffffffffa3c35b7fffffffffffffffff7d3679 <|
  consChunk 288 0x7fffffffffffffffffde7997800000000000000000257d497fffffffffffffffffce0d61 <|
  consChunk 288 0x800000000000000000107cc67ffffffffffffffffff0b4b1800000000000000000214bdc <|
  consChunk 288 0x7ffffffffffffffffff40c807fffffffffffffffffef37e78000000000000000000ebf7d <|
  consChunk 288 0x7fffffffffffffffffff0cc38000000000000000001069b6800000000000000000028608 <|
  consChunk 288 0x7ffffffffffffffffffb3efd8000000000000000000813bf7ffffffffffffffffff5b488 <|
  consChunk 288 0x7ffffffffffffffffff851ca7ffffffffffffffffffb3bfc7ffffffffffffffffff5c815 <|
  consChunk 288 0x80000000000000008a23f65280000000000000007df8f82d800000000000000000019c11 <|
  consChunk 288 0x80000000000000004cb5e69780000000000000005f2da04680000000000000007e54230e <|
  consChunk 288 0x800000000000000005cd42ad80000000000000002fbf0e5f8000000000000000404b5b54 <|
  consChunk 288 0x8000000000000000124bf2fe80000000000000001d04e93180000000000000002712e90a <|
  consChunk 288 0x8000000000000000004f531580000000000000000cfba386800000000000000006f3e87f <|
  consChunk 288 0x800000000000000003e02956800000000000000001603394800000000000000009b0e7b6 <|
  consChunk 288 0x800000000000000004a556898000000000000000006bbe3c800000000000000004a0852b <|
  consChunk 288 0x800000000000000001176a8e80000000000000000235e7ed800000000000000001042450 <|
  consChunk 288 0x8000000000000000003635e5800000000000000000b6b188800000000000000001044e9e <|
  0x80000000000001f751bfeb63800000000000002471aa16c580000000000000019cf1d48e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1774` pass. -/
theorem node1774_first : firstCheck 1774 node1774 = true := by
  cega

/-- The fields `13` to `24` of the node `1774` pass. -/
theorem node1774_second : fieldsCheck 13 12 1774 node1774 = true := by
  cega

/-- The stored value of the node `1775`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1775 : ℕ :=
  consChunk 288 0x80000000000000000049395c800000000000000001ea09f47ffffffffffffffffe4c5d9b <|
  consChunk 288 0x8000000000000000003cbd937fffffffffffffffffa895a67fffffffffffffffff834054 <|
  consChunk 288 0x7fffffffffffffffffe13e7f80000000000000000023c8797fffffffffffffffffd15ec2 <|
  consChunk 288 0x8000000000000000000f378d7ffffffffffffffffff271f68000000000000000001ec0cc <|
  consChunk 288 0x7ffffffffffffffffff5571f7fffffffffffffffffef9e148000000000000000000d361b <|
  consChunk 288 0x7fffffffffffffffffffd0568000000000000000000f717180000000000000000002e693 <|
  consChunk 288 0x7ffffffffffffffffffafa9e8000000000000000000732187ffffffffffffffffff5f0f2 <|
  consChunk 288 0x7ffffffffffffffffff8b25d7ffffffffffffffffffaf7277ffffffffffffffffff66a5e <|
  consChunk 288 0x800000000000000098920c04800000000000000089c9d66080000000000000000001e4ee <|
  consChunk 288 0x800000000000000057772a8780000000000000006b3f85e980000000000000008c90fb41 <|
  consChunk 288 0x800000000000000006ce56a3800000000000000037cc440c80000000000000004a3f4e5c <|
  consChunk 288 0x80000000000000001613bcfb800000000000000022bfc06e80000000000000002e48055d <|
  consChunk 288 0x8000000000000000004b6d1880000000000000000fc85e5680000000000000000873588d <|
  consChunk 288 0x8000000000000000046b010d800000000000000001d7170d80000000000000000bb526cb <|
  consChunk 288 0x800000000000000005973b908000000000000000006588ac800000000000000005d6158d <|
  consChunk 288 0x80000000000000000175e4638000000000000000026d95b2800000000000000001617722 <|
  consChunk 288 0x80000000000000000034c7ed800000000000000000f5d03380000000000000000108d92c <|
  0x800000000000021720add56f8000000000000023f52f6d7080000000000000019cfade5d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1775` pass. -/
theorem node1775_first : firstCheck 1775 node1775 = true := by
  cega

/-- The fields `13` to `24` of the node `1775` pass. -/
theorem node1775_second : fieldsCheck 13 12 1775 node1775 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

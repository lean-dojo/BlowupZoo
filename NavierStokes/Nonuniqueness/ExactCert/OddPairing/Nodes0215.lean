/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0203
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1720` to `1727` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1720` to `1727`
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

* `node1720` to `node1727`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1720_first`, `_second` to `node1727_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1720`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1720 : ℕ :=
  consChunk 288 0x80000000000000000148b92c8000000000000000077c02e67ffffffffffffffff956903b <|
  consChunk 288 0x8000000000000000010d88a57ffffffffffffffffe8aa1217ffffffffffffffffdf872d8 <|
  consChunk 288 0x7fffffffffffffffff69ea9e80000000000000000094f0cc7fffffffffffffffff2d5cf2 <|
  consChunk 288 0x8000000000000000004853d27fffffffffffffffffb5f98a8000000000000000009181d5 <|
  consChunk 288 0x7fffffffffffffffffc6fe007fffffffffffffffffc24d92800000000000000000458a6a <|
  consChunk 288 0x7ffffffffffffffffff2b14c8000000000000000004405e38000000000000000000368c7 <|
  consChunk 288 0x7ffffffffffffffffff3a213800000000000000000266e5f7fffffffffffffffffda4ab6 <|
  consChunk 288 0x7fffffffffffffffffe138007ffffffffffffffffff35ce47fffffffffffffffffd526cc <|
  consChunk 288 0x80000000000000006691e22780000000000000005e6c6f418000000000000000000182e9 <|
  consChunk 288 0x8000000000000000372b755480000000000000004534d5ae80000000000000005d117baa <|
  consChunk 288 0x80000000000000000405da14800000000000000021913cce80000000000000002d9d3002 <|
  consChunk 288 0x80000000000000000c5a9bf4800000000000000013b1dc3f80000000000000001acd7b70 <|
  consChunk 288 0x800000000000000000439d7f800000000000000008ae389b800000000000000004a13862 <|
  consChunk 288 0x800000000000000002c8e14a800000000000000000ccaa5a800000000000000006874f80 <|
  consChunk 288 0x80000000000000000328b8098000000000000000005c5776800000000000000002efcc67 <|
  consChunk 288 0x800000000000000000a49a35800000000000000001a69ea18000000000000000009340cf <|
  consChunk 288 0x800000000000000000c8d44880000000000000000068ace1800000000000000000d17ab4 <|
  0x80000000000001ed3c0f2ce38000000000000045353619e78000000000000001a21cc378

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1720` pass. -/
theorem node1720_first : firstCheck 1720 node1720 = true := by
  cega

/-- The fields `13` to `24` of the node `1720` pass. -/
theorem node1720_second : fieldsCheck 13 12 1720 node1720 = true := by
  cega

/-- The stored value of the node `1721`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1721 : ℕ :=
  consChunk 288 0x80000000000000000136857180000000000000000746afc47ffffffffffffffff98676ff <|
  consChunk 288 0x800000000000000000feed797ffffffffffffffffe9c01797ffffffffffffffffe0dc61c <|
  consChunk 288 0x7fffffffffffffffff7473578000000000000000008eee147fffffffffffffffff39afd1 <|
  consChunk 288 0x8000000000000000004384967fffffffffffffffffbcbe9280000000000000000087eb96 <|
  consChunk 288 0x7fffffffffffffffffcc00277fffffffffffffffffc37d358000000000000000003f9a56 <|
  consChunk 288 0x7ffffffffffffffffff5d39b800000000000000000407765800000000000000000050ca8 <|
  consChunk 288 0x7ffffffffffffffffff263ba8000000000000000002303c57fffffffffffffffffdafb17 <|
  consChunk 288 0x7fffffffffffffffffe290107ffffffffffffffffff21d977fffffffffffffffffd77d10 <|
  consChunk 288 0x800000000000000096c11ce18000000000000000890183d980000000000000000002bbe2 <|
  consChunk 288 0x8000000000000000548558628000000000000000687a2ff280000000000000008a283dc5 <|
  consChunk 288 0x8000000000000000067129d18000000000000000350648168000000000000000471cbbd1 <|
  consChunk 288 0x80000000000000001483797f800000000000000020710a3380000000000000002b864cae <|
  consChunk 288 0x800000000000000000531dee80000000000000000e9666ce800000000000000007ced73a <|
  consChunk 288 0x80000000000000000444f47e80000000000000000197cac880000000000000000ade3d1c <|
  consChunk 288 0x80000000000000000534c435800000000000000000709e9080000000000000000541e05a <|
  consChunk 288 0x80000000000000000143ee9c80000000000000000268a2248000000000000000012ec1b8 <|
  consChunk 288 0x800000000000000000c46b56800000000000000000d3d84380000000000000000115aef2 <|
  0x80000000000002062c491101800000000000004473a2d1008000000000000001a21295ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1721` pass. -/
theorem node1721_first : firstCheck 1721 node1721 = true := by
  cega

/-- The fields `13` to `24` of the node `1721` pass. -/
theorem node1721_second : fieldsCheck 13 12 1721 node1721 = true := by
  cega

/-- The stored value of the node `1722`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1722 : ℕ :=
  consChunk 288 0x8000000000000000012c52bf8000000000000000071a2cf07ffffffffffffffff9ae2818 <|
  consChunk 288 0x800000000000000000f6a94c7ffffffffffffffffea6a6587ffffffffffffffffe1bcc54 <|
  consChunk 288 0x7fffffffffffffffff79bbd38000000000000000008aef287fffffffffffffffff40665b <|
  consChunk 288 0x800000000000000000410e9a7fffffffffffffffffbfca0d80000000000000000082f89b <|
  consChunk 288 0x7fffffffffffffffffce4a1d7fffffffffffffffffc4c58c8000000000000000003cdae4 <|
  consChunk 288 0x7ffffffffffffffffff6ea678000000000000000003e6ab38000000000000000000573fb <|
  consChunk 288 0x7ffffffffffffffffff23bb38000000000000000002175b27fffffffffffffffffdbc167 <|
  consChunk 288 0x7fffffffffffffffffe36ae57ffffffffffffffffff1f6447fffffffffffffffffd8cf48 <|
  consChunk 288 0x80000000000000008e7f1ab480000000000000008041a253800000000000000000030ea1 <|
  consChunk 288 0x800000000000000053077df880000000000000006527dc0d800000000000000083c77d60 <|
  consChunk 288 0x800000000000000006893cbd800000000000000035ae9c52800000000000000046e8e736 <|
  consChunk 288 0x8000000000000000158500bc800000000000000021b3fc9880000000000000002ca1f109 <|
  consChunk 288 0x80000000000000000041092580000000000000000f6dd7668000000000000000083f4b9b <|
  consChunk 288 0x80000000000000000430f42b800000000000000001dd8def80000000000000000b69fea4 <|
  consChunk 288 0x800000000000000005737b6980000000000000000056fcf6800000000000000005c92453 <|
  consChunk 288 0x8000000000000000017ca439800000000000000002432387800000000000000001684f1d <|
  consChunk 288 0x800000000000000000c017ea800000000000000000f9866a800000000000000000ed635e <|
  0x800000000000021d274b01e98000000000000043ab1192298000000000000001a23d1135

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1722` pass. -/
theorem node1722_first : firstCheck 1722 node1722 = true := by
  cega

/-- The fields `13` to `24` of the node `1722` pass. -/
theorem node1722_second : fieldsCheck 13 12 1722 node1722 = true := by
  cega

/-- The stored value of the node `1723`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1723 : ℕ :=
  consChunk 288 0x8000000000000000012a836b800000000000000006f6df3d7ffffffffffffffff9cd4937 <|
  consChunk 288 0x800000000000000000f50a557ffffffffffffffffeaa3d3e7ffffffffffffffffe222bb2 <|
  consChunk 288 0x7fffffffffffffffff798378800000000000000000890ce17fffffffffffffffff413af5 <|
  consChunk 288 0x800000000000000000410e2e7fffffffffffffffffbeedc580000000000000000082e2a9 <|
  consChunk 288 0x7fffffffffffffffffcdba0f7fffffffffffffffffc628318000000000000000003d7417 <|
  consChunk 288 0x7ffffffffffffffffff5dc2b8000000000000000003df247800000000000000000048fce <|
  consChunk 288 0x7ffffffffffffffffff3374880000000000000000021db7f7fffffffffffffffffdc9ede <|
  consChunk 288 0x7fffffffffffffffffe3c2587ffffffffffffffffff2f4807fffffffffffffffffd910d7 <|
  consChunk 288 0x800000000000000054a549e780000000000000004b6d9747800000000000000000026fe0 <|
  consChunk 288 0x800000000000000033fe9fce80000000000000003e0761fb80000000000000004f3d5429 <|
  consChunk 288 0x8000000000000000043a1316800000000000000023120a3280000000000000002d3d3b1a <|
  consChunk 288 0x80000000000000000e91606280000000000000001677491880000000000000001d3a7e17 <|
  consChunk 288 0x8000000000000000001c312380000000000000000a877db1800000000000000005976bb4 <|
  consChunk 288 0x8000000000000000029e111780000000000000000164cbc2800000000000000007baa146 <|
  consChunk 288 0x800000000000000003b333ba8000000000000000002482408000000000000000041763cc <|
  consChunk 288 0x800000000000000001207df2800000000000000001553bc880000000000000000110b1ab <|
  consChunk 288 0x800000000000000000bbd9a7800000000000000000babd1e80000000000000000079eee3 <|
  0x80000000000001fedf5af38f8000000000000042e53e4fdd8000000000000001a2612f6f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1723` pass. -/
theorem node1723_first : firstCheck 1723 node1723 = true := by
  cega

/-- The fields `13` to `24` of the node `1723` pass. -/
theorem node1723_second : fieldsCheck 13 12 1723 node1723 = true := by
  cega

/-- The stored value of the node `1724`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1724 : ℕ :=
  consChunk 288 0x8000000000000000012faee9800000000000000006db574e7ffffffffffffffff9e53510 <|
  consChunk 288 0x800000000000000000f8f36b7ffffffffffffffffea7f36c7ffffffffffffffffe222806 <|
  consChunk 288 0x7fffffffffffffffff74b83980000000000000000088ee147fffffffffffffffff3d2a55 <|
  consChunk 288 0x8000000000000000004318937fffffffffffffffffbad2fc80000000000000000086d868 <|
  consChunk 288 0x7fffffffffffffffffcacb6d7fffffffffffffffffc79f9f80000000000000000040d574 <|
  consChunk 288 0x7ffffffffffffffffff306528000000000000000003eca5b800000000000000000029944 <|
  consChunk 288 0x7ffffffffffffffffff5242980000000000000000023e0d07fffffffffffffffffdd8ed3 <|
  consChunk 288 0x7fffffffffffffffffe3ac1a7ffffffffffffffffff4e5d27fffffffffffffffffd86f5f <|
  consChunk 288 0x800000000000000019105ffb8000000000000000163b2d538000000000000000000108d7 <|
  consChunk 288 0x80000000000000001131e69c80000000000000001383cf4a8000000000000000180797d5 <|
  consChunk 288 0x8000000000000000016bd50580000000000000000cb6fec780000000000000000f70f97a <|
  consChunk 288 0x80000000000000000574adc580000000000000000812307c80000000000000000a12b120 <|
  consChunk 288 0x80000000000000000002d961800000000000000003f96f2a8000000000000000020c58ea <|
  consChunk 288 0x800000000000000000da86c7800000000000000000922a28800000000000000002e2804d <|
  consChunk 288 0x8000000000000000016a8e7480000000000000000002b41b80000000000000000195f0c3 <|
  consChunk 288 0x8000000000000000007cd47080000000000000000063c41480000000000000000070e4ed <|
  consChunk 288 0x800000000000000000b7b0308000000000000000004b968b8000000000000000001ad8bd <|
  0x80000000000001eb5c6069fd80000000000000423e6674ba8000000000000001a1cc33b9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1724` pass. -/
theorem node1724_first : firstCheck 1724 node1724 = true := by
  cega

/-- The fields `13` to `24` of the node `1724` pass. -/
theorem node1724_second : fieldsCheck 13 12 1724 node1724 = true := by
  cega

/-- The stored value of the node `1725`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1725 : ℕ :=
  consChunk 288 0x80000000000000000138f9d4800000000000000006c4aac47ffffffffffffffff9f8a74c <|
  consChunk 288 0x8000000000000000010021b17ffffffffffffffffea22c527ffffffffffffffffe1e53b3 <|
  consChunk 288 0x7fffffffffffffffff6d3c7380000000000000000089dd507fffffffffffffffff3635c1 <|
  consChunk 288 0x8000000000000000004656047fffffffffffffffffb4d10e8000000000000000008d308f <|
  consChunk 288 0x7fffffffffffffffffc678c27fffffffffffffffffc9209080000000000000000045d955 <|
  consChunk 288 0x7fffffffffffffffffef2664800000000000000000406974800000000000000000000399 <|
  consChunk 288 0x7ffffffffffffffffff79cb580000000000000000026da327fffffffffffffffffde87e0 <|
  consChunk 288 0x7fffffffffffffffffe354647ffffffffffffffffff7640d7fffffffffffffffffd74799 <|
  consChunk 288 0x80000000000000000d2c809d80000000000000000ccd927a7fffffffffffffffffff2d21 <|
  consChunk 288 0x8000000000000000079b8572800000000000000008eca42880000000000000000bf82412 <|
  consChunk 288 0x80000000000000000070577a8000000000000000054d004780000000000000000657a534 <|
  consChunk 288 0x800000000000000001c99ebe8000000000000000027f15df8000000000000000030df932 <|
  consChunk 288 0x80000000000000000009d9748000000000000000013bb95a8000000000000000009085a3 <|
  consChunk 288 0x8000000000000000005dccfa80000000000000000014c0ab800000000000000000ec0dbb <|
  consChunk 288 0x800000000000000000827fed8000000000000000000d6e4b8000000000000000005abc4d <|
  consChunk 288 0x8000000000000000001a65d88000000000000000003713d48000000000000000000da255 <|
  consChunk 288 0x800000000000000000b39b2d8000000000000000000825698000000000000000001f29f3 <|
  0x80000000000001eeccd8583a80000000000000419c7e5a428000000000000001a11ebaae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1725` pass. -/
theorem node1725_first : firstCheck 1725 node1725 = true := by
  cega

/-- The fields `13` to `24` of the node `1725` pass. -/
theorem node1725_second : fieldsCheck 13 12 1725 node1725 = true := by
  cega

/-- The stored value of the node `1726`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1726 : ℕ :=
  consChunk 288 0x80000000000000000142bc67800000000000000006af1d837ffffffffffffffffa0b1ddf <|
  consChunk 288 0x80000000000000000107b04d7ffffffffffffffffe9bf6747ffffffffffffffffe19f9ee <|
  consChunk 288 0x7fffffffffffffffff6579248000000000000000008af22c7fffffffffffffffff2eee42 <|
  consChunk 288 0x80000000000000000049b2d77fffffffffffffffffae9f4180000000000000000093caae <|
  consChunk 288 0x7fffffffffffffffffc202a27fffffffffffffffffca9c978000000000000000004b07c3 <|
  consChunk 288 0x7fffffffffffffffffeb2ed9800000000000000000421fab7ffffffffffffffffffd61e4 <|
  consChunk 288 0x7ffffffffffffffffffa1f2380000000000000000029ec277fffffffffffffffffdf7e0a <|
  consChunk 288 0x7fffffffffffffffffe2f3ed7ffffffffffffffffff9ec957fffffffffffffffffd6103d <|
  consChunk 288 0x80000000000000003b2ad3ce80000000000000003747879d7ffffffffffffffffffd47b7 <|
  consChunk 288 0x80000000000000001f75a3408000000000000000274cc63f80000000000000003561689d <|
  consChunk 288 0x8000000000000000021913fa800000000000000013361be1800000000000000019bab87d <|
  consChunk 288 0x800000000000000006aeb42280000000000000000a7453e080000000000000000e10e26f <|
  consChunk 288 0x8000000000000000002b7d0c800000000000000004a1e13b80000000000000000263f265 <|
  consChunk 288 0x800000000000000001926304800000000000000000553cba80000000000000000381f383 <|
  consChunk 288 0x800000000000000001c17eac8000000000000000003bfcc28000000000000000016ea4da <|
  consChunk 288 0x8000000000000000004c0b8a800000000000000000f5a6be8000000000000000003995c6 <|
  consChunk 288 0x800000000000000000af9a4580000000000000000028596d800000000000000000843b63 <|
  0x80000000000001ef219c5ca88000000000000040eda33f238000000000000001a0cad1d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1726` pass. -/
theorem node1726_first : firstCheck 1726 node1726 = true := by
  cega

/-- The fields `13` to `24` of the node `1726` pass. -/
theorem node1726_second : fieldsCheck 13 12 1726 node1726 = true := by
  cega

/-- The stored value of the node `1727`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1727 : ℕ :=
  consChunk 288 0x80000000000000000149517b80000000000000000696f4a77ffffffffffffffffa2013cc <|
  consChunk 288 0x8000000000000000010cbc527ffffffffffffffffe985e587ffffffffffffffffe186443 <|
  consChunk 288 0x7fffffffffffffffff5fd5668000000000000000008b44a37fffffffffffffffff29e341 <|
  consChunk 288 0x8000000000000000004c1c737fffffffffffffffffa9f3968000000000000000009887a8 <|
  consChunk 288 0x7fffffffffffffffffbea8c37fffffffffffffffffcc05578000000000000000004ee9aa <|
  consChunk 288 0x7fffffffffffffffffe8116f800000000000000000433d997ffffffffffffffffffb4692 <|
  consChunk 288 0x7ffffffffffffffffffc2a388000000000000000002c3bb57fffffffffffffffffe06570 <|
  consChunk 288 0x7fffffffffffffffffe2c35b7ffffffffffffffffffbfd497fffffffffffffffffd53fbf <|
  consChunk 288 0x80000000000000007d7ed15c800000000000000072fcf17c7ffffffffffffffffffbc342 <|
  consChunk 288 0x8000000000000000455c545c800000000000000055e051bd800000000000000072793c7f <|
  consChunk 288 0x80000000000000000509b40080000000000000002b322c95800000000000000039db1052 <|
  consChunk 288 0x8000000000000000102d9978800000000000000019799e9e8000000000000000221d6cce <|
  consChunk 288 0x8000000000000000004c320880000000000000000b6b7a9f8000000000000000060a7a0b <|
  consChunk 288 0x8000000000000000037d07cd8000000000000000011f34da8000000000000000088c1282 <|
  consChunk 288 0x800000000000000004261370800000000000000000683dea800000000000000003f1b87e <|
  consChunk 288 0x800000000000000000e9f96380000000000000000203ef8c800000000000000000d0f3e7 <|
  consChunk 288 0x800000000000000000abad2380000000000000000091c23c800000000000000000f7aa66 <|
  0x80000000000001fd3e459c7980000000000000402efcaec78000000000000001a0e59106

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1727` pass. -/
theorem node1727_first : firstCheck 1727 node1727 = true := by
  cega

/-- The fields `13` to `24` of the node `1727` pass. -/
theorem node1727_second : fieldsCheck 13 12 1727 node1727 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

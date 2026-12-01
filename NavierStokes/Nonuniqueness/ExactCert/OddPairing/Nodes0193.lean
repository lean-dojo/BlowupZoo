/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0181
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1544` to `1551` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1544` to `1551`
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

* `node1544` to `node1551`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1544_first`, `_second` to `node1551_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1544`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1544 : ℕ :=
  consChunk 288 0x800000000000000022d5857c8000000000000000bd7a31d97fffffffffffffff57383315 <|
  consChunk 288 0x80000000000000001c5f95697fffffffffffffffd9613b137fffffffffffffffcae4100b <|
  consChunk 288 0x7fffffffffffffffef84e88080000000000000000f3b8ca47fffffffffffffffe9ad59ff <|
  consChunk 288 0x800000000000000007d961a17ffffffffffffffff78e916680000000000000000fc0ef4e <|
  consChunk 288 0x7ffffffffffffffff98aef4a7ffffffffffffffffa06440b800000000000000007d4b154 <|
  consChunk 288 0x7ffffffffffffffffe01466980000000000000000724398e7fffffffffffffffffe815b8 <|
  consChunk 288 0x7fffffffffffffffff2be41f80000000000000000457f2b27ffffffffffffffffc5bd79f <|
  consChunk 288 0x7ffffffffffffffffcd63a297fffffffffffffffff1fc09a7ffffffffffffffffb77b8a8 <|
  consChunk 288 0x80000000000000001e4b0b0c80000000000000001ac0b9607fffffffffffffffffd38ec4 <|
  consChunk 288 0x800000000000000014d1ac6f800000000000000017a190ee80000000000000001d0925f3 <|
  consChunk 288 0x800000000000000001b9eba980000000000000000f7473af800000000000000012bc5d44 <|
  consChunk 288 0x800000000000000006a60db9800000000000000009d0e76980000000000000000c3da5e6 <|
  consChunk 288 0x80000000000000000003a273800000000000000004d823138000000000000000027dc22e <|
  consChunk 288 0x800000000000000001087b4d800000000000000000b298ba800000000000000003842884 <|
  consChunk 288 0x800000000000000001ba3f57800000000000000000032d1d800000000000000001ef52de <|
  consChunk 288 0x80000000000000000099824680000000000000000078492a8000000000000000008a1c20 <|
  consChunk 288 0x8000000000000000138e93d18000000000000000005c52008000000000000000001fe9d1 <|
  0x800000000000000201234ee780000000000001546eb6d890800000000000000002326c72

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1544` pass. -/
theorem node1544_first : firstCheck 1544 node1544 = true := by
  cega

/-- The fields `13` to `24` of the node `1544` pass. -/
theorem node1544_second : fieldsCheck 13 12 1544 node1544 = true := by
  cega

/-- The stored value of the node `1545`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1545 : ℕ :=
  consChunk 288 0x800000000000000021f8b5948000000000000000ba2fc3667fffffffffffffff5a2a52f2 <|
  consChunk 288 0x80000000000000001bad93c07fffffffffffffffda3ff0687fffffffffffffffcc021476 <|
  consChunk 288 0x7fffffffffffffffeffc9e5c80000000000000000eea4d147fffffffffffffffea3fd33a <|
  consChunk 288 0x800000000000000007a1f89c7ffffffffffffffff7d69b8080000000000000000f52853d <|
  consChunk 288 0x7ffffffffffffffff9c0ae407ffffffffffffffffa1cea7680000000000000000794aaec <|
  consChunk 288 0x7ffffffffffffffffe1e5af9800000000000000006f8535c7ffffffffffffffffff548ad <|
  consChunk 288 0x7fffffffffffffffff23e2a7800000000000000004337e2b7ffffffffffffffffc6955ea <|
  consChunk 288 0x7ffffffffffffffffce7c4337fffffffffffffffff17e4a57ffffffffffffffffb943400 <|
  consChunk 288 0x80000000000000001f84b32080000000000000001d9b11ce7fffffffffffffffffdd98b2 <|
  consChunk 288 0x80000000000000001054c30f80000000000000001486105f80000000000000001c2be2e7 <|
  consChunk 288 0x8000000000000000010da0e680000000000000000a097c4c80000000000000000d3d8baf <|
  consChunk 288 0x8000000000000000035325428000000000000000051ada22800000000000000006e3d455 <|
  consChunk 288 0x8000000000000000001a747880000000000000000246d504800000000000000001230b09 <|
  consChunk 288 0x800000000000000000cfca708000000000000000001fa807800000000000000001bc1580 <|
  consChunk 288 0x800000000000000000e6d13c80000000000000000023f1aa800000000000000000a4c328 <|
  consChunk 288 0x80000000000000000022ae9a8000000000000000008337b580000000000000000013b786 <|
  consChunk 288 0x8000000000000000134026548000000000000000000db40d8000000000000000004af8ff <|
  0x8000000000000002031e14a08000000000000151d3da38648000000000000000022e0188

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1545` pass. -/
theorem node1545_first : firstCheck 1545 node1545 = true := by
  cega

/-- The fields `13` to `24` of the node `1545` pass. -/
theorem node1545_second : fieldsCheck 13 12 1545 node1545 = true := by
  cega

/-- The stored value of the node `1546`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1546 : ℕ :=
  consChunk 288 0x80000000000000002118aabc8000000000000000b6eadae47fffffffffffffff5d178425 <|
  consChunk 288 0x80000000000000001af90cdf7fffffffffffffffdb20ce8b7fffffffffffffffcd21d533 <|
  consChunk 288 0x7ffffffffffffffff076cb0880000000000000000e989b377fffffffffffffffead4b4f2 <|
  consChunk 288 0x8000000000000000076986d07ffffffffffffffff820996780000000000000000ee1f386 <|
  consChunk 288 0x7ffffffffffffffff9f7d77e7ffffffffffffffffa3325bb80000000000000000752f93c <|
  consChunk 288 0x7ffffffffffffffffe3ca9a8800000000000000006cbdb1b80000000000000000003403f <|
  consChunk 288 0x7fffffffffffffffff1b25408000000000000000040e0c767ffffffffffffffffc76905e <|
  consChunk 288 0x7ffffffffffffffffcf975f07fffffffffffffffff0f46527ffffffffffffffffbb118be <|
  consChunk 288 0x800000000000000050b8887080000000000000004b27f86e7fffffffffffffffffe8368a <|
  consChunk 288 0x800000000000000028f47a5d8000000000000000346addb98000000000000000482be47e <|
  consChunk 288 0x800000000000000002c218b1800000000000000017dd6235800000000000000020f9a45a <|
  consChunk 288 0x80000000000000000806b43080000000000000000ceb3477800000000000000011fa030b <|
  consChunk 288 0x8000000000000000004170c780000000000000000581dde0800000000000000002e60380 <|
  consChunk 288 0x8000000000000000020fdeee8000000000000000005187f480000000000000000437ce2a <|
  consChunk 288 0x80000000000000000217293980000000000000000059fba78000000000000000019dc2d2 <|
  consChunk 288 0x8000000000000000004669958000000000000000014fdbd980000000000000000033aea2 <|
  consChunk 288 0x800000000000000012f2df1d80000000000000000026d4e3800000000000000000bba27d <|
  0x8000000000000002043ee499800000000000014f35a774de800000000000000002299e5f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1546` pass. -/
theorem node1546_first : firstCheck 1546 node1546 = true := by
  cega

/-- The fields `13` to `24` of the node `1546` pass. -/
theorem node1546_second : fieldsCheck 13 12 1546 node1546 = true := by
  cega

/-- The stored value of the node `1547`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1547 : ℕ :=
  consChunk 288 0x8000000000000000204887488000000000000000b3bee13c7fffffffffffffff5fedac3e <|
  consChunk 288 0x80000000000000001a512a4a7fffffffffffffffdbf3d3b77fffffffffffffffce32150d <|
  consChunk 288 0x7ffffffffffffffff0e6cb2b80000000000000000e4b38417fffffffffffffffeb5e89db <|
  consChunk 288 0x80000000000000000735aeb57ffffffffffffffff86387ad80000000000000000e7a61ae <|
  consChunk 288 0x7ffffffffffffffffa29d7847ffffffffffffffffa4945a98000000000000000071751f5 <|
  consChunk 288 0x7ffffffffffffffffe5738ec800000000000000006a26a588000000000000000000ef84f <|
  consChunk 288 0x7fffffffffffffffff145648800000000000000003ec1dfd7ffffffffffffffffc83c997 <|
  consChunk 288 0x7ffffffffffffffffd0a28b47fffffffffffffffff0894937ffffffffffffffffbcbf828 <|
  consChunk 288 0x8000000000000000893635fa80000000000000007dbbbf327ffffffffffffffffff13496 <|
  consChunk 288 0x80000000000000004a39107f80000000000000005ce2f04980000000000000007c9f9de9 <|
  consChunk 288 0x8000000000000000056f0b9380000000000000002d5ebf5780000000000000003d83024e <|
  consChunk 288 0x800000000000000010d062ed80000000000000001abebf4d8000000000000000244e9f8e <|
  consChunk 288 0x800000000000000000588a3580000000000000000bd3ff5e8000000000000000064e84af <|
  consChunk 288 0x800000000000000003bf0ff78000000000000000011df723800000000000000008e30567 <|
  consChunk 288 0x8000000000000000044b8d3f80000000000000000078dc158000000000000000040965b6 <|
  consChunk 288 0x800000000000000000e5c0fc80000000000000000234f9ec800000000000000000ced960 <|
  consChunk 288 0x800000000000000012a6b9fe80000000000000000092a7ac80000000000000000114cf12 <|
  0x800000000000000211a09ec4800000000000014c923a23368000000000000000022542ea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1547` pass. -/
theorem node1547_first : firstCheck 1547 node1547 = true := by
  cega

/-- The fields `13` to `24` of the node `1547` pass. -/
theorem node1547_second : fieldsCheck 13 12 1547 node1547 = true := by
  cega

/-- The stored value of the node `1548`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1548 : ℕ :=
  consChunk 288 0x80000000000000001f981fd08000000000000000b0bbec777fffffffffffffff629dd7a1 <|
  consChunk 288 0x800000000000000019c277917fffffffffffffffdcabc1667fffffffffffffffcf248c32 <|
  consChunk 288 0x7ffffffffffffffff1422cb180000000000000000e06149d7fffffffffffffffebd22f18 <|
  consChunk 288 0x8000000000000000070b16967ffffffffffffffff897f31880000000000000000e250a97 <|
  consChunk 288 0x7ffffffffffffffffa513e5d7ffffffffffffffffa5f8b88800000000000000006e81666 <|
  consChunk 288 0x7ffffffffffffffffe69ec608000000000000000067efb5280000000000000000015f509 <|
  consChunk 288 0x7fffffffffffffffff11a7c9800000000000000003d16c747ffffffffffffffffc9137b2 <|
  consChunk 288 0x7ffffffffffffffffd18e76c7fffffffffffffffff0606317ffffffffffffffffbe2cea3 <|
  consChunk 288 0x80000000000000009a6954f580000000000000008ba0d6937ffffffffffffffffff6c15e <|
  consChunk 288 0x800000000000000058a9075280000000000000006c8a697380000000000000008e4437d6 <|
  consChunk 288 0x800000000000000006e0044b800000000000000038c36d8380000000000000004b46356c <|
  consChunk 288 0x8000000000000000166b646e800000000000000023293d8a80000000000000002ec180f0 <|
  consChunk 288 0x8000000000000000004cbc4680000000000000001002d0558000000000000000088bad5b <|
  consChunk 288 0x800000000000000004796d0f800000000000000001dbe4ba80000000000000000be14549 <|
  consChunk 288 0x800000000000000005b0d3588000000000000000006730bc800000000000000005e75c90 <|
  consChunk 288 0x8000000000000000017c984e80000000000000000275a78880000000000000000164e773 <|
  consChunk 288 0x8000000000000000125bb2d6800000000000000000f826988000000000000000010d0227 <|
  0x800000000000000254bc057f8000000000000149e9f60f2880000000000000000220ef1a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1548` pass. -/
theorem node1548_first : firstCheck 1548 node1548 = true := by
  cega

/-- The fields `13` to `24` of the node `1548` pass. -/
theorem node1548_second : fieldsCheck 13 12 1548 node1548 = true := by
  cega

/-- The stored value of the node `1549`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1549 : ℕ :=
  consChunk 288 0x80000000000000001f1099178000000000000000adeb486e7fffffffffffffff651f71a6 <|
  consChunk 288 0x8000000000000000195433e97fffffffffffffffdd40f1637fffffffffffffffcff0f69e <|
  consChunk 288 0x7ffffffffffffffff182e9e480000000000000000dcb78127fffffffffffffffec29356d <|
  consChunk 288 0x800000000000000006ec6a5f7ffffffffffffffff8b98fcf80000000000000000de743bc <|
  consChunk 288 0x7ffffffffffffffffa6ae8ce7ffffffffffffffffa761c77800000000000000006c8f6af <|
  consChunk 288 0x7ffffffffffffffffe72654880000000000000000663460c80000000000000000016ca77 <|
  consChunk 288 0x7fffffffffffffffff145bb5800000000000000003c01f397ffffffffffffffffc9ef8fb <|
  consChunk 288 0x7ffffffffffffffffd2523187fffffffffffffffff08e0fa7ffffffffffffffffbf471f3 <|
  consChunk 288 0x80000000000000007626b419800000000000000069635fd77ffffffffffffffffff7d0ec <|
  consChunk 288 0x80000000000000004865d37d8000000000000000567eb8c380000000000000006e920141 <|
  consChunk 288 0x800000000000000005e4dcec800000000000000030af8e1280000000000000003ef2a6e4 <|
  consChunk 288 0x8000000000000000143bb41880000000000000001f3def42800000000000000028b7b9ae <|
  consChunk 288 0x80000000000000000027a0c580000000000000000e9da514800000000000000007c5be84 <|
  consChunk 288 0x800000000000000003a5a67f800000000000000001eee41f80000000000000000abc5fe6 <|
  consChunk 288 0x800000000000000005215ef2800000000000000000336def800000000000000005ae40c1 <|
  consChunk 288 0x8000000000000000018eb4e2800000000000000001dc9f9a8000000000000000017a3a4e <|
  consChunk 288 0x80000000000000001211c59280000000000000000103b9bb800000000000000000aaae00 <|
  0x80000000000000025ee85432800000000000014743f2632f8000000000000000021ca2e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1549` pass. -/
theorem node1549_first : firstCheck 1549 node1549 = true := by
  cega

/-- The fields `13` to `24` of the node `1549` pass. -/
theorem node1549_second : fieldsCheck 13 12 1549 node1549 = true := by
  cega

/-- The stored value of the node `1550`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1550 : ℕ :=
  consChunk 288 0x80000000000000001eb285ca8000000000000000ab4d85897fffffffffffffff67720edc <|
  consChunk 288 0x80000000000000001906d3f07fffffffffffffffddb2e9977fffffffffffffffd096c91e <|
  consChunk 288 0x7ffffffffffffffff1a8a6a780000000000000000d9b892e7fffffffffffffffec63347a <|
  consChunk 288 0x800000000000000006d9ceec7ffffffffffffffff8c81b7b80000000000000000dc1640f <|
  consChunk 288 0x7ffffffffffffffffa76a5877ffffffffffffffffa8cfa1f800000000000000006ba2f8e <|
  consChunk 288 0x7ffffffffffffffffe707f388000000000000000064f65a9800000000000000000116723 <|
  consChunk 288 0x7fffffffffffffffff1c81e6800000000000000003b859e57ffffffffffffffffcad0de6 <|
  consChunk 288 0x7ffffffffffffffffd2ed05c7fffffffffffffffff1136f37ffffffffffffffffc00cea1 <|
  consChunk 288 0x80000000000000003a5ab21b80000000000000003342fc487ffffffffffffffffff453cb <|
  consChunk 288 0x800000000000000026f26bc880000000000000002cfc94c6800000000000000037b662ae <|
  consChunk 288 0x8000000000000000034c5ee480000000000000001be9f061800000000000000022cc047d <|
  consChunk 288 0x80000000000000000c19aad18000000000000000124383418000000000000000173256b3 <|
  consChunk 288 0x800000000000000000079151800000000000000008d2b11d800000000000000004a29ef1 <|
  consChunk 288 0x800000000000000001f3577380000000000000000147fee48000000000000000066b5278 <|
  consChunk 288 0x80000000000000000316d7148000000000000000000800a58000000000000000038f898c <|
  consChunk 288 0x8000000000000000010e0ba6800000000000000000e82d5e800000000000000000fdb45d <|
  consChunk 288 0x800000000000000011c8ee29800000000000000000ac0e2e8000000000000000003eeb4a <|
  0x80000000000000020c65b0868000000000000144bc926813800000000000000002185e33

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1550` pass. -/
theorem node1550_first : firstCheck 1550 node1550 = true := by
  cega

/-- The fields `13` to `24` of the node `1550` pass. -/
theorem node1550_second : fieldsCheck 13 12 1550 node1550 = true := by
  cega

/-- The stored value of the node `1551`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1551 : ℕ :=
  consChunk 288 0x80000000000000001e75e6c58000000000000000a8da73517fffffffffffffff699d6bd4 <|
  consChunk 288 0x800000000000000018d401c67fffffffffffffffde085c177fffffffffffffffd11d3394 <|
  consChunk 288 0x7ffffffffffffffff1b8aeee80000000000000000d744c957fffffffffffffffec85cab2 <|
  consChunk 288 0x800000000000000006d0e3987ffffffffffffffff8c75c3080000000000000000daec40b <|
  consChunk 288 0x7ffffffffffffffffa77348e7ffffffffffffffffaa40323800000000000000006b88a5d <|
  consChunk 288 0x7ffffffffffffffffe664f5080000000000000000641d88480000000000000000007128e <|
  consChunk 288 0x7fffffffffffffffff28f96b800000000000000003b83c4f7ffffffffffffffffcbb599b <|
  consChunk 288 0x7ffffffffffffffffd36681c7fffffffffffffffff1de7317ffffffffffffffffc08e82c <|
  consChunk 288 0x80000000000000001874a170800000000000000015feb7347fffffffffffffffffed367e <|
  consChunk 288 0x8000000000000000101459f3800000000000000012620a1180000000000000001711a7bb <|
  consChunk 288 0x8000000000000000013a6d7880000000000000000bc4475d80000000000000000e360a78 <|
  consChunk 288 0x800000000000000004cb5c81800000000000000007005be3800000000000000008b053c1 <|
  consChunk 288 0x80000000000000000006ca2d80000000000000000374e8b4800000000000000001bce2fb <|
  consChunk 288 0x800000000000000000ca905980000000000000000071c8dd800000000000000002860d00 <|
  consChunk 288 0x800000000000000001456c428000000000000000000887d58000000000000000014e4740 <|
  consChunk 288 0x800000000000000000660c0c800000000000000000626d9780000000000000000056a1a5 <|
  consChunk 288 0x8000000000000000118128a280000000000000000039a9be80000000000000000022e1cd <|
  0x80000000000000021426183280000000000001424816c400800000000000000002142100

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1551` pass. -/
theorem node1551_first : firstCheck 1551 node1551 = true := by
  cega

/-- The fields `13` to `24` of the node `1551` pass. -/
theorem node1551_second : fieldsCheck 13 12 1551 node1551 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0184
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1568` to `1575` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1568` to `1575`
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

* `node1568` to `node1575`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1568_first`, `_second` to `node1575_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1568`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1568 : ℕ :=
  consChunk 288 0x80000000000000001805c36480000000000000008160fd287fffffffffffffff8cbcaa15 <|
  consChunk 288 0x80000000000000001390859b7fffffffffffffffe5712d697fffffffffffffffdb8e67be <|
  consChunk 288 0x7ffffffffffffffff4944fc780000000000000000a72cd937ffffffffffffffff094cb7c <|
  consChunk 288 0x8000000000000000056f5b947ffffffffffffffffa1b6cdb80000000000000000ae77777 <|
  consChunk 288 0x7ffffffffffffffffb7f95ae7ffffffffffffffffbef304a800000000000000005746dee <|
  consChunk 288 0x7ffffffffffffffffe904db0800000000000000004ebaba47fffffffffffffffffe3937e <|
  consChunk 288 0x7fffffffffffffffff7a328a800000000000000003079d747ffffffffffffffffd86107e <|
  consChunk 288 0x7ffffffffffffffffdd3debd7fffffffffffffffff7226c47ffffffffffffffffce01d6f <|
  consChunk 288 0x80000000000000009d5ed4ab80000000000000008e6fb55a7fffffffffffffffffd91496 <|
  consChunk 288 0x80000000000000005ad211f680000000000000006eb5e4bd8000000000000000910a1ca8 <|
  consChunk 288 0x800000000000000006e96e4b80000000000000003a79485480000000000000004d1da7ed <|
  consChunk 288 0x800000000000000016f64c05800000000000000023d05ca080000000000000002f545547 <|
  consChunk 288 0x8000000000000000004e444c80000000000000001061be59800000000000000008af6c8c <|
  consChunk 288 0x80000000000000000491e878800000000000000001df2cf680000000000000000c27a39c <|
  consChunk 288 0x800000000000000005daf44780000000000000000069aec1800000000000000005fdf6a6 <|
  consChunk 288 0x80000000000000000183be288000000000000000028243e0800000000000000001662576 <|
  consChunk 288 0x80000000000000000d52db79800000000000000000f7659480000000000000000115737e <|
  0x800000000000022637161ae1800000000000011949b9190b8000000000000001a69982e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1568` pass. -/
theorem node1568_first : firstCheck 1568 node1568 = true := by
  cega

/-- The fields `13` to `24` of the node `1568` pass. -/
theorem node1568_second : fieldsCheck 13 12 1568 node1568 = true := by
  cega

/-- The stored value of the node `1569`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1569 : ℕ :=
  consChunk 288 0x800000000000000017a9b8e980000000000000007f53484b7fffffffffffffff8e911bc4 <|
  consChunk 288 0x8000000000000000134577967fffffffffffffffe5d8bc827fffffffffffffffdc1e24c0 <|
  consChunk 288 0x7ffffffffffffffff4bedd6680000000000000000a4983127ffffffffffffffff0cf5a91 <|
  consChunk 288 0x8000000000000000055aecef7ffffffffffffffffa30735080000000000000000abe9f01 <|
  consChunk 288 0x7ffffffffffffffffb8fbf317ffffffffffffffffc0008a380000000000000000560caf5 <|
  consChunk 288 0x7ffffffffffffffffe947133800000000000000004d8b3fb7fffffffffffffffffe305a8 <|
  consChunk 288 0x7fffffffffffffffff7d3fbd800000000000000002fccc3f7ffffffffffffffffd9055ab <|
  consChunk 288 0x7ffffffffffffffffddc5d757fffffffffffffffff7560727ffffffffffffffffcec1871 <|
  consChunk 288 0x80000000000000007996365180000000000000006ca8a04c7fffffffffffffffffd8ef27 <|
  consChunk 288 0x80000000000000004a800214800000000000000058d40d21800000000000000071b4652b <|
  consChunk 288 0x800000000000000005f4098f8000000000000000322aee39800000000000000040adc914 <|
  consChunk 288 0x800000000000000014afff0580000000000000001fd54efa8000000000000000295458f3 <|
  consChunk 288 0x8000000000000000002a6ac580000000000000000eec1c09800000000000000007e58309 <|
  consChunk 288 0x800000000000000003be84f8800000000000000001f052a280000000000000000af79400 <|
  consChunk 288 0x80000000000000000543ae5e8000000000000000003761a1800000000000000005bf9960 <|
  consChunk 288 0x800000000000000001933468800000000000000001eb3a218000000000000000017a3509 <|
  consChunk 288 0x80000000000000000d1bf3568000000000000000010279fb800000000000000000b45d0a <|
  0x8000000000000229bfe129428000000000000116ea040a4d8000000000000001a6c1fd40

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1569` pass. -/
theorem node1569_first : firstCheck 1569 node1569 = true := by
  cega

/-- The fields `13` to `24` of the node `1569` pass. -/
theorem node1569_second : fieldsCheck 13 12 1569 node1569 = true := by
  cega

/-- The stored value of the node `1570`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1570 : ℕ :=
  consChunk 288 0x8000000000000000172d555480000000000000007d2af6457fffffffffffffff907eb062 <|
  consChunk 288 0x800000000000000012e0cfa47fffffffffffffffe65af91a7fffffffffffffffdcca276a <|
  consChunk 288 0x7ffffffffffffffff4ff0a8080000000000000000a1872917ffffffffffffffff120c048 <|
  consChunk 288 0x8000000000000000053cdf327ffffffffffffffffa55073880000000000000000a82bc63 <|
  consChunk 288 0x7ffffffffffffffffbab3ec87ffffffffffffffffc1017518000000000000000053fdf9d <|
  consChunk 288 0x7ffffffffffffffffea145ef800000000000000004bfacab7fffffffffffffffffe7c7f2 <|
  consChunk 288 0x7fffffffffffffffff7b91a8800000000000000002ea37477ffffffffffffffffd9a00bc <|
  consChunk 288 0x7ffffffffffffffffde6c43d7fffffffffffffffff73d6077ffffffffffffffffcfc2ee7 <|
  consChunk 288 0x80000000000000003bb5c47a8000000000000000349a1cb57fffffffffffffffffdca97c <|
  consChunk 288 0x800000000000000027af9d4080000000000000002dd9f1bc800000000000000038ef73b7 <|
  consChunk 288 0x800000000000000003508f7f80000000000000001c6584208000000000000000236228d4 <|
  consChunk 288 0x80000000000000000c3c2c4a800000000000000012704eca800000000000000017619a76 <|
  consChunk 288 0x800000000000000000094ac0800000000000000008e93cc7800000000000000004ab7689 <|
  consChunk 288 0x800000000000000001fc3475800000000000000001475a378000000000000000067cb4b4 <|
  consChunk 288 0x80000000000000000321144d8000000000000000000a292f80000000000000000392f11b <|
  consChunk 288 0x8000000000000000010f086e800000000000000000ee021e800000000000000000fccdd0 <|
  consChunk 288 0x80000000000000000ce5dc21800000000000000000aaba74800000000000000000430bfd <|
  0x80000000000001fb47e164c98000000000000114a801f1e28000000000000001a6c3d3bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1570` pass. -/
theorem node1570_first : firstCheck 1570 node1570 = true := by
  cega

/-- The fields `13` to `24` of the node `1570` pass. -/
theorem node1570_second : fieldsCheck 13 12 1570 node1570 = true := by
  cega

/-- The stored value of the node `1571`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1571 : ℕ :=
  consChunk 288 0x8000000000000000169772be80000000000000007aeedacc7fffffffffffffff927ef2da <|
  consChunk 288 0x80000000000000001267fb007fffffffffffffffe6f229c57fffffffffffffffdd8c4dd5 <|
  consChunk 288 0x7ffffffffffffffff5504bd5800000000000000009e14cbe7ffffffffffffffff1842bb0 <|
  consChunk 288 0x800000000000000005173c407ffffffffffffffffa85eaf180000000000000000a37cdcc <|
  consChunk 288 0x7ffffffffffffffffbcfb7dc7ffffffffffffffffc1f7ab6800000000000000005146e8f <|
  consChunk 288 0x7ffffffffffffffffeb5012f800000000000000004a1dfdc7ffffffffffffffffff0c084 <|
  consChunk 288 0x7fffffffffffffffff762132800000000000000002d17b1a7ffffffffffffffffda32b61 <|
  consChunk 288 0x7ffffffffffffffffdf2ab857fffffffffffffffff6e808e7ffffffffffffffffd0f828d <|
  consChunk 288 0x8000000000000000162e6b74800000000000000013f47dbf7fffffffffffffffffe3780a <|
  consChunk 288 0x80000000000000000ead5e10800000000000000010ca2c72800000000000000014ffc249 <|
  consChunk 288 0x80000000000000000128599b80000000000000000acd113d80000000000000000d093e18 <|
  consChunk 288 0x8000000000000000047803f180000000000000000689b87580000000000000000824e388 <|
  consChunk 288 0x8000000000000000000600f28000000000000000033b5095800000000000000001a2888d <|
  consChunk 288 0x800000000000000000b97f508000000000000000006e6d6b8000000000000000025ad4d5 <|
  consChunk 288 0x8000000000000000012e073d80000000000000000006f0688000000000000000013db67e <|
  consChunk 288 0x80000000000000000062b65c80000000000000000058f6a380000000000000000054a1b6 <|
  consChunk 288 0x80000000000000000cb092ed800000000000000000382f998000000000000000001d8705 <|
  0x80000000000001fc4981208880000000000001127ef737588000000000000001a6a550cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1571` pass. -/
theorem node1571_first : firstCheck 1571 node1571 = true := by
  cega

/-- The fields `13` to `24` of the node `1571` pass. -/
theorem node1571_second : fieldsCheck 13 12 1571 node1571 = true := by
  cega

/-- The stored value of the node `1572`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1572 : ℕ :=
  consChunk 288 0x800000000000000015f4a340800000000000000078aba5e77fffffffffffffff9485fce1 <|
  consChunk 288 0x800000000000000011e4ef157fffffffffffffffe793cb9a7fffffffffffffffde594b7b <|
  consChunk 288 0x7ffffffffffffffff5aa50f8800000000000000009a72f267ffffffffffffffff1f0c63f <|
  consChunk 288 0x800000000000000004edbba27ffffffffffffffffabd30d5800000000000000009e526a0 <|
  consChunk 288 0x7ffffffffffffffffbf8d7997ffffffffffffffffc2e6820800000000000000004e387f5 <|
  consChunk 288 0x7ffffffffffffffffecc5cbe80000000000000000481ab127ffffffffffffffffffbf07b <|
  consChunk 288 0x7fffffffffffffffff6eb19f800000000000000002b58c747ffffffffffffffffdac025b <|
  consChunk 288 0x7ffffffffffffffffdff52ed7fffffffffffffffff6725377ffffffffffffffffd247ae2 <|
  consChunk 288 0x80000000000000002772e4bf8000000000000000252de1157fffffffffffffffffebe78e <|
  consChunk 288 0x800000000000000013b5371280000000000000001938c4258000000000000000230d86fb <|
  consChunk 288 0x8000000000000000013fc49f80000000000000000b93487a80000000000000000fb97dd5 <|
  consChunk 288 0x800000000000000003aecdee800000000000000005ce83ce8000000000000000080ce029 <|
  consChunk 288 0x8000000000000000002328158000000000000000027d9e24800000000000000001434e59 <|
  consChunk 288 0x800000000000000000fc08bc80000000000000000016fbb0800000000000000001ebdd34 <|
  consChunk 288 0x800000000000000000fdd42a800000000000000000302759800000000000000000a6a035 <|
  consChunk 288 0x8000000000000000001a7cce800000000000000000a4e6a38000000000000000000b6e65 <|
  consChunk 288 0x80000000000000000c7c14d580000000000000000008e34c8000000000000000006195bd <|
  0x80000000000001fd48e0cee88000000000000110559eb85e8000000000000001a68cde5a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1572` pass. -/
theorem node1572_first : firstCheck 1572 node1572 = true := by
  cega

/-- The fields `13` to `24` of the node `1572` pass. -/
theorem node1572_second : fieldsCheck 13 12 1572 node1572 = true := by
  cega

/-- The stored value of the node `1573`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1573 : ℕ :=
  consChunk 288 0x800000000000000015545fd18000000000000000767106ab7fffffffffffffff9685261d <|
  consChunk 288 0x80000000000000001163ee2b7fffffffffffffffe832ed8c7fffffffffffffffdf233233 <|
  consChunk 288 0x7ffffffffffffffff602e0f88000000000000000096df13a7ffffffffffffffff25baec2 <|
  consChunk 288 0x800000000000000004c4ed6f7ffffffffffffffffaf38f0380000000000000000993cb5a <|
  consChunk 288 0x7ffffffffffffffffc214cc77ffffffffffffffffc3d2015800000000000000004b36736 <|
  consChunk 288 0x7ffffffffffffffffee3527d80000000000000000461f77380000000000000000006e62e <|
  consChunk 288 0x7fffffffffffffffff676bb28000000000000000029a0ed07ffffffffffffffffdb4bb94 <|
  consChunk 288 0x7ffffffffffffffffe0bcc737fffffffffffffffff5ff0017ffffffffffffffffd3920ba <|
  consChunk 288 0x800000000000000060fd78ae800000000000000059cef27c7ffffffffffffffffff43022 <|
  consChunk 288 0x8000000000000000325b81de80000000000000003ff2e700800000000000000057393134 <|
  consChunk 288 0x80000000000000000382029a80000000000000001dd62d73800000000000000028fc2368 <|
  consChunk 288 0x80000000000000000a6fdc32800000000000000010be408b80000000000000001716434d <|
  consChunk 288 0x80000000000000000048bdbd8000000000000000073cad3d800000000000000003d60196 <|
  consChunk 288 0x80000000000000000289ec2180000000000000000087bee78000000000000000057fc589 <|
  consChunk 288 0x800000000000000002b18bac80000000000000000063d320800000000000000002456473 <|
  consChunk 288 0x8000000000000000007021188000000000000000019202f48000000000000000005c9f60 <|
  consChunk 288 0x80000000000000000c485efc800000000000000000436eca800000000000000000d67fa1 <|
  0x80000000000001fde6180fc9800000000000010e2752a1c08000000000000001a681dcc5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1573` pass. -/
theorem node1573_first : firstCheck 1573 node1573 = true := by
  cega

/-- The fields `13` to `24` of the node `1573` pass. -/
theorem node1573_second : fieldsCheck 13 12 1573 node1573 = true := by
  cega

/-- The stored value of the node `1574`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1574 : ℕ :=
  consChunk 288 0x800000000000000014c5a1a38000000000000000744e338d7fffffffffffffff986e4140 <|
  consChunk 288 0x800000000000000010f0d5917fffffffffffffffe8c308f27fffffffffffffffdfdc82da <|
  consChunk 288 0x7ffffffffffffffff6501959800000000000000009394be87ffffffffffffffff2ba5d7e <|
  consChunk 288 0x800000000000000004a139b37ffffffffffffffffb21f9328000000000000000094c7647 <|
  consChunk 288 0x7ffffffffffffffffc43f2c57ffffffffffffffffc4be05f8000000000000000048a1480 <|
  consChunk 288 0x7ffffffffffffffffef5fe898000000000000000044596008000000000000000000f4673 <|
  consChunk 288 0x7fffffffffffffffff6264658000000000000000028287c67ffffffffffffffffdbd8a6f <|
  consChunk 288 0x7ffffffffffffffffe1730d27fffffffffffffffff5af9bb7ffffffffffffffffd4b8cd4 <|
  consChunk 288 0x8000000000000000934466d98000000000000000865bb85a7ffffffffffffffffffa9948 <|
  consChunk 288 0x80000000000000005137cc65800000000000000064ef5c0380000000000000008663598a <|
  consChunk 288 0x8000000000000000061206fe80000000000000003263312c800000000000000043dbd2e8 <|
  consChunk 288 0x8000000000000000131bf89980000000000000001e456e11800000000000000028d00d3f <|
  consChunk 288 0x80000000000000000057d7ac80000000000000000d8502e880000000000000000737dd16 <|
  consChunk 288 0x80000000000000000419a79d80000000000000000162c19580000000000000000a1c76e3 <|
  consChunk 288 0x800000000000000004ddda168000000000000000007774d7800000000000000004c0ef66 <|
  consChunk 288 0x8000000000000000011bb90a8000000000000000025c666c800000000000000001048fde <|
  consChunk 288 0x80000000000000000c156e8b800000000000000000b744808000000000000000011bb9d2 <|
  0x8000000000000204c53d3a39800000000000010bf31e56bd8000000000000001a68614c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1574` pass. -/
theorem node1574_first : firstCheck 1574 node1574 = true := by
  cega

/-- The fields `13` to `24` of the node `1574` pass. -/
theorem node1574_second : fieldsCheck 13 12 1574 node1574 = true := by
  cega

/-- The stored value of the node `1575`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1575 : ℕ :=
  consChunk 288 0x80000000000000001453a4f88000000000000000724e9ae77fffffffffffffff9a36b158 <|
  consChunk 288 0x800000000000000010948c9a7fffffffffffffffe93ab7757fffffffffffffffe07b197c <|
  consChunk 288 0x7ffffffffffffffff68a912d8000000000000000090c0b3f7ffffffffffffffff304eb3c <|
  consChunk 288 0x80000000000000000485ec8b7ffffffffffffffffb4326b380000000000000000915b461 <|
  consChunk 288 0x7ffffffffffffffffc5cee247ffffffffffffffffc5ad6ea8000000000000000046c16ef <|
  consChunk 288 0x7fffffffffffffffff01766a8000000000000000042ea397800000000000000000134ee1 <|
  consChunk 288 0x7fffffffffffffffff6129dc800000000000000002719c237ffffffffffffffffdc694d4 <|
  consChunk 288 0x7ffffffffffffffffe20d1977fffffffffffffffff59d41f7ffffffffffffffffd5a5147 <|
  consChunk 288 0x800000000000000094d1ff6e8000000000000000861600f67ffffffffffffffffffdd910 <|
  consChunk 288 0x800000000000000056d0f141800000000000000069ab0619800000000000000089a565d3 <|
  consChunk 288 0x800000000000000006d307988000000000000000383f433980000000000000004a287c6e <|
  consChunk 288 0x80000000000000001688cd0980000000000000002338bb2180000000000000002e9a6cc1 <|
  consChunk 288 0x80000000000000000043ff0e80000000000000001025c4148000000000000000089df31d <|
  consChunk 288 0x800000000000000004615ee0800000000000000001f3135780000000000000000bf28001 <|
  consChunk 288 0x800000000000000005b6e9ef8000000000000000005ae35b8000000000000000060c4883 <|
  consChunk 288 0x8000000000000000018f445a8000000000000000025d2d14800000000000000001788144 <|
  consChunk 288 0x80000000000000000be340b480000000000000000104cc90800000000000000000f836e5 <|
  0x800000000000022cb22845108000000000000109ba4450078000000000000001a697de16

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1575` pass. -/
theorem node1575_first : firstCheck 1575 node1575 = true := by
  cega

/-- The fields `13` to `24` of the node `1575` pass. -/
theorem node1575_second : fieldsCheck 13 12 1575 node1575 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

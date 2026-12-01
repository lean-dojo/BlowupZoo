/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0681
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5544` to `5551` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5544` to `5551`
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

* `node5544` to `node5551`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5544_first`, `_second` to `node5551_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5544`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5544 : ℕ :=
  consChunk 288 0x8000000000000000395592d18000000000000000be3d4ac57ffffffffffffffdbb8c5f1a <|
  consChunk 288 0x800000000000000021ddeae97fffffffffffffffc9d3a5f17fffffffffffffffc3163d34 <|
  consChunk 288 0x7fffffffffffffffecdc1d0880000000000000001a53e6707fffffffffffffffe3a03801 <|
  consChunk 288 0x80000000000000000a6c381b7ffffffffffffffff60c3c7680000000000000001571b2fb <|
  consChunk 288 0x7ffffffffffffffff7ed95eb7ffffffffffffffff86870e580000000000000000a6ca93a <|
  consChunk 288 0x7ffffffffffffffffd533c8f80000000000000000957dbdd8000000000000000000487fb <|
  consChunk 288 0x7ffffffffffffffffe9abf24800000000000000005a0db0c7ffffffffffffffffbb02570 <|
  consChunk 288 0x7ffffffffffffffffc2396987fffffffffffffffff156db47ffffffffffffffffa104331 <|
  consChunk 288 0x80000000000195989189d2b280000000004872ae8fb3834d7fffffffffffffffff9b5c71 <|
  consChunk 288 0x8000000000000298702dda98800000000000083b04fea6768000000000001504d5b86285 <|
  consChunk 288 0x8000000000000642fdc89785800000000000000a6fe56bb7800000000000012417c4d516 <|
  consChunk 288 0x80000000000000263394571f8000000000000027c13c760b80000000000000b3fefe7973 <|
  consChunk 288 0x8000000000000000679aca5880000000000000029bcf7fc5800000000000000281c7bf97 <|
  consChunk 288 0x80000000000000008c566c1c800000000000000112422aaf8000000000000003d104a142 <|
  consChunk 288 0x800000000000000013f52f7f80000000000000050a3ad06280000000000000001f2d963d <|
  consChunk 288 0x80000000000000012d0dd056800000000000000040e0b25a8000000000000004ae1ca24c <|
  consChunk 288 0x8000000000000000191ffc678000000000000000bfc7b49f8000000000000001d45b4033 <|
  0x800000000000762e3e8d20ea8000000000001c9ab7b4b38a80000000000000001658ec69

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5544` pass. -/
theorem node5544_first : firstCheck 5544 node5544 = true := by
  cega

/-- The fields `13` to `24` of the node `5544` pass. -/
theorem node5544_second : fieldsCheck 13 12 5544 node5544 = true := by
  cega

/-- The stored value of the node `5545`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5545 : ℕ :=
  consChunk 288 0x80000000000000003881931f8000000000000000bb4dd2cc7ffffffffffffffdc41f2322 <|
  consChunk 288 0x800000000000000021604e307fffffffffffffffca9f3df67fffffffffffffffc3fe334f <|
  consChunk 288 0x7fffffffffffffffed213a15800000000000000019f0535f7fffffffffffffffe408af0f <|
  consChunk 288 0x80000000000000000a4615a47ffffffffffffffff62ec4bb8000000000000000152386ed <|
  consChunk 288 0x7ffffffffffffffff809e0627ffffffffffffffff88678ac80000000000000000a47e09a <|
  consChunk 288 0x7ffffffffffffffffd5b206d8000000000000000093505de800000000000000000030bd9 <|
  consChunk 288 0x7ffffffffffffffffea175d98000000000000000058d2af37ffffffffffffffffbc1471e <|
  consChunk 288 0x7ffffffffffffffffc3225097fffffffffffffffff1a75f87ffffffffffffffffa264a53 <|
  consChunk 288 0x80000000000192e3e4345445800000000047fee3bfd688d07fffffffffffffffff9bbf92 <|
  consChunk 288 0x80000000000002956b37a9ed800000000000082a6567452180000000000014e8e26654e9 <|
  consChunk 288 0x800000000000063989d3db71800000000000000a31163a8680000000000001214d15aa51 <|
  consChunk 288 0x8000000000000025cf8ca20880000000000000279dd7cdf880000000000000b2604f4afa <|
  consChunk 288 0x800000000000000065a2137c80000000000000029a024e4d800000000000000280089ed4 <|
  consChunk 288 0x80000000000000008b51a2da8000000000000001105375048000000000000003c0e1ef8b <|
  consChunk 288 0x8000000000000000125860c18000000000000004ff59847880000000000000001eeed190 <|
  consChunk 288 0x80000000000000012bbf097880000000000000004023d4968000000000000004a63b6b4f <|
  consChunk 288 0x800000000000000018bcbf028000000000000000befe835e8000000000000001cf3d3d0c <|
  0x80000000000075f78c83b7c48000000000001c7ed93dd2df800000000000000016424317

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5545` pass. -/
theorem node5545_first : firstCheck 5545 node5545 = true := by
  cega

/-- The fields `13` to `24` of the node `5545` pass. -/
theorem node5545_second : fieldsCheck 13 12 5545 node5545 = true := by
  cega

/-- The stored value of the node `5546`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5546 : ℕ :=
  consChunk 288 0x80000000000000003782af998000000000000000b83aacf27ffffffffffffffdccbfaac3 <|
  consChunk 288 0x800000000000000020c028157fffffffffffffffcb8e52047fffffffffffffffc50c28c5 <|
  consChunk 288 0x7fffffffffffffffed83a1bc80000000000000001982bfd27fffffffffffffffe48fe94d <|
  consChunk 288 0x80000000000000000a1300d67ffffffffffffffff666690e800000000000000014bbbe05 <|
  consChunk 288 0x7ffffffffffffffff83585f87ffffffffffffffff8a3545f80000000000000000a11258f <|
  consChunk 288 0x7ffffffffffffffffd6ed1848000000000000000090a0e3480000000000000000008cd03 <|
  consChunk 288 0x7ffffffffffffffffea1b2dd8000000000000000056ef9c47ffffffffffffffffbd18a4f <|
  consChunk 288 0x7ffffffffffffffffc433f097fffffffffffffffff18ff547ffffffffffffffffa41d657 <|
  consChunk 288 0x80000000000190372be2baef8000000000478bab24d1fc3b7fffffffffffffffffa16880 <|
  consChunk 288 0x800000000000029224132e65800000000000081a499e203780000000000014cc3f7bc2ed <|
  consChunk 288 0x80000000000006300a5b0b938000000000000009ee317d83800000000000011ea05d52bb <|
  consChunk 288 0x80000000000000256f18f01780000000000000276992de4680000000000000b0d2d018c8 <|
  consChunk 288 0x800000000000000063b384c1800000000000000292b7c0fd80000000000000027b0d3b86 <|
  consChunk 288 0x8000000000000000894bdda180000000000000010e02ef448000000000000003afe39aa9 <|
  consChunk 288 0x80000000000000000f7c182b8000000000000004f49193d180000000000000001cb5b654 <|
  consChunk 288 0x8000000000000001298749b080000000000000003f00c18380000000000000049e790dc2 <|
  consChunk 288 0x8000000000000000185af39b8000000000000000bd9299a78000000000000001ca5d1ec1 <|
  0x80000000000075c13a722e3c8000000000001c633763dfaf8000000000000000162b8d3b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5546` pass. -/
theorem node5546_first : firstCheck 5546 node5546 = true := by
  cega

/-- The fields `13` to `24` of the node `5546` pass. -/
theorem node5546_second : fieldsCheck 13 12 5546 node5546 = true := by
  cega

/-- The stored value of the node `5547`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5547 : ℕ :=
  consChunk 288 0x80000000000000003661f75c8000000000000000b50cde167ffffffffffffffdd565b6cd <|
  consChunk 288 0x80000000000000002004a83d7fffffffffffffffcc994f767fffffffffffffffc638015f <|
  consChunk 288 0x7fffffffffffffffedfd4d338000000000000000190d65d07fffffffffffffffe52f85bf <|
  consChunk 288 0x800000000000000009d5ad7a7ffffffffffffffff6aedc148000000000000000143fa181 <|
  consChunk 288 0x7ffffffffffffffff86d64ad7ffffffffffffffff8bf2d8b800000000000000009cc201a <|
  consChunk 288 0x7ffffffffffffffffd8bef44800000000000000008d8aa15800000000000000000145480 <|
  consChunk 288 0x7ffffffffffffffffe9cc1a68000000000000000054869ef7ffffffffffffffffbe1124e <|
  consChunk 288 0x7ffffffffffffffffc565ce27fffffffffffffffff1254a97ffffffffffffffffa61c0d2 <|
  consChunk 288 0x8000000000018d92b126654880000000004718fe93e0ded77fffffffffffffffffab486d <|
  consChunk 288 0x800000000000028eb2e001a4800000000000080add1fc63380000000000014af0d01510a <|
  consChunk 288 0x80000000000006267dd8af9b8000000000000009b98d8028800000000000011c2d02385c <|
  consChunk 288 0x800000000000002519d5b8fd80000000000000272e6812f780000000000000af6778aa65 <|
  consChunk 288 0x800000000000000061e4ec3b80000000000000028aabde45800000000000000275523749 <|
  consChunk 288 0x800000000000000087ae156f80000000000000010be527e28000000000000003a1e0e2fd <|
  consChunk 288 0x80000000000000000d1ec8f28000000000000004e9fa310a80000000000000001a40c4d8 <|
  consChunk 288 0x800000000000000126c0bdfe80000000000000003e42cb3c80000000000000049750f568 <|
  consChunk 288 0x800000000000000017fa94f58000000000000000bbc539a08000000000000001c617bf22 <|
  0x800000000000758b25650a918000000000001c47c214506980000000000000001614d711

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5547` pass. -/
theorem node5547_first : firstCheck 5547 node5547 = true := by
  cega

/-- The fields `13` to `24` of the node `5547` pass. -/
theorem node5547_second : fieldsCheck 13 12 5547 node5547 = true := by
  cega

/-- The stored value of the node `5548`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5548 : ℕ :=
  consChunk 288 0x8000000000000000353052fe8000000000000000b1d577ef7ffffffffffffffdde018a09 <|
  consChunk 288 0x80000000000000001f3b370b7fffffffffffffffcdb211207fffffffffffffffc772888c <|
  consChunk 288 0x7fffffffffffffffee8308b08000000000000000189474477fffffffffffffffe5db9dc5 <|
  consChunk 288 0x800000000000000009931c6f7ffffffffffffffff7001f7d800000000000000013b90dc5 <|
  consChunk 288 0x7ffffffffffffffff8aba8d37ffffffffffffffff8da4d4f8000000000000000097fa185 <|
  consChunk 288 0x7ffffffffffffffffdae1052800000000000000008a408c680000000000000000022f14e <|
  consChunk 288 0x7ffffffffffffffffe9503388000000000000000051d76727ffffffffffffffffbf01cbd <|
  consChunk 288 0x7ffffffffffffffffc6a7d387fffffffffffffffff08d8e67ffffffffffffffffa83e37f <|
  consChunk 288 0x8000000000018af5df630c8b800000000046a6de3d44f8267fffffffffffffffffb76a2f <|
  consChunk 288 0x800000000000028b327c965980000000000007fc23be361f8000000000001491813972b5 <|
  consChunk 288 0x800000000000061ce7f2249e80000000000000099fbb389d8000000000000119fec75405 <|
  consChunk 288 0x8000000000000024d4a87b8a8000000000000026f6bee25680000000000000ae26c92418 <|
  consChunk 288 0x80000000000000006033b0518000000000000002868303aa80000000000000027157fc15 <|
  consChunk 288 0x800000000000000087751da880000000000000010aa269ac800000000000000399d50ef1 <|
  consChunk 288 0x80000000000000000cc2207e8000000000000004df8a9cb080000000000000001972c80c <|
  consChunk 288 0x800000000000000123fe6f9980000000000000003e5a42d98000000000000004913a6535 <|
  consChunk 288 0x8000000000000000179b9de38000000000000000b9fe19308000000000000001c27971f3 <|
  0x800000000000755518a941a78000000000001c2c6126e91a800000000000000015fe3345

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5548` pass. -/
theorem node5548_first : firstCheck 5548 node5548 = true := by
  cega

/-- The fields `13` to `24` of the node `5548` pass. -/
theorem node5548_second : fieldsCheck 13 12 5548 node5548 = true := by
  cega

/-- The stored value of the node `5549`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5549 : ℕ :=
  consChunk 288 0x80000000000000003402bb218000000000000000aea9bf027ffffffffffffffde67f8363 <|
  consChunk 288 0x80000000000000001e74753c7fffffffffffffffcec70ac27fffffffffffffffc8a8da0c <|
  consChunk 288 0x7fffffffffffffffef06f4e28000000000000000181d1ea37fffffffffffffffe6856f0d <|
  consChunk 288 0x800000000000000009517d1c7ffffffffffffffff7504d92800000000000000013343d6b <|
  consChunk 288 0x7ffffffffffffffff8e91aaa7ffffffffffffffff8f50c61800000000000000009341dfb <|
  consChunk 288 0x7ffffffffffffffffdcfbef0800000000000000008701d0d80000000000000000031523b <|
  consChunk 288 0x7ffffffffffffffffe8d663d800000000000000004f30ef37ffffffffffffffffbfef409 <|
  consChunk 288 0x7ffffffffffffffffc7e5ebc7ffffffffffffffffeff7ea27ffffffffffffffffaa59373 <|
  consChunk 288 0x800000000001885f5703a242800000000046355041e06d2e7fffffffffffffffffc36231 <|
  consChunk 288 0x8000000000000287af8aa6fd80000000000007edeca207738000000000001473ccea3183 <|
  consChunk 288 0x80000000000006134f925d1c80000000000000099ceda82a800000000000011805740368 <|
  consChunk 288 0x80000000000000249d1c46958000000000000026c59f030a80000000000000ad0802d6e8 <|
  consChunk 288 0x80000000000000005e8626888000000000000002871fcfd480000000000000026faac116 <|
  consChunk 288 0x8000000000000000886cc68580000000000000010a6718fa8000000000000003974fc621 <|
  consChunk 288 0x80000000000000000e71281d8000000000000004d51dd25480000000000000001acaf7e8 <|
  consChunk 288 0x80000000000000012196fc2080000000000000003f061ab680000000000000048c3b5718 <|
  consChunk 288 0x8000000000000000173e094a8000000000000000b87b3b1e8000000000000001bf3096c0 <|
  0x800000000000751f07aa92b68000000000001c110edaf2e5800000000000000015e7a62a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5549` pass. -/
theorem node5549_first : firstCheck 5549 node5549 = true := by
  cega

/-- The fields `13` to `24` of the node `5549` pass. -/
theorem node5549_second : fieldsCheck 13 12 5549 node5549 = true := by
  cega

/-- The stored value of the node `5550`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5550 : ℕ :=
  consChunk 288 0x800000000000000032ed9c438000000000000000ab9e76c57ffffffffffffffdeecc81b3 <|
  consChunk 288 0x80000000000000001dc0947e7fffffffffffffffcfc724e87fffffffffffffffc9c889e1 <|
  consChunk 288 0x7fffffffffffffffef7b92dd800000000000000017ac77937fffffffffffffffe71e99c1 <|
  consChunk 288 0x80000000000000000916d1b57ffffffffffffffff795c57a800000000000000012bd1984 <|
  consChunk 288 0x7ffffffffffffffff91eb4137ffffffffffffffff90fbff8800000000000000008f1d14b <|
  consChunk 288 0x7ffffffffffffffffdebabb080000000000000000840bf088000000000000000003c4019 <|
  consChunk 288 0x7ffffffffffffffffe88c275800000000000000004ce023e7ffffffffffffffffc0ddf50 <|
  consChunk 288 0x7ffffffffffffffffc90c6db7ffffffffffffffffef922a77ffffffffffffffffac43737 <|
  consChunk 288 0x80000000000185cd446a0880800000000045c45f1fb6c63a7fffffffffffffffffccd65b <|
  consChunk 288 0x80000000000002842906923780000000000007dfe27bf5ee800000000000145619092af7 <|
  consChunk 288 0x8000000000000609bd6da0bc80000000000000099ec089ed80000000000001161a835d4c <|
  consChunk 288 0x800000000000002469b3a088800000000000002695e4929880000000000000abf363609a <|
  consChunk 288 0x80000000000000005cc134ce8000000000000002892d8ea380000000000000026ea1245e <|
  consChunk 288 0x80000000000000008967f94f80000000000000010aae825e8000000000000003966c7065 <|
  consChunk 288 0x800000000000000010b130288000000000000004ca913af580000000000000001d0365af <|
  consChunk 288 0x80000000000000011f6dbee880000000000000003f8f8f8d800000000000000487c292e7 <|
  consChunk 288 0x800000000000000016e1d21c8000000000000000b72b2c358000000000000001bbc64bd6 <|
  0x80000000000074e8f11500c18000000000001bf5ca8018ed800000000000000015d13026

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5550` pass. -/
theorem node5550_first : firstCheck 5550 node5550 = true := by
  cega

/-- The fields `13` to `24` of the node `5550` pass. -/
theorem node5550_second : fieldsCheck 13 12 5550 node5550 = true := by
  cega

/-- The stored value of the node `5551`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5551 : ℕ :=
  consChunk 288 0x800000000000000032006a988000000000000000a8c35bc47ffffffffffffffdf6da1aca <|
  consChunk 288 0x80000000000000001d2bd6177fffffffffffffffd0a570c17fffffffffffffffcac3a23d <|
  consChunk 288 0x7fffffffffffffffefd6af778000000000000000174657497fffffffffffffffe79c3cf4 <|
  consChunk 288 0x800000000000000008e7a2747ffffffffffffffff7c9403a8000000000000000125ca5c7 <|
  consChunk 288 0x7ffffffffffffffff94725707ffffffffffffffff92aa7be800000000000000008bef6f6 <|
  consChunk 288 0x7ffffffffffffffffdfdd34d80000000000000000818d71c800000000000000000414f90 <|
  consChunk 288 0x7ffffffffffffffffe893b98800000000000000004b1f4177ffffffffffffffffc1d133c <|
  consChunk 288 0x7ffffffffffffffffca0c5f77ffffffffffffffffef7edb27ffffffffffffffffaddd6da <|
  consChunk 288 0x800000000001833ddfc935d28000000000455417475f45387fffffffffffffffffd2002c <|
  consChunk 288 0x80000000000002809f8df0f180000000000007d1b0f832b180000000000014389759461f <|
  consChunk 288 0x80000000000006003b31a8318000000000000009913ccc73800000000000011415ee38dd <|
  consChunk 288 0x80000000000000242f5033dd800000000000002660bf1f2980000000000000aaceaddb42 <|
  consChunk 288 0x80000000000000005ae04fa780000000000000028831eb0880000000000000026bfca841 <|
  consChunk 288 0x8000000000000000894550bf80000000000000010a979e908000000000000003926f93c3 <|
  consChunk 288 0x800000000000000011abd6bc8000000000000004bfe5055c80000000000000001e24b88e <|
  consChunk 288 0x80000000000000011d23c95d80000000000000003f65c2cf800000000000000482ef9a33 <|
  consChunk 288 0x80000000000000001686f3598000000000000000b5cdb8178000000000000001b7f120a8 <|
  0x80000000000074b2dc1c26818000000000001bda972c81f8800000000000000015bace90

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5551` pass. -/
theorem node5551_first : firstCheck 5551 node5551 = true := by
  cega

/-- The fields `13` to `24` of the node `5551` pass. -/
theorem node5551_second : fieldsCheck 13 12 5551 node5551 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

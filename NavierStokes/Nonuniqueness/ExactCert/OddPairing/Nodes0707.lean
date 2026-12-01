/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0695
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5656` to `5663` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5656` to `5663`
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

* `node5656` to `node5663`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5656_first`, `_second` to `node5663_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5656`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5656 : ℕ :=
  consChunk 288 0x800000000000000008bbce5780000000000000001c8de55a7fffffffffffffffa2741653 <|
  consChunk 288 0x800000000000000004fb69cc7ffffffffffffffff7cfc9407ffffffffffffffff6eac8a6 <|
  consChunk 288 0x7ffffffffffffffffd439a378000000000000000041246207ffffffffffffffffbd1737d <|
  consChunk 288 0x8000000000000000018613227ffffffffffffffffe9bf938800000000000000003271656 <|
  consChunk 288 0x7ffffffffffffffffedb2eb47ffffffffffffffffed16ec28000000000000000017ec63e <|
  consChunk 288 0x7fffffffffffffffffaa84a580000000000000000163ea6f8000000000000000000e4d14 <|
  consChunk 288 0x7fffffffffffffffffbc208c800000000000000000cd41c37fffffffffffffffff547601 <|
  consChunk 288 0x7fffffffffffffffff6bfa877fffffffffffffffffd1284c7fffffffffffffffff1e84b8 <|
  consChunk 288 0x800000000000bd5d4a11105c800000000022c685d6a6ce437ffffffffffffffffff9996c <|
  consChunk 288 0x8000000000000161812b7abf80000000000003983378d6438000000000000ac8097581a0 <|
  consChunk 288 0x80000000000003105909bdef800000000000000278ebc156800000000000007630815207 <|
  consChunk 288 0x800000000000000f6e449c0f800000000000001633739223800000000000004bf72326b0 <|
  consChunk 288 0x80000000000000000f98cca28000000000000001af5c225280000000000000017a6f0ab6 <|
  consChunk 288 0x80000000000000006850e9e580000000000000008e6ad41780000000000000013adb017c <|
  consChunk 288 0x8000000000000000051ac1ac80000000000000020bbcdf5a80000000000000001591d75b <|
  consChunk 288 0x80000000000000008a0cd7978000000000000000311e0e04800000000000000256c812bd <|
  consChunk 288 0x800000000000000003e23da580000000000000005a7ae3058000000000000000b23baf24 <|
  0x80000000000060080637ecdc8000000000001288f453669e80000000000000000d90f236

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5656` pass. -/
theorem node5656_first : firstCheck 5656 node5656 = true := by
  cega

/-- The fields `13` to `24` of the node `5656` pass. -/
theorem node5656_second : fieldsCheck 13 12 5656 node5656 = true := by
  cega

/-- The stored value of the node `5657`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5657 : ℕ :=
  consChunk 288 0x80000000000000000879ef1f80000000000000001beeb9d47fffffffffffffffa437940f <|
  consChunk 288 0x800000000000000004cffd5f7ffffffffffffffff80b12e67ffffffffffffffff72c1c24 <|
  consChunk 288 0x7ffffffffffffffffd613d3c800000000000000003f922c27ffffffffffffffffbf6d6b3 <|
  consChunk 288 0x800000000000000001777d607ffffffffffffffffeae7abf800000000000000003098c0f <|
  consChunk 288 0x7ffffffffffffffffee9485f7ffffffffffffffffed67ed18000000000000000016d8608 <|
  consChunk 288 0x7fffffffffffffffffb2b92c80000000000000000158a7f58000000000000000001210e6 <|
  consChunk 288 0x7fffffffffffffffffb9cb70800000000000000000c3844d7fffffffffffffffff573b1c <|
  consChunk 288 0x7fffffffffffffffff7037467fffffffffffffffffce6dc37fffffffffffffffff25dc65 <|
  consChunk 288 0x800000000000bc07b49cfc88800000000022889c1c1b74787ffffffffffffffffffca8e9 <|
  consChunk 288 0x800000000000015f3454753b8000000000000391be784bc98000000000000ab582623de2 <|
  consChunk 288 0x800000000000030aeda84730800000000000000287bcebb4800000000000007570f6e09e <|
  consChunk 288 0x800000000000000f5c203a12800000000000001616c1d9bd800000000000004b81b1db7f <|
  consChunk 288 0x80000000000000000f6673a08000000000000001b1c1a8ef80000000000000017a9820bf <|
  consChunk 288 0x800000000000000068fd99de80000000000000008e8ac28880000000000000013d45a15a <|
  consChunk 288 0x8000000000000000071696a3800000000000000207a1eabf800000000000000017a95931 <|
  consChunk 288 0x8000000000000000897d11ea8000000000000000317ba220800000000000000253cc3cce <|
  consChunk 288 0x800000000000000003d0477f80000000000000005a1fdb768000000000000000b112312f <|
  0x8000000000005fd861c07b958000000000001275e288748480000000000000000d7f62ca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5657` pass. -/
theorem node5657_first : firstCheck 5657 node5657 = true := by
  cega

/-- The fields `13` to `24` of the node `5657` pass. -/
theorem node5657_second : fieldsCheck 13 12 5657 node5657 = true := by
  cega

/-- The stored value of the node `5658`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5658 : ℕ :=
  consChunk 288 0x80000000000000000849cbbb80000000000000001b6320d87fffffffffffffffa5e41231 <|
  consChunk 288 0x800000000000000004b27a2c7ffffffffffffffff837754e7ffffffffffffffff75d5c3b <|
  consChunk 288 0x7ffffffffffffffffd73627d800000000000000003e489f87ffffffffffffffffc0fe780 <|
  consChunk 288 0x8000000000000000016e0f417ffffffffffffffffeb8d731800000000000000002f63197 <|
  consChunk 288 0x7ffffffffffffffffef16e727ffffffffffffffffedbbdbd80000000000000000163424f <|
  consChunk 288 0x7fffffffffffffffffb6773180000000000000000150b701800000000000000000132366 <|
  consChunk 288 0x7fffffffffffffffffb9d2d0800000000000000000bdd99c7fffffffffffffffff5a2d65 <|
  consChunk 288 0x7fffffffffffffffff7361677fffffffffffffffffce146b7fffffffffffffffff2af7cb <|
  consChunk 288 0x800000000000bab412e9958f8000000000224b04efdc460e7ffffffffffffffffffdc1ab <|
  consChunk 288 0x800000000000015cc66b5e9a800000000000038b38bd2b118000000000000aa2ca9638da <|
  consChunk 288 0x80000000000003058266109a80000000000000028519981f80000000000000749df32f92 <|
  consChunk 288 0x800000000000000f43f866678000000000000015edf27d2f800000000000004b008434b9 <|
  consChunk 288 0x80000000000000000f1219e88000000000000001af1a09b0800000000000000177f186d2 <|
  consChunk 288 0x8000000000000000681f554180000000000000008e40349980000000000000013c3f2718 <|
  consChunk 288 0x8000000000000000075983168000000000000002035ab911800000000000000018053798 <|
  consChunk 288 0x8000000000000000887c7a63800000000000000030f64fd5800000000000000250973166 <|
  consChunk 288 0x800000000000000003be9b828000000000000000597eba7d8000000000000000af89d7cd <|
  0x8000000000005fa8b1e1e2808000000000001262d7bed42380000000000000000d6de343

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5658` pass. -/
theorem node5658_first : firstCheck 5658 node5658 = true := by
  cega

/-- The fields `13` to `24` of the node `5658` pass. -/
theorem node5658_second : fieldsCheck 13 12 5658 node5658 = true := by
  cega

/-- The stored value of the node `5659`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5659 : ℕ :=
  consChunk 288 0x8000000000000000082cc01c80000000000000001aec7fc37fffffffffffffffa7785876 <|
  consChunk 288 0x800000000000000004a3f4bc7ffffffffffffffff853ccf67ffffffffffffffff77d4bcf <|
  consChunk 288 0x7ffffffffffffffffd79253f800000000000000003d4d3187ffffffffffffffffc1bb030 <|
  consChunk 288 0x8000000000000000016a2d597ffffffffffffffffeba6b38800000000000000002edd2b0 <|
  consChunk 288 0x7ffffffffffffffffef329747ffffffffffffffffee130f680000000000000000160881b <|
  consChunk 288 0x7fffffffffffffffffb5649d8000000000000000014c58fa800000000000000000114f7f <|
  consChunk 288 0x7fffffffffffffffffbc65c4800000000000000000bc940c7fffffffffffffffff5d5116 <|
  consChunk 288 0x7fffffffffffffffff7563287fffffffffffffffffd04c4e7fffffffffffffffff2daa5f <|
  consChunk 288 0x800000000000b96201cb73278000000000220dc74a0992c97ffffffffffffffffffcbbfd <|
  consChunk 288 0x800000000000015a42bdc6148000000000000384969797578000000000000a9008571a96 <|
  consChunk 288 0x80000000000003001ba187388000000000000002701abf658000000000000073b305c4b3 <|
  consChunk 288 0x800000000000000f23d0c6ce8000000000000015b9998fca800000000000004a6f4e0cf0 <|
  consChunk 288 0x80000000000000000eafd1f08000000000000001a6f544f98000000000000001724e8aa2 <|
  consChunk 288 0x800000000000000065e46ef180000000000000008d3721f080000000000000013713a99a <|
  consChunk 288 0x800000000000000005b118178000000000000001ff06ebe580000000000000001630e858 <|
  consChunk 288 0x800000000000000086e3a45d80000000000000002fc06d5180000000000000024cd441a1 <|
  consChunk 288 0x800000000000000003ad38948000000000000000587c1a9b8000000000000000adc8955f <|
  0x8000000000005f7920bd6b0a800000000000124fe373f45f80000000000000000d5c6837

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5659` pass. -/
theorem node5659_first : firstCheck 5659 node5659 = true := by
  cega

/-- The fields `13` to `24` of the node `5659` pass. -/
theorem node5659_second : fieldsCheck 13 12 5659 node5659 = true := by
  cega

/-- The stored value of the node `5660`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5660 : ℕ :=
  consChunk 288 0x80000000000000000820230380000000000000001a8821a67fffffffffffffffa8f702f5 <|
  consChunk 288 0x800000000000000004a2524c7ffffffffffffffff862535f7ffffffffffffffff78e4db0 <|
  consChunk 288 0x7ffffffffffffffffd7447e2800000000000000003c955b07ffffffffffffffffc1c0e6c <|
  consChunk 288 0x8000000000000000016b0d407ffffffffffffffffeb47768800000000000000002eee3b5 <|
  consChunk 288 0x7ffffffffffffffffeef630b7ffffffffffffffffee6cdb880000000000000000164465c <|
  consChunk 288 0x7fffffffffffffffffb032618000000000000000014b0db88000000000000000000d01f0 <|
  consChunk 288 0x7fffffffffffffffffc1247b800000000000000000bf143a7fffffffffffffffff609cee <|
  consChunk 288 0x7fffffffffffffffff7664f87fffffffffffffffffd4b5997fffffffffffffffff2e4a50 <|
  consChunk 288 0x800000000000b81153b0cb50800000000021d0e99769de2c7ffffffffffffffffff9e62c <|
  consChunk 288 0x8000000000000157ca90588e800000000000037de96fac1b8000000000000a7d82462af9 <|
  consChunk 288 0x80000000000002fabfa5ff248000000000000002570d8f5e8000000000000072c0073500 <|
  consChunk 288 0x800000000000000f002f6e6c8000000000000015842492dd8000000000000049d7222146 <|
  consChunk 288 0x80000000000000000e5f793480000000000000019d7b9f1780000000000000016bfcc692 <|
  consChunk 288 0x800000000000000063a08a8380000000000000008bbb075280000000000000013078a79c <|
  consChunk 288 0x800000000000000003839d538000000000000001fad5ac5880000000000000001388a675 <|
  consChunk 288 0x80000000000000008508bffa80000000000000002ea14a5a800000000000000248a93ff2 <|
  consChunk 288 0x8000000000000000039c1d9f800000000000000057500bf98000000000000000ac27d251 <|
  0x8000000000005f49fd24e515800000000000123d22b0348d80000000000000000d4adc78

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5660` pass. -/
theorem node5660_first : firstCheck 5660 node5660 = true := by
  cega

/-- The fields `13` to `24` of the node `5660` pass. -/
theorem node5660_second : fieldsCheck 13 12 5660 node5660 = true := by
  cega

/-- The stored value of the node `5661`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5661 : ℕ :=
  consChunk 288 0x8000000000000000081deb9680000000000000001a2fde947fffffffffffffffaa65e4e0 <|
  consChunk 288 0x800000000000000004a8cbe37ffffffffffffffff86814a47ffffffffffffffff795d021 <|
  consChunk 288 0x7ffffffffffffffffd68c63d800000000000000003c092617ffffffffffffffffc153ef4 <|
  consChunk 288 0x8000000000000000016ee6c67ffffffffffffffffea9d221800000000000000002f5e1e6 <|
  consChunk 288 0x7ffffffffffffffffee82d0f7ffffffffffffffffeec7bbb8000000000000000016c106e <|
  consChunk 288 0x7fffffffffffffffffa871548000000000000000014bb2b1800000000000000000072ed3 <|
  consChunk 288 0x7fffffffffffffffffc73792800000000000000000c3efd67fffffffffffffffff63fc77 <|
  consChunk 288 0x7fffffffffffffffff76c39f7fffffffffffffffffda77fc7fffffffffffffffff2d9b90 <|
  consChunk 288 0x800000000000b6c1fb6d4876800000000021947028c9146c7ffffffffffffffffff5f16d <|
  consChunk 288 0x80000000000001557ea9810c8000000000000377486dc2348000000000000a6b765a5420 <|
  consChunk 288 0x80000000000002f574384e8480000000000000024b280fe58000000000000071d8eff733 <|
  consChunk 288 0x800000000000000edfb97d4080000000000000155a23100a800000000000004944ef9889 <|
  consChunk 288 0x80000000000000000e3314cb800000000000000198258c84800000000000000167fb89c9 <|
  consChunk 288 0x800000000000000062bc2c9b80000000000000008a6e0c4d80000000000000012c2a079a <|
  consChunk 288 0x800000000000000002a6ff438000000000000001f6e1b0f08000000000000000121e641f <|
  consChunk 288 0x80000000000000008381e10d80000000000000002e53b3be800000000000000244857704 <|
  consChunk 288 0x8000000000000000038b49928000000000000000565cfb5e8000000000000000aae67f2e <|
  0x8000000000005f1adedb65e8800000000000122a6e52ebe580000000000000000d395c7f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5661` pass. -/
theorem node5661_first : firstCheck 5661 node5661 = true := by
  cega

/-- The fields `13` to `24` of the node `5661` pass. -/
theorem node5661_second : fieldsCheck 13 12 5661 node5661 = true := by
  cega

/-- The stored value of the node `5662`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5662 : ℕ :=
  consChunk 288 0x8000000000000000081e0f2b800000000000000019db7f3f7fffffffffffffffabccbbb1 <|
  consChunk 288 0x800000000000000004b103527ffffffffffffffff86bcb047ffffffffffffffff79b121b <|
  consChunk 288 0x7ffffffffffffffffd5bee92800000000000000003b889947ffffffffffffffffc0ce7ed <|
  consChunk 288 0x800000000000000001735b437ffffffffffffffffe9e42f9800000000000000002fe1f07 <|
  consChunk 288 0x7ffffffffffffffffee0497b7ffffffffffffffffef21aca80000000000000000174aac1 <|
  consChunk 288 0x7fffffffffffffffffa0375e8000000000000000014cc4c1800000000000000000011a4c <|
  consChunk 288 0x7fffffffffffffffffcd80ec800000000000000000c943c07fffffffffffffffff6754b7 <|
  consChunk 288 0x7fffffffffffffffff76fb417fffffffffffffffffe073b37fffffffffffffffff2ca36d <|
  consChunk 288 0x800000000000b573f10d8265800000000021585c1951b8ed7ffffffffffffffffff1c9b4 <|
  consChunk 288 0x800000000000015367ba47c18000000000000370b72ec8ba8000000000000a59f2eaa217 <|
  consChunk 288 0x80000000000002f03c07e7a6800000000000000251f2b0e8800000000000007103259c7a <|
  consChunk 288 0x800000000000000ec543d4b88000000000000015408db27e8000000000000048bd681d41 <|
  consChunk 288 0x80000000000000000e2085e4800000000000000199523220800000000000000167997771 <|
  consChunk 288 0x8000000000000000638ff5ac800000000000000089baa6c880000000000000012bb8b077 <|
  consChunk 288 0x800000000000000003db29368000000000000001f31db251800000000000000013074977 <|
  consChunk 288 0x800000000000000082b0c71080000000000000002eed4a93800000000000000240b7a63d <|
  consChunk 288 0x8000000000000000037abb61800000000000000055e20a198000000000000000a9f15ef4 <|
  0x8000000000005eeba064649e8000000000001217b85a9eed80000000000000000d27f27e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5662` pass. -/
theorem node5662_first : firstCheck 5662 node5662 = true := by
  cega

/-- The fields `13` to `24` of the node `5662` pass. -/
theorem node5662_second : fieldsCheck 13 12 5662 node5662 = true := by
  cega

/-- The stored value of the node `5663`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5663 : ℕ :=
  consChunk 288 0x800000000000000008184806800000000000000019828c797fffffffffffffffad337e09 <|
  consChunk 288 0x800000000000000004b46b6f7ffffffffffffffff87462717ffffffffffffffff7a5899b <|
  consChunk 288 0x7ffffffffffffffffd53355c800000000000000003af2c687ffffffffffffffffc08d94e <|
  consChunk 288 0x80000000000000000175fba27ffffffffffffffffe95acda80000000000000000302ca2c <|
  consChunk 288 0x7ffffffffffffffffeda8e627ffffffffffffffffef789ee8000000000000000017ac1c5 <|
  consChunk 288 0x7fffffffffffffffff99a9688000000000000000014cb5b67ffffffffffffffffffc10db <|
  consChunk 288 0x7fffffffffffffffffd2daf4800000000000000000cd1ed77fffffffffffffffff6a8a30 <|
  consChunk 288 0x7fffffffffffffffff778bea7fffffffffffffffffe5812c7fffffffffffffffff2c6eda <|
  consChunk 288 0x800000000000b4272dc3806c8000000000211caafb56cc017fffffffffffffffffee6185 <|
  consChunk 288 0x800000000000015170659d83800000000000036a209003ef8000000000000a48cf6fdd0e <|
  consChunk 288 0x80000000000002eb15ab4e6580000000000000026080add180000000000000703017cf28 <|
  consChunk 288 0x800000000000000ead536168800000000000001530eeddb380000000000000483890af45 <|
  consChunk 288 0x80000000000000000e0a351280000000000000019e5aa6c78000000000000001696b0f7d <|
  consChunk 288 0x8000000000000000651bd8f680000000000000008976f7cd80000000000000012d326bc0 <|
  consChunk 288 0x8000000000000000062976a88000000000000001ef60d359800000000000000015779cb8 <|
  consChunk 288 0x80000000000000008276831f80000000000000002fcc23f380000000000000023d2561dc <|
  consChunk 288 0x8000000000000000036a7208800000000000000055c83a3b8000000000000000a8f01f14 <|
  0x8000000000005ebc3611d6f18000000000001204fc90355c80000000000000000d16a153

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5663` pass. -/
theorem node5663_first : firstCheck 5663 node5663 = true := by
  cega

/-- The fields `13` to `24` of the node `5663` pass. -/
theorem node5663_second : fieldsCheck 13 12 5663 node5663 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

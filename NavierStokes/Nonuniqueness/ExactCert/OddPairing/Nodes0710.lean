/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0698
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5680` to `5687` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5680` to `5687`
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

* `node5680` to `node5687`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5680_first`, `_second` to `node5687_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5680`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5680 : ℕ :=
  consChunk 288 0x800000000000000005e023ae8000000000000000127cc1027fffffffffffffffc3a82c8f <|
  consChunk 288 0x8000000000000000036841f57ffffffffffffffffa86a34f7ffffffffffffffff9f265c4 <|
  consChunk 288 0x7ffffffffffffffffe1133fe800000000000000002ad3df97ffffffffffffffffd20741b <|
  consChunk 288 0x8000000000000000010ea76d7ffffffffffffffffefa49018000000000000000022e4357 <|
  consChunk 288 0x7fffffffffffffffff2bdefb7fffffffffffffffff3fd539800000000000000001120b1f <|
  consChunk 288 0x7fffffffffffffffffb67daf800000000000000000f1187f7ffffffffffffffffffdc570 <|
  consChunk 288 0x7fffffffffffffffffdea0c480000000000000000094674e7fffffffffffffffff93670e <|
  consChunk 288 0x7fffffffffffffffff9d0e887fffffffffffffffffec5d8e7fffffffffffffffff66ba94 <|
  consChunk 288 0x8000000000009f3a88b6aef980000000001d55d02f23dd227ffffffffffffffffff39b97 <|
  consChunk 288 0x800000000000012d973b8e3380000000000002ffa3d7d72780000000000009299fb37e2e <|
  consChunk 288 0x80000000000002970bf0cca58000000000000001d7f1ba0a8000000000000061a553d4d8 <|
  consChunk 288 0x800000000000000cbc9bef6f800000000000001303fbbd9a800000000000003f155b5a1b <|
  consChunk 288 0x80000000000000000ac608bc8000000000000001753ce729800000000000000144b31cc9 <|
  consChunk 288 0x80000000000000005b470a8f8000000000000000795b88c78000000000000000faa37e6c <|
  consChunk 288 0x80000000000000000378e6ea8000000000000001b0d804ba80000000000000001246b50f <|
  consChunk 288 0x800000000000000073adc16780000000000000002ac59b078000000000000001fbb7db62 <|
  consChunk 288 0x8000000000000000027b1f5b80000000000000004c2e21a7800000000000000091c029b7 <|
  0x8000000000005b9c99292ade80000000000010cf574a904580000000000000000bf5f946

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5680` pass. -/
theorem node5680_first : firstCheck 5680 node5680 = true := by
  cega

/-- The fields `13` to `24` of the node `5680` pass. -/
theorem node5680_second : fieldsCheck 13 12 5680 node5680 = true := by
  cega

/-- The stored value of the node `5681`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5681 : ℕ :=
  consChunk 288 0x800000000000000005a63daf800000000000000012046f907fffffffffffffffc4e6c2a5 <|
  consChunk 288 0x800000000000000003405fc47ffffffffffffffffab9d2f17ffffffffffffffffa2a6656 <|
  consChunk 288 0x7ffffffffffffffffe2e0e2c80000000000000000298f7107ffffffffffffffffd431480 <|
  consChunk 288 0x80000000000000000100d5f77fffffffffffffffff0d17218000000000000000021288fc <|
  consChunk 288 0x7fffffffffffffffff39fdf97fffffffffffffffff430512800000000000000001010358 <|
  consChunk 288 0x7fffffffffffffffffbf8625800000000000000000e6fb6d80000000000000000002747e <|
  consChunk 288 0x7fffffffffffffffffdb29c08000000000000000008aaf087fffffffffffffffff9514a6 <|
  consChunk 288 0x7fffffffffffffffffa0b6787fffffffffffffffffe8a0557fffffffffffffffff6d6094 <|
  consChunk 288 0x8000000000009e0f45cff16d80000000001d1fbd538117e67ffffffffffffffffff73832 <|
  consChunk 288 0x800000000000012b94e88b8280000000000002f9a519a05c800000000000091994605aa4 <|
  consChunk 288 0x80000000000002925e16a5bd8000000000000001c9901d338000000000000060cafd58b9 <|
  consChunk 288 0x800000000000000c9cc881c18000000000000012e1d23711800000000000003e8a2a0b43 <|
  consChunk 288 0x80000000000000000aad8a81800000000000000170bc2abe800000000000000141a2d5ee <|
  consChunk 288 0x80000000000000005a7177d3800000000000000077ccd7d88000000000000000f5cfa631 <|
  consChunk 288 0x8000000000000000027cf7bb8000000000000001ad86dc79800000000000000010f1343a <|
  consChunk 288 0x800000000000000072933a1280000000000000002a7267f58000000000000001f766fc9c <|
  consChunk 288 0x8000000000000000026f0def80000000000000004b6a6553800000000000000090817171 <|
  0x8000000000005b6e21e49b6080000000000010bdb42ff81f80000000000000000be5477d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5681` pass. -/
theorem node5681_first : firstCheck 5681 node5681 = true := by
  cega

/-- The fields `13` to `24` of the node `5681` pass. -/
theorem node5681_second : fieldsCheck 13 12 5681 node5681 = true := by
  cega

/-- The stored value of the node `5682`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5682 : ℕ :=
  consChunk 288 0x8000000000000000056b88ca8000000000000000118c492b7fffffffffffffffc621ca39 <|
  consChunk 288 0x80000000000000000317bfda7ffffffffffffffffaeda4c17ffffffffffffffffa631635 <|
  consChunk 288 0x7ffffffffffffffffe4b95f68000000000000000028493987ffffffffffffffffd666126 <|
  consChunk 288 0x800000000000000000f2bd437fffffffffffffffff2068f8800000000000000001f63b93 <|
  consChunk 288 0x7fffffffffffffffff487be47fffffffffffffffff462095800000000000000000ef8cb4 <|
  consChunk 288 0x7fffffffffffffffffc8dcdd800000000000000000dcb4628000000000000000000753d8 <|
  consChunk 288 0x7fffffffffffffffffd784ec80000000000000000080b5157fffffffffffffffff96b5d6 <|
  consChunk 288 0x7fffffffffffffffffa46b4f7fffffffffffffffffe4b5087fffffffffffffffff742445 <|
  consChunk 288 0x8000000000009ce6aec45a3780000000001ce9e860d11d1d7ffffffffffffffffffaf8d9 <|
  consChunk 288 0x8000000000000129a4b852b880000000000002f3f44ca657800000000000090997ba6a25 <|
  consChunk 288 0x800000000000028db0df5ee88000000000000001d169350380000000000000601758a4f7 <|
  consChunk 288 0x800000000000000c879f21b18000000000000012ca1f82b0800000000000003e17c739f0 <|
  consChunk 288 0x80000000000000000aacf475800000000000000171bf608180000000000000014172c5a5 <|
  consChunk 288 0x80000000000000005b223ff38000000000000000771b081c8000000000000000f5e98ceb <|
  consChunk 288 0x8000000000000000039d38a08000000000000001aa557df6800000000000000011d2963e <|
  consChunk 288 0x800000000000000071f2314f80000000000000002af572568000000000000001f3dde84f <|
  consChunk 288 0x80000000000000000263307180000000000000004afa16ac80000000000000008fab7697 <|
  0x8000000000005b3f9be3c86880000000000010ac16b07fad80000000000000000bd4a539

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5682` pass. -/
theorem node5682_first : firstCheck 5682 node5682 = true := by
  cega

/-- The fields `13` to `24` of the node `5682` pass. -/
theorem node5682_second : fieldsCheck 13 12 5682 node5682 = true := by
  cega

/-- The stored value of the node `5683`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5683 : ℕ :=
  consChunk 288 0x80000000000000000536d9e28000000000000000111b42c17fffffffffffffffc752d0ca <|
  consChunk 288 0x800000000000000002f3cbdb7ffffffffffffffffb1c61f97ffffffffffffffffa964cd2 <|
  consChunk 288 0x7ffffffffffffffffe65492380000000000000000271c5e07ffffffffffffffffd858caf <|
  consChunk 288 0x800000000000000000e660447fffffffffffffffff310810800000000000000001dd55e9 <|
  consChunk 288 0x7fffffffffffffffff55008b7fffffffffffffffff49436e800000000000000000e0671e <|
  consChunk 288 0x7fffffffffffffffffd0bbdc800000000000000000d38c458000000000000000000b5065 <|
  consChunk 288 0x7fffffffffffffffffd4a53a80000000000000000078146f7fffffffffffffffff986187 <|
  consChunk 288 0x7fffffffffffffffffa7c33b7fffffffffffffffffe1903c7fffffffffffffffff7a2781 <|
  consChunk 288 0x8000000000009bc0986b0d7a80000000001cb451d32b73a57ffffffffffffffffffe14fc <|
  consChunk 288 0x8000000000000127b350ae0480000000000002ee7893c83f80000000000008f986c61348 <|
  consChunk 288 0x8000000000000289021c20f88000000000000001e4991ad2800000000000005f7b0f4a4d <|
  consChunk 288 0x800000000000000c7952341a8000000000000012b6927b6e800000000000003db5811355 <|
  consChunk 288 0x80000000000000000aa6a9cd800000000000000175aa0d94800000000000000142b2d8c7 <|
  consChunk 288 0x80000000000000005c60f93c8000000000000000771e3b2e8000000000000000f8f5a1b9 <|
  consChunk 288 0x800000000000000005e5e8a68000000000000001a71a68af8000000000000000141e37a0 <|
  consChunk 288 0x800000000000000071a6f81080000000000000002bb233118000000000000001f105d7fd <|
  consChunk 288 0x80000000000000000257861a80000000000000004ac7484880000000000000008eeb656a <|
  0x8000000000005b10fb64267f800000000000109a7a96c99880000000000000000bc4157c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5683` pass. -/
theorem node5683_first : firstCheck 5683 node5683 = true := by
  cega

/-- The fields `13` to `24` of the node `5683` pass. -/
theorem node5683_second : fieldsCheck 13 12 5683 node5683 = true := by
  cega

/-- The stored value of the node `5684`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5684 : ℕ :=
  consChunk 288 0x8000000000000000050dafd8800000000000000010b6f70e7fffffffffffffffc874a8b2 <|
  consChunk 288 0x800000000000000002d8deb17ffffffffffffffffb4171a17ffffffffffffffffabf149a <|
  consChunk 288 0x7ffffffffffffffffe77879980000000000000000261ebb57ffffffffffffffffd9cb9cc <|
  consChunk 288 0x800000000000000000dd5c8a7fffffffffffffffff3c5efe800000000000000001cb0be5 <|
  consChunk 288 0x7fffffffffffffffff5da9247fffffffffffffffff4c83d1800000000000000000d5c925 <|
  consChunk 288 0x7fffffffffffffffffd5b612800000000000000000cc8ba28000000000000000000d8d7a <|
  consChunk 288 0x7fffffffffffffffffd34da28000000000000000007217da7fffffffffffffffff9a2a06 <|
  consChunk 288 0x7fffffffffffffffffaa68dd7fffffffffffffffffdff66b7fffffffffffffffff7eb778 <|
  consChunk 288 0x8000000000009a9ca4b8448580000000001c7efd06af8c8b7fffffffffffffffffffeb5d <|
  consChunk 288 0x8000000000000125a6071a6880000000000002e9071def7f80000000000008e93c338257 <|
  consChunk 288 0x80000000000002845085e8708000000000000001efe450b2800000000000005edad350f7 <|
  consChunk 288 0x800000000000000c69dd171780000000000000129bb788ea800000000000003d5211fa8b <|
  consChunk 288 0x80000000000000000a816c2c8000000000000001772c6812800000000000000142871e3a <|
  consChunk 288 0x80000000000000005cb005898000000000000000772f899a8000000000000000fada1e0f <|
  consChunk 288 0x80000000000000000770f7308000000000000001a3b459f4800000000000000015d36d65 <|
  consChunk 288 0x800000000000000071354d1780000000000000002bd6ab1b8000000000000001ee5dd1e5 <|
  consChunk 288 0x8000000000000000024c0e2280000000000000004a7f998e80000000000000008de77258 <|
  0x8000000000005ae240b025ce8000000000001088dfe4bce280000000000000000bb39806

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5684` pass. -/
theorem node5684_first : firstCheck 5684 node5684 = true := by
  cega

/-- The fields `13` to `24` of the node `5684` pass. -/
theorem node5684_second : fieldsCheck 13 12 5684 node5684 = true := by
  cega

/-- The stored value of the node `5685`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5685 : ℕ :=
  consChunk 288 0x800000000000000004f308ed8000000000000000106275267fffffffffffffffc98485ec <|
  consChunk 288 0x800000000000000002c957ff7ffffffffffffffffb5a526e7ffffffffffffffffadab88f <|
  consChunk 288 0x7ffffffffffffffffe80583c80000000000000000255c4107ffffffffffffffffda9cd28 <|
  consChunk 288 0x800000000000000000d8928d7fffffffffffffffff4105a2800000000000000001c11c95 <|
  consChunk 288 0x7fffffffffffffffff616eb57fffffffffffffffff4fedcd800000000000000000d0e7cd <|
  consChunk 288 0x7fffffffffffffffffd704bc800000000000000000c8428d8000000000000000000d9397 <|
  consChunk 288 0x7fffffffffffffffffd3e7cf8000000000000000006f73c17fffffffffffffffff9c1926 <|
  consChunk 288 0x7fffffffffffffffffac2d6d7fffffffffffffffffe052577fffffffffffffffff81729f <|
  consChunk 288 0x800000000000997a761d92ea80000000001c49ef82350cab80000000000000000000243e <|
  consChunk 288 0x800000000000012372d91fbd80000000000002e382bc28a480000000000008d8b5b1fb01 <|
  consChunk 288 0x800000000000027f9d6e7a128000000000000001e76c7174800000000000005e24baff20 <|
  consChunk 288 0x800000000000000c5359d638800000000000001272b894d1800000000000003ce1123838 <|
  consChunk 288 0x80000000000000000a3d0792800000000000000172b3d6d980000000000000013f0b9d01 <|
  consChunk 288 0x80000000000000005b4ae4f0800000000000000076b0a9088000000000000000f8b33b73 <|
  consChunk 288 0x800000000000000006f752de8000000000000001a026042c8000000000000000156654ee <|
  consChunk 288 0x80000000000000007030d88680000000000000002b0a07688000000000000001eb6164b2 <|
  consChunk 288 0x80000000000000000240c7c6800000000000000049da3d0b80000000000000008c888960 <|
  0x8000000000005ab37d4a446580000000000010774ca3410e80000000000000000ba328b4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5685` pass. -/
theorem node5685_first : firstCheck 5685 node5685 = true := by
  cega

/-- The fields `13` to `24` of the node `5685` pass. -/
theorem node5685_second : fieldsCheck 13 12 5685 node5685 = true := by
  cega

/-- The stored value of the node `5686`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5686 : ℕ :=
  consChunk 288 0x800000000000000004e6c89b8000000000000000101da2017fffffffffffffffca829150 <|
  consChunk 288 0x800000000000000002c521f07ffffffffffffffffb671bcd7ffffffffffffffffae94fc6 <|
  consChunk 288 0x7ffffffffffffffffe7fce658000000000000000024d488d7ffffffffffffffffdacd9d0 <|
  consChunk 288 0x800000000000000000d7f8947fffffffffffffffff3f0977800000000000000001bf784e <|
  consChunk 288 0x7fffffffffffffffff605ae07fffffffffffffffff5380f7800000000000000000d1b878 <|
  consChunk 288 0x7fffffffffffffffffd4af52800000000000000000c6aba88000000000000000000b685c <|
  consChunk 288 0x7fffffffffffffffffd66ef78000000000000000007021f57fffffffffffffffff9e2e56 <|
  consChunk 288 0x7fffffffffffffffffad12227fffffffffffffffffe29fa07fffffffffffffffff825c51 <|
  consChunk 288 0x8000000000009859d0e0ea0580000000001c152fbd00f72c7ffffffffffffffffffec2f4 <|
  consChunk 288 0x80000000000001212c5d806180000000000002dded62a6a280000000000008c8225ee309 <|
  consChunk 288 0x800000000000027aed56e2c78000000000000001d02bc648800000000000005d5ce01d22 <|
  consChunk 288 0x800000000000000c3663ac6c80000000000000123f9fbd1a800000000000003c63c14109 <|
  consChunk 288 0x800000000000000009f29d588000000000000001697a0609800000000000000138f70e2a <|
  consChunk 288 0x800000000000000058cec83d80000000000000007588664f8000000000000000f31ba5ec <|
  consChunk 288 0x800000000000000004decc0080000000000000019c952f3b80000000000000001309e85e <|
  consChunk 288 0x80000000000000006e9bfc50800000000000000029b87b288000000000000001e7eb8777 <|
  consChunk 288 0x80000000000000000235b243800000000000000048d7c13780000000000000008b0b5360 <|
  0x8000000000005a84f2c53f558000000000001065d7c92a5a80000000000000000b92b718

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5686` pass. -/
theorem node5686_first : firstCheck 5686 node5686 = true := by
  cega

/-- The fields `13` to `24` of the node `5686` pass. -/
theorem node5686_second : fieldsCheck 13 12 5686 node5686 = true := by
  cega

/-- The stored value of the node `5687`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5687 : ℕ :=
  consChunk 288 0x800000000000000004e5cc9080000000000000000fe54c937fffffffffffffffcb71d4f5 <|
  consChunk 288 0x800000000000000002c9c1c17ffffffffffffffffb6a6c757ffffffffffffffffaedab25 <|
  consChunk 288 0x7ffffffffffffffffe77fbca80000000000000000247b26c7ffffffffffffffffda8129d <|
  consChunk 288 0x800000000000000000daa13c7fffffffffffffffff37e396800000000000000001c44cc8 <|
  consChunk 288 0x7fffffffffffffffff5b80a67fffffffffffffffff5730c6800000000000000000d6f93f <|
  consChunk 288 0x7fffffffffffffffffcf85f2800000000000000000c73015800000000000000000078aee <|
  consChunk 288 0x7fffffffffffffffffda73028000000000000000007366887fffffffffffffffffa05ef9 <|
  consChunk 288 0x7fffffffffffffffffad47137fffffffffffffffffe66dd67fffffffffffffffff81da31 <|
  consChunk 288 0x800000000000973a9787096b80000000001be0c398d765cf7ffffffffffffffffffc2379 <|
  consChunk 288 0x800000000000011ef70e7d8580000000000002d85e82c94780000000000008b7cbc582d1 <|
  consChunk 288 0x8000000000000276469323448000000000000001bb75e3c2800000000000005c974d0d9b <|
  consChunk 288 0x800000000000000c1902238180000000000000120ed11aa3800000000000003be634d043 <|
  consChunk 288 0x800000000000000009c04a67800000000000000160a67d838000000000000001331eea49 <|
  consChunk 288 0x800000000000000056c0feb18000000000000000742e83618000000000000000ed8c704a <|
  consChunk 288 0x800000000000000002e5dfde8000000000000001992dae0f8000000000000000108a404f <|
  consChunk 288 0x80000000000000006ced9404800000000000000028bd3b008000000000000001e44632a0 <|
  consChunk 288 0x8000000000000000022accd9800000000000000047c63037800000000000000089caf557 <|
  0x8000000000005a56c6a65ac180000000000010548e3d1f5a80000000000000000b823a2f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5687` pass. -/
theorem node5687_first : firstCheck 5687 node5687 = true := by
  cega

/-- The fields `13` to `24` of the node `5687` pass. -/
theorem node5687_second : fieldsCheck 13 12 5687 node5687 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

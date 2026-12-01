/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0507
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4152` to `4159` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4152` to `4159`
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

* `node4152` to `node4159`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4152_first`, `_second` to `node4159_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4152`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4152 : ℕ :=
  consChunk 288 0x7ffffffffffffcad6218c67b7ffffffffffffc53474dd1c0800000000000039e69945b60 <|
  consChunk 288 0x7ffffffffffffe327030166e800000000000022ed9417c9380000000000002aa132879b2 <|
  consChunk 288 0x8000000000000117312473ae7fffffffffffff8acd84b869800000000000015f85745ab0 <|
  consChunk 288 0x7fffffffffffffb02a7701b78000000000000091d988105d7fffffffffffff30233aef00 <|
  consChunk 288 0x800000000000005ee20193e38000000000000045e0cce49a7fffffffffffff968204efc5 <|
  consChunk 288 0x800000000000001d20ed16ed7fffffffffffffa56b5322d37fffffffffffffec78d420ac <|
  consChunk 288 0x800000000000001537624aff7fffffffffffffc78a2555f4800000000000004382aad804 <|
  consChunk 288 0x8000000000000032e360158b800000000000000dba46f4c9800000000000004205cf9d5b <|
  consChunk 288 0x80000004e3bc3d8f9b91628280000004b4f796bacf23abc57ffffffffffffff699f599f0 <|
  consChunk 288 0x80000001d3c866b99fca6dc180000002a85fdf266d98ca5f800000040d39cc4ae2435a68 <|
  consChunk 288 0x80000000163baf37767f137b80000000c519e4dec8a98fd280000001483889d9f3321cf8 <|
  consChunk 288 0x800000002642312e73924516800000004b2287b8945edd0e8000000081805012872c444b <|
  consChunk 288 0x80000000069acad8c47429e58000000014e75b472492507d800000000c1a6038b40afaa8 <|
  consChunk 288 0x800000000d30640bfa37740e8000000000bba12e4cf0023a8000000010648ff5537c5ae8 <|
  consChunk 288 0x8000000005f3ec40be8722178000000006ec2cc7a1621d96800000000283a6b9f4bc9bcf <|
  consChunk 288 0x8000000000b48a9a1ab512838000000007353e7b81db1e8c8000000000fef4c8b1088d97 <|
  consChunk 288 0x8000000000000000115b17918000000000788470e69198cd80000000044e5452e7c62a90 <|
  0x8000000000055c5a30a2db5e8000000000055bde0231401680000000000000000163e41a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4152` pass. -/
theorem node4152_first : firstCheck 4152 node4152 = true := by
  cega

/-- The fields `13` to `24` of the node `4152` pass. -/
theorem node4152_second : fieldsCheck 13 12 4152 node4152 = true := by
  cega

/-- The stored value of the node `4153`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4153 : ℕ :=
  consChunk 288 0x7ffffffffffffca9bd4e85cf7ffffffffffffc4ec15be9f580000000000003a32007755d <|
  consChunk 288 0x7ffffffffffffe319c2a5f6e80000000000002305eb0377e80000000000002ac8090d01b <|
  consChunk 288 0x800000000000011719a5ac3f7fffffffffffff8ac3576bd0800000000000015fc85fc6c7 <|
  consChunk 288 0x7fffffffffffffb06191780c80000000000000919878ce707fffffffffffff3069d03d63 <|
  consChunk 288 0x800000000000005ed9a5ce0e800000000000004669e6589e7fffffffffffff96b38575e9 <|
  consChunk 288 0x800000000000001d0232ac797fffffffffffffa5304e85287fffffffffffffec23555f37 <|
  consChunk 288 0x800000000000001546e42e757fffffffffffffc7703090208000000000000043c11b77a2 <|
  consChunk 288 0x8000000000000032f9c89983800000000000000dafc36ca080000000000000422ffca622 <|
  consChunk 288 0x80000004ee2a31029132247b80000004bf73b19bebcc47587ffffffffffffff6afdcd767 <|
  consChunk 288 0x80000001d66234ccea13ab2480000002ace9ea42eda3529680000004152597c6f0727c8f <|
  consChunk 288 0x8000000016491ab35009417a80000000c5ad11acd016cbef8000000149a3b5409125d144 <|
  consChunk 288 0x8000000026396d6bab150237800000004b22177b453074cc8000000081afa2debb3f52dc <|
  consChunk 288 0x8000000006b192f9639e52248000000014de82116ce19962800000000c13d0cc7a1e0e2c <|
  consChunk 288 0x800000000d3e945b554e355a8000000000c022eadbd9de3c8000000010637d5fa6b08403 <|
  consChunk 288 0x8000000005f4cf7237ffa2048000000006fb69b6e7b874588000000002801197487f7409 <|
  consChunk 288 0x8000000000b5b98b3fe0256a80000000073bb3d247c59f5780000000010201e7ecf7781e <|
  consChunk 288 0x800000000000000011889cb08000000000788e83fba401c38000000004512d0c169e5fd5 <|
  0x80000000000564274884242580000000000563aae96c8c51800000000000000001669bd5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4153` pass. -/
theorem node4153_first : firstCheck 4153 node4153 = true := by
  cega

/-- The fields `13` to `24` of the node `4153` pass. -/
theorem node4153_second : fieldsCheck 13 12 4153 node4153 = true := by
  cega

/-- The stored value of the node `4154`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4154 : ℕ :=
  consChunk 288 0x7ffffffffffffca63c8d6bb57ffffffffffffc4a60ca883d80000000000003a7b30ebb45 <|
  consChunk 288 0x7ffffffffffffe30dfeb84f28000000000000231c8cfcfa780000000000002aeced55ef4 <|
  consChunk 288 0x8000000000000116f37096537fffffffffffff8abf6dbd40800000000000015ff892a573 <|
  consChunk 288 0x7fffffffffffffb09bb80d7f80000000000000915139d9837fffffffffffff30baa8a3c8 <|
  consChunk 288 0x800000000000005ecf180f0e8000000000000046f019d1a27fffffffffffff96e823c05a <|
  consChunk 288 0x800000000000001ce4a0e4cf7fffffffffffffa4f83f9f827fffffffffffffebd02e396e <|
  consChunk 288 0x800000000000001553483e967fffffffffffffc756b988cc8000000000000043fb517050 <|
  consChunk 288 0x80000000000000330d3bb6e5800000000000000da2a423d68000000000000042576ae763 <|
  consChunk 288 0x80000004f88586d9f8ed0c2180000004c9e09edb610368b87ffffffffffffff6c78ce3b6 <|
  consChunk 288 0x80000001d8ee875fbbd9227c80000002b163af74c5c95b88800000041cfdca8ca5dfcef6 <|
  consChunk 288 0x800000001655b45a9a5611d680000000c639214177418c6f800000014b040a55418841a5 <|
  consChunk 288 0x80000000262f955a99cc7753800000004b1f144889df87068000000081da345353e18751 <|
  consChunk 288 0x8000000006c851a9c5a0b7a08000000014d552c0e959b430800000000c0cf814ed42263c <|
  consChunk 288 0x800000000d4c97b4765db58f8000000000c4ab2d9bf3f1568000000010624516c9e1ddab <|
  consChunk 288 0x8000000005f5bb766e78201980000000070a65fcf35bf97480000000027c91ab31744f23 <|
  consChunk 288 0x8000000000b6cb56a303ae71800000000742027e3d30649f800000000104f351c9d9e490 <|
  consChunk 288 0x800000000000000011b609fb8000000000787fbea57987bb800000000453de2831f2e097 <|
  0x8000000000056be74dffe2ae8000000000056b6ac11ac0448000000000000000016952ff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4154` pass. -/
theorem node4154_first : firstCheck 4154 node4154 = true := by
  cega

/-- The fields `13` to `24` of the node `4154` pass. -/
theorem node4154_second : fieldsCheck 13 12 4154 node4154 = true := by
  cega

/-- The stored value of the node `4155`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4155 : ℕ :=
  consChunk 288 0x7ffffffffffffca2e03899c17ffffffffffffc46260d4d8f80000000000003ac2235e15f <|
  consChunk 288 0x7ffffffffffffe303b8bbbcb80000000000002331771a54780000000000002b0fdaf5328 <|
  consChunk 288 0x8000000000000116be943b227fffffffffffff8ac1c628618000000000000160160a4dba <|
  consChunk 288 0x7fffffffffffffb0d8d823c3800000000000009103e50cec7fffffffffffff3115aa4e0c <|
  consChunk 288 0x800000000000005ec264f37c8000000000000047735427d17fffffffffffff971fc8e36f <|
  consChunk 288 0x800000000000001cc840a4db7fffffffffffffa4c32cca1e7fffffffffffffeb7f7114a1 <|
  consChunk 288 0x80000000000000155c8e69317fffffffffffffc73dc8100c8000000000000044313fb74b <|
  consChunk 288 0x80000000000000331daa3920800000000000000d92f31d4280000000000000427c0931b1 <|
  consChunk 288 0x8000000502ce93fc1e5a4ffe80000004d43eaa36063d6aff7ffffffffffffff6e0f719ad <|
  consChunk 288 0x80000001db6da090fc62c29b80000002b5cd757d5f4fac508000000424c2b7afee7554d9 <|
  consChunk 288 0x80000000166182f5012faae180000000c6be491288323279800000014c59c948a9b64d5d <|
  consChunk 288 0x800000002624be870b95eae9800000004b19a2253a1c03f0800000008200344a8a67c06b <|
  consChunk 288 0x8000000006df05481e8882508000000014cbdab3f43b703b800000000c05dddccf628f61 <|
  consChunk 288 0x800000000d5a71d26bd8a1388000000000c9385c28c5f870800000001060f04a1c6b383d <|
  consChunk 288 0x8000000005f6b221dd2d897a800000000719202e378b4bac80000000027927e11872bae0 <|
  consChunk 288 0x8000000000b7be21aca6b07a8000000007482b8b97799e66800000000107c6e38a3d2568 <|
  consChunk 288 0x800000000000000011e35e2580000000007857275eed9fcd8000000004566833e46a2d9b <|
  0x800000000005739b2642784e800000000005731e6e6841868000000000000000016c0993

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4155` pass. -/
theorem node4155_first : firstCheck 4155 node4155 = true := by
  cega

/-- The fields `13` to `24` of the node `4155` pass. -/
theorem node4155_second : fieldsCheck 13 12 4155 node4155 = true := by
  cega

/-- The stored value of the node `4156`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4156 : ℕ :=
  consChunk 288 0x7ffffffffffffc9fa8da66de7ffffffffffffc4211c10b5380000000000003b06ce0f201 <|
  consChunk 288 0x7ffffffffffffe2faf3e4ba680000000000002344a4937da80000000000002b30cb6335e <|
  consChunk 288 0x80000000000001167b0a9bc27fffffffffffff8aca673d31800000000000016020ad0143 <|
  consChunk 288 0x7fffffffffffffb118e864828000000000000090b08586d17fffffffffffff317acdb175 <|
  consChunk 288 0x800000000000005eb38d86828000000000000047f381017a7fffffffffffff975a6adc43 <|
  consChunk 288 0x800000000000001cad1289de7fffffffffffffa49123efad7fffffffffffffeb312c4eee <|
  consChunk 288 0x800000000000001562ba44977fffffffffffffc7256c8d44800000000000004462d7fa50 <|
  consChunk 288 0x80000000000000332b015e23800000000000000d80be447c80000000000000429dc086e7 <|
  consChunk 288 0x800000050d05ea568381f7e480000004de8e576b2cf199c77ffffffffffffff6fc09c0c0 <|
  consChunk 288 0x80000001dddfe1539ff4f84a80000002ba27ab191d7b1ae4800000042c74e91582fbf5cb <|
  consChunk 288 0x80000000166c8f3c9b4bb3e980000000c73ccf13a5395813800000014da54aa3d34b5fbc <|
  consChunk 288 0x800000002619025ca9e9293e800000004b11eca814384c4f800000008221deb1cf9553fa <|
  consChunk 288 0x8000000006f5ac608719bc158000000014c2293050f3e021800000000bfe8b2b3324c4d8 <|
  consChunk 288 0x800000000d68275a232e91c58000000000cdc8921106357480000000105f896678beca71 <|
  consChunk 288 0x8000000005f7b5689d4ce312800000000727971c47df5b0a800000000275d4e6857501e9 <|
  consChunk 288 0x8000000000b88fba4c3858b480000000074e307bdbba23a880000000010a7a21c7a4217c <|
  consChunk 288 0x8000000000000000121097e580000000007813922f1d3850800000000458cc084a118352 <|
  0x8000000000057b43ef9a72b78000000000057ac70fa3b3ae8000000000000000016ebf8a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4156` pass. -/
theorem node4156_first : firstCheck 4156 node4156 = true := by
  cega

/-- The fields `13` to `24` of the node `4156` pass. -/
theorem node4156_second : fieldsCheck 13 12 4156 node4156 = true := by
  cega

/-- The stored value of the node `4157`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4157 : ℕ :=
  consChunk 288 0x7ffffffffffffc9c97167d7b7ffffffffffffc3e249d1b3380000000000003b4925a7b9c <|
  consChunk 288 0x7ffffffffffffe2f3b48490e800000000000023560f6876480000000000002b4fb6baf76 <|
  consChunk 288 0x800000000000011628bf8b777fffffffffffff8ad95cef0780000000000001601851ac64 <|
  consChunk 288 0x7fffffffffffffb15be610828000000000000090571c15037fffffffffffff31ea17d151 <|
  consChunk 288 0x800000000000005ea28a77b98000000000000048708b97437fffffffffffff979808eabc <|
  consChunk 288 0x800000000000001c9310d71c7fffffffffffffa4623838927fffffffffffffeae56af250 <|
  consChunk 288 0x800000000000001565d296b37fffffffffffffc70dbdbe838000000000000044900b84f0 <|
  consChunk 288 0x8000000000000033352c3cfc800000000000000d6c16d1648000000000000042bc75fc49 <|
  consChunk 288 0x80000005172c2cf8c2ff90ee80000004e8d039edbda669a47ffffffffffffff718b0900a <|
  consChunk 288 0x80000001e045b3165ed648d480000002be72ca251d1c7c1f800000043414f7fc2cb7c0e7 <|
  consChunk 288 0x800000001676e26745446eeb80000000c7b4fd6d61b1c198800000014ee6ed77e7dc2b84 <|
  consChunk 288 0x80000000260c7ac9315837d3800000004b0820d694a1243580000000823f723df83bf8bd <|
  consChunk 288 0x80000000070c459e3e7341e28000000014b84d77c60a83ae800000000bf7091b9b7aeab5 <|
  consChunk 288 0x800000000d75bd1473cb8f998000000000d259c7b5973b6b80000000105e1abdfb083312 <|
  consChunk 288 0x8000000005f8c70a74111de0800000000735c9c2a6a98f3380000000027299129b96ca33 <|
  consChunk 288 0x8000000000b93de2a29dc01d80000000075412e6f6be61a780000000010d0a7dcfa26df3 <|
  consChunk 288 0x8000000000000000123db5f9800000000077b3d8df2e8d9780000000045b0a9a70c20d93 <|
  0x80000000000582e2c39ef57a8000000000058265be644f578000000000000000017174dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4157` pass. -/
theorem node4157_first : firstCheck 4157 node4157 = true := by
  cega

/-- The fields `13` to `24` of the node `4157` pass. -/
theorem node4157_second : fieldsCheck 13 12 4157 node4157 = true := by
  cega

/-- The stored value of the node `4158`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4158 : ℕ :=
  consChunk 288 0x7ffffffffffffc99ab95aab97ffffffffffffc3a5f5e23e380000000000003b891e80a07 <|
  consChunk 288 0x7ffffffffffffe2edff2d28b80000000000002365b155ee780000000000002b6c94ce96d <|
  consChunk 288 0x8000000000000115c79b07277fffffffffffff8aeeb48b5d800000000000015ffccb7e25 <|
  consChunk 288 0x7fffffffffffffb1a1d0d887800000000000008ff7a5fd3b7fffffffffffff3263918575 <|
  consChunk 288 0x800000000000005e8f5109488000000000000048ea5fa3627fffffffffffff97d8a5f015 <|
  consChunk 288 0x800000000000001c7a328dce7fffffffffffffa4367e9bea7fffffffffffffea9c35fac1 <|
  consChunk 288 0x800000000000001565e064f57fffffffffffffc6f6d545fc8000000000000044b8cc5f55 <|
  consChunk 288 0x80000000000000333c15b8d7800000000000000d55102ae48000000000000042d80d7287 <|
  consChunk 288 0x800000052141e076ca0ddada80000004f304c926af0a7ce37ffffffffffffff736d59af3 <|
  consChunk 288 0x80000001e29f6faf5b4aa85c80000002c2af387005f71a78800000043ba3623c874b0058 <|
  consChunk 288 0x80000000168084981ad379a880000000c8271562859b409080000001501f044064c8d449 <|
  consChunk 288 0x8000000025ff3ec80688d672800000004afc66be1a0e4ae780000000825926981056690a <|
  consChunk 288 0x800000000722cfb6689134188000000014ae54df41f7b3f4800000000bef5fb3477f1180 <|
  consChunk 288 0x800000000d83371e038e60f58000000000d6ea02b8fe485f80000000105cad3492258a76 <|
  consChunk 288 0x8000000005f9e8480f4da461800000000743b72c73b00f6180000000026f74610a69e759 <|
  consChunk 288 0x8000000000b9c6a43f1516f2800000000759d415e1ea195f80000000010f75a3390393cc <|
  consChunk 288 0x8000000000000000126ab71f8000000000773716ac28977b80000000045d24c4ec833605 <|
  0x8000000000058a7875156cfa80000000000589fb4d6f825a800000000000000001742986

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4158` pass. -/
theorem node4158_first : firstCheck 4158 node4158 = true := by
  cega

/-- The fields `13` to `24` of the node `4158` pass. -/
theorem node4158_second : fieldsCheck 13 12 4158 node4158 = true := by
  cega

/-- The stored value of the node `4159`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4159 : ℕ :=
  consChunk 288 0x7ffffffffffffc96e6efc3937ffffffffffffc36c2aee9b980000000000003bc6ae07645 <|
  consChunk 288 0x7ffffffffffffe2e9d7bd0c88000000000000237384e335480000000000002b875e57432 <|
  consChunk 288 0x8000000000000115578cc7827fffffffffffff8b0a783a07800000000000015fcdf6d0ab <|
  consChunk 288 0x7fffffffffffffb1eaa62906800000000000008f9224a4677fffffffffffff32e73dab70 <|
  consChunk 288 0x800000000000005e79d8a21b800000000000004960ea485f7fffffffffffff981c420dd2 <|
  consChunk 288 0x800000000000001c626f027e7fffffffffffffa40e0a15cf7fffffffffffffea5595e79a <|
  consChunk 288 0x800000000000001562edc0957fffffffffffffc6e0cbc4ea8000000000000044dd0e685a <|
  consChunk 288 0x80000000000000333faa95d6800000000000000d3bbe85178000000000000042f06c8e01 <|
  consChunk 288 0x800000052b4742098e42ffda80000004fd2c3ae62c7b7d327ffffffffffffff756627685 <|
  consChunk 288 0x80000001e4ed4cd54c7564fd80000002c6dd2d0f8eeed65480000004432065a40f67ffde <|
  consChunk 288 0x8000000016897b90773d312d80000000c89344437057550980000001514dc4a9eb3f8638 <|
  consChunk 288 0x8000000025f15f98aa36da71800000004aeedc305619918580000000826f242a43233d1a <|
  consChunk 288 0x8000000007394950ff0afe088000000014a4495323449f97800000000be794f4ed554571 <|
  consChunk 288 0x800000000d90983a75bc87948000000000db778538389a7b80000000105b473b2eaf7655 <|
  consChunk 288 0x8000000005fb19b14d460eef8000000007515e58cc7a7a7280000000026c6681027347c0 <|
  consChunk 288 0x8000000000ba289859bb4e2d80000000075f74acec960bf8800000000111b9bc6f14b246 <|
  consChunk 288 0x800000000000000012979a1a8000000000769cda098c151180000000045f1b175cee578f <|
  0x80000000000592055004eba6800000000005918808cc3da380000000000000000176dd7e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4159` pass. -/
theorem node4159_first : firstCheck 4159 node4159 = true := by
  cega

/-- The fields `13` to `24` of the node `4159` pass. -/
theorem node4159_second : fieldsCheck 13 12 4159 node4159 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

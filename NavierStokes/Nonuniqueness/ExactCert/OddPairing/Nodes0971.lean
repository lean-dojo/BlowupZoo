/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0959
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7768` to `7775` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7768` to `7775`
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

* `node7768` to `node7775`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7768_first`, `_second` to `node7775_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7768`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7768 : ℕ :=
  consChunk 288 0x800000000000000d0d870f508000000000000005f76ab6708000000000000003893e814a <|
  consChunk 288 0x800000000000002c266567d47fffffffffffffd8059b8b7d7fffffffffffffe37c950151 <|
  consChunk 288 0x7fffffffffffffe60187e63a800000000000000d28725eb87fffffffffffffdb12f3e69a <|
  consChunk 288 0x8000000000000001b554bb167ffffffffffffff9b9051ac4800000000000000e002b19d5 <|
  consChunk 288 0x7ffffffffffffffaca4750be7ffffffffffffff6c05148af8000000000000003c89d6087 <|
  consChunk 288 0x7ffffffffffffffc4f516e92800000000000000804c4848f8000000000000002068ec89c <|
  consChunk 288 0x800000000000000030c3a31480000000000000086da1efb87ffffffffffffffaa23a66c5 <|
  consChunk 288 0x7ffffffffffffffc62f6399680000000000000014b5ba68c7ffffffffffffff7f516ecab <|
  consChunk 288 0x80000003ff3a408194c17b6b80000003e07e01ea1826d32f7fffffffffffffff22aca13c <|
  consChunk 288 0x8000000167a0ad961efd12a380000002213395acb9ae52cf8000000350dc8cb495be8225 <|
  consChunk 288 0x800000000e17ab2a590b5e2b80000000819fa79b47e73d5c80000000ebc2369baef873c3 <|
  consChunk 288 0x8000000015bcd4c0f97141fb800000002a927b3ff9209415800000004dc1a9e51ae27f24 <|
  consChunk 288 0x8000000004b75e6a335864ea800000000ca01b6859440ff58000000006e9420c251f9711 <|
  consChunk 288 0x800000000ab1c34a0596676e800000000055dad9a2c401f5800000000b2dfe95274302a4 <|
  consChunk 288 0x8000000004e279704f3cd4d080000000060c4231db28855d80000000017d803ae835282b <|
  consChunk 288 0x80000000003cb702dde137468000000005bf15430f2200f380000000008d7efe69801c17 <|
  consChunk 288 0x800000000000000020f62f32800000000019aadad6e412a48000000002b909daa2cc19db <|
  0x800000000007a5b2953dc486800000000007a51e9fda111280000000000000000280f8e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7768` pass. -/
theorem node7768_first : firstCheck 7768 node7768 = true := by
  cega

/-- The fields `13` to `24` of the node `7768` pass. -/
theorem node7768_second : fieldsCheck 13 12 7768 node7768 = true := by
  cega

/-- The stored value of the node `7769`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7769 : ℕ :=
  consChunk 288 0x8000000000000009b45c862d800000000000000279f497728000000000000006ddf1fd79 <|
  consChunk 288 0x800000000000002a6c0189d07fffffffffffffda4bfae4a97fffffffffffffe6492c61a1 <|
  consChunk 288 0x7fffffffffffffe6bb0bc659800000000000000ccc33f3aa7fffffffffffffdc305b4028 <|
  consChunk 288 0x8000000000000001760f538b7ffffffffffffffa254f8b2c800000000000000d80aeae94 <|
  consChunk 288 0x7ffffffffffffffb421c0a197ffffffffffffff70ab7f6aa8000000000000003548166c9 <|
  consChunk 288 0x7ffffffffffffffc88ffcb958000000000000007983cf13180000000000000020dd527d8 <|
  consChunk 288 0x80000000000000003ffcb9e1800000000000000828740c597ffffffffffffffad8238b62 <|
  consChunk 288 0x7ffffffffffffffc689deced80000000000000015d776a717ffffffffffffff81c72a000 <|
  consChunk 288 0x80000003f819e01b38453f1d80000003d9198e6f1de95b727fffffffffffffff0f341e44 <|
  consChunk 288 0x80000001664d949c2db72f7b800000021e7a1c7b7c2713e2800000034ba73be94dc34c78 <|
  consChunk 288 0x800000000e152df9c2f1654280000000817b005aaecd52a880000000eb3775cd2e9caa46 <|
  consChunk 288 0x8000000015ab530cf4cdb35d800000002a8218464d88d210800000004db24ac12a672007 <|
  consChunk 288 0x8000000004ac60abe9482a53800000000c8ea6361c2e6c648000000006e289badd3f95e4 <|
  consChunk 288 0x800000000a9d95447191d508800000000054a3c352ba7352800000000b1993ee76d9950c <|
  consChunk 288 0x8000000004debea47ba7fa6a800000000604cca2d3df5b0d80000000017b452ec0611456 <|
  consChunk 288 0x80000000003d9da8d9e71b718000000005c28e4f2810904e80000000008decd376e4c1ee <|
  consChunk 288 0x800000000000000020e640ce80000000001a51cccadc11fc8000000002bde3fff695eca5 <|
  0x8000000000079d2c86e69e5e8000000000079c983a866ccc8000000000000000027fb380

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7769` pass. -/
theorem node7769_first : firstCheck 7769 node7769 = true := by
  cega

/-- The fields `13` to `24` of the node `7769` pass. -/
theorem node7769_second : fieldsCheck 13 12 7769 node7769 = true := by
  cega

/-- The stored value of the node `7770`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7770 : ℕ :=
  consChunk 288 0x800000000000000660c27f267fffffffffffffff03c13569800000000000000a2ab45ab4 <|
  consChunk 288 0x8000000000000028b0be3b567fffffffffffffdc91d889597fffffffffffffe9130534d6 <|
  consChunk 288 0x7fffffffffffffe774aa8cc1800000000000000c6f9d992b7fffffffffffffdd4ececfd8 <|
  consChunk 288 0x8000000000000001381552167ffffffffffffffa8fd30da4800000000000000d025a93cd <|
  consChunk 288 0x7ffffffffffffffbb8f31c647ffffffffffffff75523546e8000000000000002e215fedb <|
  consChunk 288 0x7ffffffffffffffcc30b803b80000000000000072bc575a7800000000000000215040a2d <|
  consChunk 288 0x80000000000000004eca7c278000000000000007e21672487ffffffffffffffb0e264cb2 <|
  consChunk 288 0x7ffffffffffffffc6e7c287180000000000000016f390bae7ffffffffffffff844fc25fb <|
  consChunk 288 0x80000003f0f3b9ad95c0a4e480000003d1b1c5e216fa17527ffffffffffffffefb995353 <|
  consChunk 288 0x8000000164f4ba89e3b2a447800000021bb9a8c4a83ccbef80000003466a4cb85a918b34 <|
  consChunk 288 0x800000000e128457001e7fbe8000000081547b255cd2a9df80000000eaa8aa62d15f0884 <|
  consChunk 288 0x800000001599fb7124cb3221800000002a71c93e30cee463800000004da2694fccd36636 <|
  consChunk 288 0x8000000004a164ca57bf0847800000000c7d55223847892b8000000006dbe31834142c00 <|
  consChunk 288 0x800000000a8930606081f90c8000000000537091d78d9c75800000000b052d71a2a2f818 <|
  consChunk 288 0x8000000004dab5789157a4c28000000005fd1b22717ee3c7800000000178fc818dc451a3 <|
  consChunk 288 0x80000000003e82b56fdcf26c8000000005c5bc32ce554b1080000000008e51ff5eccacf2 <|
  consChunk 288 0x800000000000000020d63a1880000000001afe21d11967f58000000002c2c132bef8b7f6 <|
  0x80000000000794999ef9dfe98000000000079404fc157feb8000000000000000027e67c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7770` pass. -/
theorem node7770_first : firstCheck 7770 node7770 = true := by
  cega

/-- The fields `13` to `24` of the node `7770` pass. -/
theorem node7770_second : fieldsCheck 13 12 7770 node7770 = true := by
  cega

/-- The stored value of the node `7771`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7771 : ℕ :=
  consChunk 288 0x800000000000000312c160407ffffffffffffffb94d28ece800000000000000d6f894443 <|
  consChunk 288 0x8000000000000026f4989dcb7fffffffffffffded72d17597fffffffffffffebda145653 <|
  consChunk 288 0x7fffffffffffffe82e7d95b6800000000000000c12a89abf7fffffffffffffde6e5dce0a <|
  consChunk 288 0x8000000000000000fb603e0c7ffffffffffffffaf89e8580800000000000000c8515e6e6 <|
  consChunk 288 0x7ffffffffffffffc2ec62e887ffffffffffffff79f91f36d80000000000000027159fd04 <|
  consChunk 288 0x7ffffffffffffffcfd6eefa78000000000000006bf6558ec80000000000000021c18c659 <|
  consChunk 288 0x80000000000000005d2739fe80000000000000079a89eaa07ffffffffffffffb443f9dc6 <|
  consChunk 288 0x7ffffffffffffffc74a48eae80000000000000018094e4eb7ffffffffffffff86ebe3380 <|
  consChunk 288 0x80000003e9c7cfcd3ef05ea780000003ca46abd9cdb8b4167ffffffffffffffee7e86660 <|
  consChunk 288 0x80000001639610cb588eb5228000000218f23133cb06b925800000034125bc411b8070f3 <|
  consChunk 288 0x800000000e0fac49f3a1bd5080000000812c07f1176046f980000000ea15c2011e1f00f6 <|
  consChunk 288 0x800000001588cb1e7a32ea55800000002a6187fac1fa1e5b800000004d91f9d467a4be2c <|
  consChunk 288 0x8000000004966afadb3b07c7800000000c6c27568aa28d238000000006d54d35663d2597 <|
  consChunk 288 0x800000000a749685d4e04aa9800000000052416f9db666b6800000000af0cc2b309650c4 <|
  consChunk 288 0x8000000004d65db60e99bd168000000005f52e3c76d002ff800000000176a709b6a42ccf <|
  consChunk 288 0x80000000003f65bfc1bde9148000000005c89b94687550cb80000000008eae7391d6b579 <|
  consChunk 288 0x800000000000000020c618db80000000001bafb7db1476ff8000000002c79f66c7bbda21 <|
  0x8000000000078bf9faa815a78000000000078b6501bfc5938000000000000000027d15c9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7771` pass. -/
theorem node7771_first : firstCheck 7771 node7771 = true := by
  cega

/-- The fields `13` to `24` of the node `7771` pass. -/
theorem node7771_second : fieldsCheck 13 12 7771 node7771 = true := by
  cega

/-- The stored value of the node `7772`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7772 : ℕ :=
  consChunk 288 0x7fffffffffffffffca297c377ffffffffffffff82cef89378000000000000010acad417b <|
  consChunk 288 0x8000000000000025376853537fffffffffffffe11c1b25ff7fffffffffffffee9e7e70b6 <|
  consChunk 288 0x7fffffffffffffe8e8ba857f800000000000000bb5434bc37fffffffffffffdf8f36ef4d <|
  consChunk 288 0x8000000000000000bfddc72a7ffffffffffffffb5fd40864800000000000000c08af81c0 <|
  consChunk 288 0x7ffffffffffffffca39cc66f7ffffffffffffff7ea04f0b08000000000000002023c21d9 <|
  consChunk 288 0x7ffffffffffffffd382cadec8000000000000006531a833680000000000000022314369e <|
  consChunk 288 0x80000000000000006b0b1a57800000000000000751c68eff7ffffffffffffffb7a6f7fb8 <|
  consChunk 288 0x7ffffffffffffffc7b2fd3268000000000000001917ca8c77ffffffffffffff899ca2a68 <|
  consChunk 288 0x80000003e2960201c42c1b4080000003c2d823a7776430907ffffffffffffffed42ff61b <|
  consChunk 288 0x8000000162317855ab298d3480000002162395f6d1801711800000033bd96837bba57c62 <|
  consChunk 288 0x800000000e0ca31ae8d8291f800000008101900cf152f90e80000000e97e9e965bbeddf5 <|
  consChunk 288 0x800000001577be66f3e31e75800000002a514c8e21db9e81800000004d80eccc48aed788 <|
  consChunk 288 0x80000000048b7342e25aa2f6800000000c5b1b30fbc7a6128000000006cec6e9ed2869dc <|
  consChunk 288 0x800000000a5fc8e4c27a251580000000005116869899195a800000000adc7040da7f7955 <|
  consChunk 288 0x8000000004d1b6b076e7a5048000000005ed0653b4240dac80000000017445533d2319bb <|
  consChunk 288 0x800000000040463c23412bec8000000005cb28ce172f137a80000000008f020dd65d076c <|
  consChunk 288 0x800000000000000020b5dae780000000001c66510dcbb7c98000000002cc7c4c73e8a80e <|
  0x800000000007834db83aec2680000000000782b869d6c3098000000000000000027bbda1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7772` pass. -/
theorem node7772_first : firstCheck 7772 node7772 = true := by
  cega

/-- The fields `13` to `24` of the node `7772` pass. -/
theorem node7772_second : fieldsCheck 13 12 7772 node7772 = true := by
  cega

/-- The stored value of the node `7773`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7773 : ℕ :=
  consChunk 288 0x7ffffffffffffffc86a9ceda7ffffffffffffff4cbbbddb58000000000000013e27eb991 <|
  consChunk 288 0x800000000000002378ef0bef7fffffffffffffe360de07157ffffffffffffff1608480f3 <|
  consChunk 288 0x7fffffffffffffe9a3a78742800000000000000b575598627fffffffffffffe0b19b42a4 <|
  consChunk 288 0x80000000000000008574827b7ffffffffffffffbc5a11f94800000000000000b8ce7eb7e <|
  consChunk 288 0x7ffffffffffffffd1786af857ffffffffffffff8347eeef2800000000000000194a185b5 <|
  consChunk 288 0x7ffffffffffffffd734bfcd48000000000000005e6dd5a77800000000000000229f93fcc <|
  consChunk 288 0x8000000000000000786d2fc3800000000000000707bfab627ffffffffffffffbb0b7c700 <|
  consChunk 288 0x7ffffffffffffffc8239895d8000000000000001a1e0a7c87ffffffffffffff8c6350d0c <|
  consChunk 288 0x80000003db5e1e0c716d7b5480000003bb660025817f1a347ffffffffffffffec0800c78 <|
  consChunk 288 0x8000000160c6c9f8064b1bcd80000002134dabfcefd350c98000000336851e7c85c375b0 <|
  consChunk 288 0x800000000e0965bcc8e4e0a18000000080d4f9c9c01d0f0d80000000e8e31c6c7eaaea3d <|
  consChunk 288 0x800000001566d187b376f786800000002a410eab15f92e0c800000004d6f314891d08ad0 <|
  consChunk 288 0x8000000004807d8854704132800000000c4a2edaeded006c8000000006c84f1a3f76f85d <|
  consChunk 288 0x800000000a4ac850f247c3d380000000004feffe567d3a78800000000ac8197c0ecae7b0 <|
  consChunk 288 0x8000000004ccbf8ad8a4b2a88000000005e4a3b34aa2bc6e800000000171d7cab6b99bf1 <|
  consChunk 288 0x800000000041237e356f03f18000000005cd601b33c7502380000000008f4c99e0cfcbda <|
  consChunk 288 0x800000000000000020a57e1a80000000001d21926ead03ce8000000002d155643b879283 <|
  0x8000000000077a94f76baafb80000000000779ff541b83198000000000000000027a5f60

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7773` pass. -/
theorem node7773_first : firstCheck 7773 node7773 = true := by
  cega

/-- The fields `13` to `24` of the node `7773` pass. -/
theorem node7773_second : fieldsCheck 13 12 7773 node7773 = true := by
  cega

/-- The stored value of the node `7774`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7774 : ℕ :=
  consChunk 288 0x7ffffffffffffff947edd5777ffffffffffffff170d7813c8000000000000017115fc142 <|
  consChunk 288 0x8000000000000021b8ece8267fffffffffffffe5a5b327a07ffffffffffffff4206a4434 <|
  consChunk 288 0x7fffffffffffffea5f8beadb800000000000000af8c701d37fffffffffffffe1d5ccfdce <|
  consChunk 288 0x80000000000000004c0a1cda7ffffffffffffffc2a34a744800000000000000b117e59fe <|
  consChunk 288 0x7ffffffffffffffd8a94a5447ffffffffffffff87f02bbc18000000000000001286dff79 <|
  consChunk 288 0x7ffffffffffffffdaed4338480000000000000057aa5d433800000000000000230cae6aa <|
  consChunk 288 0x80000000000000008544de668000000000000006bc68d4527ffffffffffffffbe71a7a86 <|
  consChunk 288 0x7ffffffffffffffc89dd455a8000000000000001b1b1762d7ffffffffffffff8f4137edf <|
  consChunk 288 0x80000003d41ff527d537ee7f80000003b3f01730bd1cd6167ffffffffffffffeace8c2aa <|
  consChunk 288 0x800000015f55e08f604fdcd48000000210704ac5a6305f31800000033128b043b9b237f3 <|
  consChunk 288 0x800000000e05f14b1b69ee248000000080a62cd63873f4f680000000e843198e0b9932aa <|
  consChunk 288 0x800000001556017451b2fa70800000002a30c719506b2061800000004d5cb799fc1a23d7 <|
  consChunk 288 0x80000000047589a8f1669d9a800000000c3960e58130451f8000000006c1e4f9a7bd8027 <|
  consChunk 288 0x800000000a3595b2dfc0a95d80000000004ecdf9b599cc40800000000ab3c7e25ebf256c <|
  consChunk 288 0x8000000004c77791fb2d4dc28000000005dc06a72398122080000000016f5eefe77c7f4d <|
  consChunk 288 0x800000000041fcc2b3f86ad78000000005cf3dd28065cd3080000000008f8dd802e0ac5e <|
  consChunk 288 0x80000000000000002095005d80000000001de107b5aa77d08000000002d6281762777b6c <|
  0x80000000000771cfe20d9b4b8000000000077139ea68fceb80000000000000000278fb19

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7774` pass. -/
theorem node7774_first : firstCheck 7774 node7774 = true := by
  cega

/-- The fields `13` to `24` of the node `7774` pass. -/
theorem node7774_second : fieldsCheck 13 12 7774 node7774 = true := by
  cega

/-- The stored value of the node `7775`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7775 : ℕ :=
  consChunk 288 0x7ffffffffffffff60dbbf4247fffffffffffffee1bfea258800000000000001a399754ac <|
  consChunk 288 0x800000000000001ff73535807fffffffffffffe7eac30a137ffffffffffffff6de5c2fb6 <|
  consChunk 288 0x7fffffffffffffeb1ca0830e800000000000000a9984b5057fffffffffffffe2fbfdffcc <|
  consChunk 288 0x80000000000000001389a6047ffffffffffffffc8db485e2800000000000000a963de855 <|
  consChunk 288 0x7ffffffffffffffdfcd0e04c7ffffffffffffff8c991eb818000000000000000bd8cac7f <|
  consChunk 288 0x7ffffffffffffffdeac815b880000000000000050e709e328000000000000002378a60ff <|
  consChunk 288 0x8000000000000000918b43e980000000000000066fbb11ed7ffffffffffffffc1d9827b1 <|
  consChunk 288 0x7ffffffffffffffc9233ac9d8000000000000001c0e1957a7ffffffffffffff92375b211 <|
  consChunk 288 0x80000003ccdb70a17b01892380000003ac7654906492553e7ffffffffffffffe9978e1fd <|
  consChunk 288 0x800000015ddea2e5fb84227c800000020d8b59bf42069e79800000032bc404a34fe104e5 <|
  consChunk 288 0x800000000e024380bfa97b78800000008075165e79bb958680000000e79e7ce46961358c <|
  consChunk 288 0x8000000015454c7746c9aaac800000002a2070ec75930647800000004d4973bbf8b41219 <|
  consChunk 288 0x80000000046a979395fbf270800000000c28b0c7fdcf21518000000006bb8838b9633e2b <|
  consChunk 288 0x800000000a20327488eca0f680000000004db0946d1907cb800000000a9f7c39ae880d23 <|
  consChunk 288 0x8000000004c1de973bd928f68000000005d32f9648f9972f80000000016cdb841650c387 <|
  consChunk 288 0x800000000042d13f0b42a2f68000000005d0bea122e6387480000000008fc58767a895df <|
  consChunk 288 0x800000000000000020845fa980000000001ea42babb5bee88000000002daf1d0e7036189 <|
  0x80000000000768fe9aa42c2b80000000000768684f4a38758000000000000000027790de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7775` pass. -/
theorem node7775_first : firstCheck 7775 node7775 = true := by
  cega

/-- The fields `13` to `24` of the node `7775` pass. -/
theorem node7775_second : fieldsCheck 13 12 7775 node7775 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0943
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7640` to `7647` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7640` to `7647`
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

* `node7640` to `node7647`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7640_first`, `_second` to `node7647_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7640`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7640 : ℕ :=
  consChunk 288 0x80000000000000c526b137d880000000000000fa4710376e7ffffffffffffee3cd52a26d <|
  consChunk 288 0x800000000000005d8f92863f7fffffffffffff93ba0410847fffffffffffff76ce06859b <|
  consChunk 288 0x7fffffffffffffc84838b8ee8000000000000018752e892c7fffffffffffffb716cd983a <|
  consChunk 288 0x800000000000000d88424c147fffffffffffffe55d8f64bb8000000000000024dc34bcf7 <|
  consChunk 288 0x7fffffffffffffe843f29bbd7fffffffffffffee2dec577380000000000000185336cf9f <|
  consChunk 288 0x7ffffffffffffff54089434680000000000000142f4b9b947ffffffffffffffdb6ae4b9a <|
  consChunk 288 0x7ffffffffffffffafdc8cd6c800000000000000c6a4291647ffffffffffffff77345965f <|
  consChunk 288 0x7ffffffffffffff7b7e54fc57ffffffffffffffafd0bd8297ffffffffffffff5a22860e4 <|
  consChunk 288 0x80000006069ef3a0d407123780000006578aa9aeb9f2737280000000000000039da79471 <|
  consChunk 288 0x80000001570213db19a36fef8000000265dc68d689a02b2f800000046832fa840e2f3807 <|
  consChunk 288 0x800000000c86d0a02cdf3b3a8000000070c6b4ac1cb9d0ff80000000caa6ab8bba12295b <|
  consChunk 288 0x800000001b67d2ac84c9ad42800000003261080af0cd5f1f800000004ef02ef9ebaa7d2a <|
  consChunk 288 0x800000000881b87f4f892eb5800000000e513b9b6047ece380000000083900a622e3bdae <|
  consChunk 288 0x800000000a25fc8f66aaa4ce8000000000d8eeda93725c4a800000000bdd0fadd8f5f9b0 <|
  consChunk 288 0x8000000003d2fb457f8f4bc18000000003a4e7319226db7980000000014d7af71cacd41c <|
  consChunk 288 0x800000000013cc1f12e26171800000000402c108ac54897b80000000001a7e28f2603f84 <|
  consChunk 288 0x8000000000000000415db26980000000000c4359003547928000000002bc9c1a0f029c40 <|
  0x80000000000a4a1282f253b480000000000a498ac2b40c858000000000000000033a18b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7640` pass. -/
theorem node7640_first : firstCheck 7640 node7640 = true := by
  cega

/-- The fields `13` to `24` of the node `7640` pass. -/
theorem node7640_second : fieldsCheck 13 12 7640 node7640 = true := by
  cega

/-- The stored value of the node `7641`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7641 : ℕ :=
  consChunk 288 0x80000000000000c8c0c74c8980000000000000fd7e776b2b7ffffffffffffee1a16b80b7 <|
  consChunk 288 0x800000000000005f24da1e4b7fffffffffffff9158018dc17fffffffffffff739a90eb37 <|
  consChunk 288 0x7fffffffffffffc737b510f48000000000000018de73da0c7fffffffffffffb5ff90d5de <|
  consChunk 288 0x800000000000000ddc59ac187fffffffffffffe4a9a72e248000000000000025dd6ad288 <|
  consChunk 288 0x7fffffffffffffe8007c4a847fffffffffffffedc7b597438000000000000018acfe602c <|
  consChunk 288 0x7ffffffffffffff51e89b38e800000000000001486f7517b7ffffffffffffffde524aed7 <|
  consChunk 288 0x7ffffffffffffffb1f5296d8800000000000000cc52f93087ffffffffffffff73e0a9d98 <|
  consChunk 288 0x7ffffffffffffff78c6904627ffffffffffffffb123e08ee7ffffffffffffff552844759 <|
  consChunk 288 0x8000000606544d5fd92862358000000655f1bc08535a8ce18000000000000003adaf6bb2 <|
  consChunk 288 0x800000015837596942b05cc380000002675199ff873bf30280000004694280dbc1c81599 <|
  consChunk 288 0x800000000c8b781d140ee3498000000071013c817a4b122d80000000cb59bc2b0e137345 <|
  consChunk 288 0x800000001b79175eaf4b8f78800000003266b5d0dacbc04c800000004ef58912e089d540 <|
  consChunk 288 0x800000000880e87581ebfed0800000000e630271ed8e2826800000000841fec363878372 <|
  consChunk 288 0x800000000a3156d02cf10de88000000000d9b37dc80f63ca800000000be8e9928adefa8c <|
  consChunk 288 0x8000000003d186eff571e1298000000003ad60a8853348a180000000014c656501b7244c <|
  consChunk 288 0x800000000014045f9d2bd232800000000400d8ba434daef580000000001a51601aabf434 <|
  consChunk 288 0x8000000000000000408b132b80000000000bf9743275e0188000000002bc25b6a0bfe774 <|
  0x80000000000a492ba8e7a44a80000000000a48a4dd26d4d98000000000000000033a33df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7641` pass. -/
theorem node7641_first : firstCheck 7641 node7641 = true := by
  cega

/-- The fields `13` to `24` of the node `7641` pass. -/
theorem node7641_second : fieldsCheck 13 12 7641 node7641 = true := by
  cega

/-- The stored value of the node `7642`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7642 : ℕ :=
  consChunk 288 0x80000000000000cc39cd99bb80000000000001009139b6dd7ffffffffffffedf97218e11 <|
  consChunk 288 0x8000000000000060af6a98fe7fffffffffffff8f0533d5a47fffffffffffff707e9c7d7c <|
  consChunk 288 0x7fffffffffffffc63181863180000000000000194409a67f7fffffffffffffb4f1e5f9b5 <|
  consChunk 288 0x800000000000000e2efcbd777fffffffffffffe3f9e795438000000000000026d692b365 <|
  consChunk 288 0x7fffffffffffffe7bf552f537fffffffffffffed6456207780000000000000190539cc59 <|
  consChunk 288 0x7ffffffffffffff4ff7b1f0d8000000000000014db7d31137ffffffffffffffe1339edf0 <|
  consChunk 288 0x7ffffffffffffffb403fb197800000000000000d1c4b334a7ffffffffffffff709de9e7d <|
  consChunk 288 0x7ffffffffffffff7616cd6157ffffffffffffffb28c50b8f7ffffffffffffff50500cedd <|
  consChunk 288 0x8000000605f9629c20dcdb7d8000000654492fdb8f583df38000000000000003bb423340 <|
  consChunk 288 0x80000001596a04ee3c5aadeb8000000268c068a1168493b6800000046a45a5783a0170be <|
  consChunk 288 0x800000000c901c6937bc91b880000000713bb089dacd0f8080000000cc0c2a816c534189 <|
  consChunk 288 0x800000001b89b0ef05e07a2280000000326b7dd171925323800000004efa7a854cc52880 <|
  consChunk 288 0x80000000087ff22c1e9fcb2c800000000e74af98ac32640b80000000084ad18c2f5c1aa3 <|
  consChunk 288 0x800000000a3cba44f3bdcfb68000000000da675083487b77800000000bf4d0e1673e40a6 <|
  consChunk 288 0x8000000003d026987f491d128000000003b5ecc6c846bca080000000014b5febb8cbf598 <|
  consChunk 288 0x80000000001437d375281fbf8000000003fee083f10d148e80000000001a269c6032dc87 <|
  consChunk 288 0x80000000000000003fbd42d180000000000bbbe2178207238000000002bb88815fbbcd33 <|
  0x80000000000a482f2ea63aa780000000000a47a9507056438000000000000000033a4122

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7642` pass. -/
theorem node7642_first : firstCheck 7642 node7642 = true := by
  cega

/-- The fields `13` to `24` of the node `7642` pass. -/
theorem node7642_second : fieldsCheck 13 12 7642 node7642 = true := by
  cega

/-- The stored value of the node `7643`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7643 : ℕ :=
  consChunk 288 0x80000000000000cf91bff80a80000000000001037f6de0b57ffffffffffffeddae553110 <|
  consChunk 288 0x80000000000000622f2724bf7fffffffffffff8cc1c693c97fffffffffffff6d7a4af54c <|
  consChunk 288 0x7fffffffffffffc535a4eb108000000000000019a5ee85027fffffffffffffb3edd3db2f <|
  consChunk 288 0x800000000000000e80143beb7fffffffffffffe34e760a548000000000000027c78fa98b <|
  consChunk 288 0x7fffffffffffffe7807aa0f27fffffffffffffed03cdd41580000000000000195bd3b44c <|
  consChunk 288 0x7ffffffffffffff4e350cc3880000000000000152ce2f2ba7ffffffffffffffe40e659c2 <|
  consChunk 288 0x7ffffffffffffffb607c747b800000000000000d6f8d12a77ffffffffffffff6d6c27f98 <|
  consChunk 288 0x7ffffffffffffff7370287417ffffffffffffffb407eb9ce7ffffffffffffff4b9b51bd1 <|
  consChunk 288 0x80000006058e1b59e9b6e17e800000065290f7acc15bbf288000000000000003c6724773 <|
  consChunk 288 0x800000015a9a066b9d95d7e5800000026a28bc01a652473e800000046b3c498fde5bc46c <|
  consChunk 288 0x800000000c94bd87d2b29ee18000000071760fc9f59cea0f80000000ccbdefc9242e2fdf <|
  consChunk 288 0x800000001b999cdf4609e5f980000000326f6175193240a0800000004eff055d2f18d530 <|
  consChunk 288 0x80000000087ed5995a850c21800000000e86404635735f058000000008537781c1c5684d <|
  consChunk 288 0x800000000a482645139cfccf8000000000db0a4d65100f62800000000c00c4accfe0847f <|
  consChunk 288 0x8000000003cedb99a9026f948000000003be8b078f65f39b80000000014a6a26a55afe77 <|
  consChunk 288 0x80000000001465f9cb1fa94f8000000003fcda7a2bef1a08800000000019fe5318db0002 <|
  consChunk 288 0x80000000000000003ef4295980000000000b8a1f99bd27ca8000000002bac3b6a176ac44 <|
  0x80000000000a471d2687d5b980000000000a46982f049aa08000000000000000033a40a4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7643` pass. -/
theorem node7643_first : firstCheck 7643 node7643 = true := by
  cega

/-- The fields `13` to `24` of the node `7643` pass. -/
theorem node7643_second : fieldsCheck 13 12 7643 node7643 = true := by
  cega

/-- The stored value of the node `7644`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7644 : ℕ :=
  consChunk 288 0x80000000000000d2c8d730128000000000000106496b26fe7ffffffffffffedbe6a92903 <|
  consChunk 288 0x8000000000000063a41a68757fffffffffffff8a8db88c287fffffffffffff6a8d8a3fb3 <|
  consChunk 288 0x7fffffffffffffc44408865b800000000000001a042c80ad7fffffffffffffb2f34087c1 <|
  consChunk 288 0x800000000000000ecf93fdd37fffffffffffffe2a764ecb88000000000000028b05e1c46 <|
  consChunk 288 0x7fffffffffffffe743dd3ef07fffffffffffffeca6188ab08000000000000019b0c5692b <|
  consChunk 288 0x7ffffffffffffff4c9f5ce6f80000000000000157b385adf7ffffffffffffffe6e20068d <|
  consChunk 288 0x7ffffffffffffffb7ff7a906800000000000000dbef7a8887ffffffffffffff6a4b316cb <|
  consChunk 288 0x7ffffffffffffff70d3641ad7ffffffffffffffb594b43f67ffffffffffffff470af6133 <|
  consChunk 288 0x80000006051287b23af7a2548000000650c92a8ba7cd68a18000000000000003cf515f0e <|
  consChunk 288 0x800000015bc75cfb679cf339800000026b8a92d50ffa09a4800000046c2671c7ced5bd88 <|
  consChunk 288 0x800000000c995c3a2afa6cd08000000071b05f6e6fdc90d980000000cd6f0f1340b1e1fa <|
  consChunk 288 0x800000001ba8db0bafe419f5800000003272661a4c6cd618800000004f0330bf6d03cfbc <|
  consChunk 288 0x80000000087d92d54fc41690800000000e97b2d401904d4180000000085befdf10e117a6 <|
  consChunk 288 0x800000000a539aa0f458cdd88000000000db9c60186b3dc3800000000c0cc4c192783bd9 <|
  consChunk 288 0x8000000003cda7916fa2d1168000000003c73afd4f1521ac80000000014983cbaa840ffd <|
  consChunk 288 0x8000000000148e62ce887ca28000000003fac9160b2d6fe6800000000019d8fd508481a8 <|
  consChunk 288 0x80000000000000003e2faf2c80000000000b6399602bd2a18000000002b9d6e0b09c6a75 <|
  0x80000000000a45f5a7360ac580000000000a45718fa73bef8000000000000000033a3286

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7644` pass. -/
theorem node7644_first : firstCheck 7644 node7644 = true := by
  cega

/-- The fields `13` to `24` of the node `7644` pass. -/
theorem node7644_second : fieldsCheck 13 12 7644 node7644 = true := by
  cega

/-- The stored value of the node `7645`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7645 : ℕ :=
  consChunk 288 0x80000000000000d5df8a15828000000000000108efca26a57ffffffffffffeda3f81d788 <|
  consChunk 288 0x80000000000000650e77f5457fffffffffffff8868da43027fffffffffffff67b81345ae <|
  consChunk 288 0x7fffffffffffffc35c769d06800000000000001a5ed99cba7fffffffffffffb201efd673 <|
  consChunk 288 0x800000000000000f1d7bc7767fffffffffffffe204b2542f80000000000000299114f876 <|
  consChunk 288 0x7fffffffffffffe7096013237fffffffffffffec4b2e7f47800000000000001a041801e5 <|
  consChunk 288 0x7ffffffffffffff4b34c3a608000000000000015c6977b4d7ffffffffffffffe9ada2692 <|
  consChunk 288 0x7ffffffffffffffb9ea33459800000000000000e0a98d1857ffffffffffffff673a985ba <|
  consChunk 288 0x7ffffffffffffff6e40e9e917ffffffffffffffb730ddcc47ffffffffffffff429f4bb22 <|
  consChunk 288 0x800000060486d9f34c8f136a800000064ef1fec3e7784d328000000000000003d5effc84 <|
  consChunk 288 0x800000015cf21436f8fb6faa800000026ce5ffb38714874d800000046d0441208841a362 <|
  consChunk 288 0x800000000c9df9d7ff258f918000000071eaa96f339f9f4c80000000ce1f93433b82eb63 <|
  consChunk 288 0x800000001bb76d60ce0f19c88000000032749481327d5e67800000004f0707f171808170 <|
  consChunk 288 0x80000000087c2a18c3639df8800000000ea9068ed944f6f98000000008643a7f0147206d <|
  consChunk 288 0x800000000a5f178410f3906a8000000000dc1d6a3e0fecba800000000c18d17518b42936 <|
  consChunk 288 0x8000000003cc8c4777e5f02f8000000003cffc510e3b561c800000000148ac9a4204d049 <|
  consChunk 288 0x800000000014b0b1957a42d58000000003f8af270f6cdcbb800000000019b71874488413 <|
  consChunk 288 0x80000000000000003d6fbd1e80000000000b47adfcdb17568000000002b8c1d5e29d0d85 <|
  0x80000000000a44b8c69636bf80000000000a4435885756a08000000000000000033a16ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7645` pass. -/
theorem node7645_first : firstCheck 7645 node7645 = true := by
  cega

/-- The fields `13` to `24` of the node `7645` pass. -/
theorem node7645_second : fieldsCheck 13 12 7645 node7645 = true := by
  cega

/-- The stored value of the node `7646`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7646 : ℕ :=
  consChunk 288 0x80000000000000d8d681221f800000000000010b735776fc7ffffffffffffed8b812380c <|
  consChunk 288 0x80000000000000666e94a59b7fffffffffffff8652d6c55a7fffffffffffff64f974393b <|
  consChunk 288 0x7fffffffffffffc27e9fbd14800000000000001ab615b40f7fffffffffffffb119899638 <|
  consChunk 288 0x800000000000000f69d571bf7fffffffffffffe1664b421f800000000000002a69e16c20 <|
  consChunk 288 0x7fffffffffffffe6d0dae5d47fffffffffffffebf3056f49800000000000001a55e1cb8f <|
  consChunk 288 0x7ffffffffffffff49f2e4bd680000000000000160f22ac2a7ffffffffffffffec705217d <|
  consChunk 288 0x7ffffffffffffffbbc743fdc800000000000000e5288237e7ffffffffffffff6439c6ae2 <|
  consChunk 288 0x7ffffffffffffff6bb8e02f17ffffffffffffffb8dacc6e07ffffffffffffff3e582db0f <|
  consChunk 288 0x8000000603eb595ddfd5dc70800000064d0bbdccfb0533c48000000000000003da5d60b6 <|
  consChunk 288 0x800000015e1a3edd817ce112800000026e3b213996409942800000046dd5ed4e1cf9fb01 <|
  consChunk 288 0x800000000ca2980699494412800000007224fa2274ca5f2b80000000cecf8b4e795231ed <|
  consChunk 288 0x800000001bc557230bbb8eb0800000003275f77d7a718d12800000004f0a987646b97947 <|
  consChunk 288 0x80000000087a9bb5b6a582a5800000000eba3b4fc790401280000000086c57a03a7a5698 <|
  consChunk 288 0x800000000a6a9d41d5cdb1338000000000dc8d4c4a2f4d51800000000c24eb53ff632170 <|
  consChunk 288 0x8000000003cb8b8415039ae08000000003d8cebbc06cbaa3800000000147e44866f02736 <|
  consChunk 288 0x800000000014cc9ce4cdd3c88000000003f68fb3aa285da6800000000019992627069312 <|
  consChunk 288 0x80000000000000003cb43c6a80000000000b35b0ec708ae28000000002b784ac3ebd2725 <|
  0x80000000000a43669c454fa480000000000a42e430cb5b8580000000000000000339edf7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7646` pass. -/
theorem node7646_first : firstCheck 7646 node7646 = true := by
  cega

/-- The fields `13` to `24` of the node `7646` pass. -/
theorem node7646_second : fieldsCheck 13 12 7646 node7646 = true := by
  cega

/-- The stored value of the node `7647`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7647 : ℕ :=
  consChunk 288 0x80000000000000dbae7f3c4c800000000000010dd4fadd737ffffffffffffed74f73bab9 <|
  consChunk 288 0x8000000000000067c4d78e027fffffffffffff844b44ad797fffffffffffff6251242f57 <|
  consChunk 288 0x7fffffffffffffc1aa25a7e7800000000000001b0a0629487fffffffffffffb039a6036d <|
  consChunk 288 0x800000000000000fb4b0cb2d7fffffffffffffe0cc128aa6800000000000002b3afddf59 <|
  consChunk 288 0x7fffffffffffffe69a1f455c7fffffffffffffeb9d923288800000000000001aa640a2b4 <|
  consChunk 288 0x7ffffffffffffff48d71413780000000000000165500aac47ffffffffffffffef28f657d <|
  consChunk 288 0x7ffffffffffffffbd962d85c800000000000000e96e361287ffffffffffffff61481a491 <|
  consChunk 288 0x7ffffffffffffff693b501047ffffffffffffffba910c3717ffffffffffffff3a3532770 <|
  consChunk 288 0x800000060340505fa49759b2800000064b16b4177404e7238000000000000003dca7ff2f <|
  consChunk 288 0x800000015f3fefe0559bb158800000026f8a178401dbdd5a800000046e9baf022e6d52b9 <|
  consChunk 288 0x800000000ca7385e8690a30f80000000725f5d473585f2e380000000cf7f058ebdeddd73 <|
  consChunk 288 0x800000001bd29befa60d2b358000000032769a37a39f5cae800000004f0defabe231a67a <|
  consChunk 288 0x800000000878e80b3e307c28800000000ecb50f2efcf81b480000000087447936285d3c5 <|
  consChunk 288 0x800000000a762c186dfd8f6d8000000000dcebf0559642a7800000000c3112c22307bedc <|
  consChunk 288 0x8000000003caa6e1a6133cff8000000003e1b1fb09d69d268000000001472a7210d9237e <|
  consChunk 288 0x800000000014e1eeac7d7e1c8000000003f46dcf2c38fa248000000000197fab34745ca2 <|
  consChunk 288 0x80000000000000003bfd16ae80000000000b2cede47beb178000000002b61fa594353cbe <|
  0x80000000000a41ff42bd2e6880000000000a417da3965a7d80000000000000000339b7ca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7647` pass. -/
theorem node7647_first : firstCheck 7647 node7647 = true := by
  cega

/-- The fields `13` to `24` of the node `7647` pass. -/
theorem node7647_second : fieldsCheck 13 12 7647 node7647 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

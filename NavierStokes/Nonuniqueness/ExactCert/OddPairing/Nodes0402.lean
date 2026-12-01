/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0390
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3216` to `3223` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3216` to `3223`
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

* `node3216` to `node3223`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3216_first`, `_second` to `node3223_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3216`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3216 : ℕ :=
  consChunk 288 0x8000000000008583543c409a80000000000093607e5005a47fffffffffffab115e65d587 <|
  consChunk 288 0x8000000000003ff93255098c7fffffffffffc44eafab6bb77fffffffffffb2406e0f1c0c <|
  consChunk 288 0x7fffffffffffdc58abd3572f800000000000100e7355222e7fffffffffffe15ea2763157 <|
  consChunk 288 0x8000000000000dba32e4e3c57ffffffffffff550c9161d9d8000000000001b84d351c15d <|
  consChunk 288 0x7ffffffffffff603d206a2467ffffffffffff48c71d0727c80000000000011f04c4d317b <|
  consChunk 288 0x7ffffffffffffc103e58054f80000000000008d282d30475800000000000007fe58e5fb9 <|
  consChunk 288 0x80000000000000c3e7bcdf0e8000000000000a31e616b15c7ffffffffffff59ce0ae5223 <|
  consChunk 288 0x7ffffffffffff6437c725c947ffffffffffffd2a6cd8f4d57ffffffffffffc7f04250f38 <|
  consChunk 288 0x800000091b07bfd67e4e943a8000000492c462449e0224eb80000000000001efa3ef7830 <|
  consChunk 288 0x8000000136ff357380c7d7c480000001a81f3d28f99378338000000484d20c0f28d7ff97 <|
  consChunk 288 0x8000000013e003052fd350fa8000000055ee3b8ec8b420f280000000fa8063861446d47b <|
  consChunk 288 0x800000000fc47f6f245a39fd8000000033a2d6b4d307c0d98000000055cdf0f03ca306e2 <|
  consChunk 288 0x8000000008081de3cae107cb800000001514fb1f5a324b858000000008462d59c83d3560 <|
  consChunk 288 0x8000000008ee2315a764ed3380000000001e5fac5d05a344800000000829393ffed80988 <|
  consChunk 288 0x80000000059b7f068aca58f5800000000522b1b3d071b69b80000000010cd01dc927d2a0 <|
  consChunk 288 0x80000000009a03de85b2be398000000002a80d66963d82ba8000000000222c90d35f8f46 <|
  consChunk 288 0x80000000000004bdd307c65a8000000000278acd34235fc08000000004424f3a70f9af16 <|
  0x800000000018d0e0a0aeec24800000000018d7f4b4e867eb8000000000000001c05bfa74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3216` pass. -/
theorem node3216_first : firstCheck 3216 node3216 = true := by
  cega

/-- The fields `13` to `24` of the node `3216` pass. -/
theorem node3216_second : fieldsCheck 13 12 3216 node3216 = true := by
  cega

/-- The stored value of the node `3217`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3217 : ℕ :=
  consChunk 288 0x8000000000007b4270d2306a80000000000085b6642cfccc7fffffffffffb2a0475ad349 <|
  consChunk 288 0x8000000000003b43f2f76bbe7fffffffffffc99f7a02a6e37fffffffffffb8727fde98f7 <|
  consChunk 288 0x7fffffffffffdf3b9a7d24cc8000000000000ea316f77e0f7fffffffffffe41b00248006 <|
  consChunk 288 0x8000000000000cacdf0881da7ffffffffffff682c2be8b718000000000001985747e7c43 <|
  consChunk 288 0x7ffffffffffff6c0fddd06107ffffffffffff56ce9efb8a2800000000000109c2b87a6da <|
  consChunk 288 0x7ffffffffffffc7b3988f46780000000000007e1ff698016800000000000006b721157d3 <|
  consChunk 288 0x80000000000000db838002548000000000000989836ce4467ffffffffffff6420993595c <|
  consChunk 288 0x7ffffffffffff6f2e392f6667ffffffffffffd5a7969296a7ffffffffffffcf602e6b2d1 <|
  consChunk 288 0x80000008ab46dffaa789e93e800000046c312b17cc6c26ad80000000000001f1d113363b <|
  consChunk 288 0x8000000126c313ab3c05da488000000193f70090159865ee800000044e3169ad14d851a1 <|
  consChunk 288 0x8000000012c85f95277fdcc080000000519ba386e2f4be6c80000000ef673230460d3912 <|
  consChunk 288 0x800000000edbd6886b58f3fb80000000319d3ba0e5935133800000005160bafef1d32c7b <|
  consChunk 288 0x8000000007a3d75a2d6b04e880000000142a42f8ac62a1da8000000007c48e6091d345b8 <|
  consChunk 288 0x80000000086fac3b63a3454480000000001d366b717c8b4d8000000007da4fb00eceea8f <|
  consChunk 288 0x8000000005616201801d02ca8000000004f17fc9d6a8a9958000000000f754fd75b0e9b6 <|
  consChunk 288 0x800000000096556f9d2d7bea80000000028302934738153c800000000022666f8b15edb4 <|
  consChunk 288 0x800000000000049e8b32d3c08000000000294cedf86929fd80000000040eddc67febdb1c <|
  0x80000000001821ddd1fe0fb88000000000182600654373628000000000000001b92a6b5c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3217` pass. -/
theorem node3217_first : firstCheck 3217 node3217 = true := by
  cega

/-- The fields `13` to `24` of the node `3217` pass. -/
theorem node3217_second : fieldsCheck 13 12 3217 node3217 = true := by
  cega

/-- The stored value of the node `3218`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3218 : ℕ :=
  consChunk 288 0x80000000000071a68ed2397b800000000000790b3521b1477fffffffffffb99b2db7641b <|
  consChunk 288 0x80000000000036d7ae9a6d557fffffffffffce9023edc1747fffffffffffbe3dd76fd714 <|
  consChunk 288 0x7fffffffffffe1edf4c893348000000000000d50f30974397fffffffffffe6a5c9008fd7 <|
  consChunk 288 0x8000000000000bb0b257bf307ffffffffffff79bf418ea8b80000000000017a4b0326636 <|
  consChunk 288 0x7ffffffffffff7716d462e077ffffffffffff63f010236458000000000000f5bbe4927b1 <|
  consChunk 288 0x7ffffffffffffcddff815e1e80000000000007034635b44c8000000000000058507b83c9 <|
  consChunk 288 0x80000000000000efefe5624280000000000008e9b69bbdc47ffffffffffff6ddd4fe7dfa <|
  consChunk 288 0x7ffffffffffff798c3f74aad7ffffffffffffd89244331d97ffffffffffffd62a0c7f45a <|
  consChunk 288 0x80000008422c48442ad0b29280000004481274d20ec3626c80000000000001f34a24d4a9 <|
  consChunk 288 0x800000011779af9a7c23bc148000000180de7169f99da6aa800000041a5330886690859a <|
  consChunk 288 0x8000000011c0a3ed456cf34f800000004d8aa6c073b58fd180000000e4d485be3b56358a <|
  consChunk 288 0x800000000e0364a26bd007d7800000002faf3da7c07ca312800000004d3062df6fc0735c <|
  consChunk 288 0x800000000744df61ebd402a18000000013492177f4870d3080000000074a288a05aa8c01 <|
  consChunk 288 0x8000000007f9137c48c1343080000000001c25e71d0302ad80000000078fd5479d4bdfe6 <|
  consChunk 288 0x800000000529042c8bcadf5e8000000004c28ea0f74500b78000000000e38fba803c3cd3 <|
  consChunk 288 0x8000000000928f4b6aee7326800000000260c208f434a2aa800000000022d9f63048d106 <|
  consChunk 288 0x800000000000047ff707c27880000000002b1b77a912c55a8000000003dda25aab848398 <|
  0x80000000001776bb8fb29e0b80000000001778064b4e5da78000000000000001b22ca0cb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3218` pass. -/
theorem node3218_first : firstCheck 3218 node3218 = true := by
  cega

/-- The fields `13` to `24` of the node `3218` pass. -/
theorem node3218_second : fieldsCheck 13 12 3218 node3218 = true := by
  cega

/-- The stored value of the node `3219`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3219 : ℕ :=
  consChunk 288 0x80000000000068a75def064a8000000000006d50ef15f6057fffffffffffc00ab1a3f623 <|
  consChunk 288 0x80000000000032b0d685ff357fffffffffffd325dc14b6037fffffffffffc3a7cc233e45 <|
  consChunk 288 0x7fffffffffffe4722857740d8000000000000c16b6aef7d27fffffffffffe901cbe39edf <|
  consChunk 288 0x8000000000000ac4df3dea667ffffffffffff89de0cd1b7880000000000015e0f9f03a72 <|
  consChunk 288 0x7ffffffffffff815ea2b65767ffffffffffff70371d72d658000000000000e2e2d40d447 <|
  consChunk 288 0x7ffffffffffffd38f7d6ea85800000000000063559f3594d80000000000000467e42cfc7 <|
  consChunk 288 0x80000000000001015766323f8000000000000852300d68ad7ffffffffffff770b6ec8777 <|
  consChunk 288 0x7ffffffffffff835739d3c4f7ffffffffffffdb663b0f2b37ffffffffffffdc5937857fb <|
  consChunk 288 0x80000007df6305ee0b64001c8000000426465c02a5bed25a80000000000001f4042d188b <|
  consChunk 288 0x800000010917477e5420272e800000016ec95ac3f028f00180000003e91921a75dda2e87 <|
  consChunk 288 0x8000000010c817630e72f97f8000000049b7dc38c3b2adf780000000dac300ad199f2c47 <|
  consChunk 288 0x800000000d3a2ed2069c4af0800000002dd7d83b7af5dadc80000000493a5b278bed0cac <|
  consChunk 288 0x8000000006eafa7822337a1d80000000127156491c238eac8000000006d6b57878edfadc <|
  consChunk 288 0x800000000789ef443cdd584d80000000001b2ef8cd53136a80000000074983f2413cc356 <|
  consChunk 288 0x8000000004f263048de31f6f800000000495c705d703fb1a8000000000d16a69edf3013e <|
  consChunk 288 0x80000000008eb4df47c43c6a8000000002411a267fc356428000000000238137befee087 <|
  consChunk 288 0x800000000000046213aa8b9980000000002cf58fbef15f808000000003ae922b48b6b23a <|
  0x800000000016cf75337fe9e6800000000016ce01379e07278000000000000001ab3701eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3219` pass. -/
theorem node3219_first : firstCheck 3219 node3219 = true := by
  cega

/-- The fields `13` to `24` of the node `3219` pass. -/
theorem node3219_second : fieldsCheck 13 12 3219 node3219 = true := by
  cega

/-- The stored value of the node `3220`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3220 : ℕ :=
  consChunk 288 0x800000000000603cd88ee187800000000000627a1b4cec9a7fffffffffffc5f716613b19 <|
  consChunk 288 0x8000000000002ecbfa028bf07fffffffffffd765a068a87e7fffffffffffc8b5843a10b7 <|
  consChunk 288 0x7fffffffffffe6ca8f4cfa8b8000000000000af31c1baf4c7fffffffffffeb31bbcbdcc7 <|
  consChunk 288 0x80000000000009e89c7f720a7ffffffffffff989fd89ae688000000000001438d38bed05 <|
  consChunk 288 0x7ffffffffffff8af34b63b0d7ffffffffffff7baf09a363b8000000000000d12a65d9163 <|
  consChunk 288 0x7ffffffffffffd8c8934dac5800000000000057745f8b8238000000000000035f8c21071 <|
  consChunk 288 0x800000000000010fe3ce2ab680000000000007c2a240622c7ffffffffffff7fb1f306c5b <|
  consChunk 288 0x7ffffffffffff8c94869627b7ffffffffffffde22e060da67ffffffffffffe1f88114c47 <|
  consChunk 288 0x8000000782992a5b174edcf88000000406ac6077d4f135a980000000000001f3f6c6929f <|
  consChunk 288 0x80000000fb907fbf4ce89806800000015dabecb4192d88c580000003ba65e63b72c4a798 <|
  consChunk 288 0x800000000fde062d314c832080000000461ffe33c1bf4a1880000000d12d6b2b9067e2cd <|
  consChunk 288 0x800000000c7f453edbe3ea03800000002c1610b61aac0f5780000000457c26916992ccc5 <|
  consChunk 288 0x800000000695eec2da817cc58000000011a2a1aaf6d9459b800000000669ef3586390f8b <|
  consChunk 288 0x800000000721d97fa165096080000000001a5261a65774e780000000070719b0ff4c4d9e <|
  consChunk 288 0x8000000004bd7c35c70945ad80000000046b126cece359c68000000000c0cf0fa169b5b4 <|
  consChunk 288 0x80000000008ac9bf505b4c33800000000223dc1ec7f545bc800000000024564c5bbfe3f9 <|
  consChunk 288 0x8000000000000444de49e79d80000000002eda2dad6025d6800000000381a18311d8a4f5 <|
  0x8000000000162c06cd623be180000000001627ecf7cf7de98000000000000001a4473d73

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3220` pass. -/
theorem node3220_first : firstCheck 3220 node3220 = true := by
  cega

/-- The fields `13` to `24` of the node `3220` pass. -/
theorem node3220_second : fieldsCheck 13 12 3220 node3220 = true := by
  cega

/-- The stored value of the node `3221`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3221 : ℕ :=
  consChunk 288 0x800000000000585f44df446d8000000000005879cdc888c37fffffffffffcb68428c54f6 <|
  consChunk 288 0x8000000000002b25c77ec97b7fffffffffffdb543d4ca9d77fffffffffffcd6bf3e3209c <|
  consChunk 288 0x7fffffffffffe8f96f3c1acf80000000000009e4e8fbbe297fffffffffffed382f1b5cfd <|
  consChunk 288 0x800000000000091b25ef20917ffffffffffffa61af6497ed80000000000012aacdece8f9 <|
  consChunk 288 0x7ffffffffffff93e0304521e7ffffffffffff8662ae46ab18000000000000c085d746aa4 <|
  consChunk 288 0x7ffffffffffffdd918b85d8b80000000000004c81e8dbefb8000000000000026bce65162 <|
  consChunk 288 0x800000000000011bbe6a3777800000000000073ac2075c5a7ffffffffffff87d79802b05 <|
  consChunk 288 0x7ffffffffffff95497e7c8717ffffffffffffe0c79fde9a77ffffffffffffe7122fbd3c9 <|
  consChunk 288 0x800000072b7fc5c8546b9fea80000003e92560038d5c375580000000000001f31bd82e19 <|
  consChunk 288 0x80000000eeda626f1a227dfe800000014d7abbd8b9309629800000038e1d105d8e0a8679 <|
  consChunk 288 0x800000000f01c182c40838288000000042bfe98a9861fec380000000c80eb34272296034 <|
  consChunk 288 0x800000000bd1c2f956c3e5ab800000002a68f61508e8ed648000000041f3583c32f5f9b2 <|
  consChunk 288 0x80000000064584193485ac988000000010dcc4657abfa5f4800000000603905c127e9c46 <|
  consChunk 288 0x8000000006c06fab8f77276a80000000001990c916aadcc58000000006c85867ffd9f938 <|
  consChunk 288 0x80000000048a4d847fd1e2c58000000004425af4928ce74d8000000000b1a7b7ce4b0339 <|
  consChunk 288 0x800000000086d1a085ade406800000000208dbe10ac17229800000000025535a042d686a <|
  consChunk 288 0x8000000000000428541dcc60800000000030c81aab19b429800000000356c3d5c22496d6 <|
  0x8000000000158c6a89f8e09280000000001585c2b438f86e80000000000000019d5e0e17

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3221` pass. -/
theorem node3221_first : firstCheck 3221 node3221 = true := by
  cega

/-- The fields `13` to `24` of the node `3221` pass. -/
theorem node3221_second : fieldsCheck 13 12 3221 node3221 = true := by
  cega

/-- The stored value of the node `3222`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3222 : ℕ :=
  consChunk 288 0x800000000000510735de85858000000000004f43a488d3087fffffffffffd065c05a4410 <|
  consChunk 288 0x80000000000027bb0dbb49137fffffffffffdef64cbe6c7a7fffffffffffd1cfdc49e241 <|
  consChunk 288 0x7fffffffffffeb00f80e4a6d80000000000008eaeedf82a57fffffffffffef179ed1ee73 <|
  consChunk 288 0x800000000000085bbd27c6197ffffffffffffb264b36afc7800000000000113589d9bf06 <|
  consChunk 288 0x7ffffffffffff9c300d58dce7ffffffffffff905c7d1ad428000000000000b0e8cf01a5c <|
  consChunk 288 0x7ffffffffffffe1f09473acc800000000000042701425a048000000000000018c6d8f2fc <|
  consChunk 288 0x8000000000000125103a8d8e80000000000006ba46d0ef297ffffffffffff8f82d84902b <|
  consChunk 288 0x7ffffffffffff9d7b70b16667ffffffffffffe353f1d85717ffffffffffffebaffd8a11c <|
  consChunk 288 0x80000006d9cae08371a2c8c880000003cd93916c9f27b12b80000000000001f16f4cf1a3 <|
  consChunk 288 0x80000000e2ea5e9245a298c9800000013e2ac060255e3f908000000364231ac4f1244685 <|
  consChunk 288 0x800000000e329fb52ac1daa9800000003f949cdfbe0e851380000000bf61ecbfad4af658 <|
  consChunk 288 0x800000000b30cdcf303f4cc28000000028cfa09de038087c800000003e9d93e4405172fa <|
  consChunk 288 0x8000000005f984099554d0b980000000101f7fbf3471bad18000000005a3543e5cc3a918 <|
  consChunk 288 0x80000000066552e21b99e283800000000018eabae8afcadb80000000068d05a9138537f5 <|
  consChunk 288 0x800000000458d4b568707f6480000000041b8b668822ccd28000000000a3de90b0efe68c <|
  consChunk 288 0x800000000082d0522e0aef2f8000000001efefff8a0c2495800000000026729c47368e67 <|
  consChunk 288 0x800000000000040c72661aef800000000032bdf2fdcf2eff80000000032debd37c73211e <|
  0x800000000014f09a225cc3f1800000000014e77c1aec98548000000000000001967c4831

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3222` pass. -/
theorem node3222_first : firstCheck 3222 node3222 = true := by
  cega

/-- The fields `13` to `24` of the node `3222` pass. -/
theorem node3222_second : fieldsCheck 13 12 3222 node3222 = true := by
  cega

/-- The stored value of the node `3223`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3223 : ℕ :=
  consChunk 288 0x8000000000004a2d8bebcaad80000000000046cbc64897b27fffffffffffd4f6be3d4603 <|
  consChunk 288 0x8000000000002488bca6a5637fffffffffffe25035d9ccb67fffffffffffd5e5cb03f62f <|
  consChunk 288 0x7fffffffffffece3432ae59c80000000000008040b8db4257ffffffffffff0d2660bae40 <|
  consChunk 288 0x80000000000007a9aa27ccd97ffffffffffffbd915249e5c8000000000000fd7b88fa7b0 <|
  consChunk 288 0x7ffffffffffffa3ecf5916de7ffffffffffff99a6818b7ce8000000000000a24765f8614 <|
  consChunk 288 0x7ffffffffffffe5ebafd2e748000000000000393152f3a05800000000000000c11b8f873 <|
  consChunk 288 0x800000000000012c0218b6c28000000000000640eade98137ffffffffffff96b9eeae7b1 <|
  consChunk 288 0x7ffffffffffffa52f9f0daf67ffffffffffffe5c7608f6c87ffffffffffffefdb1787c27 <|
  consChunk 288 0x800000068d3173135f04c21480000003b3da7f5057f50df880000000000001eeeed37acd <|
  consChunk 288 0x80000000d7b6474be16ca66c800000012fb154d66ec626c6800000033c5d67c1e84de0bc <|
  consChunk 288 0x800000000d6ffc45b066fb3d800000003c9b37cabb6011ed80000000b7225103151c4330 <|
  consChunk 288 0x800000000a9b961fcd1d2b44800000002749317acfc032e5800000003b788e1a18dd0e21 <|
  consChunk 288 0x8000000005b1b9dddeb02683800000000f6a95768dd64504800000000548f709629d9abb <|
  consChunk 288 0x80000000061027e32f5c639980000000001860a4e5a8272a800000000654ea7e0ea7b363 <|
  consChunk 288 0x8000000004290f7766479cef8000000003f68f38e6f1d2f78000000000975e045d58f6eb <|
  consChunk 288 0x80000000007ec9b65bc9a9928000000001d8f19537e4ce4e800000000027ae6b0f38a37c <|
  consChunk 288 0x80000000000003f1366979f3800000000034ba28ae7e123c8000000003070b7d200e9809 <|
  0x800000000014588e7b8e06508000000000144d10fe938c2480000000000000018fa2b6f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3223` pass. -/
theorem node3223_first : firstCheck 3223 node3223 = true := by
  cega

/-- The fields `13` to `24` of the node `3223` pass. -/
theorem node3223_second : fieldsCheck 13 12 3223 node3223 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

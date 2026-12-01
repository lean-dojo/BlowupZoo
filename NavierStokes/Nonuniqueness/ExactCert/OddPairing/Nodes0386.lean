/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0374
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3088` to `3095` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3088` to `3095`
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

* `node3088` to `node3095`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3088_first`, `_second` to `node3095_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3088`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3088 : ℕ :=
  consChunk 288 0x7fffffffffedc01fc7603add7fffffffffe599718107dcf780000000000d4c5d1ad17864 <|
  consChunk 288 0x7ffffffffff80fd121de8e9580000000000a4962d334c91280000000000b50fbc64a22bf <|
  consChunk 288 0x8000000000051109c9bddd4a7ffffffffffd3e5ef8294cd68000000000058ea5fc0b6d32 <|
  consChunk 288 0x7ffffffffffe35319e050ba6800000000002d3888928b5547ffffffffffc8f0fbd6c239d <|
  consChunk 288 0x800000000001cb0da14d651d8000000000019285f40144847ffffffffffe35710e667a12 <|
  consChunk 288 0x800000000000829ff5681d417ffffffffffe1e41bc453a258000000000001376d40703ce <|
  consChunk 288 0x800000000000060b652049397fffffffffff105124f1de1380000000000111f7ece6dc67 <|
  consChunk 288 0x800000000000ad9c443d37ee8000000000005a15e6c32c45800000000001594272ad745d <|
  consChunk 288 0x800000fbc316c8c88405db808000006809790b116c747c30800000000000006ed265226e <|
  consChunk 288 0x800000225ac72aefffccca0080000024d848daf73082a2a88000005a986983d318ae8470 <|
  consChunk 288 0x80000001ceda607e0b0908478000000ae16787dca21837348000001059ea0f2bc6ffc0e8 <|
  consChunk 288 0x80000002a23c7add57da336880000003cbdef9e36412a31880000006e6cce37673d8e8f9 <|
  consChunk 288 0x80000000a01b5d167c18aa56800000012ecf73737f6ad25d800000007c82298c890d5bc0 <|
  consChunk 288 0x80000000dff880f9831e987780000000058c3d0c474aeeb3800000011baa0eb04532d49f <|
  consChunk 288 0x80000000653bdace77911bc780000000465a478ba3f6421d8000000015914624a2f4cbe6 <|
  consChunk 288 0x800000000392dd84604d79b3800000006e007887c42c1f4580000000081c96958409e1c1 <|
  consChunk 288 0x8000000000006285fb606cfc80000000007aadc64b61bb17800000002f0ebac48345f7cd <|
  0x8000000000778cfbb61f6f21800000000079ce42dbcaa57e8000000000000009c614d4d6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3088` pass. -/
theorem node3088_first : firstCheck 3088 node3088 = true := by
  cega

/-- The fields `13` to `24` of the node `3088` pass. -/
theorem node3088_second : fieldsCheck 13 12 3088 node3088 = true := by
  cega

/-- The stored value of the node `3089`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3089 : ℕ :=
  consChunk 288 0x7fffffffffeee2f8328ab57c7fffffffffe7a37682d2489380000000000bd93ab9086d23 <|
  consChunk 288 0x7ffffffffff887b830004e348000000000098c0be937bbcb80000000000a968bdb45bc39 <|
  consChunk 288 0x800000000004c0fe1e5677c27ffffffffffd6415ee30d99c80000000000521e78b82061f <|
  consChunk 288 0x7ffffffffffe41d7c58e24cf8000000000029c6a18fdd1097ffffffffffccbf9f2b89702 <|
  consChunk 288 0x800000000001a6620b7ea1b98000000000017bc577dc79777ffffffffffe580af864b01e <|
  consChunk 288 0x8000000000007b1a82256e317ffffffffffe392a8c5405d58000000000001a380780a39b <|
  consChunk 288 0x7ffffffffffffe5b24cf537c7fffffffffff277c1938595580000000000103c19f078722 <|
  consChunk 288 0x8000000000009ff60412279a800000000000576dd30904b3800000000001465401b9b64c <|
  consChunk 288 0x800000fc9cafd9c4000b14808000006821bc02f67bc05c6080000000000000fb99bc6905 <|
  consChunk 288 0x8000002282c0ca1786b7ae00800000250e738da2674406f88000005b31423e39cce3dc60 <|
  consChunk 288 0x80000001d21d24238c7eb03e8000000aebf2d22eb13c228a8000001077dcf589dbc300c8 <|
  consChunk 288 0x80000002a4d4df0c79c1558e80000003d07f37114cf43ba980000006f2c22e34060f9210 <|
  consChunk 288 0x80000000a160acadd155d7fd80000001300de809b02d663f800000007ecefe00ccf35a05 <|
  consChunk 288 0x80000000e1c7105442e483858000000005846d341056b41f800000011c642b5e4bfc4ef2 <|
  consChunk 288 0x8000000065379972064d85e680000000470d7bf8fbc803f48000000015c821a810d9f576 <|
  consChunk 288 0x800000000396dd351219638f800000006eef0289c6c8a71480000000080ecc30b485b906 <|
  consChunk 288 0x800000000000623187312b4080000000007b5ff619be7742800000002f383a349e378d6b <|
  0x80000000007a3eb9e23dea5980000000007c8de02ba8aeeb8000000000000009ba9f8534

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3089` pass. -/
theorem node3089_first : firstCheck 3089 node3089 = true := by
  cega

/-- The fields `13` to `24` of the node `3089` pass. -/
theorem node3089_second : fieldsCheck 13 12 3089 node3089 = true := by
  cega

/-- The stored value of the node `3090`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3090 : ℕ :=
  consChunk 288 0x7ffffffffff011e6485f2e0f7fffffffffe9bf636b8aad9480000000000a5d3eb1c2a0d1 <|
  consChunk 288 0x7ffffffffff90510f2b34c08800000000008c7eedb7b2c4e800000000009d46631685b4b <|
  consChunk 288 0x8000000000046d7a4ed83a7f7ffffffffffd8bd62735b6c9800000000004b19ab2881c5e <|
  consChunk 288 0x7ffffffffffe4ffb44241c3c80000000000263728df42b6e7ffffffffffd0b20d000e1db <|
  consChunk 288 0x800000000001808e974761cd80000000000163e658507f827ffffffffffe7bb11c140463 <|
  consChunk 288 0x800000000000734a04b51f607ffffffffffe5572a165a2fa80000000000020bd0749aed5 <|
  consChunk 288 0x7ffffffffffff6d73e876d8e7fffffffffff3f234120d452800000000000f4c51806b2b2 <|
  consChunk 288 0x80000000000091fc0a60d05c800000000000546b95889148800000000001325bf998a0a6 <|
  consChunk 288 0x800000fd2ce1b86908a09c808000006822fd3788817a969080000000000001833d8a704a <|
  consChunk 288 0x80000022a0ca54031104f3a08000002538d2f0312b83bbb88000005bae316c0df0dc1390 <|
  consChunk 288 0x80000001d4aff118dedff6718000000af377fa7d5890bd1280000010906eca801af6752c <|
  consChunk 288 0x80000002a6b76f24756fbe7880000003d3f95aac75b77c6a80000006fc88313c0e2a31f9 <|
  consChunk 288 0x80000000a26e7ce6cd68cd1a8000000130fbdf81c88c71628000000080e0074e8177c2ae <|
  consChunk 288 0x80000000e346acadbe75cbae80000000057d193779a4fcfc800000011cd256d98ccc5a45 <|
  consChunk 288 0x80000000651d6c301a5b55a58000000047a751fe190385b18000000015f99d564c0fba33 <|
  consChunk 288 0x8000000003981b38a01ac15d800000006fb4fc17b45e62ae8000000008016f62c150ee45 <|
  consChunk 288 0x80000000000061c5f60bbc0a80000000007c33200cbff08f800000002f5664a2302532b6 <|
  0x80000000007cd8284bb33f7a80000000007f3438608ba8698000000000000009ae33e397

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3090` pass. -/
theorem node3090_first : firstCheck 3090 node3090 = true := by
  cega

/-- The fields `13` to `24` of the node `3090` pass. -/
theorem node3090_second : fieldsCheck 13 12 3090 node3090 = true := by
  cega

/-- The stored value of the node `3091`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3091 : ℕ :=
  consChunk 288 0x7ffffffffff14b94e5f2ce8e7fffffffffebead75dfda2d8800000000008da0e1ebc912f <|
  consChunk 288 0x7ffffffffff9874c516e6f3b800000000007fde73c89299c8000000000090b67b3ada5cf <|
  consChunk 288 0x80000000000416dd457bd0227ffffffffffdb57176f5d83a8000000000043e3cb084b565 <|
  consChunk 288 0x7ffffffffffe5f8a3bba969a80000000000228e23e0e301b7ffffffffffd4c3da0b4457d <|
  consChunk 288 0x80000000000159bef4c1f3848000000000014b03f7cc8e437ffffffffffea03d1b597a0e <|
  consChunk 288 0x8000000000006b357195ed167ffffffffffe72f9ee2136968000000000002700165eb8b7 <|
  consChunk 288 0x7fffffffffffef861842641e7fffffffffff572b6e105242800000000000e513b27e8fb3 <|
  consChunk 288 0x80000000000083bd8e61fc68800000000000511553fe6d888000000000011d710900b462 <|
  consChunk 288 0x800000fd79a44fb936878c8080000068101730ee16ee8bf080000000000002072e952371 <|
  consChunk 288 0x80000022b5a24fffe67402e08000002558258a2b551e64108000005c10ec27e4e92a8610 <|
  consChunk 288 0x80000001d69b890e6798e7c08000000af8342ac26e21620e80000010a3ece910b0720480 <|
  consChunk 288 0x80000002a7f4478547ad0ec080000003d660ee59c808a8388000000704417aa6cf589302 <|
  consChunk 288 0x80000000a3479d6bd903712380000001319f0b96d0270fd78000000082b545afac2d0bb3 <|
  consChunk 288 0x80000000e47b57ff38f329558000000005762b304c6c860e800000011cfbd328ef4a739c <|
  consChunk 288 0x8000000064efdfa32d044249800000004828ccce821987db800000001625e3a990898135 <|
  consChunk 288 0x800000000396b79c58c689ab8000000070547709cc32add68000000007f47feaf89551eb <|
  consChunk 288 0x8000000000006143c506f30580000000007d26f059349d74800000002f6a09c5f7d873e4 <|
  0x80000000007f582b4a294e1a800000000081c030dab7385a8000000000000009a0d9c143

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3091` pass. -/
theorem node3091_first : firstCheck 3091 node3091 = true := by
  cega

/-- The fields `13` to `24` of the node `3091` pass. -/
theorem node3091_second : fieldsCheck 13 12 3091 node3091 = true := by
  cega

/-- The stored value of the node `3092`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3092 : ℕ :=
  consChunk 288 0x7ffffffffff28ea72ad3697d7fffffffffee2368a10a1395800000000007514eec4e2a18 <|
  consChunk 288 0x7ffffffffffa0dd75b2f221a8000000000072ed4344bd2818000000000083c7247189b7b <|
  consChunk 288 0x800000000003bd883f8239fe7ffffffffffde0b7f329ff13800000000003c84c5f286c1b <|
  consChunk 288 0x7ffffffffffe707102da22c8800000000001ecfa5096b27d7ffffffffffd8f086bfdd0fe <|
  consChunk 288 0x800000000001321f40faf7e7800000000001313a99badc2d7ffffffffffec5883974b964 <|
  consChunk 288 0x80000000000062e3eecf8a347ffffffffffe919f3fb0891c8000000000002cfc162c93c8 <|
  consChunk 288 0x7fffffffffffe86d833d62157fffffffffff6f7998f16aed800000000000d4bf7390636f <|
  consChunk 288 0x8000000000007549b28addba8000000000004d719fc684cd80000000000107aad7092572 <|
  consChunk 288 0x800000fd8926ea1389bc5bc080000067ebe0a9a939b303f08000000000000288d881f11a <|
  consChunk 288 0x80000022c20f3c32b0870b28800000256d369aa4e65383688000005c5b44fdaca4c03de0 <|
  consChunk 288 0x80000001d7e9b80d13cb28cc8000000afa66793e453395ae80000010b2ab3a0c2a6833b8 <|
  consChunk 288 0x80000002a89bea870fad6f3080000003d7ca823392257cb9800000070a13140d8a095eff <|
  consChunk 288 0x80000000a3ef2a702e0913108000000131fd4df22e3fc49580000000844f47971baeccfb <|
  consChunk 288 0x80000000e569892e241e2bd980000000056f891e6cda3a01800000011ce7fc08798013d6 <|
  consChunk 288 0x8000000064b16ff2d93e895680000000489316aa2734a24580000000164d25d939c00898 <|
  consChunk 288 0x800000000392d984e60a7eb68000000070cfc8b554e885a28000000007e7f81a8ceeb7fb <|
  consChunk 288 0x80000000000060ab86253fe780000000007e3ad6ed449392800000002f73fa68e0faf74c <|
  0x800000000081bdbbb365670180000000008430c3e5bce954800000000000000992cf09c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3092` pass. -/
theorem node3092_first : firstCheck 3092 node3092 = true := by
  cega

/-- The fields `13` to `24` of the node `3092` pass. -/
theorem node3092_second : fieldsCheck 13 12 3092 node3092 = true := by
  cega

/-- The stored value of the node `3093`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3093 : ℕ :=
  consChunk 288 0x7ffffffffff3d9bafeda8a877ffffffffff066a8fe158880800000000005c4a50406ca26 <|
  consChunk 288 0x7ffffffffffa981c5d2987bd8000000000065b96ec44a4af800000000007686b24df9e1d <|
  consChunk 288 0x80000000000361de170a3ffa7ffffffffffe0d78532b52b280000000000350495017e6a2 <|
  consChunk 288 0x7ffffffffffe829a54fa5a4c800000000001affc4a15670a7ffffffffffdd33878a9a920 <|
  consChunk 288 0x80000000000109dbb6fc906a80000000000116a72bb7dad67ffffffffffeeb6b9e621476 <|
  consChunk 288 0x8000000000005a5cc865ba247ffffffffffeb1407e7db1c680000000000032ac890859b4 <|
  consChunk 288 0x7fffffffffffe192b90e6fda7fffffffffff87f3101206f7800000000000c3dae6ee5b61 <|
  consChunk 288 0x80000000000066af6bbc8bc0800000000000498763be0ce3800000000000f121d4323806 <|
  consChunk 288 0x800000fd61b81e5d628f2b8080000067b92255329863057080000000000003099c5014d6 <|
  consChunk 288 0x80000022c6dc6a707b4fcf188000002578dabec4eca331008000005c8f24032bd0de17b0 <|
  consChunk 288 0x80000001d8a5261b3ececfb48000000afa4ef1b882479bf680000010bd02be92c020aae0 <|
  consChunk 288 0x80000002a8befebebf14647080000003d84b58d529a5cb2c800000070e23e049f2d92075 <|
  consChunk 288 0x80000000a4687e60c64cbd0780000001321ca1fdf65cbcea8000000085af21ff9cfc1793 <|
  consChunk 288 0x80000000e61617242e37061d80000000056915c5e57eee79800000011c9e2a262f7158d8 <|
  consChunk 288 0x800000006464808d231d22a28000000048e77b0d4176d17680000000166f9b00a0f6c0f8 <|
  consChunk 288 0x80000000038cae36026106388000000071297eb1007cccc88000000007dbcd85b0dbae65 <|
  consChunk 288 0x8000000000005ffddeddbe2580000000007f6e034e105ede800000002f7505d00ab439c8 <|
  0x80000000008407e8835ae40f800000000086850251da64cf8000000000000009847ebf5a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3093` pass. -/
theorem node3093_first : firstCheck 3093 node3093 = true := by
  cega

/-- The fields `13` to `24` of the node `3093` pass. -/
theorem node3093_second : fieldsCheck 13 12 3093 node3093 = true := by
  cega

/-- The stored value of the node `3094`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3094 : ℕ :=
  consChunk 288 0x7ffffffffff52b6b895510277ffffffffff2b229fd33ff4980000000000435af99b4a017 <|
  consChunk 288 0x7ffffffffffb2583f50626e4800000000005851106ff67f380000000000690393d233ca9 <|
  consChunk 288 0x8000000000030442900aa3f47ffffffffffe3b804e954fd2800000000002d6b2f0ff232c <|
  consChunk 288 0x7ffffffffffe95ef84a3307c80000000000172299b898dd87ffffffffffe1884ce48622a <|
  consChunk 288 0x800000000000e12063453b76800000000000fb670fb18fca7fffffffffff11c0986725da <|
  consChunk 288 0x80000000000051a7648d3d4b7ffffffffffed1baee777a7b800000000000380d92ee84c6 <|
  consChunk 288 0x7fffffffffffdafa5a874e8c7fffffffffffa07da2ba939d800000000000b278fb4127cd <|
  consChunk 288 0x80000000000057fd69f2e31f800000000000455dd2356512800000000000d9ef0b5f0a55 <|
  consChunk 288 0x800000fd09ae89789fdd7900800000677a8d6f5fb2d626d0800000000000038acacd645b <|
  consChunk 288 0x80000022c4d6f8349cd414a0800000257beca2c0d613c9b08000005cae7f129a043bec90 <|
  consChunk 288 0x80000001d8d9286cdcbb19368000000af82da8d24ac2c4ae80000010c3501bd0f198d1e0 <|
  consChunk 288 0x80000002a86e1077df9c003680000003d7f91582e639f4fc80000007109bfb28cfe4a9a9 <|
  consChunk 288 0x80000000a4b7236c3d5b0343800000013203079ecb5c8a568000000086d66720faac5c8b <|
  consChunk 288 0x80000000e68623999d9e8efe800000000562b188bccefbef800000011c2598167d6d523b <|
  consChunk 288 0x80000000640b54ce17d86dbc80000000492760ad5f6218ae80000000168d7f3e23e729ea <|
  consChunk 288 0x800000000384680a6d8bd3f9800000007164534ce7e1eb1d8000000007cff1ba8409997c <|
  consChunk 288 0x8000000000005f3b8692a460800000000080bf6279509e21800000002f6df75e66ebc13d <|
  0x80000000008635d68e9ad202800000000088bc1318715cce80000000000000097551d0b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3094` pass. -/
theorem node3094_first : firstCheck 3094 node3094 = true := by
  cega

/-- The fields `13` to `24` of the node `3094` pass. -/
theorem node3094_second : fieldsCheck 13 12 3094 node3094 = true := by
  cega

/-- The stored value of the node `3095`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3095 : ℕ :=
  consChunk 288 0x7ffffffffff68253943d2b197ffffffffff50380f6602196800000000002a6069f9554dc <|
  consChunk 288 0x7ffffffffffbb5761c09cb40800000000004ac2326096448800000000005b4c3a5fecae3 <|
  consChunk 288 0x800000000002a519aa22885a7ffffffffffe6a9cf9e899eb8000000000025c07b80b9b8e <|
  consChunk 288 0x7ffffffffffeaa58aea3f24480000000000133c335e20c647ffffffffffe5ea4b22aa467 <|
  consChunk 288 0x800000000000b818da5b419d800000000000df97e75da13c7fffffffffff3860db05c3fb <|
  consChunk 288 0x80000000000048cb37e3efe77ffffffffffef2eb6e3b58ea8000000000003d1bf8acbf6d <|
  consChunk 288 0x7fffffffffffd4a8703f93787fffffffffffb8ffca12dc19800000000000a0acdf35d370 <|
  consChunk 288 0x800000000000494202a67d8b80000000000040fc53119a15800000000000c22bf3333a86 <|
  consChunk 288 0x800000fc8752a009534c9e408000006732b33964346b5d30800000000000040d9f2b1248 <|
  consChunk 288 0x80000022bccaee1ac2ce4c38800000257749c974c59167708000005cbb5249c19767b140 <|
  consChunk 288 0x80000001d8919340108fca828000000af441dc939e6d8dde80000010c5f22e57083ef784 <|
  consChunk 288 0x80000002a7b9577e52c6189f80000003d6e96d96a84bbc7f8000000711a41e0cc1346fe2 <|
  consChunk 288 0x80000000a4dec51d9677e1a38000000131b66f1c9b714e3e8000000087c71bd81e84b4b7 <|
  consChunk 288 0x80000000e6bf060654d1c1ec80000000055c3b35bd6631fd800000011b854964eb2842db <|
  consChunk 288 0x8000000063a809a0bda34f268000000049544359527f1a0e8000000016a712d2371fc998 <|
  consChunk 288 0x80000000037a3d5fbceed1ef8000000071832202340c0e9d8000000007c452f820470193 <|
  consChunk 288 0x8000000000005e6544f94b048000000000822d9fa2edeecb800000002f5f946b52061216 <|
  0x80000000008846c2120dad3980000000008ad534e1585ad3800000000000000965503b37

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3095` pass. -/
theorem node3095_first : firstCheck 3095 node3095 = true := by
  cega

/-- The fields `13` to `24` of the node `3095` pass. -/
theorem node3095_second : fieldsCheck 13 12 3095 node3095 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

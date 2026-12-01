/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0979
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7928` to `7935` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7928` to `7935`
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

* `node7928` to `node7935`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7928_first`, `_second` to `node7935_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7928`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7928 : ℕ :=
  consChunk 288 0x7fffffffffffffbb51d9eea77fffffffffffffbbea0e0f118000000000000040ca79e764 <|
  consChunk 288 0x7fffffffffffffce11711e3c80000000000000373d520a6c800000000000003cef2578f0 <|
  consChunk 288 0x800000000000002341bbc91f7ffffffffffffff1663822e980000000000000291de86063 <|
  consChunk 288 0x7ffffffffffffff5646efb538000000000000014a406b07e7fffffffffffffe42475db89 <|
  consChunk 288 0x800000000000000cdb393f91800000000000000b474218ac7fffffffffffffeff1f98452 <|
  consChunk 288 0x80000000000000051ee4da707ffffffffffffff4bfc222768000000000000000da01a55c <|
  consChunk 288 0x800000000000000041dc2d4e7ffffffffffffff789f09d998000000000000003ff98c8f3 <|
  consChunk 288 0x8000000000000004fc71929f7ffffffffffffffded51849d8000000000000007283dd2b1 <|
  consChunk 288 0x800000003cf89083418e42e1800000003822774065f1e4bd8000000000000002679973ce <|
  consChunk 288 0x800000002098868668a51f2180000000297202cae5386f2d8000000037e852a78ab54dce <|
  consChunk 288 0x80000000023ead879fc697db8000000012739f3b58afbdcd800000001a596a70457d91c0 <|
  consChunk 288 0x8000000005c8e21e464c3a6c8000000009e3bec5444ad546800000000e5be24b07b5ce7d <|
  consChunk 288 0x80000000005b60fa5167221a8000000003c559727772763580000000020c90e5ad779316 <|
  consChunk 288 0x800000000142e5a931ca0207800000000041e0168ae2ab538000000002a86cd345319da7 <|
  consChunk 288 0x800000000112c88bb7cc3d2a800000000032b7da7de6edb98000000000f3265f8fc9ce10 <|
  consChunk 288 0x80000000001f8518a2a3205480000000009f2e212eda44c180000000001f573a5b475647 <|
  consChunk 288 0x80000000000000000b9a353a800000000011dac52b6ed48780000000004eaf9bc31d1490 <|
  0x800000000001b6450ff4d4af80000000000176aa889941848000000000000000010c52ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7928` pass. -/
theorem node7928_first : firstCheck 7928 node7928 = true := by
  cega

/-- The fields `13` to `24` of the node `7928` pass. -/
theorem node7928_second : fieldsCheck 13 12 7928 node7928 = true := by
  cega

/-- The stored value of the node `7929`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7929 : ℕ :=
  consChunk 288 0x7fffffffffffffbcf2c963dc7fffffffffffffbd8ca12acc800000000000003f3c2d7c12 <|
  consChunk 288 0x7fffffffffffffcf22d3d6598000000000000035ffa6fa00800000000000003b845c2888 <|
  consChunk 288 0x80000000000000229b0842db7ffffffffffffff1ae20829880000000000000284a1b1c1b <|
  consChunk 288 0x7ffffffffffffff58d4f5b66800000000000001453d7949a7fffffffffffffe49c5bcdcf <|
  consChunk 288 0x800000000000000cb2a4e812800000000000000b3111c0727ffffffffffffff0289d73c9 <|
  consChunk 288 0x80000000000000050abd7e8d7ffffffffffffff4ddc5af1d8000000000000000d24be3d1 <|
  consChunk 288 0x80000000000000004541605c7ffffffffffffff7a5fb41158000000000000003f4c0e8d3 <|
  consChunk 288 0x8000000000000004e24ef43c7ffffffffffffffdf587561080000000000000070c8f4342 <|
  consChunk 288 0x800000003aa2e3d8b9a4aa308000000035fa9165ca8051fe80000000000000025fab95ac <|
  consChunk 288 0x800000001f6521feaeb1db2f8000000027e41fe31b97efbd8000000035c8c068f8cc47cf <|
  consChunk 288 0x80000000022af3eee0f19d188000000011ce88975958ac73800000001966abc25bb93a92 <|
  consChunk 288 0x80000000059c763f1622639a800000000992f6a65eb44b70800000000de0910b40ae2bb2 <|
  consChunk 288 0x8000000000598e7620c3b0ce8000000003ab6725640588db8000000001fd5ed2219040a8 <|
  consChunk 288 0x80000000013b066bb3ba4a3c800000000040c6fd331f10768000000002978a7420e1064d <|
  consChunk 288 0x80000000010e4f2d38f48a8d800000000030dd22458e8b278000000000ef07c1b7baee1f <|
  consChunk 288 0x8000000000201770eaf38aa780000000009bc79b9d793c2780000000001f8fc5bbd7dc57 <|
  consChunk 288 0x80000000000000000b6cc0d880000000001261be2f79c5d280000000004cd537dca90147 <|
  0x800000000001b17d5a01c44b8000000000016e87cb0b3c9e8000000000000000010995ca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7929` pass. -/
theorem node7929_first : firstCheck 7929 node7929 = true := by
  cega

/-- The fields `13` to `24` of the node `7929` pass. -/
theorem node7929_second : fieldsCheck 13 12 7929 node7929 = true := by
  cega

/-- The stored value of the node `7930`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7930 : ℕ :=
  consChunk 288 0x7fffffffffffffbe92f6e7b87fffffffffffffbf2e319215800000000000003daef99576 <|
  consChunk 288 0x7fffffffffffffd035a030d78000000000000034c16062c5800000000000003a19b4b458 <|
  consChunk 288 0x8000000000000021f1b7f4a67ffffffffffffff1f6e1820b80000000000000277446f68e <|
  consChunk 288 0x7ffffffffffffff5b7b83e5580000000000000140133a5887fffffffffffffe517089f64 <|
  consChunk 288 0x800000000000000c883c6c3b800000000000000b1a78f6ca7ffffffffffffff0617b956e <|
  consChunk 288 0x8000000000000004f56147bd7ffffffffffffff4fcd3f4af8000000000000000c9d4003f <|
  consChunk 288 0x8000000000000000495f58657ffffffffffffff7c31a49f78000000000000003ea23fdd8 <|
  consChunk 288 0x8000000000000004c81943537ffffffffffffffdfea514c28000000000000006f0848993 <|
  consChunk 288 0x80000000385c84423fccd43f8000000033e0f450fa96368e800000000000000256cd5c0d <|
  consChunk 288 0x800000001e38bf7c53b3dd3280000000265fcaf608b200b18000000033b6bf356359fd3f <|
  consChunk 288 0x800000000217973ec304091280000000112ca5ddfd48b28a80000000187917cacce42979 <|
  consChunk 288 0x8000000005707b11d584e31e80000000094348f414261392800000000d675373cd19f4d2 <|
  consChunk 288 0x800000000057c7718c1a5ba08000000003918a8a7a7cefe78000000001ee48b6186d7781 <|
  consChunk 288 0x800000000133327ce96dd64680000000003fa28f7f8ce2f0800000000286a5d3bb6c797a <|
  consChunk 288 0x800000000109bc574a5b937480000000002f13168721f32d8000000000eac8b2d1ff5787 <|
  consChunk 288 0x8000000000209ec33b2d8d708000000000986896945aee9b80000000001fbe4a0d056edf <|
  consChunk 288 0x80000000000000000b3f66f0800000000012e4c31575512080000000004b0590672f07a4 <|
  0x800000000001acb219fb51cc8000000000016675fbfe7b0a80000000000000000106d8dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7930` pass. -/
theorem node7930_first : firstCheck 7930 node7930 = true := by
  cega

/-- The fields `13` to `24` of the node `7930` pass. -/
theorem node7930_second : fieldsCheck 13 12 7930 node7930 = true := by
  cega

/-- The stored value of the node `7931`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7931 : ℕ :=
  consChunk 288 0x7fffffffffffffc03206b15b7fffffffffffffc0ce63fef0800000000000003c23338c74 <|
  consChunk 288 0x7fffffffffffffd1498a43f8800000000000003382ce28c48000000000000038af837a43 <|
  consChunk 288 0x8000000000000021460550377ffffffffffffff24063e7a680000000000000269caddf32 <|
  consChunk 288 0x7ffffffffffffff5e3973c6d8000000000000013ac3be99e7fffffffffffffe5944d7d0a <|
  consChunk 288 0x800000000000000c5c0ee8ad800000000000000b037a3b3d7ffffffffffffff09c7d770e <|
  consChunk 288 0x8000000000000004ded6df3e7ffffffffffffff51ce5e4d78000000000000000c09ece85 <|
  consChunk 288 0x80000000000000004e34c8227ffffffffffffff7e14908e28000000000000003dfc2b0d0 <|
  consChunk 288 0x8000000000000004add40e1b7ffffffffffffffe08a997828000000000000006d4206352 <|
  consChunk 288 0x80000000362533707e06b9478000000031d563a20749161e80000000000000024d0027e4 <|
  consChunk 288 0x800000001d134c57e2a535108000000024e4e5025b32f9f28000000031b21c8d19880765 <|
  consChunk 288 0x800000000204974c0e24620580000000108df3e74130cd55800000001790a47d34b98f05 <|
  consChunk 288 0x800000000544f3a6e5ef7bf18000000008f4b8da2fae51eb800000000cf02a890a834273 <|
  consChunk 288 0x8000000000560b8d1084aca8800000000377c6661fe1ffbe8000000001df4ff84d8fcc6f <|
  consChunk 288 0x80000000012b698f418244d480000000003e734a21272223800000000275c089c45e5077 <|
  consChunk 288 0x8000000001050fa41fea707f80000000002d591d64f33cbd8000000000e669f09516c794 <|
  consChunk 288 0x8000000000211a38c9dc03d88000000000950ff777611db180000000001fe265cf0409af <|
  consChunk 288 0x80000000000000000b12291a80000000001362ec68243a108000000000493fb702738f44 <|
  0x800000000001a7e3467217e28000000000015e753eb990b5800000000000000001041c2a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7931` pass. -/
theorem node7931_first : firstCheck 7931 node7931 = true := by
  cega

/-- The fields `13` to `24` of the node `7931` pass. -/
theorem node7931_second : fieldsCheck 13 12 7931 node7931 = true := by
  cega

/-- The stored value of the node `7932`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7932 : ℕ :=
  consChunk 288 0x7fffffffffffffc1cf8662e67fffffffffffffc26cc5576d800000000000003a9947cb61 <|
  consChunk 288 0x7fffffffffffffd25e36aa56800000000000003244514521800000000000003746301e81 <|
  consChunk 288 0x80000000000000209836d83e7ffffffffffffff28a8bd5638000000000000025c39f004d <|
  consChunk 288 0x7ffffffffffffff610d4c05580000000000000135519bd0f7fffffffffffffe613f11f17 <|
  consChunk 288 0x800000000000000c2e31cad4800000000000000aec1933367ffffffffffffff0d98583f2 <|
  consChunk 288 0x8000000000000004c728fde07ffffffffffffff53df015848000000000000000b6b2e17e <|
  consChunk 288 0x800000000000000053bf06cf7ffffffffffffff8007e618c8000000000000003d59ee835 <|
  consChunk 288 0x800000000000000493851fc97ffffffffffffffe13921f4e8000000000000006b768d62c <|
  consChunk 288 0x8000000033fc9397346b8827800000002fd7858c6648ffff80000000000000024246b45d <|
  consChunk 288 0x800000001bf4a6a4de061dc98000000023733b43dc796d4b800000002fba8a50b467d406 <|
  consChunk 288 0x8000000001f1f2cc0f61a0de800000000ff2667b45fec30b8000000016ad3b5588366e92 <|
  consChunk 288 0x800000000519df783a218d898000000008a743ddd9eddffe800000000c7b0fc25da2f167 <|
  consChunk 288 0x8000000000545a43a53b704680000000035e1ae8b43601c28000000001d074aa93258694 <|
  consChunk 288 0x800000000123aa4ffbad3afb80000000003d3982d888ff74800000000264da37417e92f6 <|
  consChunk 288 0x80000000010047d1f87bad3480000000002bae6b81ad63598000000000e1eb8a516bd58d <|
  consChunk 288 0x80000000002188ef3a2e8007800000000091bc10d32471cb80000000001ffbad126e3ea0 <|
  consChunk 288 0x80000000000000000ae508f0800000000013db4e70ba7907800000000047826de28cabb9 <|
  0x800000000001a310d5d5908f8000000000015685b72858ac800000000000000001015fb5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7932` pass. -/
theorem node7932_first : firstCheck 7932 node7932 = true := by
  cega

/-- The fields `13` to `24` of the node `7932` pass. -/
theorem node7932_second : fieldsCheck 13 12 7932 node7932 = true := by
  cega

/-- The stored value of the node `7933`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7933 : ℕ :=
  consChunk 288 0x7fffffffffffffc36afbaac77fffffffffffffc408d9f8be800000000000003911ab1c59 <|
  consChunk 288 0x7fffffffffffffd37344c2e6800000000000003106507f728000000000000035de28ea94 <|
  consChunk 288 0x800000000000001fe8973ff67ffffffffffffff2d53bd6148000000000000024e96e03fd <|
  consChunk 288 0x7ffffffffffffff63f5744a68000000000000012fbf98f9d7fffffffffffffe695b68087 <|
  consChunk 288 0x800000000000000bfebd01cd800000000000000ad45a23107ffffffffffffff1187368f7 <|
  consChunk 288 0x8000000000000004ae63f1807ffffffffffffff55fe545c88000000000000000ac17647a <|
  consChunk 288 0x800000000000000059faef787ffffffffffffff820af67248000000000000003cbbb22c3 <|
  consChunk 288 0x8000000000000004793336997ffffffffffffffe1f5b4d7c80000000000000069a6547bb <|
  consChunk 288 0x8000000031e23652494b528c800000002de6f0ba9327e692800000000000000236a44f0a <|
  consChunk 288 0x800000001adca47bbc250b6b80000000220a909c4da19b72800000002dcfabda7297286b <|
  consChunk 288 0x8000000001dfa7dc2b7749af800000000f59eca0a2a4fd728000000015cebf4b1d4d8233 <|
  consChunk 288 0x8000000004ef3c079e8394db80000000085ae478c08a8260800000000c07f8952d632288 <|
  consChunk 288 0x800000000052b2fc701ec23780000000034486cf982986fb8000000001c1b623856bac45 <|
  consChunk 288 0x80000000011bf2d5eb8c367780000000003bf57a60f59e6a800000000253f15f56f511bc <|
  consChunk 288 0x8000000000fb631ce778804280000000002a121b6a9e775a8000000000dd4d2b1f3c9d62 <|
  consChunk 288 0x800000000021e9fae25cb94e80000000008e6adf3f1b82aa80000000002009ae0a327216 <|
  consChunk 288 0x80000000000000000ab8080a8000000000144cf71b9d8c1b800000000045cc48e77aa366 <|
  0x8000000000019e3ac15d08928000000000014ea78e95ceb9800000000000000000fea385

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7933` pass. -/
theorem node7933_first : firstCheck 7933 node7933 = true := by
  cega

/-- The fields `13` to `24` of the node `7933` pass. -/
theorem node7933_second : fieldsCheck 13 12 7933 node7933 = true := by
  cega

/-- The stored value of the node `7934`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7934 : ℕ :=
  consChunk 288 0x7fffffffffffffc503f46dd47fffffffffffffc5a22ea9bf80000000000000378cca570b <|
  consChunk 288 0x7fffffffffffffd48859dd6f800000000000002fc92c13ff800000000000003477d4e896 <|
  consChunk 288 0x800000000000001f376cea627ffffffffffffff320582b9680000000000000240e699b98 <|
  consChunk 288 0x7ffffffffffffff66f06c9ec8000000000000012a105427f7fffffffffffffe719641685 <|
  consChunk 288 0x800000000000000bcdc6e9a2800000000000000abc4143777ffffffffffffff15928c4fe <|
  consChunk 288 0x8000000000000004949303857ffffffffffffff582b921598000000000000000a0d2f621 <|
  consChunk 288 0x800000000000000060e5b8107ffffffffffffff841d22a368000000000000003c219a8d0 <|
  consChunk 288 0x80000000000000045ee48a187ffffffffffffffe2c0216d480000000000000067d1c5e42 <|
  consChunk 288 0x800000002fd5aec419d37bc3800000002c033d3b82a0efd880000000000000022a1c1275 <|
  consChunk 288 0x8000000019cb1cbfdf98c7888000000020aaa8f00382d1f1800000002bf125e07898ce68 <|
  consChunk 288 0x8000000001cdb4a5db59ac10800000000ec475ccc4a276b58000000014f513f813777abe <|
  consChunk 288 0x8000000004c506e67d67559580000000080f954e7b408401800000000b96dac2d8f4213f <|
  consChunk 288 0x8000000000511520710a9c5d80000000032b08db919b75168000000001b313c109846e52 <|
  consChunk 288 0x80000000011441351e367c8b80000000003aa775e5e668358000000002430486c9a47743 <|
  consChunk 288 0x8000000000f65fc180c119b4800000000028834aee080fde8000000000d88e84c20887e8 <|
  consChunk 288 0x8000000000223c71c594ddf080000000008b1a5dee8381f38000000000200bfc7b15af55 <|
  consChunk 288 0x80000000000000000a8b2801800000000014b6f189e60ee78000000000441bdac2a8935f <|
  0x80000000000199610810848d80000000000146daf8445800800000000000000000fbe79e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7934` pass. -/
theorem node7934_first : firstCheck 7934 node7934 = true := by
  cega

/-- The fields `13` to `24` of the node `7934` pass. -/
theorem node7934_second : fieldsCheck 13 12 7934 node7934 = true := by
  cega

/-- The stored value of the node `7935`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7935 : ℕ :=
  consChunk 288 0x7fffffffffffffc69a14ea9e7fffffffffffffc7386778b080000000000000360afc0711 <|
  consChunk 288 0x7fffffffffffffd59d2ade5a800000000000002e8d32fecd80000000000000331387ca09 <|
  consChunk 288 0x800000000000001e84f2a7837ffffffffffffff36bc9a406800000000000002332d35e6b <|
  consChunk 288 0x7ffffffffffffff69fcfc20a8000000000000012445f637a7fffffffffffffe79ec9f27b <|
  consChunk 288 0x800000000000000b9b60d79b800000000000000aa3d219107ffffffffffffff19b8d1d34 <|
  consChunk 288 0x800000000000000479be53fc7ffffffffffffff5a662a5de800000000000000094eac572 <|
  consChunk 288 0x8000000000000000687d90287ffffffffffffff863e018228000000000000003b8bbc246 <|
  consChunk 288 0x8000000000000004449d765e7ffffffffffffffe39847cd280000000000000065f9223a3 <|
  consChunk 288 0x800000002dd6a2fdc3d03abc800000002a2c14cc4f0213f280000000000000021cb04fce <|
  consChunk 288 0x8000000018bfef7b266203e3800000001f53540001b99956800000002a1eadade740752a <|
  consChunk 288 0x8000000001bc17fb7dcdd673800000000e31f6d662c16d7980000000142024686abf2d41 <|
  consChunk 288 0x80000000049b3fb5d085723e8000000007c554497391b794800000000b27b07a57b585a3 <|
  consChunk 288 0x80000000004f802f58feb17e800000000311a14adb70fafb8000000001a48da932aa2d38 <|
  consChunk 288 0x80000000010c94173d6fdcf18000000000394fda739b5213800000000232135b99b71733 <|
  consChunk 288 0x8000000000f13c8c97805b778000000000270137dfa279e68000000000d3afc449095044 <|
  consChunk 288 0x8000000000227f7d83d97ece800000000087c8e0fc0bc4818000000000200241da1d989a <|
  consChunk 288 0x80000000000000000a5e6a72800000000015184f423a53608000000000426fe4a8cca67c <|
  0x8000000000019483b4165c1c8000000000013f2039427a3d800000000000000000f92c05

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7935` pass. -/
theorem node7935_first : firstCheck 7935 node7935 = true := by
  cega

/-- The fields `13` to `24` of the node `7935` pass. -/
theorem node7935_second : fieldsCheck 13 12 7935 node7935 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

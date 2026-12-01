/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0576
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4704` to `4711` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4704` to `4711`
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

* `node4704` to `node4711`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4704_first`, `_second` to `node4711_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4704`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4704 : ℕ :=
  consChunk 288 0x7ffffffffffffbf57fc675817fffffffffffe754b16127828000000000001c274b9b9434 <|
  consChunk 288 0x7ffffffffffffbc7e6f45c6880000000000004218ac3e10b7fffffffffffff70db359eaf <|
  consChunk 288 0x800000000000012ee230382c7fffffffffffffaa263d31637fffffffffffffb166546967 <|
  consChunk 288 0x80000000000000f6ee8ab958800000000000005b59bae0737ffffffffffffd737133749a <|
  consChunk 288 0x80000000000000eee10f1a1f80000000000000582f4c1f927fffffffffffff7c5adf552e <|
  consChunk 288 0x7fffffffffffffade80c614d7ffffffffffffeeb55a7fc8280000000000000c5baee2031 <|
  consChunk 288 0x7fffffffffffff7b263a14dd8000000000000069cb3910ab80000000000000bd1ed2e5b7 <|
  consChunk 288 0x80000000000000fb597465a17fffffffffffff746ddcabb58000000000000025196d03ef <|
  consChunk 288 0x80000004572e2c1165ce2fe780000002ee19e6f030d8f7427fffffffffffff72174a4f10 <|
  consChunk 288 0x80000000affbc0e4844293ab8000000127036082624a8acd80000002d58689c861d530b7 <|
  consChunk 288 0x8000000006c8e5ca10982dac800000004b822cf549fc3efa800000008e5707d8ce8a944a <|
  consChunk 288 0x800000000ea8cfdcfa21038a8000000020d27ef176dd1285800000002a5c9569257b42d4 <|
  consChunk 288 0x800000000513ec4dc0ed0c9d800000000777b2f78c3d4e2d80000000047b4fa1b7714e4c <|
  consChunk 288 0x800000000593a890db2fd46880000000001a423d6b5bce7f800000000757cbec807346a0 <|
  consChunk 288 0x800000000218f25977c5e0fa8000000002ef9a668c53aa5e80000000011c129c49617aa2 <|
  consChunk 288 0x80000000000eed24e970ba738000000002b0aeecb8ecd5e480000000004965f0354794c9 <|
  consChunk 288 0x800000000000003f6656666a80000000000b13e3f9b7e47f8000000001a92cbc62f83b17 <|
  0x80000000000fe54b03789e3480000000000ffbf7331078db800000000000000043e2ba2f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4704` pass. -/
theorem node4704_first : firstCheck 4704 node4704 = true := by
  cega

/-- The fields `13` to `24` of the node `4704` pass. -/
theorem node4704_second : fieldsCheck 13 12 4704 node4704 = true := by
  cega

/-- The stored value of the node `4705`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4705 : ℕ :=
  consChunk 288 0x7ffffffffffffbf55b486ce37fffffffffffe6ec1ff26b2b8000000000001c792cc41a62 <|
  consChunk 288 0x7ffffffffffffbbe70ff31358000000000000439628b77c97fffffffffffff6cb7d885a0 <|
  consChunk 288 0x800000000000013becdc1f227fffffffffffffa5b9a688517fffffffffffffa7d70f73ae <|
  consChunk 288 0x80000000000000fc442ec712800000000000005401b7cc3b7ffffffffffffd6ba12d38e5 <|
  consChunk 288 0x80000000000000f61177a1e68000000000000057a94d50837fffffffffffff73679bacd5 <|
  consChunk 288 0x7fffffffffffffa53b5a8fe67ffffffffffffeea0bbc25c780000000000000c613d7ccd6 <|
  consChunk 288 0x7fffffffffffff73e144cf74800000000000006a49d9430380000000000000bd2d2c8413 <|
  consChunk 288 0x80000000000000fbc17c69867fffffffffffff7468cdd492800000000000002b7e857739 <|
  consChunk 288 0x800000045e31150fed69072c80000002f0a148025702306c7fffffffffffff6a035056fe <|
  consChunk 288 0x80000000b0c8caed2dfff2e9800000012761d53a298e01bf80000002d76766ca935b0b17 <|
  consChunk 288 0x8000000006cbcae7758e2581800000004b8f825a56158618800000008ed6b04ba4e470d3 <|
  consChunk 288 0x800000000ea5ac5fd68480c78000000020f968e853fc7c82800000002a8d86f511b1d47a <|
  consChunk 288 0x800000000516d2381d76141b8000000007822a06bfe82acf80000000047a247ebf4c7cf0 <|
  consChunk 288 0x8000000005963a40e5ab5c9d800000000019d29d9dfe12c88000000007654b9504f12a8b <|
  consChunk 288 0x800000000218806576c279cc8000000002f2f07349581a35800000000119ee27e1b1a1f2 <|
  consChunk 288 0x80000000000ebe37712433478000000002b5dbbd253c4310800000000048d64ae803a264 <|
  consChunk 288 0x8000000000000040e5ac2fb280000000000bbb0fbad269778000000001a959fbba0e02a9 <|
  0x80000000000ff87c22e224228000000000100f5041a45849800000000000000044ca3eb5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4705` pass. -/
theorem node4705_first : firstCheck 4705 node4705 = true := by
  cega

/-- The fields `13` to `24` of the node `4705` pass. -/
theorem node4705_second : fieldsCheck 13 12 4705 node4705 = true := by
  cega

/-- The stored value of the node `4706`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4706 : ℕ :=
  consChunk 288 0x7ffffffffffffbf386a793957fffffffffffe67f059665908000000000001ccd7f333fda <|
  consChunk 288 0x7ffffffffffffbb4307895398000000000000452c9b60bbc7fffffffffffff69c0f7d06d <|
  consChunk 288 0x8000000000000149e50c2c327fffffffffffffa0d728190f7fffffffffffff9eb3d4efaf <|
  consChunk 288 0x8000000000000101643c8432800000000000004cbf5afc297ffffffffffffd638aabeec3 <|
  consChunk 288 0x80000000000000fd6f9590f480000000000000574461c8f47fffffffffffff69d451e4d7 <|
  consChunk 288 0x7fffffffffffff9c6581ed487ffffffffffffee8b5d9105e80000000000000c63c456611 <|
  consChunk 288 0x7fffffffffffff6c7000a423800000000000006a5c3cbfe980000000000000bd454c3914 <|
  consChunk 288 0x80000000000000fc085c51637fffffffffffff74aa5481bc80000000000000321daf03f3 <|
  consChunk 288 0x80000004654d7a328817aaa880000002f335fdb7d545571f7fffffffffffff61b9b05a89 <|
  consChunk 288 0x80000000b1984d36ec6478588000000127c067b940ba4c0d80000002d94744571ee43734 <|
  consChunk 288 0x8000000006ced78bf9db1696800000004b9cacbc8c846b37800000008f561a410d7f1442 <|
  consChunk 288 0x800000000ea27322500103d680000000211feae8768e78e5800000002abf76f4e7ad978c <|
  consChunk 288 0x800000000519b787705523e180000000078d196665752ab380000000047901d8d5f73ec8 <|
  consChunk 288 0x800000000598a9c15ff9100e8000000000195d55d410208a800000000772b3a62823420a <|
  consChunk 288 0x8000000002182eece640caa48000000002f6479f4e03eada800000000117d0199ab54d53 <|
  consChunk 288 0x80000000000e860482f8da0f8000000002bb139331d515a380000000004849fdaaf9f34b <|
  consChunk 288 0x80000000000000426f3e3b4780000000000c7415230511088000000001a967d08ed4f3b8 <|
  0x8000000000100bc40c9fe48880000000001022bf8dc0dc5e800000000000000045b3a1b4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4706` pass. -/
theorem node4706_first : firstCheck 4706 node4706 = true := by
  cega

/-- The fields `13` to `24` of the node `4706` pass. -/
theorem node4706_second : fieldsCheck 13 12 4706 node4706 = true := by
  cega

/-- The stored value of the node `4707`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4707 : ℕ :=
  consChunk 288 0x7ffffffffffffbefe488ddc57fffffffffffe60d2a8e9fb78000000000001d246337b7e8 <|
  consChunk 288 0x7ffffffffffffba91993e98a800000000000046dd4b2d7167fffffffffffff680a39844a <|
  consChunk 288 0x8000000000000158d580f5b57fffffffffffff9b78d686c77fffffffffffff96062d7cfb <|
  consChunk 288 0x80000000000001064a48df2a800000000000004597582ad97ffffffffffffd5b2a6b8e50 <|
  consChunk 288 0x8000000000000104fba6dcf38000000000000057033e64107fffffffffffff5f9b290d79 <|
  consChunk 288 0x7fffffffffffff9368342bbe7ffffffffffffee751e963b180000000000000c631b05d39 <|
  consChunk 288 0x7fffffffffffff64d371070c8000000000000069fc9bb82d80000000000000bd6854567f <|
  consChunk 288 0x80000000000000fc2efcc5fe7fffffffffffff75369893678000000000000038f6998815 <|
  consChunk 288 0x800000046c8411c5b4d912d580000002f5d83f61c5c1bdb37fffffffffffff593b9fc423 <|
  consChunk 288 0x80000000b26a5daf9d101fc880000001281f2d94099a9c3d80000002db263fe85aac50e2 <|
  consChunk 288 0x8000000006d20e4865d1971e800000004ba9b24983f0c4a0800000008fd54a96deb5b67d <|
  consChunk 288 0x800000000e9f26a34ed992a380000000214603165d84f68f800000002af26bda228aa427 <|
  consChunk 288 0x80000000051c9c9fab22170c800000000798841c532db19a800000000477e88f1a64c107 <|
  consChunk 288 0x80000000059af8296d07d59f800000000018e273d4f4a74f80000000078000f0973fa57d <|
  consChunk 288 0x800000000217ffb9aaed95498000000002f99fde983a02df800000000115b95890e4bbb7 <|
  consChunk 288 0x80000000000e446632d5ff4e8000000002c0544adcf5496a800000000047c171d93a0a80 <|
  consChunk 288 0x8000000000000044035acae680000000000d3f14599eaca18000000001a957a5c9ba71fa <|
  0x8000000000101f2369f946408000000000103645b66548b68000000000000000469ed94c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4707` pass. -/
theorem node4707_first : firstCheck 4707 node4707 = true := by
  cega

/-- The fields `13` to `24` of the node `4707` pass. -/
theorem node4707_second : fieldsCheck 13 12 4707 node4707 = true := by
  cega

/-- The stored value of the node `4708`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4708 : ℕ :=
  consChunk 288 0x7ffffffffffffbea576f25e07fffffffffffe59655fc15258000000000001d7df9840957 <|
  consChunk 288 0x7ffffffffffffb9d20eef73e800000000000048a97d1cb737fffffffffffff67a717ad53 <|
  consChunk 288 0x8000000000000168c89d9f7e7fffffffffffff9598d7dc1c7fffffffffffff8dd74ce652 <|
  consChunk 288 0x800000000000010af20ec669800000000000003e8e21e0737ffffffffffffd527dae680a <|
  consChunk 288 0x800000000000010cb58166868000000000000056e8bd8bd47fffffffffffff54b69a119f <|
  consChunk 288 0x7fffffffffffff8a4506ca717ffffffffffffee5dde6a23980000000000000c5f1519829 <|
  consChunk 288 0x7fffffffffffff5d0cea63ab8000000000000069254eff1b80000000000000bd977a3a4e <|
  consChunk 288 0x80000000000000fc36687ab17fffffffffffff76120252e1800000000000004008ba3d72 <|
  consChunk 288 0x8000000473d58b54e4a71ab580000002f8883b408889b6aa7fffffffffffff508a64a308 <|
  consChunk 288 0x80000000b33f0fa57009f92080000001287e3917700baee280000002dd04709441fb47d6 <|
  consChunk 288 0x8000000006d571a0ad8dfc0d800000004bb6980aa6bb19e080000000905443910029d4b1 <|
  consChunk 288 0x800000000e9bc90ded95bbab80000000216baeb372abae10800000002b266b1c4a76c65c <|
  consChunk 288 0x80000000051f81e0f09affdb8000000007a46ce6d10751ed800000000476d9786ef9080a <|
  consChunk 288 0x80000000059d267e0ba88c1c8000000000186209d4da6d4180000000078d30010fbddbcf <|
  consChunk 288 0x800000000217f4a40ca53db08000000002fcf91dbb325221800000000113aab0b8c3c471 <|
  consChunk 288 0x80000000000df94cae501ec28000000002c59b9a85afe7028000000000473cffc0348914 <|
  consChunk 288 0x8000000000000045a252a5db80000000000e1c12be2e7ada8000000001a92aef1072c46a <|
  0x800000000010329ae9f41c3a80000000001049e35feef27e800000000000000047902784

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4708` pass. -/
theorem node4708_first : firstCheck 4708 node4708 = true := by
  cega

/-- The fields `13` to `24` of the node `4708` pass. -/
theorem node4708_second : fieldsCheck 13 12 4708 node4708 = true := by
  cega

/-- The stored value of the node `4709`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4709 : ℕ :=
  consChunk 288 0x7ffffffffffffbe2c14ebccf7fffffffffffe51a4d6b7abb8000000000001dda639def19 <|
  consChunk 288 0x7ffffffffffffb903b41657480000000000004a9279b79ba7fffffffffffff68ab3e710b <|
  consChunk 288 0x8000000000000179c8a9ea587fffffffffffff8f314974217fffffffffffff86305a8e99 <|
  consChunk 288 0x800000000000010f57506e858000000000000037a81930917ffffffffffffd49820328a4 <|
  consChunk 288 0x80000000000001149cb3d60b8000000000000056f7df55487fffffffffffff492148ff0c <|
  consChunk 288 0x7fffffffffffff80fd8e878c7ffffffffffffee457c4d35680000000000000c57830de8d <|
  consChunk 288 0x7fffffffffffff551e06fde48000000000000067d0ba2ce480000000000000bdd4062fe7 <|
  consChunk 288 0x80000000000000fc1fd59df57fffffffffffff77412bd5ec800000000000004753575ef7 <|
  consChunk 288 0x800000047b4293838a4eb1c380000002fb461b07e47fc4077fffffffffffff47a7628a30 <|
  consChunk 288 0x80000000b4167409beb2239b8000000128dd98dddc351a9c80000002dee1e6ff0d0c357c <|
  consChunk 288 0x8000000006d90409c9a84d28800000004bc361bcdb30ab2e8000000090d3052baad0c4d7 <|
  consChunk 288 0x800000000e985c38efdc4951800000002190ea49a7ef34f1800000002b5b79337aaa4453 <|
  consChunk 288 0x80000000052267a7fac2d09d8000000007b0d6387f55cb7c800000000475d553bc2dde32 <|
  consChunk 288 0x80000000059f35b8a75fae86800000000017dc343d65df3b80000000079a3d26bae0c94c <|
  consChunk 288 0x8000000002180f8ae70f28d48000000003005341dc743d26800000000111a4cfda9ada3f <|
  consChunk 288 0x80000000000da4c2733756828000000002cae71299bf41e5800000000046bcf0fadbebe6 <|
  consChunk 288 0x80000000000000474c792e0480000000000f0af7f00c594a8000000001a8e329cb9a8931 <|
  0x800000000010462b41033dbb8000000000105d9933c5000d800000000000000048aaacbb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4709` pass. -/
theorem node4709_first : firstCheck 4709 node4709 = true := by
  cega

/-- The fields `13` to `24` of the node `4709` pass. -/
theorem node4709_second : fieldsCheck 13 12 4709 node4709 = true := by
  cega

/-- The stored value of the node `4710`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4710 : ℕ :=
  consChunk 288 0x7ffffffffffffbd902ee6eaf7fffffffffffe498d42f10f98000000000001e39c47f43f8 <|
  consChunk 288 0x7ffffffffffffb825ce4a8c080000000000004c999530abd7fffffffffffff6b2b16f760 <|
  consChunk 288 0x800000000000018be03550e87fffffffffffff883c1965a87fffffffffffff7f1add0166 <|
  consChunk 288 0x800000000000011375a9bb3f8000000000000030e9d529e87ffffffffffffd4034edf0a2 <|
  consChunk 288 0x800000000000011cb0b79e94800000000000005733c8d63e7fffffffffffff3cd5ca77db <|
  consChunk 288 0x7fffffffffffff779387d68b7ffffffffffffee2bd54972380000000000000c4c33c5671 <|
  consChunk 288 0x7fffffffffffff4d0894d07f8000000000000065f92a464980000000000000be1f52b21e <|
  consChunk 288 0x80000000000000fbecb2521a7fffffffffffff78c8cb3763800000000000004ed59a5ed9 <|
  consChunk 288 0x8000000482cbda6c4d03e93b80000002fe120a143e550baa7fffffffffffff3e942d2498 <|
  consChunk 288 0x80000000b4f09a7540f0ba6c80000001293d586bdae50d7e80000002e0beaf2602ca340a <|
  consChunk 288 0x8000000006dcc7f1ac6cc946800000004bd011fa7b0c83f78000000091518e00f1a2aee1 <|
  consChunk 288 0x800000000e94e1b83d63581c8000000021b5b206a7d42923800000002b9199d7a1158643 <|
  consChunk 288 0x8000000005254e50444843768000000007bdc245401472e6800000000474dcbedd3262eb <|
  consChunk 288 0x8000000005a126d3f11b0e58800000000017511f2df8e5af8000000007a72489056e952f <|
  consChunk 288 0x800000000218524f8c49105e800000000303ae2a8089ef0e80000000010fa8437e181df2 <|
  consChunk 288 0x80000000000d46f090bee2358000000002d034226fd9488a80000000004641831e832ddf <|
  consChunk 288 0x80000000000000490224756c8000000000100b8a46a2b1c88000000001a881e000b3b13b <|
  0x80000000001059d528f85dd58000000000107167e0475669800000000000000049c84606

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4710` pass. -/
theorem node4710_first : firstCheck 4710 node4710 = true := by
  cega

/-- The fields `13` to `24` of the node `4710` pass. -/
theorem node4710_second : fieldsCheck 13 12 4710 node4710 = true := by
  cega

/-- The stored value of the node `4711`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4711 : ℕ :=
  consChunk 288 0x7ffffffffffffbccfb35c6227fffffffffffe411aaa597748000000000001e9c414948d5 <|
  consChunk 288 0x7ffffffffffffb73794d4ec780000000000004ec0387e84f7fffffffffffff6f3c62f782 <|
  consChunk 288 0x800000000000019f1a8684397fffffffffffff80b2db6b187fffffffffffff78a132a397 <|
  consChunk 288 0x8000000000000117485d4123800000000000002a587363bf7ffffffffffffd369386d17d <|
  consChunk 288 0x8000000000000124f1297a3180000000000000579fc318ac7fffffffffffff2fce61e517 <|
  consChunk 288 0x7fffffffffffff6e09043c187ffffffffffffee10c21900880000000000000c3cf6312c5 <|
  consChunk 288 0x7fffffffffffff44ce80c366800000000000006398b0445180000000000000be7acb5b7c <|
  consChunk 288 0x80000000000000fb9eb22ae27fffffffffffff7aad9a017580000000000000568ea4bf04 <|
  consChunk 288 0x800000048a721b35408c02c98000000300ec3bfe51a67dd57fffffffffffff35529d0063 <|
  consChunk 288 0x80000000b5cd92b7c22887eb80000001299d81b4f21d196b80000002e29ad3a4392bdd53 <|
  consChunk 288 0x8000000006e0bfcfde631075800000004bdcaaaf75e613328000000091cfdc905836f358 <|
  consChunk 288 0x800000000e915afcda0df8cb8000000021da0232b4a6c40e800000002bc8d077724a8c1f <|
  consChunk 288 0x800000000528363781e49cdc8000000007cb331d4fbba933800000000473f03685529fe4 <|
  consChunk 288 0x8000000005a2fadc16b8efc0800000000016c10a7a2349b18000000007b3e248731586de <|
  consChunk 288 0x800000000218bed66c72e97d80000000030709b4c24ee87480000000010db57820c5a807 <|
  consChunk 288 0x80000000000ce0222d40f6118000000002d580219ae3726b800000000045cae9f8f07b0b <|
  consChunk 288 0x800000000000004ac3ad54888000000000111d6b48a0de008000000001a808abfb152a3d <|
  0x8000000000106d996144b0ca8000000000108550190c431880000000000000004ae8ecc4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4711` pass. -/
theorem node4711_first : firstCheck 4711 node4711 = true := by
  cega

/-- The fields `13` to `24` of the node `4711` pass. -/
theorem node4711_second : fieldsCheck 13 12 4711 node4711 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0876
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7104` to `7111` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7104` to `7111`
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

* `node7104` to `node7111`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7104_first`, `_second` to `node7111_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7104`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7104 : ℕ :=
  consChunk 288 0x7fffffffffebb1b18a0fffcc7fffffffffde7774f655981a80000000001573bb22b5a22c <|
  consChunk 288 0x7ffffffffff74e72af1a00e180000000000c67bb178ee33580000000000cf04ac7fecfdc <|
  consChunk 288 0x800000000005b475030e387f7ffffffffffd219c69e9e54a800000000006e49eb9507976 <|
  consChunk 288 0x7ffffffffffe7e7be783a55e80000000000386cbae4bb0c87ffffffffffbf93d20a8198c <|
  consChunk 288 0x8000000000023be9adce1982800000000001b2c03fb5be187ffffffffffdca8ae7465421 <|
  consChunk 288 0x80000000000090a49b688e5a7ffffffffffdeeae0e7ea9877fffffffffffdb92f9fb6cc7 <|
  consChunk 288 0x80000000000036800dd5be717ffffffffffebeb5fecc59768000000000011d981bc2bd7b <|
  consChunk 288 0x800000000000d125d18814e380000000000054f16fe484688000000000017c22ad73443b <|
  consChunk 288 0x800000c1eb1b2a180c98dfc0800000586043fa7c3efa0d907ffffffffffffee778af13e8 <|
  consChunk 288 0x80000019b0fc2d02bbf80c788000001b3afda552942d866c800000418cc7f2a3be65ac10 <|
  consChunk 288 0x8000000148e9a3815b2e21908000000838a4cc356a9f6bf88000000be00ccf86dce91230 <|
  consChunk 288 0x8000000203b0a69c6121c1e380000002cde0cc41a77c6ebe800000051024e0573ac51eb1 <|
  consChunk 288 0x8000000072ad91f0446ff56c80000000e5a55e6e938bb3c68000000050ca992f15d60aff <|
  consChunk 288 0x80000000a2775a25359714188000000005bc906145c8c2bc80000000d772a3f709de62a4 <|
  consChunk 288 0x800000004ecd0edf981fc8b98000000031a1b48d15d55980800000000fe8fb93d55b2761 <|
  consChunk 288 0x80000000027b5325e700f27880000000501157cc4b208d7d80000000079cd96fc86fbd0a <|
  consChunk 288 0x8000000000006285fb606cfc80000000006ebd53ce7af6ce80000000233268ae7e2f3a49 <|
  0x8000000000724684f2a33b7280000000007210c83c76a5518000000000000009d840e8ba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7104` pass. -/
theorem node7104_first : firstCheck 7104 node7104 = true := by
  cega

/-- The fields `13` to `24` of the node `7104` pass. -/
theorem node7104_second : fieldsCheck 13 12 7104 node7104 = true := by
  cega

/-- The stored value of the node `7105`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7105 : ℕ :=
  consChunk 288 0x7fffffffffec294af7900e2d7fffffffffdf5fb07e2ba3ad800000000014bc98e78f823b <|
  consChunk 288 0x7ffffffffff77c5a8530fe8180000000000c13d88a356a6080000000000ca49502ace37a <|
  consChunk 288 0x800000000005949ef129365f7ffffffffffd2e4152151d62800000000006b289a9e211fe <|
  consChunk 288 0x7ffffffffffe7d246a003f608000000000036ce602ed2d0a7ffffffffffc1371f63e85a3 <|
  consChunk 288 0x8000000000022a32fcc58577800000000001aabd6942e13a7ffffffffffddaa73c30922a <|
  consChunk 288 0x8000000000008dd9047be4067ffffffffffdf80efecbcef17fffffffffffe1950c3ddb78 <|
  consChunk 288 0x800000000000306175f879c47ffffffffffecb3f048540f4800000000001193a3a4661f6 <|
  consChunk 288 0x800000000000ca8e15dedcea80000000000055097450686a80000000000175bd7c8ac3c6 <|
  consChunk 288 0x800000c5625ee3d50a00738080000059da735a2301eb73407fffffffffffff1a532dc088 <|
  consChunk 288 0x8000001a29d5d8f85a7d2fe48000001bba758db207bc2ce880000042cad157c3c0bce690 <|
  consChunk 288 0x800000014eb78e6e8ee2ce03800000085e6a3a892a70ddd68000000c19459ae6eeaf3bde <|
  consChunk 288 0x800000020cab94a8ac0b71b180000002daea750bc5cc53028000000528cb757f24ec3a7f <|
  consChunk 288 0x8000000074f9065765c74abd80000000e98f951035de77bf800000005297b52a1b9db5ae <|
  consChunk 288 0x80000000a5b9032cb299d0c78000000005b4b80218a465c080000000db19313e54a8168c <|
  consChunk 288 0x800000004ff92446dff573118000000032b0a1b7b59991258000000010385f888f33dbeb <|
  consChunk 288 0x8000000002828720ed47f9aa8000000051afde571a06cf5280000000079eecb0afa35fa2 <|
  consChunk 288 0x800000000000623187312b4080000000006eca3a0df535e08000000023c86972f5c50c05 <|
  0x80000000007571aff11061768000000000754b635a6f09ec8000000000000009cda983e8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7105` pass. -/
theorem node7105_first : firstCheck 7105 node7105 = true := by
  cega

/-- The fields `13` to `24` of the node `7105` pass. -/
theorem node7105_second : fieldsCheck 13 12 7105 node7105 = true := by
  cega

/-- The stored value of the node `7106`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7106 : ℕ :=
  consChunk 288 0x7fffffffffecafed7cdd74527fffffffffe060ea74e7ab57800000000013f62473d4a51c <|
  consChunk 288 0x7ffffffffff7b0d5a9e12dac80000000000bb6d6e5e0428780000000000c4f222a542e9d <|
  consChunk 288 0x800000000005708015face667ffffffffffd3d39e934c4bc8000000000067b7688c53b0b <|
  consChunk 288 0x7ffffffffffe7d3083115846800000000003506e68c4af287ffffffffffc309c3831c02c <|
  consChunk 288 0x80000000000216d1fd349f78800000000001a167b0ce06957ffffffffffdec3f91c4213f <|
  consChunk 288 0x8000000000008ab76a066bbc7ffffffffffe030b5eb7704f7fffffffffffe786b549a5c4 <|
  consChunk 288 0x8000000000002a4702fb7c087ffffffffffed8a3d1f7e65e80000000000113fa1a01e7c8 <|
  consChunk 288 0x800000000000c3732eb8e59780000000000054bf31ff26e58000000000016e274415f50b <|
  consChunk 288 0x800000c8c2469a694622a7208000005b4521da6fa877c0207fffffffffffff409c749a92 <|
  consChunk 288 0x8000001aa0469406973533ac8000001c37a97b286a2c0ff48000004404fb8f78d11f3940 <|
  consChunk 288 0x80000001547505cd5f6b2de680000008834aa2f58bd9d5888000000c51c9a84fecf4e538 <|
  consChunk 288 0x8000000215745ca51524094780000002e7afaebaf4489acd80000005411f0824c666190b <|
  consChunk 288 0x80000000773e77c3eb0f767680000000ed5eba14ccda27cf80000000546bf148b0a7bf8a <|
  consChunk 288 0x80000000a8ef83f9ad33551e8000000005ab98c5a74b915f80000000deab9747283ec4f6 <|
  consChunk 288 0x80000000511b5504936869188000000033bdc8950aa58fb9800000001086e6e94499dba6 <|
  consChunk 288 0x8000000002894c57c6f59995800000005348de0e31f61cd780000000079fb4b84689c2ef <|
  consChunk 288 0x80000000000061c5f60bbc0a80000000006ef0083631374b80000000245acb5d240efeba <|
  0x8000000000787eac5781f7ec8000000000786887874572df8000000000000009c21ad9d8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7106` pass. -/
theorem node7106_first : firstCheck 7106 node7106 = true := by
  cega

/-- The fields `13` to `24` of the node `7106` pass. -/
theorem node7106_second : fieldsCheck 13 12 7106 node7106 = true := by
  cega

/-- The stored value of the node `7107`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7107 : ℕ :=
  consChunk 288 0x7fffffffffed44fe120e05737fffffffffe179f0fba01dca800000000013214d79bdff25 <|
  consChunk 288 0x7ffffffffff7eba6d46eb5ef80000000000b512294b172d080000000000bf056cbfa02c7 <|
  consChunk 288 0x8000000000054842b66315c97ffffffffffd4e752e5d32ff8000000000063fa5d6a67bac <|
  consChunk 288 0x7ffffffffffe7ea09eb66bca8000000000033186c4bd5d8f7ffffffffffc509a0a9c9f0f <|
  consChunk 288 0x80000000000201de90f7a73680000000000196c9e3c515d97ffffffffffdff4010a865f6 <|
  consChunk 288 0x800000000000874204851b757ffffffffffe0f96e4074b987fffffffffffed6149320e6d <|
  consChunk 288 0x800000000000243720b1883e7ffffffffffee6d3613b4d178000000000010dddceebd60f <|
  consChunk 288 0x800000000000bbddc1970e4b8000000000005414e0a5863480000000000165682544ad7c <|
  consChunk 288 0x800000cc07c56bc3d73dbba08000005c9f0b9485505291507fffffffffffff5c2cafa279 <|
  consChunk 288 0x8000001b13e5006758792c7c8000001cb226df6a3c770300800000453a30de56b54ffe10 <|
  consChunk 288 0x800000015a1cdd78feb8f0c780000008a72487dde09c53c88000000c896642d73f9f3c9e <|
  consChunk 288 0x800000021e03ad4d8ea365d780000002f4247c74ee78650980000005590a54dbd5263461 <|
  consChunk 288 0x80000000797bc6fbe31f8d4880000000f10f79897ab643e58000000056456eac4bded04a <|
  consChunk 288 0x80000000ac181a7450ead7d18000000005a1352538e90e5280000000e22684b78a220f9c <|
  consChunk 288 0x8000000052326d02d5fd7b828000000034c821ead26e15ec8000000010d45b9e8d377699 <|
  consChunk 288 0x80000000028f9277c615b3df8000000054db145dd4c9b4bb80000000079f279719f10c46 <|
  consChunk 288 0x8000000000006143c506f30580000000006f30fe28a9c3338000000024e8f0c4edf00f30 <|
  0x80000000007b6c4de11d8d6c80000000007b6625170e33348000000000000009b59c8277

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7107` pass. -/
theorem node7107_first : firstCheck 7107 node7107 = true := by
  cega

/-- The fields `13` to `24` of the node `7107` pass. -/
theorem node7107_second : fieldsCheck 13 12 7107 node7107 = true := by
  cega

/-- The stored value of the node `7108`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7108 : ℕ :=
  consChunk 288 0x7fffffffffede7ce776f61a07fffffffffe2a9731139cbcc8000000000123f153847f9d7 <|
  consChunk 288 0x7ffffffffff82c8817e75fbc80000000000ae333599484b280000000000b88a4116f0717 <|
  consChunk 288 0x8000000000051c16a12db9a77ffffffffffd61dedea50067800000000005ff5e2df1a475 <|
  consChunk 288 0x7ffffffffffe8172dfe6c32080000000000310541150a60c7ffffffffffc7345ceba798d <|
  consChunk 288 0x800000000001eb729a0704648000000000018af09d32fa437ffffffffffe13932789e622 <|
  consChunk 288 0x800000000000837b71437aff7ffffffffffe1da30ef716a67ffffffffffff31e7c6546fb <|
  consChunk 288 0x8000000000001e37e545a81c7ffffffffffef5bbcd37189480000000000106ecaca71cfe <|
  consChunk 288 0x800000000000b3d6eff5d53b800000000000530d6128d1848000000000015b89f4e23b5b <|
  consChunk 288 0x800000cf2ffcfcf997b756c08000005de70722e2250196007fffffffffffff6eeea0d245 <|
  consChunk 288 0x8000001b844c8ae26bd40bc88000001d2980456aebe1ec5080000046696455aa4f54bb40 <|
  consChunk 288 0x800000015faa1dc326164f5f80000008c9d81558e280e55a8000000cbfea881c90d1e6ce <|
  consChunk 288 0x8000000226528f690f75e52180000003003d6d3c23e88642800000057078e832bb764e45 <|
  consChunk 288 0x800000007baee7ab0fd38e7b80000000f49eabf17fdabe708000000058224f9082fbab50 <|
  consChunk 288 0x80000000af3024cc28c574148000000005958efd726425d380000000e586cc390cf038c3 <|
  consChunk 288 0x80000000533d45f218f075448000000035ceae5811f59282800000001120890f6d9708a2 <|
  consChunk 288 0x8000000002954c131bf092f68000000056654f1050e38a8580000000079d3b2c58498dbf <|
  consChunk 288 0x80000000000060ab86253fe780000000006f8f30f5ab3d7b800000002572430368b4bbe9 <|
  0x80000000007e3983520d89d180000000007e432885f08a108000000000000009a86c3121

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7108` pass. -/
theorem node7108_first : firstCheck 7108 node7108 = true := by
  cega

/-- The fields `13` to `24` of the node `7108` pass. -/
theorem node7108_second : fieldsCheck 13 12 7108 node7108 = true := by
  cega

/-- The stored value of the node `7109`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7109 : ℕ :=
  consChunk 288 0x7fffffffffee979efec7c2c47fffffffffe3ee03e8dc6256800000000011508c17cf05da <|
  consChunk 288 0x7ffffffffff8732ba4bcbf5d80000000000a6d8b20df380880000000000b188691fe3afb <|
  consChunk 288 0x800000000004ec30ad532ec97ffffffffffd775fb216d7ae800000000005baeb92b2ff8f <|
  consChunk 288 0x7ffffffffffe85a33502a946800000000002ecfe02d05b977ffffffffffc9876857830d0 <|
  consChunk 288 0x800000000001d3a9ba325ce78000000000017dea21d02e027ffffffffffe2921c067d539 <|
  consChunk 288 0x8000000000007f66ab662fba7ffffffffffe2d1f5486f2f37ffffffffffff8b86bbc5693 <|
  consChunk 288 0x800000000000184f0a11365d7fffffffffff054a7bb3dcb1800000000000ff2f3009ba74 <|
  consChunk 288 0x800000000000ab6841b9d19c80000000000051ac30fb869c80000000000150981e21aeef <|
  consChunk 288 0x800000d2383d938f1dcc74008000005f1c04a15d6a143cc07fffffffffffff7ad76efa4e <|
  consChunk 288 0x8000001bf11d72f0874bd1248000001d9d4d7fa80d834540800000479192429341e8bf30 <|
  consChunk 288 0x80000001651804e37b696a0380000008eb4722c3cd303f0c8000000cf52781ac314ec286 <|
  consChunk 288 0x800000022e5a6262a4a7179f800000030bef9f361a6aaea980000005875724d8cfe2138a <|
  consChunk 288 0x800000007dd5e21bf812afcd80000000f809565e77478a17800000005a00bbce82c27662 <|
  consChunk 288 0x80000000b23522a8784c9f5b800000000588a7e2f69315ce80000000e8c9635b0ebdccf6 <|
  consChunk 288 0x80000000543ac6f463ec88c98000000036d0778f51e4788e80000000116b3c36ab6b188b <|
  consChunk 288 0x80000000029a6ea5bc48be118000000057e66ca1705ec020800000000799e57b250eda24 <|
  consChunk 288 0x8000000000005ffddeddbe258000000000700c74dff339c18000000025f632d9c1e692ff <|
  0x800000000080e5579e50613f800000000080fe9a9c0188a880000000000000099af4b129

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7109` pass. -/
theorem node7109_first : firstCheck 7109 node7109 = true := by
  cega

/-- The fields `13` to `24` of the node `7109` pass. -/
theorem node7109_second : fieldsCheck 13 12 7109 node7109 = true := by
  cega

/-- The stored value of the node `7110`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7110 : ℕ :=
  consChunk 288 0x7fffffffffef53a067041e5b7fffffffffe5461e5a87b99180000000001056cf41f12d88 <|
  consChunk 288 0x7ffffffffff8bf3c9405a3a0800000000009f0b4c7457c9680000000000aa08515b0e567 <|
  consChunk 288 0x800000000004b8ca323ff8db7ffffffffffd8edd9c47eaa0800000000005729ebd32d365 <|
  consChunk 288 0x7ffffffffffe8b2b705a99ad800000000002c7aea92ca95d7ffffffffffcc00035d9ab8f <|
  consChunk 288 0x800000000001baa1115b43978000000000016fc63a07e87c7ffffffffffe3fd3774d85a4 <|
  consChunk 288 0x8000000000007b0704527af47ffffffffffe3df94b9e19a67ffffffffffffe29a312ac98 <|
  consChunk 288 0x8000000000001281e604b62c7fffffffffff156c475a0f95800000000000f6aee707fc70 <|
  consChunk 288 0x800000000000a29b8fe18dd08000000000004ff55c6b56f0800000000001449f82eba186 <|
  consChunk 288 0x800000d51e0563a4d84a3300800000603d0c7d56d02c08f07fffffffffffff81de35f3a6 <|
  consChunk 288 0x8000001c59fcbbfd4d34c1488000001e0d2bb4120c26122880000048b1c061947c1fd840 <|
  consChunk 288 0x800000016a6206f18821d65b800000090b552c0acca054328000000d28f02f18eb24418e <|
  consChunk 288 0x800000023614d721bc514e41800000031730bf7aaf582b1e800000059d92437525352e64 <|
  consChunk 288 0x800000007feed463d8529eab80000000fb4ca990d7d882bb800000005bdee470d3b0ee6a <|
  consChunk 288 0x80000000b524b56b045f8a5d80000000057a817653ecf9b780000000ebeb60b5316d4632 <|
  consChunk 288 0x800000005529e41a1272a7da8000000037cc914423d971e08000000011b443a17568fe3e <|
  consChunk 288 0x80000000029ef2879630380b80000000595d5c124f0034a88000000007951d0473d7bebb <|
  consChunk 288 0x8000000000005f3b8692a461800000000070aa4a4b80cd1d80000000267438bcba83c8e5 <|
  0x8000000000836ef1137404b0800000000083979f95b1b24280000000000000098c9ebba0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7110` pass. -/
theorem node7110_first : firstCheck 7110 node7110 = true := by
  cega

/-- The fields `13` to `24` of the node `7110` pass. -/
theorem node7110_second : fieldsCheck 13 12 7110 node7110 = true := by
  cega

/-- The stored value of the node `7111`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7111 : ℕ :=
  consChunk 288 0x7ffffffffff01af5c3cbfcd37fffffffffe6b02862724e4380000000000f53063bba2614 <|
  consChunk 288 0x7ffffffffff9105fb908647c8000000000096d42db85a50a80000000000a212f500d77b1 <|
  consChunk 288 0x80000000000482207c6e27e77ffffffffffda83c0f787c4e80000000000526cc621cc603 <|
  consChunk 288 0x7ffffffffffe92036415cd3b800000000002a09210b807707ffffffffffce9b4554fa934 <|
  consChunk 288 0x800000000001a076fb42aedc80000000000160960a6559e27ffffffffffe578ed15b51c3 <|
  consChunk 288 0x80000000000076601bd52da47ffffffffffe501cdc3ac18a800000000000036d22892518 <|
  consChunk 288 0x8000000000000cd569777b4a7fffffffffff260da8edeccc800000000000ed76574fa889 <|
  consChunk 288 0x800000000000997aefc347988000000000004ded6ff90de280000000000137ae5a3b04a7 <|
  consChunk 288 0x800000d7deff3e68c40c4c0080000061493e3a4fcddd56f07fffffffffffff85f3a435f7 <|
  consChunk 288 0x8000001cbe9411079cb412a88000001e78bd4cf70f58ccc080000049c8fdecb59b84f790 <|
  consChunk 288 0x800000016f83cd3f4503b45e8000000929e74560f2eb277c8000000d5b198528fd475b66 <|
  consChunk 288 0x800000023d7bea319cca66dd8000000321f707818041846d80000005b3184e8a7a5f65ad <|
  consChunk 288 0x8000000081f7f31849677a8280000000fe66007d542f11db800000005dbb0685dde0164b <|
  consChunk 288 0x80000000b7fc9fd48bfacd6080000000056b1dae13dc72f180000000eee9f9b53689cae5 <|
  consChunk 288 0x8000000056099dcee230a6858000000038c219d08efb48118000000011fb6f6461ee2534 <|
  consChunk 288 0x8000000002a2d2caaf212071800000005ac91c674d7bba9080000000078ed91d8a7f1277 <|
  consChunk 288 0x8000000000005e6544f94b0380000000007169cf485c72b38000000026ebd508a798f7c5 <|
  0x800000000085d5925de129328000000000860d78271fe58080000000000000097d7219c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7111` pass. -/
theorem node7111_first : firstCheck 7111 node7111 = true := by
  cega

/-- The fields `13` to `24` of the node `7111` pass. -/
theorem node7111_second : fieldsCheck 13 12 7111 node7111 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

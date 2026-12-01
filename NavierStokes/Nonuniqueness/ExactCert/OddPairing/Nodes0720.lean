/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0708
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5760` to `5767` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5760` to `5767`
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

* `node5760` to `node5767`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5760_first`, `_second` to `node5767_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5760`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5760 : ℕ :=
  consChunk 288 0x8000000000000000011bc7ba8000000000000000036126e37ffffffffffffffff4d8aeb0 <|
  consChunk 288 0x800000000000000000a5ee2f7ffffffffffffffffef8bd7c7ffffffffffffffffedeadbb <|
  consChunk 288 0x7fffffffffffffffffa085088000000000000000007f5f137fffffffffffffffff733624 <|
  consChunk 288 0x80000000000000000033ecdb7fffffffffffffffffcbf2938000000000000000006b007d <|
  consChunk 288 0x7fffffffffffffffffd627e77fffffffffffffffffdd313f80000000000000000035bdad <|
  consChunk 288 0x7ffffffffffffffffff03e5d8000000000000000002d940b7ffffffffffffffffffe32d9 <|
  consChunk 288 0x7ffffffffffffffffffb22ba8000000000000000001d58467fffffffffffffffffec621e <|
  consChunk 288 0x7fffffffffffffffffed73fa7ffffffffffffffffffdd4697fffffffffffffffffe3031b <|
  consChunk 288 0x8000000000005475041b1b6080000000000fa897457870b97ffffffffffffffffffcc208 <|
  consChunk 288 0x80000000000000a4adac7de080000000000001911cdd980380000000000004f6b0d137de <|
  consChunk 288 0x80000000000001636cac1b778000000000000000d683cbc480000000000000322b345a88 <|
  consChunk 288 0x80000000000000068da27077800000000000000a7daea8708000000000000020bdd47f76 <|
  consChunk 288 0x800000000000000003da21088000000000000000d598a83f8000000000000000b58b9aa8 <|
  consChunk 288 0x800000000000000036484df58000000000000000427d8dff80000000000000007b27d3a5 <|
  consChunk 288 0x800000000000000002f3eb128000000000000000de0b3d0a80000000000000000b287eda <|
  consChunk 288 0x80000000000000003cfd87dd8000000000000000199528f1800000000000000112451ac3 <|
  consChunk 288 0x80000000000000000073962b800000000000000028766845800000000000000049c79185 <|
  0x8000000000004d42ec99131a8000000000000bd66f19fe42800000000000000007416520

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5760` pass. -/
theorem node5760_first : firstCheck 5760 node5760 = true := by
  cega

/-- The fields `13` to `24` of the node `5760` pass. -/
theorem node5760_second : fieldsCheck 13 12 5760 node5760 = true := by
  cega

/-- The stored value of the node `5761`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5761 : ℕ :=
  consChunk 288 0x800000000000000001085a248000000000000000033fa4987ffffffffffffffff527fda7 <|
  consChunk 288 0x80000000000000000097f0017fffffffffffffffff0998437ffffffffffffffffef0fe4a <|
  consChunk 288 0x7fffffffffffffffffab2ca88000000000000000007933f17fffffffffffffffff7f75e4 <|
  consChunk 288 0x8000000000000000002ef3107fffffffffffffffffd325578000000000000000006112b1 <|
  consChunk 288 0x7fffffffffffffffffdb80187fffffffffffffffffddd20f8000000000000000002f5d3e <|
  consChunk 288 0x7ffffffffffffffffff3e94d8000000000000000002a1be9800000000000000000003db9 <|
  consChunk 288 0x7ffffffffffffffffff97c6d80000000000000000019abf27fffffffffffffffffecaf76 <|
  consChunk 288 0x7fffffffffffffffffeea9b07ffffffffffffffffffc1bd07fffffffffffffffffe55013 <|
  consChunk 288 0x80000000000053b85990bd2c80000000000f86299c6a169e7ffffffffffffffffffe4a19 <|
  consChunk 288 0x80000000000000a35ff17f1d800000000000018d57d8203580000000000004ec47f5d0b6 <|
  consChunk 288 0x8000000000000160710134d28000000000000000ca2496bf80000000000000319dbbac50 <|
  consChunk 288 0x80000000000000067761ee9a800000000000000a67557ef78000000000000020614dea36 <|
  consChunk 288 0x800000000000000003d5fd8d8000000000000000d2188ea78000000000000000b3582801 <|
  consChunk 288 0x8000000000000000359098318000000000000000412cb320800000000000000077377da2 <|
  consChunk 288 0x8000000000000000020139518000000000000000dc238fa6800000000000000009f8c622 <|
  consChunk 288 0x80000000000000003c4f057a80000000000000001947b29a80000000000000010f16044d <|
  consChunk 288 0x80000000000000000070d987800000000000000027fb8167800000000000000048fb61e1 <|
  0x8000000000004d159e3226008000000000000bc83ca271dc80000000000000000733f116

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5761` pass. -/
theorem node5761_first : firstCheck 5761 node5761 = true := by
  cega

/-- The fields `13` to `24` of the node `5761` pass. -/
theorem node5761_second : fieldsCheck 13 12 5761 node5761 = true := by
  cega

/-- The stored value of the node `5762`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5762 : ℕ :=
  consChunk 288 0x800000000000000000f4e4768000000000000000031e5d687ffffffffffffffff57619ca <|
  consChunk 288 0x80000000000000000089e3a87fffffffffffffffff1a77517fffffffffffffffff035426 <|
  consChunk 288 0x7fffffffffffffffffb5e446800000000000000000730ce97fffffffffffffffff8bc36b <|
  consChunk 288 0x80000000000000000029f40a7fffffffffffffffffda65d4800000000000000000571841 <|
  consChunk 288 0x7fffffffffffffffffe0e1fd7fffffffffffffffffde6de780000000000000000028f175 <|
  consChunk 288 0x7ffffffffffffffffff79d6080000000000000000026a14f800000000000000000024e3b <|
  consChunk 288 0x7ffffffffffffffffff7d03280000000000000000015f8c27fffffffffffffffffecf9f3 <|
  consChunk 288 0x7fffffffffffffffffefe0037ffffffffffffffffffa5d427fffffffffffffffffe79f21 <|
  consChunk 288 0x80000000000052fd47fb9a9d80000000000f63e3d4b914a67fffffffffffffffffffd6a9 <|
  consChunk 288 0x80000000000000a22d385c698000000000000189cf30eb0a80000000000004e2060b288e <|
  consChunk 288 0x800000000000015d77e368338000000000000000d3e1883680000000000000313240fb72 <|
  consChunk 288 0x80000000000000066ad133de800000000000000a5d344adf80000000000000201a657a5a <|
  consChunk 288 0x800000000000000003ed20d48000000000000000d47fee068000000000000000b4464b2c <|
  consChunk 288 0x8000000000000000367da232800000000000000040a9262d8000000000000000780f334b <|
  consChunk 288 0x8000000000000000033774988000000000000000da612bdc80000000000000000b103582 <|
  consChunk 288 0x80000000000000003c2881a1800000000000000019e1e65180000000000000010c90f83e <|
  consChunk 288 0x8000000000000000006e2b35800000000000000027dcf08080000000000000004897d4b5 <|
  0x8000000000004ce837bc3d278000000000000bba0c19fd7a800000000000000007268c27

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5762` pass. -/
theorem node5762_first : firstCheck 5762 node5762 = true := by
  cega

/-- The fields `13` to `24` of the node `5762` pass. -/
theorem node5762_second : fieldsCheck 13 12 5762 node5762 = true := by
  cega

/-- The stored value of the node `5763`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5763 : ℕ :=
  consChunk 288 0x800000000000000000e444d3800000000000000003003d317ffffffffffffffff5c04cd1 <|
  consChunk 288 0x8000000000000000007e0e8f7fffffffffffffffff28f4ce7fffffffffffffffff13199f <|
  consChunk 288 0x7fffffffffffffffffbec7be8000000000000000006da0447fffffffffffffffff961afc <|
  consChunk 288 0x80000000000000000025c7de7fffffffffffffffffe05b368000000000000000004ebc94 <|
  consChunk 288 0x7fffffffffffffffffe551e87fffffffffffffffffdf103880000000000000000023a192 <|
  consChunk 288 0x7ffffffffffffffffffa9c3980000000000000000023ae3e80000000000000000003f112 <|
  consChunk 288 0x7ffffffffffffffffff683d580000000000000000012eb167fffffffffffffffffed4b02 <|
  consChunk 288 0x7ffffffffffffffffff0ea627ffffffffffffffffff8ff3f7fffffffffffffffffe99310 <|
  consChunk 288 0x8000000000005243ef56e5b680000000000f41c4e017d98d8000000000000000000113bc <|
  consChunk 288 0x80000000000000a0fd5385f8800000000000018672cd931380000000000004d7b892ad8f <|
  consChunk 288 0x800000000000015a7d43a90a8000000000000000e8f02bd68000000000000030dbe3cfdd <|
  consChunk 288 0x8000000000000006648691bd800000000000000a57eb2e03800000000000001fe1e6a52d <|
  consChunk 288 0x800000000000000004042f528000000000000000d9e4df788000000000000000b6b853cd <|
  consChunk 288 0x8000000000000000380d8854800000000000000040c8b16480000000000000007bb6b4cc <|
  consChunk 288 0x80000000000000000595aa628000000000000000d89d501980000000000000000d8772c9 <|
  consChunk 288 0x80000000000000003c57417980000000000000001ac654f680000000000000010aa542bf <|
  consChunk 288 0x8000000000000000006b8af6800000000000000027fa073b8000000000000000485259eb <|
  0x8000000000004cbaacd5cd728000000000000babd9d5b29f80000000000000000719388a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5763` pass. -/
theorem node5763_first : firstCheck 5763 node5763 = true := by
  cega

/-- The fields `13` to `24` of the node `5763` pass. -/
theorem node5763_second : fieldsCheck 13 12 5763 node5763 = true := by
  cega

/-- The stored value of the node `5764`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5764 : ℕ :=
  consChunk 288 0x800000000000000000d8b1d4800000000000000002e785e07ffffffffffffffff6047fd6 <|
  consChunk 288 0x8000000000000000007631927fffffffffffffffff3336d67fffffffffffffffff1e4f8c <|
  consChunk 288 0x7fffffffffffffffffc4617c800000000000000000697adc7fffffffffffffffff9cee5a <|
  consChunk 288 0x80000000000000000023151f7fffffffffffffffffe3fb5c8000000000000000004949b9 <|
  consChunk 288 0x7fffffffffffffffffe80d937fffffffffffffffffdfc1dc80000000000000000020519c <|
  consChunk 288 0x7ffffffffffffffffffc52ec80000000000000000021ad3680000000000000000004cd6c <|
  consChunk 288 0x7ffffffffffffffffff5e5c780000000000000000011080d7fffffffffffffffffeda9e4 <|
  consChunk 288 0x7ffffffffffffffffff1a6587ffffffffffffffffff850d27fffffffffffffffffeae3e8 <|
  consChunk 288 0x800000000000518c4130b14480000000000f1fce41bd6db080000000000000000001c07c <|
  consChunk 288 0x800000000000009faf01acff80000000000001832015e67780000000000004cd262bd1a7 <|
  consChunk 288 0x80000000000001577d8ed48f8000000000000000f5cda16d8000000000000030816ddd59 <|
  consChunk 288 0x80000000000000065cef970e800000000000000a4abb6dba800000000000001fa80f0b19 <|
  consChunk 288 0x800000000000000003ffb86b8000000000000000dca4088f8000000000000000b79f663d <|
  consChunk 288 0x800000000000000038a8fe7f800000000000000040ebc08880000000000000007e18ddb7 <|
  consChunk 288 0x80000000000000000725db178000000000000000d6b2a54080000000000000000f4c7e93 <|
  consChunk 288 0x80000000000000003c552b3180000000000000001b146462800000000000000108e1b811 <|
  consChunk 288 0x80000000000000000068f888800000000000000027f98b5f800000000000000047cf6ccf <|
  0x8000000000004c8cf733d9498000000000000b9da4064cd98000000000000000070bf752

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5764` pass. -/
theorem node5764_first : firstCheck 5764 node5764 = true := by
  cega

/-- The fields `13` to `24` of the node `5764` pass. -/
theorem node5764_second : fieldsCheck 13 12 5764 node5764 = true := by
  cega

/-- The stored value of the node `5765`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5765 : ℕ :=
  consChunk 288 0x800000000000000000d343c4800000000000000002d555fe7ffffffffffffffff641ac91 <|
  consChunk 288 0x800000000000000000732af57fffffffffffffffff3852d17fffffffffffffffff23f873 <|
  consChunk 288 0x7fffffffffffffffffc5f8c180000000000000000066e28f7fffffffffffffffff9f783b <|
  consChunk 288 0x800000000000000000222df37fffffffffffffffffe4c292800000000000000000476339 <|
  consChunk 288 0x7fffffffffffffffffe8b4d07fffffffffffffffffe0873a8000000000000000001f729b <|
  consChunk 288 0x7ffffffffffffffffffc78c280000000000000000020d2eb80000000000000000004b78e <|
  consChunk 288 0x7ffffffffffffffffff61cb38000000000000000001091a27fffffffffffffffffee1a2c <|
  consChunk 288 0x7ffffffffffffffffff202c67ffffffffffffffffff8790a7fffffffffffffffffeb6dfc <|
  consChunk 288 0x80000000000050d624c17c9080000000000efe03c93e9ca080000000000000000001bcd2 <|
  consChunk 288 0x800000000000009e320f448e800000000000017fc0c1738680000000000004c2398ad4e8 <|
  consChunk 288 0x800000000000015477ea92b18000000000000000ee6e69bc800000000000003012d5e280 <|
  consChunk 288 0x80000000000000064eb222e5800000000000000a2dcad1aa800000000000001f6201efbb <|
  consChunk 288 0x800000000000000003da93e98000000000000000d8fc03ea8000000000000000b4f7c77a <|
  consChunk 288 0x80000000000000003770d55980000000000000004084d2f780000000000000007c69e936 <|
  consChunk 288 0x8000000000000000069afbe18000000000000000d49b8b9980000000000000000ed6981e <|
  consChunk 288 0x80000000000000003bb46aa180000000000000001a60480d800000000000000106d8e208 <|
  consChunk 288 0x8000000000000000006673ae80000000000000002791d5cb800000000000000046f02904 <|
  0x8000000000004c5f214544958000000000000b8f6dddc556800000000000000006fec66c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5765` pass. -/
theorem node5765_first : firstCheck 5765 node5765 = true := by
  cega

/-- The fields `13` to `24` of the node `5765` pass. -/
theorem node5765_second : fieldsCheck 13 12 5765 node5765 = true := by
  cega

/-- The stored value of the node `5766`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5766 : ℕ :=
  consChunk 288 0x800000000000000000d3beb1800000000000000002c971487ffffffffffffffff67810db <|
  consChunk 288 0x80000000000000000074cb9c7fffffffffffffffff387a9b7fffffffffffffffff244960 <|
  consChunk 288 0x7fffffffffffffffffc3b51f80000000000000000065c8c37fffffffffffffffff9de23c <|
  consChunk 288 0x80000000000000000023004e7fffffffffffffffffe2cce280000000000000000048e6a7 <|
  consChunk 288 0x7fffffffffffffffffe75c037fffffffffffffffffe15f7880000000000000000020ecdf <|
  consChunk 288 0x7ffffffffffffffffffb1d3080000000000000000021141d80000000000000000003b935 <|
  consChunk 288 0x7ffffffffffffffffff720188000000000000000001179ff7fffffffffffffffffee9b12 <|
  consChunk 288 0x7ffffffffffffffffff2032e7ffffffffffffffffff96f757fffffffffffffffffeb38cd <|
  consChunk 288 0x80000000000050218c667b0480000000000edc6abf71a87f800000000000000000010f8b <|
  consChunk 288 0x800000000000009c957650c9800000000000017c5c2debf280000000000004b715c7af1f <|
  consChunk 288 0x80000000000001516f4b9fbd8000000000000000d82222db800000000000002f961a53cc <|
  consChunk 288 0x80000000000000063aff253e800000000000000a04bcabaa800000000000001f127a3a24 <|
  consChunk 288 0x800000000000000003aa07f28000000000000000d02c5a1e8000000000000000af75de75 <|
  consChunk 288 0x800000000000000034f7ab8780000000000000003f8ca09780000000000000007771bb11 <|
  consChunk 288 0x80000000000000000463f5268000000000000000d276f45880000000000000000c6b09b7 <|
  consChunk 288 0x80000000000000003a7a97be8000000000000000190c60f78000000000000001047acb12 <|
  consChunk 288 0x80000000000000000063fc26800000000000000026c60912800000000000000045ec1025 <|
  0x8000000000004c3164150e558000000000000b814868d0e8800000000000000006f19b9e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5766` pass. -/
theorem node5766_first : firstCheck 5766 node5766 = true := by
  cega

/-- The fields `13` to `24` of the node `5766` pass. -/
theorem node5766_second : fieldsCheck 13 12 5766 node5766 = true := by
  cega

/-- The stored value of the node `5767`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5767 : ℕ :=
  consChunk 288 0x800000000000000000d8a76b800000000000000002c255a37ffffffffffffffff6a91ac5 <|
  consChunk 288 0x80000000000000000079e7a77fffffffffffffffff34eb077fffffffffffffffff20972d <|
  consChunk 288 0x7fffffffffffffffffbe909880000000000000000065cf8a7fffffffffffffffff993633 <|
  consChunk 288 0x800000000000000000251c3c7fffffffffffffffffdecc2e8000000000000000004cf7c8 <|
  consChunk 288 0x7fffffffffffffffffe484f47fffffffffffffffffe244cd800000000000000000242861 <|
  consChunk 288 0x7ffffffffffffffffff8a26580000000000000000022298a800000000000000000020e2f <|
  consChunk 288 0x7ffffffffffffffffff8bb4180000000000000000013685e7fffffffffffffffffef27be <|
  consChunk 288 0x7ffffffffffffffffff1be757ffffffffffffffffffaff1f7fffffffffffffffffea7463 <|
  consChunk 288 0x8000000000004f6e6a39b24180000000000ebb08a7725faf7fffffffffffffffffffe3f4 <|
  consChunk 288 0x800000000000009afdabd2be80000000000001790d28623680000000000004ac02ac80c3 <|
  consChunk 288 0x800000000000014e69697dde8000000000000000c504cb83800000000000002f20ed34af <|
  consChunk 288 0x8000000000000006284ab0b08000000000000009dc280d65800000000000001ec69c91f6 <|
  consChunk 288 0x8000000000000000038c54a78000000000000000c783618d8000000000000000aa011543 <|
  consChunk 288 0x800000000000000032ce442680000000000000003e832e5c800000000000000072d73a2b <|
  consChunk 288 0x800000000000000002509e4b8000000000000000d06fbec0800000000000000009e69710 <|
  consChunk 288 0x8000000000000000391ffdc9800000000000000017fa382b8000000000000001021a5ec7 <|
  consChunk 288 0x8000000000000000006191b4800000000000000025e5bd1580000000000000004521b4a7 <|
  0x8000000000004c042398d9d18000000000000b73514219c4800000000000000006e464f7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5767` pass. -/
theorem node5767_first : firstCheck 5767 node5767 = true := by
  cega

/-- The fields `13` to `24` of the node `5767` pass. -/
theorem node5767_second : fieldsCheck 13 12 5767 node5767 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

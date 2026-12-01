/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0616
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5024` to `5031` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5024` to `5031`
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

* `node5024` to `node5031`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5024_first`, `_second` to `node5031_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5024`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5024 : ℕ :=
  consChunk 288 0x80000000000015f3c9dc73668000000000007abde0a81d1b7fffffffffff89dcfcfd47fb <|
  consChunk 288 0x8000000000000c773085d9cd7fffffffffffe399d36f5c357fffffffffffe3b80704fa7b <|
  consChunk 288 0x7ffffffffffff8f8095fb4aa80000000000006ad032b25a57fffffffffffedc367fce3cd <|
  consChunk 288 0x80000000000003443b4232017ffffffffffffcfe88426e358000000000000c57798a3ba0 <|
  consChunk 288 0x7ffffffffffffdba9d0808d47ffffffffffffc74c1e152db8000000000000773e0fb3a59 <|
  consChunk 288 0x7ffffffffffffd6fa893558c8000000000000451437131c580000000000000fc68bbbd78 <|
  consChunk 288 0x7fffffffffffff02ed1c92b58000000000000221028a38957ffffffffffffd9e9de91315 <|
  consChunk 288 0x7ffffffffffffdb43d8f16a67fffffffffffffe1d13ef58d7ffffffffffffd62ddbe0623 <|
  consChunk 288 0x800000002fa21954a6a312b380000000243e04b5579436777fffffffffffffaf98848fb8 <|
  consChunk 288 0x800000000d5e65f11ca47fa380000000052761561decfd90800000001f652aecb2fdd818 <|
  consChunk 288 0x80000000001c404482126559800000000577c8fbf0e3bca68000000001f12e1954404d21 <|
  consChunk 288 0x80000000007474a6face803e8000000001bcec7bf00c46ee8000000000e98e672c1af8ef <|
  consChunk 288 0x80000000001b211dc5d1bd318000000000f6d13e915c1c0d800000000018fa26a9646a80 <|
  consChunk 288 0x8000000000266e87efdba46e800000000024418146c53d75800000000028658603f8681d <|
  consChunk 288 0x80000000001b1d7a6528f34b80000000000d7cf285728cf080000000002932b2e7f59101 <|
  consChunk 288 0x8000000000122c9d2fbc9ee6800000000011b5d6f96c1e0b80000000001e75afe45cd6c2 <|
  consChunk 288 0x8000000000001052b6a8d20580000000000cfae77be4209c800000000015bb2cb11db297 <|
  0x8000000000020b8632bbba10800000000002ec050fe3a346800000000000000343f40825

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5024` pass. -/
theorem node5024_first : firstCheck 5024 node5024 = true := by
  cega

/-- The fields `13` to `24` of the node `5024` pass. -/
theorem node5024_second : fieldsCheck 13 12 5024 node5024 = true := by
  cega

/-- The stored value of the node `5025`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5025 : ℕ :=
  consChunk 288 0x8000000000001613f8da5d3f80000000000077d61404884c7fffffffffff8d096e729da7 <|
  consChunk 288 0x8000000000000c7b04656e317fffffffffffe41cb60215a87fffffffffffe4108191ac10 <|
  consChunk 288 0x7ffffffffffff8ef81aad1548000000000000694c6171afc7fffffffffffee23d3fe18f4 <|
  consChunk 288 0x8000000000000340ad4e86fb7ffffffffffffcf5574edef48000000000000c14ea0f89a7 <|
  consChunk 288 0x7ffffffffffffdbcacdcfb927ffffffffffffc7f63802089800000000000074b8f8ff9c5 <|
  consChunk 288 0x7ffffffffffffd7aa13024f5800000000000044761ec868580000000000000f2df004607 <|
  consChunk 288 0x7fffffffffffff0cc15b866980000000000002125f50673a7ffffffffffffda58c0c9f94 <|
  consChunk 288 0x7ffffffffffffdc7e22ccce37fffffffffffffe13a35d8c07ffffffffffffd612dccad8d <|
  consChunk 288 0x800000002497191b09e4a900800000001d6a941ef5f3a03b7fffffffffffffb984e14893 <|
  consChunk 288 0x800000000af4eaa365bcd8bb8000000003e0f00aed2d9bb28000000019a782de23f8db68 <|
  consChunk 288 0x800000000016b7d2fbd77a9180000000048f8b03e6ac5ac18000000001712fcf69fafc0f <|
  consChunk 288 0x80000000005685b3a9540759800000000173b97ec33bcde58000000000ae0f4612bd76e2 <|
  consChunk 288 0x8000000000155890e371ad0f8000000000d4d98fbda8ecf68000000000181e7ec74a8a3e <|
  consChunk 288 0x80000000001ebd38b5c6579880000000002048ece2a7f35480000000001ceb0d50fad184 <|
  consChunk 288 0x800000000014203c66b893f680000000000adadb2f5cc3798000000000257ff8e05f6923 <|
  consChunk 288 0x8000000000112fd2e3f82b1180000000000e74d8233ce98b80000000001a64f4bcc4b975 <|
  consChunk 288 0x8000000000000fa81e98e4bd80000000000c543698c2f27f8000000000110be9ea58e672 <|
  0x800000000001ca3b58029919800000000002b5a5b7c7132880000000000000032e38659d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5025` pass. -/
theorem node5025_first : firstCheck 5025 node5025 = true := by
  cega

/-- The fields `13` to `24` of the node `5025` pass. -/
theorem node5025_second : fieldsCheck 13 12 5025 node5025 = true := by
  cega

/-- The stored value of the node `5026`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5026 : ℕ :=
  consChunk 288 0x8000000000001621195102ca80000000000074deec26b9697fffffffffff9030b5a93b3c <|
  consChunk 288 0x8000000000000c72e7414baa7fffffffffffe4a56b9189ce7fffffffffffe4775591d8e2 <|
  consChunk 288 0x7ffffffffffff8ee53fa30858000000000000678996ca1197fffffffffffee860f7250f5 <|
  consChunk 288 0x8000000000000339bb218c847ffffffffffffcefcdf124508000000000000bd0decb8e31 <|
  consChunk 288 0x7ffffffffffffdc0c0de54e67ffffffffffffc8bd4698d5d800000000000072305182afc <|
  consChunk 288 0x7ffffffffffffd85c00c4c89800000000000043b2396736980000000000000ea4e89afbf <|
  consChunk 288 0x7fffffffffffff15d804d688800000000000020381d8edc27ffffffffffffdadad4a5578 <|
  consChunk 288 0x7ffffffffffffddb2e0ae8997fffffffffffffe1517384ec7ffffffffffffd61ada932f2 <|
  consChunk 288 0x800000001bf21bfd424e8d568000000017feaded481056387fffffffffffffc30f2c4860 <|
  consChunk 288 0x8000000008fab3693dad663f8000000002e5a1928ece02908000000014f62a9757e6c6f4 <|
  consChunk 288 0x800000000013207165ccb5d08000000003ced92ffda3120b80000000010fbdc2284be1c8 <|
  consChunk 288 0x80000000003f7d42698b64ca80000000013713555016dd3c8000000000807b398a36c4bc <|
  consChunk 288 0x800000000010c8c3c03d96658000000000b7fa713cf28bb68000000000173ce372f1f9d3 <|
  consChunk 288 0x8000000000189db90296efc480000000001cbf4ce2d298698000000000145ba4689b7216 <|
  consChunk 288 0x80000000000ebb4358f80fe7800000000008bfa8c001a7f980000000002235da2236310e <|
  consChunk 288 0x80000000001035f0a27a9b7780000000000bd93147309925800000000016dcc79463c044 <|
  consChunk 288 0x8000000000000f040f12370680000000000bb472a4bc001880000000000d4678646cba2c <|
  0x8000000000018fce1e3391e08000000000028a2cb1a5ce468000000000000003191ed637

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5026` pass. -/
theorem node5026_first : firstCheck 5026 node5026 = true := by
  cega

/-- The fields `13` to `24` of the node `5026` pass. -/
theorem node5026_second : fieldsCheck 13 12 5026 node5026 = true := by
  cega

/-- The stored value of the node `5027`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5027 : ℕ :=
  consChunk 288 0x800000000000161aee16e87d80000000000071d96bf7fc567fffffffffff9353775cd4e7 <|
  consChunk 288 0x8000000000000c5f7a64f9e27fffffffffffe534538866127fffffffffffe4ebb32aaca5 <|
  consChunk 288 0x7ffffffffffff8f433e3fdb38000000000000658e2d2b49e7fffffffffffeeea76c0dc2a <|
  consChunk 288 0x800000000000032fdc27c1147ffffffffffffcedf341c2dd8000000000000b8b46148eea <|
  consChunk 288 0x7ffffffffffffdc6e05c33227ffffffffffffc99f7de84f780000000000006fa180fb411 <|
  consChunk 288 0x7ffffffffffffd910f45a3c3800000000000042cb176696d80000000000000e27faac62c <|
  consChunk 288 0x7fffffffffffff1e626ebd0480000000000001f44a18e8567ffffffffffffdb6ed4ef1f8 <|
  consChunk 288 0x7ffffffffffffdee3ee17cb37fffffffffffffe1f500b8757ffffffffffffd6435868153 <|
  consChunk 288 0x80000000153973636e9ec7fb8000000013b82ef2e0d475cb7fffffffffffffcc2ca6b105 <|
  consChunk 288 0x80000000075cb0463abbf4af800000000225d00dd13b94d980000000112277a43ed60a65 <|
  consChunk 288 0x800000000010f031077585c980000000032f3b3d6f166ad58000000000c64ddcdd571cde <|
  consChunk 288 0x80000000002df7046758456e800000000104e4e6f3c908ed80000000005de7231622917f <|
  consChunk 288 0x80000000000d335f3d31b28f80000000009f7459d3a4c92180000000001652ac8cc40803 <|
  consChunk 288 0x800000000013c176cf1dab598000000000199a7adc439dd980000000000e17cf44114f92 <|
  consChunk 288 0x80000000000a9f27453ca17b8000000000071157fbe6b11480000000001f488d9a4ba001 <|
  consChunk 288 0x80000000000f414c99c468de800000000009c2fb92f7f378800000000013cd609af49c96 <|
  consChunk 288 0x8000000000000e666c2f37ad80000000000b1be22eb0bce480000000000a424eb496461f <|
  0x8000000000015bb44b84bb278000000000026593858b85e1800000000000000304a4675d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5027` pass. -/
theorem node5027_first : firstCheck 5027 node5027 = true := by
  cega

/-- The fields `13` to `24` of the node `5027` pass. -/
theorem node5027_second : fieldsCheck 13 12 5027 node5027 = true := by
  cega

/-- The stored value of the node `5028`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5028 : ℕ :=
  consChunk 288 0x8000000000001601f104a18c8000000000006ec79315a3807fffffffffff9671887d84fb <|
  consChunk 288 0x8000000000000c4197a5b6837fffffffffffe5c9585e14717fffffffffffe56c7305e660 <|
  consChunk 288 0x7ffffffffffff900ac389a9980000000000006361305acb27fffffffffffef5120404932 <|
  consChunk 288 0x800000000000032382778ed77ffffffffffffcefac4c071f8000000000000b4431dadf13 <|
  consChunk 288 0x7ffffffffffffdcefbacd6cc7ffffffffffffca9a6fccd1780000000000006d0b6b1380f <|
  consChunk 288 0x7ffffffffffffd9c9388abc9800000000000041c3f195ed180000000000000db45042413 <|
  consChunk 288 0x7fffffffffffff26870b525d80000000000001e4a9c982c87ffffffffffffdc131a41177 <|
  consChunk 288 0x7ffffffffffffe01260b772e7fffffffffffffe3062a5b107ffffffffffffd6897dee087 <|
  consChunk 288 0x800000001008acfef5df8d4e80000000105f702b685e07fe7fffffffffffffd4d512543c <|
  consChunk 288 0x80000000060ac35712844ca7800000000194b22a4c8b6829800000000e051bf054dc59d8 <|
  consChunk 288 0x80000000000fbbc9e3e059b98000000002ab2dbddf2f692380000000008f8f5202b15e32 <|
  consChunk 288 0x800000000020cc51d93679938000000000db69aa119ad5d1800000000043f0c737661645 <|
  consChunk 288 0x80000000000a65506e4792f780000000008aa1064849ae778000000000155fb0a59fc119 <|
  consChunk 288 0x80000000000fe7fc6fcbec97800000000016d0c06ad4c5a28000000000099cb4a10d3b22 <|
  consChunk 288 0x800000000007897dcf066d05800000000005ba87171eb0da80000000001cad694a86cdde <|
  consChunk 288 0x80000000000e53c77a90fd2d8000000000081816b41e0818800000000011283f19b14e43 <|
  consChunk 288 0x8000000000000dcf15574b5680000000000a8aa8b154105b800000000007dce7006cf015 <|
  0x8000000000012d68029da34880000000000259ef666adfaa8000000000000002f0c5e9a9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5028` pass. -/
theorem node5028_first : firstCheck 5028 node5028 = true := by
  cega

/-- The fields `13` to `24` of the node `5028` pass. -/
theorem node5028_second : fieldsCheck 13 12 5028 node5028 = true := by
  cega

/-- The stored value of the node `5029`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5029 : ℕ :=
  consChunk 288 0x80000000000015d720efe08a8000000000006bac0ba35dc87fffffffffff998a2958bc7b <|
  consChunk 288 0x8000000000000c1a3d20e9bd7fffffffffffe6640f28e4607fffffffffffe5f834dd74d9 <|
  consChunk 288 0x7ffffffffffff9132cb41c6580000000000006109fbee62f7fffffffffffefb9ee4c6a5e <|
  consChunk 288 0x800000000000031518d60c2b7ffffffffffffcf4c59d93588000000000000afbcd90afd5 <|
  consChunk 288 0x7ffffffffffffdd8f2af85787ffffffffffffcbab46bb39c80000000000006a6e12ea44d <|
  consChunk 288 0x7ffffffffffffda84d578bd3800000000000040a0660e1be80000000000000d47a4bb0d7 <|
  consChunk 288 0x7fffffffffffff2e62fab78780000000000001d4a0089a787ffffffffffffdcc5bffcb61 <|
  consChunk 288 0x7ffffffffffffe13eb5ac26f7fffffffffffffe46996fb5c7ffffffffffffd6ea4237151 <|
  consChunk 288 0x800000000c0d8fa8bf4e7f7b800000000dc5fd944c6638fe7fffffffffffffdd02869ee7 <|
  consChunk 288 0x8000000004f7626915b54fff800000000127ed5ccedfa6e3800000000b7d30c87ef44a67 <|
  consChunk 288 0x80000000000f312c2930bb6180000000023e05411d539be48000000000673a7e8addd80c <|
  consChunk 288 0x8000000000170bbc86867a3b8000000000b923cdda9ed4fc800000000030aa56c3b379e6 <|
  consChunk 288 0x800000000008350e5af81bef800000000078f0fd86c918be8000000000146563690ff1a1 <|
  consChunk 288 0x80000000000cdcc817c20f0380000000001458ede1b2e7c5800000000006801507be1a22 <|
  consChunk 288 0x800000000005433efabddb44800000000004a9bf404ecaec80000000001a5ad8f13f1b2b <|
  consChunk 288 0x80000000000d6ed64385972a800000000006c33ea54feb7780000000000ee02d7a4ee8b3 <|
  consChunk 288 0x8000000000000d3de5e91bda80000000000a00cb7dd1767e800000000005f9147d89c2c7 <|
  0x80000000000104689f31ab928000000000024eaeb632e3e18000000000000002dd7ffba5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5029` pass. -/
theorem node5029_first : firstCheck 5029 node5029 = true := by
  cega

/-- The fields `13` to `24` of the node `5029` pass. -/
theorem node5029_second : fieldsCheck 13 12 5029 node5029 = true := by
  cega

/-- The stored value of the node `5030`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5030 : ℕ :=
  consChunk 288 0x800000000000159bd85b59118000000000006889e7268a2b7fffffffffff9c9c365b297b <|
  consChunk 288 0x8000000000000bea7ce658217fffffffffffe703d1c09b8a7fffffffffffe68d78429887 <|
  consChunk 288 0x7ffffffffffff92b150ebf4180000000000005e8fef05eaa7ffffffffffff0249e58ff53 <|
  consChunk 288 0x8000000000000305017046027ffffffffffffcfcfb2487fe8000000000000ab255d3b4e5 <|
  consChunk 288 0x7ffffffffffffde49a2999587ffffffffffffcccef51a0b6800000000000067ca4d35cf1 <|
  consChunk 288 0x7ffffffffffffdb43a1b444180000000000003f6442e46e480000000000000ce031ac00e <|
  consChunk 288 0x7fffffffffffff360b81691180000000000001c435aa826c7ffffffffffffdd84c1e9923 <|
  consChunk 288 0x7ffffffffffffe268f8078677fffffffffffffe6074346dc7ffffffffffffd7628d623dc <|
  consChunk 288 0x8000000009055ab6a253f5a1800000000bc55e8abd02e19f7fffffffffffffe4b141d804 <|
  consChunk 288 0x8000000004173ed53573f3b78000000000d732bb1534b4d380000000096f54968b22b757 <|
  consChunk 288 0x80000000000f12bdbec4d6958000000001e3d3095b675937800000000049e5abdc4e4d1d <|
  consChunk 288 0x80000000000ff140d7b7c38380000000009cd2ffc506ec8980000000002287ea1e75605e <|
  consChunk 288 0x800000000006810fad0a4567800000000069e91d9b1b879b800000000013662783b0c9c5 <|
  consChunk 288 0x80000000000a755e620024bb8000000000122a696f154b198000000000046c9183e1abbf <|
  consChunk 288 0x8000000000039f3d62d91ef6800000000003d0d2bc36a54e800000000018485113b9ff57 <|
  consChunk 288 0x80000000000c938ddda2f5ac800000000005b33d0aca38d680000000000ce93ccc4fe272 <|
  consChunk 288 0x8000000000000cb2b5df98f08000000000097e367444b4708000000000047e5e2be61821 <|
  0x800000000000e03b8e8c3bd980000000000243cc5767b1fe8000000000000002cacf140f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5030` pass. -/
theorem node5030_first : firstCheck 5030 node5030 = true := by
  cega

/-- The fields `13` to `24` of the node `5030` pass. -/
theorem node5030_second : fieldsCheck 13 12 5030 node5030 = true := by
  cega

/-- The stored value of the node `5031`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5031 : ℕ :=
  consChunk 288 0x8000000000001551ac11bb89800000000000656468dc436b7fffffffffff9fa64f50987d <|
  consChunk 288 0x8000000000000bb370299a357fffffffffffe7a7d3e67a9b7fffffffffffe72ab0372fac <|
  consChunk 288 0x7ffffffffffff947bda9fece80000000000005bfa32dfb7f7ffffffffffff090d539cc86 <|
  consChunk 288 0x80000000000002f39530b03e7ffffffffffffd07fe7cadca8000000000000a6811b722f7 <|
  consChunk 288 0x7ffffffffffffdf1c01300377ffffffffffffce025a87e62800000000000065218034988 <|
  consChunk 288 0x7ffffffffffffdc054ff1f2c80000000000003e135d379fe80000000000000c7c9c415db <|
  consChunk 288 0x7fffffffffffff3d8f63db1080000000000001b37a32d6817ffffffffffffde4e1361d87 <|
  consChunk 288 0x7ffffffffffffe390e10cdd67fffffffffffffe7ca6e34fa7ffffffffffffd7ef51e2ca6 <|
  consChunk 288 0x8000000006ba4d12d484f1a8800000000a3df4d7e6168d627fffffffffffffebdf76f7fc <|
  consChunk 288 0x800000000360f49ac386825f80000000009be6df2d443ab28000000007c4dd36b2bc761b <|
  consChunk 288 0x80000000000f333fffaac6268000000001994ba977a13c01800000000034decf5fb18774 <|
  consChunk 288 0x80000000000adf2b89bb019e8000000000856be5bf4ef11f8000000000184f042378e6d8 <|
  consChunk 288 0x8000000000052e70498ac14580000000005d203d7d176f2680000000001264cd19857f45 <|
  consChunk 288 0x8000000000088f97c755c4128000000000103d3868dbc7c28000000000031e4c203d1e9a <|
  consChunk 288 0x80000000000278b8f48bdb2b800000000003244f40f25c648000000000166e3e6eef86c7 <|
  consChunk 288 0x80000000000bc2af46296549800000000004da353e4a855480000000000b38ba29e50fb7 <|
  consChunk 288 0x8000000000000c2d5a6f5c6480000000000902c093a3370780000000000358625082c848 <|
  0x800000000000ca3a73cde64d8000000000023943986e7bd28000000000000002b8af8908

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5031` pass. -/
theorem node5031_first : firstCheck 5031 node5031 = true := by
  cega

/-- The fields `13` to `24` of the node `5031` pass. -/
theorem node5031_second : fieldsCheck 13 12 5031 node5031 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

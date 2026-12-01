/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0093
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `840` to `847` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `840` to `847`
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

* `node0840` to `node0847`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0840_first`, `_second` to `node0847_first`, `_second`: the two tests of a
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

/-- The stored value of the node `840`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0840 : ℕ :=
  consChunk 288 0x8000000000001db3580de1398000000000006df5b12cb97f7fffffffffff8457f02509dc <|
  consChunk 288 0x800000000000197a697107307fffffffffffeae48b8cef157fffffffffffdfe5b63d6a0d <|
  consChunk 288 0x7ffffffffffff0c2c96e8e3e8000000000000a927cc1cc227ffffffffffff9958d339835 <|
  consChunk 288 0x800000000000043836f9d20a7ffffffffffffcd80dc63adf80000000000008dc899bd4d2 <|
  consChunk 288 0x7fffffffffffffb8567ef7657ffffffffffffcb98149391a8000000000000a0b87672088 <|
  consChunk 288 0x7ffffffffffffd966373b1e780000000000005949c96ad6a8000000000000247b00ca342 <|
  consChunk 288 0x7ffffffffffffde6251f10968000000000000454a99684fc7fffffffffffff581b604c42 <|
  consChunk 288 0x7ffffffffffffc6e495b200a7ffffffffffffdc6ad000f4a7ffffffffffffe9540de12f4 <|
  consChunk 288 0x8000000003399549ad5e3e5980000000053350e0723de14c7ffffffffffffd0d4fb7ce9e <|
  consChunk 288 0x800000000096f49649a63340800000000015e7d5a4596f5d8000000000a06d2947e47476 <|
  consChunk 288 0x80000000002a00d25ea2f1b1800000000092552906c7de6c8000000000e4eb7acb1930b9 <|
  consChunk 288 0x8000000000258ecaa605b75180000000000b6c688821fcba800000000035678cb3dcde07 <|
  consChunk 288 0x8000000000010160de27e9bb80000000003b4ea85cf6b73680000000000524e2de246b3a <|
  consChunk 288 0x8000000000107fc1f48c314280000000000ee9dea27c9b0a80000000001b58fe22761c58 <|
  consChunk 288 0x800000000011a318a685849380000000000d9e91d1ef677d800000000007747935a9f770 <|
  consChunk 288 0x80000000000732a96909b8ce8000000000125e4b9544886780000000000d1e12af1744df <|
  consChunk 288 0x8000000000000caf8ff634e080000000001ac671f93f0ec980000000000b28ca0b9bb3e0 <|
  0x800000000000ecaae042f4fe800000000002014aecda507d8000000000000002ce2e3455

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `840` pass. -/
theorem node0840_first : firstCheck 840 node0840 = true := by
  cega

/-- The fields `13` to `24` of the node `840` pass. -/
theorem node0840_second : fieldsCheck 13 12 840 node0840 = true := by
  cega

/-- The stored value of the node `841`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0841 : ℕ :=
  consChunk 288 0x8000000000001eb690527de28000000000007014ab620e1a7fffffffffff808baa1ff43a <|
  consChunk 288 0x8000000000001a51edfb486a7fffffffffffea7dd84f91d17fffffffffffdf293b02677d <|
  consChunk 288 0x7ffffffffffff026c372d1db8000000000000abddae87a247ffffffffffff9a65f006ce2 <|
  consChunk 288 0x800000000000047753141ca87ffffffffffffcc3f139ae6680000000000008eb580019a3 <|
  consChunk 288 0x7fffffffffffffdb6e9540257ffffffffffffc9ea33c72598000000000000a522b5c8b23 <|
  consChunk 288 0x7ffffffffffffd5828c98e0680000000000005bdd0f93460800000000000025f0fa43ea1 <|
  consChunk 288 0x7ffffffffffffdbd5c1a906e800000000000045b224aaf627fffffffffffff4d455e8e28 <|
  consChunk 288 0x7ffffffffffffc43f579bd277ffffffffffffdd9265c95327ffffffffffffe95300471b0 <|
  consChunk 288 0x80000000033b5950140c67ab8000000005306489304f45777ffffffffffffcf785006d95 <|
  consChunk 288 0x80000000009244ce8e7386028000000000154917776134b88000000000a3d4c1917e077b <|
  consChunk 288 0x80000000002a96d32f4f7103800000000094bc9eac291da08000000000e30223ee40be57 <|
  consChunk 288 0x80000000002422de6da6ee0480000000000b674b8e15df24800000000038d950f50822cf <|
  consChunk 288 0x800000000000f7feb639302980000000003a00d7b5938aa28000000000052b1d1d3194ba <|
  consChunk 288 0x800000000010601e5fc6da6480000000000ea394dea2427180000000001cc44e5d1788c5 <|
  consChunk 288 0x800000000010653497caf82480000000000d824add1d4ce08000000000084e2237f0be25 <|
  consChunk 288 0x8000000000067657bdd5edd4800000000012b14df8bd471d80000000000d7e1734aa6fce <|
  consChunk 288 0x8000000000000cff98fc3ac580000000001a1c86bfffe4d380000000000c04d4cabeec7e <|
  0x800000000000ecd2bad27a108000000000020a7acfdea9cb8000000000000002d2f0f6f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `841` pass. -/
theorem node0841_first : firstCheck 841 node0841 = true := by
  cega

/-- The fields `13` to `24` of the node `841` pass. -/
theorem node0841_second : fieldsCheck 13 12 841 node0841 = true := by
  cega

/-- The stored value of the node `842`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0842 : ℕ :=
  consChunk 288 0x8000000000001fc25c68dcde800000000000724349f5e7537fffffffffff7ca45a9d1e87 <|
  consChunk 288 0x8000000000001b2dd0f7daab7fffffffffffea116b558be87fffffffffffde69aa9bf9ba <|
  consChunk 288 0x7fffffffffffef844e15c7718000000000000aea0c243a357ffffffffffff9b769f1c7ea <|
  consChunk 288 0x80000000000004ba4954f4167ffffffffffffcac51e50d0e80000000000008f73fa0ccea <|
  consChunk 288 0x800000000000000027c709f07ffffffffffffc8271c5f9798000000000000a97f8c1a6be <|
  consChunk 288 0x7ffffffffffffd166b04b77180000000000005e9d6266d4980000000000002758d8646f1 <|
  consChunk 288 0x7ffffffffffffd937e3605ab800000000000045e2c4d299c7fffffffffffff415f43c613 <|
  consChunk 288 0x7ffffffffffffc18e4678ec17ffffffffffffdeeece5fd5b7ffffffffffffe933d138959 <|
  consChunk 288 0x80000000033cd4906a12340380000000052d120c6e5c685f7ffffffffffffce380f422a4 <|
  consChunk 288 0x80000000008d93d0f2fd91b4800000000014c370acc7f6818000000000a730824bcd6e70 <|
  consChunk 288 0x80000000002b29894960d71e800000000096f88264d0a3ca8000000000e0e1dd81c576fa <|
  consChunk 288 0x800000000022aabf8fb8e18280000000000b8fb69ac3627480000000003c57f793cefa09 <|
  consChunk 288 0x800000000000ef774d33e0ce8000000000388ddbfbd1c16f80000000000546660f880e2d <|
  consChunk 288 0x800000000010414d755ce34b80000000000e51a73c1d4d5c80000000001e2eec01042fd1 <|
  consChunk 288 0x80000000000f2d26e95c032580000000000d6521f01f33478000000000093f0da90da230 <|
  consChunk 288 0x800000000005cbf047364104800000000012f0e87ae8e78c80000000000dd91edb1be20f <|
  consChunk 288 0x8000000000000d51ea1a9c548000000000195e8f034802ca80000000000cdb7a392bdebe <|
  0x800000000000eceff7d317d480000000000213e4ee54ff698000000000000002d77fa17f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `842` pass. -/
theorem node0842_first : firstCheck 842 node0842 = true := by
  cega

/-- The fields `13` to `24` of the node `842` pass. -/
theorem node0842_second : fieldsCheck 13 12 842 node0842 = true := by
  cega

/-- The stored value of the node `843`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0843 : ℕ :=
  consChunk 288 0x80000000000020d6ea7d5b588000000000007482950f0bb17fffffffffff78a138512549 <|
  consChunk 288 0x8000000000001c0e06a726c77fffffffffffe99eea0cb62f7fffffffffffdda6dcacc0c9 <|
  consChunk 288 0x7fffffffffffeedb59012b5c8000000000000b171fe6a7ae7ffffffffffff9c8730bb1cc <|
  consChunk 288 0x800000000000050125b4888d7ffffffffffffc90e91e1aef800000000000090031067f05 <|
  consChunk 288 0x800000000000002659f12ef77ffffffffffffc64e03a5b768000000000000adcb022b8f8 <|
  consChunk 288 0x7ffffffffffffcd13c46b1138000000000000618ce87e664800000000000028b007b1b40 <|
  consChunk 288 0x7ffffffffffffd68ae77ddb5800000000000045d91f61af67fffffffffffff345d4c54b2 <|
  consChunk 288 0x7ffffffffffffbed4add90797ffffffffffffe08138d514c7ffffffffffffe8f21727590 <|
  consChunk 288 0x80000000033e03a8ca3b8c3780000000052958f5185c35577ffffffffffffcd18232c8d9 <|
  consChunk 288 0x800000000088e31abe30a90b80000000001456c82fa47b9c8000000000aa7f6ec05806d3 <|
  consChunk 288 0x80000000002bb8c4ccf238a280000000009906447dc874578000000000de8c35f9967816 <|
  consChunk 288 0x80000000002128ed16f1775080000000000be5ca78ee712380000000003fe05069d63ca6 <|
  consChunk 288 0x800000000000e7d0a9e6bbe2800000000036f800f2e7a59180000000000575e29415d297 <|
  consChunk 288 0x8000000000102408dfdd016a80000000000df4908c19fb2380000000001f95bbdeae2ce8 <|
  consChunk 288 0x80000000000dfea26963b15a80000000000d471d91ca94ae80000000000a44a40770fc40 <|
  consChunk 288 0x80000000000534b3507317c38000000000131d515c6d22f480000000000e2dd345a1468a <|
  consChunk 288 0x8000000000000da69dd4d8158000000000188dcfc7d098f780000000000daaa31168020f <|
  0x800000000000ed029e75bbd08000000000021d6f1682b3ef8000000000000002dbd824fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `843` pass. -/
theorem node0843_first : firstCheck 843 node0843 = true := by
  cega

/-- The fields `13` to `24` of the node `843` pass. -/
theorem node0843_second : fieldsCheck 13 12 843 node0843 = true := by
  cega

/-- The stored value of the node `844`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0844 : ℕ :=
  consChunk 288 0x80000000000021f46656270980000000000076d3a2fb28467fffffffffff7481753f5379 <|
  consChunk 288 0x8000000000001cf280ba3a327fffffffffffe925f88edb1e7fffffffffffdce0a6a65fb9 <|
  consChunk 288 0x7fffffffffffee2bd834a3f18000000000000b45261d9f2d7ffffffffffff9d93c00a7db <|
  consChunk 288 0x800000000000054bf0b9251c7ffffffffffffc71705e80f180000000000009061f28f3d0 <|
  consChunk 288 0x800000000000004dd8704b867ffffffffffffc45e20347168000000000000b200ffa41fd <|
  consChunk 288 0x7ffffffffffffc88b4c12906800000000000064adad6cfc4800000000000029f3ec012d4 <|
  consChunk 288 0x7ffffffffffffd3d13079d7880000000000004592037f2997fffffffffffff2633c06eb0 <|
  consChunk 288 0x7ffffffffffffbc1616381eb7ffffffffffffe24a88bb5937ffffffffffffe88955160d2 <|
  consChunk 288 0x80000000033ee354890f79e3800000000525390c52a577707ffffffffffffcc1c83df24f <|
  consChunk 288 0x800000000084342b32a04d0880000000001402ec205a76a38000000000adc096a0acbac1 <|
  consChunk 288 0x80000000002c4455b05964e980000000009ae37a38b617018000000000dc02e541024496 <|
  consChunk 288 0x80000000001f9ffac1fd4e5480000000000c695c13b5eadc8000000000436f1ed9e4f2a5 <|
  consChunk 288 0x800000000000e10f18f653c680000000003541d2451adabd800000000005b8974b18a4d2 <|
  consChunk 288 0x80000000001008fda6aa1b6180000000000d8ce612f2f1dd800000000020f59e3fd3301a <|
  consChunk 288 0x80000000000cdd3985e99f3380000000000d284476f8171b80000000000b5c1ac138fe91 <|
  consChunk 288 0x800000000004b1a58cbfb06c8000000000133700851a604b80000000000e7aeaac1ec1d4 <|
  consChunk 288 0x8000000000000dfdd006d528800000000017abc5077d42df80000000000e7060177ab999 <|
  0x800000000000ed0a9db13cd4800000000002271912d2c63b8000000000000002dff86d77

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `844` pass. -/
theorem node0844_first : firstCheck 844 node0844 = true := by
  cega

/-- The fields `13` to `24` of the node `844` pass. -/
theorem node0844_second : fieldsCheck 13 12 844 node0844 = true := by
  cega

/-- The stored value of the node `845`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0845 : ℕ :=
  consChunk 288 0x800000000000231afb5054eb800000000000793799cae5ba7fffffffffff70443c5ca3e7 <|
  consChunk 288 0x8000000000001ddb2fc713f67fffffffffffe8a6382410607fffffffffffdc16da42107b <|
  consChunk 288 0x7fffffffffffed75c2f5116d8000000000000b742fc9900f7ffffffffffff9e9820294a7 <|
  consChunk 288 0x800000000000059aafe85f4d7ffffffffffffc4da0acee71800000000000090900a6a2df <|
  consChunk 288 0x8000000000000076717a34b77ffffffffffffc256aabcac88000000000000b61d59cbb90 <|
  consChunk 288 0x7ffffffffffffc3cf26bdfba80000000000006801a3c7e3d80000000000002b21de6a692 <|
  consChunk 288 0x7ffffffffffffd10d55d93888000000000000450a7826c777fffffffffffff16d7028141 <|
  consChunk 288 0x7ffffffffffffb9563fd63837ffffffffffffe44b54db0ca7ffffffffffffe7f4fcd5ba5 <|
  consChunk 288 0x80000000033f70b60316f6a7800000000520b1ffafbd18a77ffffffffffffcb492f6749e <|
  consChunk 288 0x80000000007f8899f1f1cb60800000000013c7927d037dd08000000000b0f2f5c6972358 <|
  consChunk 288 0x80000000002ccc0feb6ebb1a80000000009c8df5fbb89e438000000000d947ad70f1381e <|
  consChunk 288 0x80000000001e12928c72776480000000000d19f60c34ff1d80000000004701112e1e78b8 <|
  consChunk 288 0x800000000000db3519bd76308000000000336e0fb48d3c8c8000000000060d68fc5e41fd <|
  consChunk 288 0x80000000000ff0ca559d062680000000000d1b5726d9d7bb8000000000224b7af577a900 <|
  consChunk 288 0x80000000000bcc51002f27cf80000000000d089d65826aea80000000000c827a20fa9d5f <|
  consChunk 288 0x800000000004438c9f9f0ebf8000000000133eadf9f6dc2c80000000000ebf2d28830dfb <|
  consChunk 288 0x8000000000000e579deae26c800000000016ba1ca8ce3d5c80000000000f2aefb9d969d1 <|
  0x800000000000ed07bd00088a80000000000230e2a65688ca8000000000000002edf6030e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `845` pass. -/
theorem node0845_first : firstCheck 845 node0845 = true := by
  cega

/-- The fields `13` to `24` of the node `845` pass. -/
theorem node0845_second : fieldsCheck 13 12 845 node0845 = true := by
  cega

/-- The stored value of the node `846`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0846 : ℕ :=
  consChunk 288 0x800000000000244ad65f9a618000000000007bafb123c8077fffffffffff6be8af4b9bec <|
  consChunk 288 0x8000000000001ec804d3de4b7fffffffffffe81f45b8cc357fffffffffffdb4943d0c72a <|
  consChunk 288 0x7fffffffffffecb912ae170d8000000000000ba44f8a1a7f7ffffffffffff9f8fc7888da <|
  consChunk 288 0x80000000000005ed663e29f87ffffffffffffc2532031b8f8000000000000908d1158d8b <|
  consChunk 288 0x800000000000009fed7318d77ffffffffffffc036ded94038000000000000ba1be3b629e <|
  consChunk 288 0x7ffffffffffffbee18acbffa80000000000006b8aa721b6d80000000000002c372b4fddb <|
  consChunk 288 0x7ffffffffffffce42270fa518000000000000443fcb3ecfc7fffffffffffff063b9bee05 <|
  consChunk 288 0x7ffffffffffffb6991c77a3c7ffffffffffffe683e607d407ffffffffffffe73071e6252 <|
  consChunk 288 0x80000000033fa98d8a17b0d080000000051bc314ec55791a7ffffffffffffcaa2206d4ec <|
  consChunk 288 0x80000000007ae226bb692668800000000013a45c36d60b8b8000000000b4155736294613 <|
  consChunk 288 0x80000000002d4fcf0421772d80000000009e03db08b61a248000000000d65c42a1cfd51e <|
  consChunk 288 0x80000000001c8373c305665080000000000df6dc6e895a2280000000004a92b8bdf706db <|
  consChunk 288 0x800000000000d643580b4f948000000000317fa317848b81800000000006731ce2d8bcf2 <|
  consChunk 288 0x80000000000fdbfd0bfbf7a280000000000ca0ac16ca48d8800000000023944d358c8954 <|
  consChunk 288 0x80000000000acf144262692880000000000ce82f161fe77c80000000000db4a387efdd2f <|
  consChunk 288 0x800000000003eaec16af2d2a800000000013354f32b52a5e80000000000ef979b02c9962 <|
  consChunk 288 0x8000000000000eb4261e775a800000000015bab148f2280280000000000fd8c3007a7959 <|
  0x800000000000ecf998c86ad98000000000023acb8df1ff6d8000000000000002fee42f25

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `846` pass. -/
theorem node0846_first : firstCheck 846 node0846 = true := by
  cega

/-- The fields `13` to `24` of the node `846` pass. -/
theorem node0846_second : fieldsCheck 13 12 846 node0846 = true := by
  cega

/-- The stored value of the node `847`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0847 : ℕ :=
  consChunk 288 0x80000000000025842798bea98000000000007e3d33f9313a7fffffffffff676de4b60d56 <|
  consChunk 288 0x8000000000001fb8f2a9c6c97fffffffffffe790b8a433b57fffffffffffda77a8b3051e <|
  consChunk 288 0x7fffffffffffebf5c20b8de68000000000000bd59a0089807ffffffffffffa075bdd6501 <|
  consChunk 288 0x80000000000006441487babf7ffffffffffffbf7dae3383b800000000000090592360ce3 <|
  consChunk 288 0x80000000000000ca0e6294897ffffffffffffbdfdfbe89dc8000000000000bdf87da2775 <|
  consChunk 288 0x7ffffffffffffb9c500a2bcd80000000000006f4a7caac2280000000000002d3111b01f1 <|
  consChunk 288 0x7ffffffffffffcb72ad4ba798000000000000432fa0275ed7ffffffffffffef45646fb8b <|
  consChunk 288 0x7ffffffffffffb3e2c84f8a57ffffffffffffe8f4352d50e7ffffffffffffe6370de781e <|
  consChunk 288 0x80000000033f8c51c0b5f4f88000000005166afc1f4e73767ffffffffffffca2b4413933 <|
  consChunk 288 0x80000000007642befb20ac1f80000000001398d99c54fbf18000000000b726422fae5b47 <|
  consChunk 288 0x80000000002dcf7834950e8280000000009f43a8e4373e988000000000d3423ef881057d <|
  consChunk 288 0x80000000001af56ec0b6c69f80000000000eff116521205b80000000004e2085fa9307dc <|
  consChunk 288 0x800000000000d238b2ee5d9c80000000002f79992a83010a800000000006e8596979714b <|
  consChunk 288 0x80000000000fcb116d914baa80000000000c1dc43df0d34a800000000024cd2e2b36c297 <|
  consChunk 288 0x800000000009e86b8a7cc67a80000000000cc7001b2fe32780000000000eef587ab6c15f <|
  consChunk 288 0x800000000003a803054d335b8000000000131c13101df57d80000000000f28ca77bb85f9 <|
  consChunk 288 0x8000000000000f1388a58ed6800000000014af84f8cb9ba88000000000107881dc3b7402 <|
  0x800000000000ecdf9ba0e2a480000000000244d38089c721800000000000000310986890

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `847` pass. -/
theorem node0847_first : firstCheck 847 node0847 = true := by
  cega

/-- The fields `13` to `24` of the node `847` pass. -/
theorem node0847_second : fieldsCheck 13 12 847 node0847 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

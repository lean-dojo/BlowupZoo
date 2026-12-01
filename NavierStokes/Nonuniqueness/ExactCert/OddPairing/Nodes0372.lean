/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0360
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2976` to `2983` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2976` to `2983`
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

* `node2976` to `node2983`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2976_first`, `_second` to `node2983_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2976`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2976 : ℕ :=
  consChunk 288 0x8000000000001d0928d8cd9b80000000000021ff5478b3dc7fffffffffffe07022382029 <|
  consChunk 288 0x80000000000008eb723880167fffffffffffee8f471ca2997ffffffffffff424fd4aca43 <|
  consChunk 288 0x7ffffffffffff864497e51e480000000000000be743a6de17ffffffffffff67e7c3952a2 <|
  consChunk 288 0x7ffffffffffffd7481554ea07ffffffffffff85efd0d7b788000000000000360dc9f07a4 <|
  consChunk 288 0x7ffffffffffffadc12581e947fffffffffffff1288d71dd980000000000002832e002e16 <|
  consChunk 288 0x7fffffffffffffd13f8dd2ec80000000000000c9e362c737800000000000025b78cc0b98 <|
  consChunk 288 0x7ffffffffffffd27925e9fbb80000000000003ef4a2cf77d7fffffffffffffd5c55df45a <|
  consChunk 288 0x7ffffffffffffda5267e1ff38000000000000113dbc9c8fb7fffffffffffffd9a1ffece3 <|
  consChunk 288 0x80000000596054ea0ae45de7800000002624d44bb628a0d3800000000000004056f8e48c <|
  consChunk 288 0x800000000cd53c8ddddc6fda800000000df74fdd2d07eebb8000000022a582d0afbd00c8 <|
  consChunk 288 0x800000000075d93d6ff36f14800000000492dab8540df88c8000000005cbe92c95d4d3d2 <|
  consChunk 288 0x800000000120c4f9ad9f8f5380000000019010ef7a5016d680000000026875f8c68ce5ac <|
  consChunk 288 0x80000000002e8f5652366bc48000000000b2ded4f9eeb0e580000000001cb86bc15a746e <|
  consChunk 288 0x8000000000433f03cf3e5bad800000000016d02f5414c93a80000000006c1e54e9b4c006 <|
  consChunk 288 0x80000000002ff8ff9c2042da800000000014be3662493c058000000000186eba67c1e3b7 <|
  consChunk 288 0x80000000000a54408d506454800000000024b57f1d0f86e680000000001dc15ad09e254f <|
  consChunk 288 0x800000000000048420cbfbe1800000000008d93e970c0cb98000000000160ec0b051ce14 <|
  0x800000000003fafab2fd5dd6800000000004254bbe58d0b7800000000000000180743db5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2976` pass. -/
theorem node2976_first : firstCheck 2976 node2976 = true := by
  cega

/-- The fields `13` to `24` of the node `2976` pass. -/
theorem node2976_second : fieldsCheck 13 12 2976 node2976 = true := by
  cega

/-- The stored value of the node `2977`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2977 : ℕ :=
  consChunk 288 0x8000000000001e9a028fc5b6800000000000245ed2e808787fffffffffffdedaa402014d <|
  consChunk 288 0x8000000000000995cab5c7387fffffffffffeda401253fa07ffffffffffff336cb85907d <|
  consChunk 288 0x7ffffffffffff7e8b8aca42880000000000000ee333ab5ce7ffffffffffff60451420f67 <|
  consChunk 288 0x7ffffffffffffd788cb880057ffffffffffff7fa7728817e8000000000000397bee67668 <|
  consChunk 288 0x7ffffffffffffa929850da057ffffffffffffefa33b805a4800000000000029c4036d0aa <|
  consChunk 288 0x7fffffffffffffd69991cc5480000000000000e106b2ee0a8000000000000269b386b052 <|
  consChunk 288 0x7ffffffffffffd0f2aa944f6800000000000042470775b1e7fffffffffffffcba8ae0208 <|
  consChunk 288 0x7ffffffffffffd86701f78a280000000000001138dc57ec97fffffffffffffd00c327359 <|
  consChunk 288 0x800000005c9982285a4892b6800000002773b6ec10fd7606800000000000003a74cd0660 <|
  consChunk 288 0x800000000d513e1902383b70800000000e706227f61f47498000000023f1492b45822c92 <|
  consChunk 288 0x8000000000796d5de5aadc758000000004bd65bec66f90a08000000006000a75849693e7 <|
  consChunk 288 0x80000000012c93f912d5aa2080000000019dcfed641a25c980000000027f869d845a09a2 <|
  consChunk 288 0x8000000000301b1e66e56d938000000000b8a467d0aa494980000000001cdd1068aa4278 <|
  consChunk 288 0x80000000004561f2eb61ed9e80000000001776858b92aae5800000000071114cf3db8b07 <|
  consChunk 288 0x8000000000326938ee1c6c218000000000155441475873748000000000190db293d0fca0 <|
  consChunk 288 0x80000000000a86cd533d3534800000000025ba4c8b51822280000000001ee0b54edc970a <|
  consChunk 288 0x80000000000004afadcb5c1c800000000008fd1ac265230b8000000000171652a7415385 <|
  0x80000000000410c013487e518000000000043be12bab9f55800000000000000188e656d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2977` pass. -/
theorem node2977_first : firstCheck 2977 node2977 = true := by
  cega

/-- The fields `13` to `24` of the node `2977` pass. -/
theorem node2977_second : fieldsCheck 13 12 2977 node2977 = true := by
  cega

/-- The stored value of the node `2978`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2978 : ℕ :=
  consChunk 288 0x800000000000203cada57ffd80000000000026dc7b7b7bce7fffffffffffdd33ba092eee <|
  consChunk 288 0x8000000000000a490b650e6b7fffffffffffecae9295a2e07ffffffffffff23c367fa059 <|
  consChunk 288 0x7ffffffffffff766ff2ecef8800000000000012112b6ef537ffffffffffff5853a4ba936 <|
  consChunk 288 0x7ffffffffffffd7e058a61067ffffffffffff7917a3416e380000000000003d107f1036b <|
  consChunk 288 0x7ffffffffffffa45aaf2d3377ffffffffffffee073f775c480000000000002b5ddc4d6b7 <|
  consChunk 288 0x7fffffffffffffdc9fcb79e480000000000000f98e94f01b8000000000000277dc5f604b <|
  consChunk 288 0x7ffffffffffffcf6521d74b2800000000000045bee712c947fffffffffffffc0de9da2c5 <|
  consChunk 288 0x7ffffffffffffd667c9fa0538000000000000112858c0ae67fffffffffffffc5cc46dde3 <|
  consChunk 288 0x800000005ffa4798073ac1a78000000028d2d7cc418c18cf8000000000000033cb835f76 <|
  consChunk 288 0x800000000dd2f57458107157800000000eef1a39105e561280000000254c26a6a93e0450 <|
  consChunk 288 0x80000000007d34b75998cd218000000004e9d1f647c355ec800000000636a7ebe0e7da7e <|
  consChunk 288 0x800000000138f2e3daebd7fa8000000001ac28a0769f7afd800000000297b4346a0b6038 <|
  consChunk 288 0x800000000031b9e41a558a1c8000000000bea2d14169d44080000000001cff26ff470b88 <|
  consChunk 288 0x8000000000479d2a9640348b8000000000182076a45158048000000000764733cd0f929d <|
  consChunk 288 0x800000000034fab63b8a1df9800000000015f0bd574c67fd800000000019b16b6a1b485a <|
  consChunk 288 0x80000000000ab8a427cd9379800000000026c909ace6227680000000002008bf9d80952f <|
  consChunk 288 0x80000000000004dd29c682368000000000092073ae1367428000000000182b221406a228 <|
  0x800000000004271a668c915880000000000453088277b99280000000000000019197922f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2978` pass. -/
theorem node2978_first : firstCheck 2978 node2978 = true := by
  cega

/-- The fields `13` to `24` of the node `2978` pass. -/
theorem node2978_second : fieldsCheck 13 12 2978 node2978 = true := by
  cega

/-- The stored value of the node `2979`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2979 : ℕ :=
  consChunk 288 0x80000000000021f1c98c94e7800000000000297982d89afc7fffffffffffdb7adbefe673 <|
  consChunk 288 0x8000000000000b059a6fb6267fffffffffffebaea98160957ffffffffffff134b5188e39 <|
  consChunk 288 0x7ffffffffffff6ded94551d580000000000001573ee229a87ffffffffffff50118f14804 <|
  consChunk 288 0x7ffffffffffffd850e5b7b2a7ffffffffffff723dcaecc65800000000000040cc7a2d6dd <|
  consChunk 288 0x7ffffffffffff9f52712b4ea7ffffffffffffec5372586dd80000000000002cffd5b056f <|
  consChunk 288 0x7fffffffffffffe3624995f780000000000001138d48fb5e8000000000000285e54cb6f1 <|
  consChunk 288 0x7ffffffffffffcdd11cd53bd8000000000000495d843b6dd7fffffffffffffb55d01a726 <|
  consChunk 288 0x7ffffffffffffd45442798488000000000000110ad7fc1797fffffffffffffbad8094963 <|
  consChunk 288 0x800000006384dcb1a2924faf800000002a4327612d46d6a7800000000000002c496e79d6 <|
  consChunk 288 0x800000000e5aafa927e2499c800000000f73c8c714a706728000000026b6e08576388271 <|
  consChunk 288 0x80000000008132d8c9acf88b8000000005183870e5c537b880000000066fe574af1588df <|
  consChunk 288 0x800000000145e91084559b1e8000000001bb237ba613dfe98000000002b10ea6f9ccbca9 <|
  consChunk 288 0x8000000000336cc13942a7428000000000c4dce4328449c480000000001d1ec0e02f6d88 <|
  consChunk 288 0x800000000049f21dd0865c19800000000018cdfdbe9ddfda80000000007bc3ae721494f9 <|
  consChunk 288 0x800000000037af26d809d11c8000000000169408a77e071080000000001a5a293aa74c6d <|
  consChunk 288 0x80000000000ae9a19cded56b800000000027e2479c13361c8000000000213987c1725530 <|
  consChunk 288 0x800000000000050cad9a798c800000000009433af4dd00658000000000194dce22f2042a <|
  0x8000000000043e0cb2735e438000000000046ac43906afc080000000000000019a8a34f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2979` pass. -/
theorem node2979_first : firstCheck 2979 node2979 = true := by
  cega

/-- The fields `13` to `24` of the node `2979` pass. -/
theorem node2979_second : fieldsCheck 13 12 2979 node2979 = true := by
  cega

/-- The stored value of the node `2980`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2980 : ℕ :=
  consChunk 288 0x80000000000023b9f418c0b58000000000002c371f947cf07fffffffffffd9af870c91de <|
  consChunk 288 0x8000000000000bcbe0322b667fffffffffffeaa3f69024787ffffffffffff01fbbdf675c <|
  consChunk 288 0x7ffffffffffff6500219af0d8000000000000190e5b1daca7ffffffffffff477d18a8da9 <|
  consChunk 288 0x7ffffffffffffd8dcc75d1787ffffffffffff6b175567ee6800000000000044b0c7d74bd <|
  consChunk 288 0x7ffffffffffff9a0e94302867ffffffffffffea86a20bcfb80000000000002ea935d93c3 <|
  consChunk 288 0x7fffffffffffffeaf29b4aca800000000000012f1595f8e38000000000000293be883001 <|
  consChunk 288 0x7ffffffffffffcc374806f8f80000000000004d241c211ab7fffffffffffffa91925f57e <|
  consChunk 288 0x7ffffffffffffd22bf6214f1800000000000010dedee9d837fffffffffffffaf24de927f <|
  consChunk 288 0x80000000673b9c02a283ed1f800000002bc5a56c8ab98b738000000000000023db849d89 <|
  consChunk 288 0x800000000ee8be277a3d0cd8800000000ffec378f2675049800000002832467965591dcb <|
  consChunk 288 0x8000000000856b92b311d164800000000548b3c2252617988000000006abe91b53c67496 <|
  consChunk 288 0x8000000001537e2f7256cc338000000001cac982b87a84328000000002cba6c94aaa30a4 <|
  consChunk 288 0x80000000003534e1505f554a8000000000cb55a49936ced080000000001d3bfa39a10964 <|
  consChunk 288 0x80000000004c6259ae939f938000000000197f14b99baeea8000000000818a909b967ed4 <|
  consChunk 288 0x80000000003a884c854898d48000000000173e87a8dc210980000000001b0836ff763b43 <|
  consChunk 288 0x80000000000b19a15a5b762680000000002906a24e643afd8000000000227316c97e3b6a <|
  consChunk 288 0x800000000000053e536d05508000000000096562f4a432a980000000001a7efc258ac8e2 <|
  0x8000000000045599f8c3987a8000000000048316b35cc4d18000000000000001a3c09b09

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2980` pass. -/
theorem node2980_first : firstCheck 2980 node2980 = true := by
  cega

/-- The fields `13` to `24` of the node `2980` pass. -/
theorem node2980_second : fieldsCheck 13 12 2980 node2980 = true := by
  cega

/-- The stored value of the node `2981`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2981 : ℕ :=
  consChunk 288 0x8000000000002595c885935a8000000000002f16889409ce7fffffffffffd7d140166130 <|
  consChunk 288 0x8000000000000c9c474108cc7fffffffffffe98e2da37b0d7fffffffffffeefcbd44147c <|
  consChunk 288 0x7ffffffffffff5ba33b648e580000000000001ce36f963947ffffffffffff3e94b8622f7 <|
  consChunk 288 0x7ffffffffffffd986834c2aa7ffffffffffff63a1b3cc6ac800000000000048be38ce120 <|
  consChunk 288 0x7ffffffffffff948cdd95c6d7ffffffffffffe89f920e931800000000000030591c43d04 <|
  consChunk 288 0x7ffffffffffffff363d09016800000000000014c3ad4183e80000000000002a15649e07b <|
  consChunk 288 0x7ffffffffffffca986fb41de80000000000005113e56793b7fffffffffffff9c07cfdf3c <|
  consChunk 288 0x7ffffffffffffcfee7997e20800000000000010a2cf973597fffffffffffffa2a7b67ee0 <|
  consChunk 288 0x800000006b2103af2f75beef800000002d5b616973a4e908800000000000001a6d38d061 <|
  consChunk 288 0x800000000f7d769190c58b05800000001090648f9ec6956e8000000029bf32453e401e99 <|
  consChunk 288 0x800000000089e2f4cb8f6b1380000000057b5fd676f817ca8000000006eadadb0cce94ff <|
  consChunk 288 0x800000000161ba3e6edc62ea8000000001db2432006c71b48000000002e78e3c7aee45e2 <|
  consChunk 288 0x80000000003713833aa5a8a68000000000d2103c2cdc76bf80000000001d56f67aba8000 <|
  consChunk 288 0x80000000004eef82a31f337980000000001a33b4b86e60128000000000879fd75963d658 <|
  consChunk 288 0x80000000003d87f8d5dd39f8800000000017f0a5df41537c80000000001bbbe379d34f21 <|
  consChunk 288 0x80000000000b487ecf9cc8f280000000002a36bf28ce817f800000000023b570b36c6cda <|
  consChunk 288 0x800000000000057236b913b080000000000986df7dcd44c480000000001bbf56f0223f7a <|
  0x8000000000046dc52a97e03d8000000000049c02365967298000000000000001ad3d37a9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2981` pass. -/
theorem node2981_first : firstCheck 2981 node2981 = true := by
  cega

/-- The fields `13` to `24` of the node `2981` pass. -/
theorem node2981_second : fieldsCheck 13 12 2981 node2981 = true := by
  cega

/-- The stored value of the node `2982`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2982 : ℕ :=
  consChunk 288 0x8000000000002785de4eb42a8000000000003218f2fc11eb7fffffffffffd5df951826fa <|
  consChunk 288 0x8000000000000d773c630caf7fffffffffffe86d069978147fffffffffffedcb29e5c83a <|
  consChunk 288 0x7ffffffffffff51d270209af800000000000020f648acc047ffffffffffff35571d682b8 <|
  consChunk 288 0x7ffffffffffffda50d65f5327ffffffffffff5bda5de60fb80000000000004cf584e0395 <|
  consChunk 288 0x7ffffffffffff8ecb0f6eac77ffffffffffffe69cfc69e928000000000000320e7f547dc <|
  consChunk 288 0x7ffffffffffffffcca7897e1800000000000016b10f8a74d80000000000002ae987b16b6 <|
  consChunk 288 0x7ffffffffffffc8f584f974c8000000000000552e0ea17397fffffffffffff8e1d43f93e <|
  consChunk 288 0x7ffffffffffffcd9b6dd28fa80000000000001054e7c22bd7fffffffffffff9554fad8d8 <|
  consChunk 288 0x800000006f37b60e4f75add0800000002f057b297f459054800000000000000fe8521c16 <|
  consChunk 288 0x8000000010193290f5ab83898000000011290a982c0e1d84800000002b5e8777961f09c6 <|
  consChunk 288 0x80000000008e9d4c951c92278000000005b059cd3d45518b80000000072ce46ebed428d2 <|
  consChunk 288 0x800000000170a57dccba0ce48000000001ec3d67395a85fc800000000304d754cf8fa4a9 <|
  consChunk 288 0x80000000003909fac5a62bc18000000000d90fef8c64e0d380000000001d6fdd1a62af3f <|
  consChunk 288 0x8000000000519b522512394380000000001aebd6962e344080000000008e07a43581c851 <|
  consChunk 288 0x800000000040b00a8c99ab6b800000000018aad6a292dcf480000000001c757e79006233 <|
  consChunk 288 0x80000000000b7616065b52c980000000002b734bc308dc5380000000002500944b3055f6 <|
  consChunk 288 0x80000000000005a8745a88cb800000000009a7a6a48af25c80000000001d0f8e2a6bc274 <|
  0x8000000000048690fd3a2269800000000004b588b79ab2558000000000000001b7029609

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2982` pass. -/
theorem node2982_first : firstCheck 2982 node2982 = true := by
  cega

/-- The fields `13` to `24` of the node `2982` pass. -/
theorem node2982_second : fieldsCheck 13 12 2982 node2982 = true := by
  cega

/-- The stored value of the node `2983`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2983 : ℕ :=
  consChunk 288 0x800000000000298ac7b331dd800000000000353f8f7f983c7fffffffffffd3da1fd27b64 <|
  consChunk 288 0x8000000000000e5d2e65bc4f7fffffffffffe7403e4a97bc7fffffffffffec8a711e4600 <|
  consChunk 288 0x7ffffffffffff47893d525aa8000000000000254a253f6197ffffffffffff2bc33880932 <|
  consChunk 288 0x7ffffffffffffdb3ebabecdb7ffffffffffff53bed4dbf078000000000000515747cd9a5 <|
  consChunk 288 0x7ffffffffffff88c6e9f94a27ffffffffffffe47d92f59df800000000000033c828fc6ad <|
  consChunk 288 0x80000000000000073ca536a6800000000000018bac9d534280000000000002bb6e635d37 <|
  consChunk 288 0x7ffffffffffffc74fa33200780000000000005973bbf729d7fffffffffffff7f4d4f18dc <|
  consChunk 288 0x7ffffffffffffcb3282fb03880000000000000ff33f2a4d37fffffffffffff87207fb00d <|
  consChunk 288 0x8000000073827ab98495b1098000000030c523c432e0d639800000000000000434c3ec75 <|
  consChunk 288 0x8000000010bc4fcc2c9332428000000011c91845b9f9b726800000002d11336997d070c3 <|
  consChunk 288 0x8000000000939f261c6d44148000000005e7bfe23ce9f788800000000772313778c3161e <|
  consChunk 288 0x800000000180486a0ec5e1918000000001fe1f52581d84f6800000000323950b71a0fd18 <|
  consChunk 288 0x80000000003b19b25744132f8000000000e05816dd237eb180000000001d86d7c522fc62 <|
  consChunk 288 0x8000000000546795968a231e80000000001ba7733a2da7e7800000000094c63a291e4b96 <|
  consChunk 288 0x800000000044026b8343a2138000000000196d95de375c8480000000001d3556fd3b025a <|
  consChunk 288 0x80000000000ba2448927b92080000000002cbcfd4d9ce541800000000026547afb4df0d4 <|
  consChunk 288 0x80000000000005e12a991cb5800000000009c7b1a314a40a80000000001e7055b72a73d0 <|
  0x8000000000049ffff08c2394800000000004cfabe74f1aa18000000000000001c11359cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2983` pass. -/
theorem node2983_first : firstCheck 2983 node2983 = true := by
  cega

/-- The fields `13` to `24` of the node `2983` pass. -/
theorem node2983_second : fieldsCheck 13 12 2983 node2983 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

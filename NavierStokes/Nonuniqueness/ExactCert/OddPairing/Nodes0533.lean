/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0521
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4264` to `4271` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4264` to `4271`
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

* `node4264` to `node4271`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4264_first`, `_second` to `node4271_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4264`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4264 : ℕ :=
  consChunk 288 0x7ffffffffffffebe796c7f9a7ffffffffffffe55cf0b0f8080000000000001cd44123043 <|
  consChunk 288 0x7fffffffffffffb7765c9cb98000000000000077158f8bcb80000000000000c6265e71b7 <|
  consChunk 288 0x80000000000000245a1fd8ea7ffffffffffffff1dbcca710800000000000002b56902a4e <|
  consChunk 288 0x7fffffffffffffefb9352f4980000000000000209eec04de7fffffffffffffde85bbfa6d <|
  consChunk 288 0x800000000000001b7365b50b800000000000002272ab5c047fffffffffffffe1a27709fe <|
  consChunk 288 0x800000000000000904350f7d7fffffffffffffeb23b414347ffffffffffffffd2b526e69 <|
  consChunk 288 0x7fffffffffffffffb45d12927ffffffffffffff6bdd081498000000000000004e7ee9be8 <|
  consChunk 288 0x80000000000000036ca868fd800000000000000047a33bfd80000000000000045b04f41d <|
  consChunk 288 0x80000007788c22735a524652800000079b5079fac9728ea47fffffffffffffff35fa01b1 <|
  consChunk 288 0x80000001ebdac3cbe93e070380000003356aab29334a3193800000059707c39c5c89fa1e <|
  consChunk 288 0x8000000011d22835ad0c108980000000a389297f4ec75e52800000012fd086d95f560a1e <|
  consChunk 288 0x80000000202ad3884349ad47800000003ac21ca33706fe838000000065a751602ef8a20e <|
  consChunk 288 0x800000000bd5b8aada66a030800000001374f81c64b61ee58000000009c7b0458cacb470 <|
  consChunk 288 0x800000000f35c81cbe3948618000000000d3f9ea8c3b4bce800000001135b9152c3697fb <|
  consChunk 288 0x8000000005fce8cc88d54a5e80000000064f79a333f3f51d80000000021f0b56522b92cb <|
  consChunk 288 0x80000000002baf1d495299ac8000000005b4bab777f594fd80000000004d5bd873acebea <|
  consChunk 288 0x80000000000000001fe767b380000000001e7f2d15ec9c708000000002bb6361284c30e5 <|
  0x800000000007b10ab550c32d800000000007b0c479efad6980000000000000000269d4ef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4264` pass. -/
theorem node4264_first : firstCheck 4264 node4264 = true := by
  cega

/-- The fields `13` to `24` of the node `4264` pass. -/
theorem node4264_second : fieldsCheck 13 12 4264 node4264 = true := by
  cega

/-- The stored value of the node `4265`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4265 : ℕ :=
  consChunk 288 0x7ffffffffffffeca4556bcd67ffffffffffffe62a2a9e39680000000000001c0d57487f9 <|
  consChunk 288 0x7fffffffffffffbd78d4efb9800000000000006f73c8add680000000000000bca6991d45 <|
  consChunk 288 0x80000000000000213cfbe9307ffffffffffffff33b641c9580000000000000271352e8a4 <|
  consChunk 288 0x7ffffffffffffff0a399a0be800000000000001f0576ba557fffffffffffffe0bbb340f6 <|
  consChunk 288 0x800000000000001a0b0a072380000000000000215b4229727fffffffffffffe2f789a81e <|
  consChunk 288 0x800000000000000876f278557fffffffffffffec93e7f89c7ffffffffffffffd7b019805 <|
  consChunk 288 0x7fffffffffffffff92edb57a7ffffffffffffff7aead0d858000000000000003fa5e1995 <|
  consChunk 288 0x80000000000000030125e6b480000000000000003cfec3aa80000000000000038a96d1d7 <|
  consChunk 288 0x8000000779aa20429e3c66f0800000079db4bede66fb362a7fffffffffffffff40a78f41 <|
  consChunk 288 0x80000001ea56c1bc27a09f2f8000000333dc68c959910f18800000059642051182d74f82 <|
  consChunk 288 0x8000000011c0f769001dbc5580000000a2e60b4bedc7c4d1800000012ea8bb7604b17a63 <|
  consChunk 288 0x800000002025f626391ecfd9800000003aa7b4a6951b2ead8000000065597605eb6ce47a <|
  consChunk 288 0x800000000bd3d4fcb5043b6180000000137493a60f86c7158000000009c5af33132df557 <|
  consChunk 288 0x800000000f2ac2301833698d8000000000d14a4d26b24289800000001133aecd776de8b5 <|
  consChunk 288 0x8000000005f6a5024d445777800000000642f1e27483b16e80000000021fbc0b21354f4f <|
  consChunk 288 0x80000000002b4fb9b3f2541e8000000005a95b5e1f7037ce80000000004cb58c78e756f2 <|
  consChunk 288 0x80000000000000001ff9932a80000000001ddd34d03375428000000002b7d09ed235f9c5 <|
  0x800000000007b45b4bf8da4b800000000007b415edb991518000000000000000026b717f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4265` pass. -/
theorem node4265_first : firstCheck 4265 node4265 = true := by
  cega

/-- The fields `13` to `24` of the node `4265` pass. -/
theorem node4265_second : fieldsCheck 13 12 4265 node4265 = true := by
  cega

/-- The stored value of the node `4266`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4266 : ℕ :=
  consChunk 288 0x7ffffffffffffed624b1978a7ffffffffffffe6f9041cb0180000000000001b44af52415 <|
  consChunk 288 0x7fffffffffffffc37d88603a8000000000000067cc5e1ec980000000000000b31b8b0f96 <|
  consChunk 288 0x800000000000001e1e92d20c7ffffffffffffff49b34f0428000000000000022cf608fed <|
  consChunk 288 0x7ffffffffffffff190457619800000000000001d68865fd37fffffffffffffe2f4374c9c <|
  consChunk 288 0x80000000000000189f6a6c5d800000000000002041cef49b7fffffffffffffe4507bf498 <|
  consChunk 288 0x8000000000000007e89180c67fffffffffffffee0581b92c7ffffffffffffffdca08e0ef <|
  consChunk 288 0x7fffffffffffffff71bfe96c7ffffffffffffff89f272fb980000000000000030d956359 <|
  consChunk 288 0x800000000000000296dac00d800000000000000031fe4de38000000000000002bc003241 <|
  consChunk 288 0x800000077ab5f805e1788cee80000007a008410bc1efdfe47fffffffffffffff4bca91e0 <|
  consChunk 288 0x80000001e8cf8d74d0e634a980000003324669ff5f6043e080000005956dac68e6cb78f5 <|
  consChunk 288 0x8000000011afe22eeb717e3c80000000a243970fa94098a1800000012d806e8fa7959c3f <|
  consChunk 288 0x8000000020212726bd13fb5d800000003a8db70aa8fb110580000000650c6943ccfacd83 <|
  consChunk 288 0x800000000bd1c08a5a9baaf580000000137411260f0118278000000009c3ad4cc0f6a0a2 <|
  consChunk 288 0x800000000f1f6eb3d5e7b6758000000000cea400041b4d818000000011316bd39adeaf18 <|
  consChunk 288 0x8000000005f035ccd3355e3b80000000063669d2632588b180000000022066867e997e55 <|
  consChunk 288 0x80000000002ae9c38cb272a480000000059e1394239cb09180000000004c132077236a67 <|
  consChunk 288 0x8000000000000000200b8c4c80000000001d39b7f2f941268000000002b4710305451cd1 <|
  0x800000000007b7a2b774e8cd800000000007b75e38637aa08000000000000000026d08bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4266` pass. -/
theorem node4266_first : firstCheck 4266 node4266 = true := by
  cega

/-- The fields `13` to `24` of the node `4266` pass. -/
theorem node4266_second : fieldsCheck 13 12 4266 node4266 = true := by
  cega

/-- The stored value of the node `4267`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4267 : ℕ :=
  consChunk 288 0x7ffffffffffffee2171b98d47ffffffffffffe7c9774b82180000000000001a7a4e6f742 <|
  consChunk 288 0x7fffffffffffffc9844cdb1e80000000000000601f91f07080000000000000a98588bfc6 <|
  consChunk 288 0x800000000000001afede67a27ffffffffffffff5fb3ccf3d800000000000001e8ac82cc5 <|
  consChunk 288 0x7ffffffffffffff27f3b9732800000000000001bc811c0bc7fffffffffffffe52f568117 <|
  consChunk 288 0x8000000000000017309996fa800000000000001f265f29b17fffffffffffffe5ad494f3d <|
  consChunk 288 0x80000000000000075921ec097fffffffffffffef7867f5d97ffffffffffffffe18657ffa <|
  consChunk 288 0x7fffffffffffffff50d0340e7ffffffffffffff98f2aa0cb800000000000000221a0190f <|
  consChunk 288 0x80000000000000022db38f01800000000000000026a1c4af8000000000000001ef42f2b1 <|
  consChunk 288 0x800000077baf8ab30c6bb9ca80000007a24adc456bf50c6a7fffffffffffffff575dc739 <|
  consChunk 288 0x80000001e7452a6ea30160518000000330a8af2932bb496480000005948aabf6d66a7daf <|
  consChunk 288 0x80000000119ee7e2d0709e6d80000000a1a1c922df991714800000012c57a0a5c1e98fc8 <|
  consChunk 288 0x80000000201c61f1a4126b8a800000003a741cd363a531b68000000064c02417ae60f0a0 <|
  consChunk 288 0x800000000bcf7c3833e040008000000013736dca9843a3868000000009c1a9201a2eca3a <|
  consChunk 288 0x800000000f13cd77d877ad0d8000000000cc07a16419e0fd80000000112eedadb49cf629 <|
  consChunk 288 0x8000000005e99b44b3dbbc8c800000000629e2d552cafe3980000000022109657aa605fb <|
  consChunk 288 0x80000000002a7d71565b0c1a800000000592e5ad05649a1680000000004b74254c09fa18 <|
  consChunk 288 0x8000000000000000201d54a180000000001c95490826fdc48000000002b144bf89ae021f <|
  0x800000000007bae09df2289e800000000007ba9d00188e838000000000000000026e9a9a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4267` pass. -/
theorem node4267_first : firstCheck 4267 node4267 = true := by
  cega

/-- The fields `13` to `24` of the node `4267` pass. -/
theorem node4267_second : fieldsCheck 13 12 4267 node4267 = true := by
  cega

/-- The stored value of the node `4268`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4268 : ℕ :=
  consChunk 288 0x7ffffffffffffeee1bf08c567ffffffffffffe89b79e267b800000000000019ae3e0d036 <|
  consChunk 288 0x7fffffffffffffcf8ccbc4f980000000000000586dd808ac800000000000009fe51f7091 <|
  consChunk 288 0x8000000000000017ddfa30d67ffffffffffffff75b6c5bbe800000000000001a45be3dea <|
  consChunk 288 0x7ffffffffffffff37070ab90800000000000001a2426b09b7fffffffffffffe76d02488c <|
  consChunk 288 0x8000000000000015bebb2598800000000000001e090338b37fffffffffffffe70dd99c95 <|
  consChunk 288 0x8000000000000006c8bdbd8f7ffffffffffffff0ec7603c57ffffffffffffffe661937e2 <|
  consChunk 288 0x7fffffffffffffff3018438d7ffffffffffffffa7e988baf8000000000000001368d1e78 <|
  consChunk 288 0x8000000000000001c5a25ee980000000000000001ae600c38000000000000001246889d0 <|
  consChunk 288 0x800000077c9658da19fef07480000007a47c12ae9d2c5cc07fffffffffffffff635e733d <|
  consChunk 288 0x80000001e5b7721b6ca52e00800000032f02fe30abc8cdeb800000059398a1d85af9b157 <|
  consChunk 288 0x80000000118e05d69a447ff180000000a1008bac94f31a4b800000012b2e3401ea4f5cbd <|
  consChunk 288 0x8000000020179e4a4f7f078c800000003a5ad846d52d722d80000000647493c48f218db8 <|
  consChunk 288 0x800000000bcd08bf425ce5c0800000001372a4454c575d118000000009bf9fff82180442 <|
  consChunk 288 0x800000000f07dca79590e3058000000000c976151520d5b580000000112c2f700a597a0a <|
  consChunk 288 0x8000000005e2d44ee19460fb80000000061d5e169784124d800000000221a2952d98eb36 <|
  consChunk 288 0x80000000002a0ae50b7b8c58800000000587d32914d0956680000000004ad8264e78e3a8 <|
  consChunk 288 0x8000000000000000202eedb980000000001bf0616ad4cfc28000000002ae4b96909a8b6b <|
  0x800000000007be147ee567cd800000000007bdd1c44b6acb800000000000000002702704

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4268` pass. -/
theorem node4268_first : firstCheck 4268 node4268 = true := by
  cega

/-- The fields `13` to `24` of the node `4268` pass. -/
theorem node4268_second : fieldsCheck 13 12 4268 node4268 = true := by
  cega

/-- The stored value of the node `4269`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4269 : ℕ :=
  consChunk 288 0x7ffffffffffffefa32512a257ffffffffffffe96efdb33e5800000000000018e08b581bc <|
  consChunk 288 0x7fffffffffffffd596870ee38000000000000050b7d06bfc80000000000000963b0eae24 <|
  consChunk 288 0x8000000000000014bc1faff17ffffffffffffff8bba8a5e8800000000000001600987a1e <|
  consChunk 288 0x7ffffffffffffff463cc909580000000000000187ce7a5757fffffffffffffe9ad122df5 <|
  consChunk 288 0x80000000000000144a01db7e800000000000001ce9ce22af7fffffffffffffe8720345ca <|
  consChunk 288 0x8000000000000006378826db7ffffffffffffff2617d3d697ffffffffffffffeb329f6fe <|
  consChunk 288 0x7fffffffffffffff0f8f2b9b7ffffffffffffffb6d48cd9f80000000000000004c6e181c <|
  consChunk 288 0x80000000000000015e9df85880000000000000000ec513e580000000000000005b810478 <|
  consChunk 288 0x800000077d69a37d516efa1280000007a69b2b85bc1c70e27fffffffffffffff6fcc2955 <|
  consChunk 288 0x80000001e42621ddefde7b3c800000032d54f6136defb631800000059296f45702230daa <|
  consChunk 288 0x80000000117d3804a516ecc680000000a05fbccc4d86e3f2800000012a03f6ce1de18eac <|
  consChunk 288 0x800000002012d19b5f8e09b4800000003a41d753e828e7618000000064299de76867b8a2 <|
  consChunk 288 0x800000000bca66adeaa60c0f800000001371ada1b31bb33b8000000009bd8e6fe6ef8022 <|
  consChunk 288 0x800000000efb9956c4e0d41b8000000000c6f05cc37827bb8000000011292a8ccb57c28c <|
  consChunk 288 0x8000000005dbdf0bb203077b800000000610dc8dddb133a08000000002222f85bf72f044 <|
  consChunk 288 0x80000000002992342f9c0d1980000000057cdcf6117c5bc280000000004a3ea5d2002cec <|
  consChunk 288 0x80000000000000002040592780000000001b4b6a98a2d2428000000002ab84f1975b7a7f <|
  0x800000000007c13dc297803f800000000007c0fbed42aea680000000000000000271ade8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4269` pass. -/
theorem node4269_first : firstCheck 4269 node4269 = true := by
  cega

/-- The fields `13` to `24` of the node `4269` pass. -/
theorem node4269_second : fieldsCheck 13 12 4269 node4269 = true := by
  cega

/-- The stored value of the node `4270`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4270 : ℕ :=
  consChunk 288 0x7fffffffffffff06593796547ffffffffffffea43f2038548000000000000181145f12ac <|
  consChunk 288 0x7fffffffffffffdba0e716d88000000000000048fe37c7d8800000000000008c8836ca0a <|
  consChunk 288 0x8000000000000011999c05047ffffffffffffffa1bcf3a858000000000000011bbc22825 <|
  consChunk 288 0x7ffffffffffffff5592e81508000000000000016d284edc17fffffffffffffebef4c987f <|
  consChunk 288 0x8000000000000012d2aaa6a3800000000000001bc8d478c17fffffffffffffe9d990e088 <|
  consChunk 288 0x8000000000000005a5aa6f0c7ffffffffffffff3d74884247ffffffffffffffeffa099c8 <|
  consChunk 288 0x7ffffffffffffffeef2a45167ffffffffffffffc5b0d6d937fffffffffffffff63563b7f <|
  consChunk 288 0x8000000000000000f89ff89f800000000000000002374ed77fffffffffffffff94a04d4d <|
  consChunk 288 0x800000077e289ac93fd318a480000007a8a75ebd54620a3c7fffffffffffffff7ca7fbf9 <|
  consChunk 288 0x80000001e290ef01285ffae9800000032b9e2ad3ec8b81cd800000059184fa72f304e718 <|
  consChunk 288 0x80000000116c7a092fe04b46800000009fbf37471bf1e91e8000000128d8b16a913d0438 <|
  consChunk 288 0x80000000200df0c6dd98aedd800000003a2906e5504ee7958000000063df26246725030e <|
  consChunk 288 0x800000000bc79671ed537141800000001370827c055c16cd8000000009bb70c4b25880ca <|
  consChunk 288 0x800000000eef004e595f5a8c8000000000c477691b4760b4800000001125d803710ef808 <|
  consChunk 288 0x8000000005d4b97728cfa5db8000000006045f0c725deb5e800000000222ad7c1226e6d0 <|
  consChunk 288 0x80000000002913754fc5257380000000057203cc6437d395800000000049a71e57242af7 <|
  consChunk 288 0x80000000000000002051988e80000000001aa6ca20cf0f068000000002a8f00415778b68 <|
  0x800000000007c45be4dec334800000000007c41af6d26965800000000000000002732f36

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4270` pass. -/
theorem node4270_first : firstCheck 4270 node4270 = true := by
  cega

/-- The fields `13` to `24` of the node `4270` pass. -/
theorem node4270_second : fieldsCheck 13 12 4270 node4270 = true := by
  cega

/-- The stored value of the node `4271`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4271 : ℕ :=
  consChunk 288 0x7fffffffffffff128f943e4e7ffffffffffffeb1a45727ad800000000000017407e17efa <|
  consChunk 288 0x7fffffffffffffe1ab4e4c12800000000000004141d19c118000000000000082cd8026b2 <|
  consChunk 288 0x800000000000000e76c12f3f7ffffffffffffffb7bbbe465800000000000000d77ab9551 <|
  consChunk 288 0x7ffffffffffffff6507306fa80000000000000152532ff087fffffffffffffee33733db7 <|
  consChunk 288 0x800000000000001158f58886800000000000001aa62b04107fffffffffffffeb44494293 <|
  consChunk 288 0x8000000000000005134f7fbf7ffffffffffffff54da130ed7fffffffffffffff4b87157f <|
  consChunk 288 0x7ffffffffffffffecede7f7a7ffffffffffffffd47b78ac77ffffffffffffffe7b58b42b <|
  consChunk 288 0x800000000000000093a222387ffffffffffffffff534c87f7ffffffffffffffecfda576a <|
  consChunk 288 0x800000077ed2906ae53a06ac80000007aaa003e16ee60f8c7fffffffffffffff89f34232 <|
  consChunk 288 0x80000001e0f79c4ac2e7e6db8000000329de43afe966646b80000005906227ac92f8c0cb <|
  consChunk 288 0x80000000115bc82c69acd3b5800000009f1edbceaa5b76088000000127ac35db020e4a0e <|
  consChunk 288 0x800000002008f2163ec3d4bf800000003a105666b6418692800000006395142d14a41bd3 <|
  consChunk 288 0x800000000bc498695279297880000000136f1c5567bad4008000000009b943c863eea31f <|
  consChunk 288 0x800000000ee20eeccdb45b688000000000c20bee513c648280000000112231ae19b1929e <|
  consChunk 288 0x8000000005cd6216fa5ef96f8000000005f7e65183addc4f80000000022319f09da029fd <|
  consChunk 288 0x8000000000288ecf808ce2c38000000005674893ba4c0ec080000000004911081bec91bc <|
  consChunk 288 0x80000000000000002062ad9a80000000001a02ed13c6dce08000000002a68bf23aaa1786 <|
  0x800000000007c76e8aa54680800000000007c72e85e2747d80000000000000000274aada

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4271` pass. -/
theorem node4271_first : firstCheck 4271 node4271 = true := by
  cega

/-- The fields `13` to `24` of the node `4271` pass. -/
theorem node4271_second : fieldsCheck 13 12 4271 node4271 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

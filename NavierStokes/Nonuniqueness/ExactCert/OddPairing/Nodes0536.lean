/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0524
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4288` to `4295` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4288` to `4295`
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

* `node4288` to `node4295`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4288_first`, `_second` to `node4295_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4288`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4288 : ℕ :=
  consChunk 288 0x7fffffffffffffe985f6d8687fffffffffffffa096508b7d80000000000000897af00a71 <|
  consChunk 288 0x80000000000000479111125b7fffffffffffffbd4bfe5deb7fffffffffffffda49825ef4 <|
  consChunk 288 0x7fffffffffffffd909ee41ef8000000000000012a098e5db7fffffffffffffc5c5929a34 <|
  consChunk 288 0x8000000000000007be1ee6177ffffffffffffff6fb87a5028000000000000015dc6eb43c <|
  consChunk 288 0x7ffffffffffffff74c26782280000000000000068c24736a8000000000000004f320035a <|
  consChunk 288 0x7ffffffffffffffb5961e21e800000000000000e10fde189800000000000000405630ba2 <|
  consChunk 288 0x7ffffffffffffffcae578484800000000000000c14f63d5c7fffffffffffffefdf96a116 <|
  consChunk 288 0x7ffffffffffffffa23e637777ffffffffffffffedae9451a7ffffffffffffff2ed812b00 <|
  consChunk 288 0x800000077e88e346eb1af73880000007c145214c04a75a3c800000000000000096e5e946 <|
  consChunk 288 0x80000001c3ebfe091e6f551580000003077eefcf398eae1c800000057405427b9ea34090 <|
  consChunk 288 0x80000000104b5f84304da6ae8000000094be66e78585aa708000000113619dcf89f0eb00 <|
  consChunk 288 0x800000001fa0e485c516a64380000000387fe81b2019d782800000005ef4a73abe44b4d4 <|
  consChunk 288 0x800000000b78fea43fa2b9bd8000000013341893d4eb811180000000098b255f93821a85 <|
  consChunk 288 0x800000000dd82d46fb20491c8000000000a02c0b568f533f8000000010b3210dd42dd560 <|
  consChunk 288 0x80000000053b49513e59b41780000000052a9ed65bae80dc80000000021dc590f6960937 <|
  consChunk 288 0x80000000001e49e4bcf87fcd8000000004cbd727bb82d48d80000000003f068693f2f7ff <|
  consChunk 288 0x800000000000000021734f5680000000001167f66289743680000000029872c6bb4c837a <|
  0x800000000007f56b4cd46271800000000007f53bf080798b8000000000000000028a36ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4288` pass. -/
theorem node4288_first : firstCheck 4288 node4288 = true := by
  cega

/-- The fields `13` to `24` of the node `4288` pass. -/
theorem node4288_second : fieldsCheck 13 12 4288 node4288 = true := by
  cega

/-- The stored value of the node `4289`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4289 : ℕ :=
  consChunk 288 0x7ffffffffffffff67b20d2ae7fffffffffffffaf2e6e6e4b800000000000007b0bcda377 <|
  consChunk 288 0x800000000000004d76fc3de57fffffffffffffb5954ce5947fffffffffffffd04a3e191f <|
  consChunk 288 0x7fffffffffffffd5e5dd43af8000000000000013f831ce7c7fffffffffffffc1a06302c6 <|
  consChunk 288 0x8000000000000008d1178a837ffffffffffffff51f4222fd800000000000001841574f37 <|
  consChunk 288 0x7ffffffffffffff5bcaba3bc800000000000000554acc69f800000000000000688468186 <|
  consChunk 288 0x7ffffffffffffffacadcceaf800000000000000f7e1660568000000000000004484e2c71 <|
  consChunk 288 0x7ffffffffffffffc8e505e61800000000000000ce325998d7fffffffffffffef117219be <|
  consChunk 288 0x7ffffffffffffff9c21d0dcd7ffffffffffffffec7a021b47ffffffffffffff24a5d3b8f <|
  consChunk 288 0x800000077ddaaf8550fbc4ac80000007c1f91d236cd6096e8000000000000000a7c17ee8 <|
  consChunk 288 0x80000001c21f14b94ed39d93800000030539bb7056a8e9d38000000571d84f1eb1280f37 <|
  consChunk 288 0x80000000103c08e558e1075a800000009426cf43984b954280000001122d786c0518c40b <|
  consChunk 288 0x800000001f9928e22670554c800000003868bc91603fd8e4800000005eb2dcd9de0bf5a6 <|
  consChunk 288 0x800000000b733f096790ef7e80000000132e444a070c804f800000000987c13a6b602cae <|
  consChunk 288 0x800000000dc62222fbb833a680000000009e9352c82f40e38000000010a987c145d5775d <|
  consChunk 288 0x800000000531e5002848223c80000000051f23feeb70310d80000000021c947abe7b24a9 <|
  consChunk 288 0x80000000001db7a962ea79a38000000004c4a3797401bcf180000000003e6a295002a789 <|
  consChunk 288 0x80000000000000002182ceaa8000000000111750ad70191e800000000298e62bf001b211 <|
  0x800000000007f7c143530050800000000007f792f2e3be378000000000000000028b3fcf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4289` pass. -/
theorem node4289_first : firstCheck 4289 node4289 = true := by
  cega

/-- The fields `13` to `24` of the node `4289` pass. -/
theorem node4289_second : fieldsCheck 13 12 4289 node4289 = true := by
  cega

/-- The stored value of the node `4290`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4290 : ℕ :=
  consChunk 288 0x800000000000000375e3fb227fffffffffffffbdd27ba740800000000000006c8da76ef6 <|
  consChunk 288 0x800000000000005358f4cf687fffffffffffffade1f644207fffffffffffffc64b3f972d <|
  consChunk 288 0x7fffffffffffffd2c203bdb080000000000000154f1e96cf7fffffffffffffbd7dc8a3e0 <|
  consChunk 288 0x8000000000000009e51fea0a7ffffffffffffff340e61bc0800000000000001aa7d37e85 <|
  consChunk 288 0x7ffffffffffffff42d30e44c80000000000000041c976f1f80000000000000081ecee3cd <|
  consChunk 288 0x7ffffffffffffffa3d2699338000000000000010e9af12c080000000000000048acd5643 <|
  consChunk 288 0x7ffffffffffffffc6e4cd98b800000000000000daf4d62007fffffffffffffee44fe25f6 <|
  consChunk 288 0x7ffffffffffffff95faf136b7ffffffffffffffeb42f590e7ffffffffffffff1a8a36406 <|
  consChunk 288 0x800000077d1b3bab6250a0c680000007c29c90b4ef56de108000000000000000b8900682 <|
  consChunk 288 0x80000001c05077c92818a0ae8000000302eec2280ffa6348800000056f9e99e107e91c28 <|
  consChunk 288 0x80000000102ccacc96d870f480000000938ff593cdac6a068000000110f9961eec30a2b3 <|
  consChunk 288 0x800000001f913ef85e818e8d8000000038519b118a6586ee800000005e718f0fef9e8b73 <|
  consChunk 288 0x800000000b6d5e6acd56aa728000000013282ec4efec72588000000009844a91e36ffc25 <|
  consChunk 288 0x800000000db3e14bd5be375980000000009d036efa7b470480000000109f9c262d5aea23 <|
  consChunk 288 0x8000000005287c62537f8200800000000513bed7bf1ae8e880000000021b4ae25259e944 <|
  consChunk 288 0x80000000001d299cb5e79a908000000004bdaecb7095123f80000000003dcdbfdbe1cb5d <|
  consChunk 288 0x800000000000000021924eed800000000010cc9399e25113800000000299742521ae0649 <|
  0x800000000007fa0db77e90b8800000000007f9e074ccfd6c8000000000000000028c418f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4290` pass. -/
theorem node4290_first : firstCheck 4290 node4290 = true := by
  cega

/-- The fields `13` to `24` of the node `4290` pass. -/
theorem node4290_second : fieldsCheck 13 12 4290 node4290 = true := by
  cega

/-- The stored value of the node `4291`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4291 : ℕ :=
  consChunk 288 0x8000000000000010764262e27fffffffffffffcc827c7677800000000000005e0073d35d <|
  consChunk 288 0x80000000000000593729ed267fffffffffffffa631dfdc107fffffffffffffbc4c7cf599 <|
  consChunk 288 0x7fffffffffffffcf9e22ba9d8000000000000016a57605187fffffffffffffb95d883ef6 <|
  consChunk 288 0x800000000000000afa44a9567ffffffffffffff16057b9ce800000000000001d1014d35c <|
  consChunk 288 0x7ffffffffffffff29db4b4828000000000000002e3ec825e8000000000000009b6c274b1 <|
  consChunk 288 0x7ffffffffffffff9b03624a1800000000000001253c85d7b8000000000000004ccd9b0b1 <|
  consChunk 288 0x7ffffffffffffffc4e553a52800000000000000e7983448a7fffffffffffffed7a37a410 <|
  consChunk 288 0x7ffffffffffffff8fc7aedec7ffffffffffffffea0a4f5667ffffffffffffff108303180 <|
  consChunk 288 0x800000077c4b5d4adb59e5e480000007c3303c1fc33fdee48000000000000000c9458373 <|
  consChunk 288 0x80000001be80899b1dcfebea80000003009e908cf0d62960800000056d58e74fae6c74fa <|
  consChunk 288 0x80000000101da8cc82ce58848000000092f9fbd26d7c352b800000010fc637ba75506d53 <|
  consChunk 288 0x800000001f892cd4839d366380000000383a8d9034a570d5800000005e30d055ce01396c <|
  consChunk 288 0x800000000b675dbd8d9c697b800000001321dce74649f837800000000980c3b862a6dc72 <|
  consChunk 288 0x800000000da16fef87f6220580000000009b7bb07ef638e8800000001095638476ce141b <|
  consChunk 288 0x80000000051f14641e95b41c8000000005087061cf7c1da6800000000219ea7b5523323d <|
  consChunk 288 0x80000000001ca03a6f9b09a98000000004b6fab45821301480000000003d319a6d2c3c1c <|
  consChunk 288 0x800000000000000021a1d30f80000000001087a1c0a495c780000000029a1b5e73848750 <|
  0x800000000007fc51096207f6800000000007fc24d6438f7f8000000000000000028d3c16

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4291` pass. -/
theorem node4291_first : firstCheck 4291 node4291 = true := by
  cega

/-- The fields `13` to `24` of the node `4291` pass. -/
theorem node4291_second : fieldsCheck 13 12 4291 node4291 = true := by
  cega

/-- The stored value of the node `4292`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4292 : ℕ :=
  consChunk 288 0x800000000000001d7c258f2d7fffffffffffffdb3e5aee6d800000000000004f644291bf <|
  consChunk 288 0x800000000000005f11baefcd7fffffffffffff9e8500d53c7fffffffffffffb24e00dda5 <|
  consChunk 288 0x7fffffffffffffcc7a07c1698000000000000017fb4a20c27fffffffffffffb53f740a7f <|
  consChunk 288 0x800000000000000c108d166f7fffffffffffffef7d83eb1b800000000000001f7a41d724 <|
  consChunk 288 0x7ffffffffffffff10e3b348c8000000000000001aab53bdc800000000000000b50237850 <|
  consChunk 288 0x7ffffffffffffff9240542418000000000000013bc5f247180000000000000050e6dbc95 <|
  consChunk 288 0x7ffffffffffffffc2e70fffc800000000000000f41d9e94c7fffffffffffffecb11c87cb <|
  consChunk 288 0x7ffffffffffffff89862330d7ffffffffffffffe8d0ddc517ffffffffffffff068e2f708 <|
  consChunk 288 0x800000077b6b9e73c184f1b480000007c3b498775266345a8000000000000000d9d73746 <|
  consChunk 288 0x80000001bcaf8de09b94f44180000002fe49877c7312879c800000056b07bb691f81dbe4 <|
  consChunk 288 0x80000000100ea503127335d7800000009264f6fb08f4f5f9800000010e93886005df02c0 <|
  consChunk 288 0x800000001f80f566048e964180000000382398b911472e2b800000005df0aa87893f1ae5 <|
  consChunk 288 0x800000000b613df0d9931ea680000000131b5151a600cd0480000000097d2de585924129 <|
  consChunk 288 0x800000000d8ed201405ce2a5800000000099fba3ab1b0ba180000000108ae10d5a54d5e7 <|
  consChunk 288 0x800000000515b0facd09d0a58000000004fd398c97cf67ab800000000218746914603a2b <|
  consChunk 288 0x80000000001c1be25517a3f08000000004b0882f45b3341e80000000003c960468406eae <|
  consChunk 288 0x800000000000000021b15e0a8000000000104849f822e39e80000000029ada5ab77c7f95 <|
  0x800000000007fe8b5d8c0173800000000007fe603bd378e28000000000000000028e2f4e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4292` pass. -/
theorem node4292_first : firstCheck 4292 node4292 = true := by
  cega

/-- The fields `13` to `24` of the node `4292` pass. -/
theorem node4292_second : fieldsCheck 13 12 4292 node4292 = true := by
  cega

/-- The stored value of the node `4293`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4293 : ℕ :=
  consChunk 288 0x800000000000002a874469637fffffffffffffea05cb82358000000000000040b95725e9 <|
  consChunk 288 0x8000000000000064e8a599847fffffffffffff96db75da3b7fffffffffffffa85000d73d <|
  consChunk 288 0x7fffffffffffffc9559a3f07800000000000001950a2fa807fffffffffffffb1237ab3b5 <|
  consChunk 288 0x800000000000000d27f5c6007fffffffffffffed98692ffa8000000000000021e66ab832 <|
  consChunk 288 0x7fffffffffffffef7ed48b4f800000000000000070fd2bb3800000000000000ceae5e06f <|
  consChunk 288 0x7ffffffffffffff89894b4a7800000000000001523685d6080000000000000054f86fd0b <|
  consChunk 288 0x7ffffffffffffffc0ea5aaf18000000000000010085c7a327fffffffffffffebe9ad49ec <|
  consChunk 288 0x7ffffffffffffff8334bf2757ffffffffffffffe79745c9c7fffffffffffffefcaa15760 <|
  consChunk 288 0x800000077a7c258404fd57a880000007c429c1575718b55e8000000000000000ea3cd108 <|
  consChunk 288 0x80000001badd9f63cd037e5a80000002fbefcd927c1b8e3e8000000568ab44739fad6000 <|
  consChunk 288 0x800000000fffbfa466d46ac98000000091d0eaea513a2afe800000010d619669bd5b8272 <|
  consChunk 288 0x800000001f78977ea23c7d2e80000000380cba4b98b7431f800000005db11c3d81c4a623 <|
  consChunk 288 0x800000000b5affdc06c5c5b28000000013148b9c910da3ba80000000097988d736641298 <|
  consChunk 288 0x800000000d7c09cab486539f8000000000988316418246d380000000108015243b7b9700 <|
  consChunk 288 0x80000000050c54da216c4e068000000004f21b2328783698800000000216e906874f4e48 <|
  consChunk 288 0x80000000001b9cd612a5eee18000000004aa5773d4f1daaf80000000003bfb3e30d149d7 <|
  consChunk 288 0x800000000000000021c0f2e78000000000100e4a5689c68f80000000029baf62fa2bf434 <|
  0x80000000000800bc7afc6c9580000000000800926c79ae008000000000000000028f1b21

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4293` pass. -/
theorem node4293_first : firstCheck 4293 node4293 = true := by
  cega

/-- The fields `13` to `24` of the node `4293` pass. -/
theorem node4293_second : fieldsCheck 13 12 4293 node4293 = true := by
  cega

/-- The stored value of the node `4294`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4294 : ℕ :=
  consChunk 288 0x8000000000000037971434f87ffffffffffffff8d83d2f1a80000000000000320037fa4d <|
  consChunk 288 0x800000000000006abbbbcb4a7fffffffffffff8f358c80a17fffffffffffff9e52ea2cbf <|
  consChunk 288 0x7fffffffffffffc630e34ee2800000000000001aa57ba7257fffffffffffffad09b010d3 <|
  consChunk 288 0x800000000000000e406d74627fffffffffffffebb11cb70680000000000000245482b7a4 <|
  consChunk 288 0x7fffffffffffffedefa097007fffffffffffffff36d2e1ad800000000000000e86eb1350 <|
  consChunk 288 0x7ffffffffffffff80dee857e800000000000001688ce81b180000000000000059026f02d <|
  consChunk 288 0x7ffffffffffffffbeef600d38000000000000010cd0c07737fffffffffffffeb23edba2f <|
  consChunk 288 0x7ffffffffffffff7cd2632f27ffffffffffffffe65df506e7fffffffffffffef2d59579b <|
  consChunk 288 0x80000007797cb2e4d86912fc80000007c48f7306779253c28000000000000000fa712375 <|
  consChunk 288 0x80000001b90aaec40b13a34c80000002f9914d689659c4f880000005664358ab83ff815d <|
  consChunk 288 0x800000000ff0f6f097175e8180000000913dc9fabec5fd46800000010c30529c8d90b392 <|
  consChunk 288 0x800000001f700db8ddd481a58000000037f5e8fca2cd0bdb800000005d72189c4e9ab147 <|
  consChunk 288 0x800000000b54a43184ff895f80000000130d883d2e6cc137800000000975d2c5675e4fa4 <|
  consChunk 288 0x800000000d6917dd9579b2df800000000097120e4243e026800000001074fd4888db285b <|
  consChunk 288 0x8000000005030171af3b87388000000004e715bfd0d35dc980000000021547dec54da38b <|
  consChunk 288 0x80000000001b233c3a07e8c28000000004a467f1eb8464b880000000003b617a781f2cd2 <|
  consChunk 288 0x800000000000000021d094bb80000000000fd9557dab210880000000029c988290f5684e <|
  0x80000000000802e3fa4a2e0e80000000000802bb00ca745a8000000000000000028fff78

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4294` pass. -/
theorem node4294_first : firstCheck 4294 node4294 = true := by
  cega

/-- The fields `13` to `24` of the node `4294` pass. -/
theorem node4294_second : fieldsCheck 13 12 4294 node4294 = true := by
  cega

/-- The stored value of the node `4295`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4295 : ℕ :=
  consChunk 288 0x8000000000000044aac7ddcf8000000000000007b4d8c145800000000000002339af1449 <|
  consChunk 288 0x80000000000000708aa2fdde7fffffffffffff8793c3d7437fffffffffffff94576287b1 <|
  consChunk 288 0x7fffffffffffffc30c0e2b73800000000000001bf9c2176e7fffffffffffffa8f24d9947 <|
  consChunk 288 0x800000000000000f59d4db6c7fffffffffffffe9c7caa4df8000000000000026c45fcb0d <|
  consChunk 288 0x7fffffffffffffec60cf1ae77ffffffffffffffdfc47ef2c80000000000000102401b592 <|
  consChunk 288 0x7ffffffffffffff78426298f8000000000000017ec7170bb8000000000000005d0531fd4 <|
  consChunk 288 0x7ffffffffffffffbcf61f73180000000000000118fdf5b307fffffffffffffea5fe5057e <|
  consChunk 288 0x7ffffffffffffff765e612337ffffffffffffffe525202f97fffffffffffffee91018879 <|
  consChunk 288 0x80000007786cb51e580a299480000007c4e51d7d673998c680000000000000010a723b21 <|
  consChunk 288 0x80000001b7368a592d289e5480000002f72dc0ea6b7af9518000000563cf8733fab15dac <|
  consChunk 288 0x800000000fe24795930d21bd8000000090ab7869a97587a1800000010aff95c031f02902 <|
  consChunk 288 0x800000001f674f4c676349ef8000000037df15e29031f598800000005d3389a09fb9b2b7 <|
  consChunk 288 0x800000000b4e2b7983101d5c800000001306411c369f92d980000000097208abc58eb952 <|
  consChunk 288 0x800000000d55fb677eb9d05a800000000095a8b476ec4ed780000000106994a6051ac9ff <|
  consChunk 288 0x8000000004f9b730dda994a58000000004dc29c90394f90a8000000002138fd7a52a1b14 <|
  consChunk 288 0x80000000001aaf2745a3abac80000000049eb8713c4d8be380000000003ac8df74c2ad83 <|
  consChunk 288 0x800000000000000021e046a580000000000fa918ca89c23d80000000029d9390aa0472e1 <|
  0x80000000000805015c9a8bf980000000000804d979e887c180000000000000000290dc3e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4295` pass. -/
theorem node4295_first : firstCheck 4295 node4295 = true := by
  cega

/-- The fields `13` to `24` of the node `4295` pass. -/
theorem node4295_second : fieldsCheck 13 12 4295 node4295 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

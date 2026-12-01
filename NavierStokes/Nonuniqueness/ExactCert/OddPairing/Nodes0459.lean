/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0447
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3672` to `3679` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3672` to `3679`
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

* `node3672` to `node3679`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3672_first`, `_second` to `node3679_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3672`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3672 : ℕ :=
  consChunk 288 0x80000000000001cc691f7f6680000000000001d22bd93e1e7ffffffffffffe5007318acb <|
  consChunk 288 0x80000000000000f86517285e7ffffffffffffec36d84752e7ffffffffffffe7b61c9734f <|
  consChunk 288 0x7fffffffffffff76e4f2eee68000000000000039b607bb7e7fffffffffffff4d2634a8d1 <|
  consChunk 288 0x800000000000002f6ed09d1a7fffffffffffffb29f31182680000000000000692513f349 <|
  consChunk 288 0x7fffffffffffffc3eaf30f177fffffffffffffda23be1595800000000000003c910d5890 <|
  consChunk 288 0x7fffffffffffffef12468e4b800000000000003cd3a2013880000000000000122b3c8d06 <|
  consChunk 288 0x7ffffffffffffffac74785ab800000000000002097d075757fffffffffffffd70acd2fde <|
  consChunk 288 0x7fffffffffffffed3d8d7fb88000000000000000c26415a27fffffffffffffe3624d3fe8 <|
  consChunk 288 0x8000000614c1ddebec5802d08000000610628fd23aca2e2b7ffffffffffffffe9b3a787b <|
  consChunk 288 0x800000018e4f834d1223fb2380000002ac7055d56cf3b0c980000004a521e9684e87b0c9 <|
  consChunk 288 0x800000000ceb6ea8a987878f8000000078e1aa41e5fed58480000000e98307b3ab9c977d <|
  consChunk 288 0x800000001cdb367da8de8d028000000030077a96e31f6da5800000004c30ad7db771c3ee <|
  consChunk 288 0x8000000008e5303b13742f2680000000126a59bb8b438e6c8000000009917802476152fb <|
  consChunk 288 0x800000000c054955898b29558000000000ab1e09a9621787800000000f8df3a7066124fb <|
  consChunk 288 0x80000000037d776820de4a258000000004bfc33bdd379501800000000181e4e0faaac166 <|
  consChunk 288 0x80000000002764c2f214c2f180000000037ef18173cea2b18000000000407c3f22eb20d1 <|
  consChunk 288 0x800000000000000029c13d2b80000000001974e3babfc4ce8000000002517acd5632fb34 <|
  0x80000000000b63c0b6923ed580000000000b63e59077d3948000000000000000030a8cd2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3672` pass. -/
theorem node3672_first : firstCheck 3672 node3672 = true := by
  cega

/-- The fields `13` to `24` of the node `3672` pass. -/
theorem node3672_second : fieldsCheck 13 12 3672 node3672 = true := by
  cega

/-- The stored value of the node `3673`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3673 : ℕ :=
  consChunk 288 0x80000000000001c0b6e5bc5880000000000001c44ccd38b67ffffffffffffe5e20ae8056 <|
  consChunk 288 0x80000000000000f3d709c61e7ffffffffffffec994864f1e7ffffffffffffe83da227292 <|
  consChunk 288 0x7fffffffffffff799ec10dc580000000000000389e8c1a547fffffffffffff5069edb81c <|
  consChunk 288 0x800000000000002e6dc98b177fffffffffffffb4716b21558000000000000066de4dc91a <|
  consChunk 288 0x7fffffffffffffc52aa27cf07fffffffffffffdb43ab46f3800000000000003b22286847 <|
  consChunk 288 0x7fffffffffffffef7703e9d0800000000000003bda1e16c68000000000000011fb1e384e <|
  consChunk 288 0x7fffffffffffffface3cee168000000000000020178680a17fffffffffffffd777852a6a <|
  consChunk 288 0x7fffffffffffffedc85427928000000000000000ce91c5507fffffffffffffe3dfda1406 <|
  consChunk 288 0x8000000612eec6ff7024bcf5800000060e1d7356041568a37ffffffffffffffe8555d199 <|
  consChunk 288 0x800000018f35d14547286ee280000002ad038a7103c0cec080000004a4a16713731dec94 <|
  consChunk 288 0x800000000cf28c3c1d96b4d98000000079333698946899de80000000ea3f397a4b83908d <|
  consChunk 288 0x800000001cc58d085ae417a3800000002fe8ced4154efcf2800000004c32a3de9b292570 <|
  consChunk 288 0x8000000008e1c121287ae9a080000000126bea7db4e1954580000000098cd73b9dd1bfeb <|
  consChunk 288 0x800000000c16eda05c2403ca8000000000a970de9eaf82bc800000000f9dfe894bd32884 <|
  consChunk 288 0x80000000038565f282719ba08000000004c7f0c351739e3a8000000001875626e3d9bda2 <|
  consChunk 288 0x800000000027981a308331b380000000037ed79faa5bc8c9800000000040cc24404ac5d9 <|
  consChunk 288 0x800000000000000029822c9c800000000019de38d7353d7c80000000024b0a32a51bcb23 <|
  0x80000000000b5efaa6c23c7880000000000b5f1c449d3da88000000000000000030898f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3673` pass. -/
theorem node3673_first : firstCheck 3673 node3673 = true := by
  cega

/-- The fields `13` to `24` of the node `3673` pass. -/
theorem node3673_second : fieldsCheck 13 12 3673 node3673 = true := by
  cega

/-- The stored value of the node `3674`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3674 : ℕ :=
  consChunk 288 0x80000000000001b508fec35f80000000000001b676cf480e7ffffffffffffe6c2f129bd5 <|
  consChunk 288 0x80000000000000ef46cc5c077ffffffffffffecfbdc264967ffffffffffffe8c5286c62c <|
  consChunk 288 0x7fffffffffffff7c56b674cc8000000000000037873ce8c07fffffffffffff53ae27d382 <|
  consChunk 288 0x800000000000002d6d77e2467fffffffffffffb6417f560580000000000000649a5babf9 <|
  consChunk 288 0x7fffffffffffffc66ba327257fffffffffffffdc6383864a8000000000000039b38f529d <|
  consChunk 288 0x7fffffffffffffefdce9c6e0800000000000003ade9aaf508000000000000011cae07af9 <|
  consChunk 288 0x7ffffffffffffffad4cc923b800000000000001f964884677fffffffffffffd7e4f8f87a <|
  consChunk 288 0x7fffffffffffffee506f84c88000000000000000da9a3dcd7fffffffffffffe45bfcad38 <|
  consChunk 288 0x800000061114f2cff9d99474800000060bd2f899480014127ffffffffffffffe6f450728 <|
  consChunk 288 0x80000001901963af50f63db080000002ad9162427b2a978680000004a4197d47c0fd15fd <|
  consChunk 288 0x800000000cf9ca1a93f8364580000000798594c9394091d580000000eafb0fa3177e6ecd <|
  consChunk 288 0x800000001caf6771af5f8476800000002fca5808e8c1558b800000004c35820b08ce07a7 <|
  consChunk 288 0x8000000008de4ee33fbc727f80000000126cab25971a0926800000000987e471fe0cf9c9 <|
  consChunk 288 0x800000000c286f238d6d9d398000000000a7c72e62041b38800000000fad73efcd8dd26b <|
  consChunk 288 0x80000000038da5928dcda7c08000000004d01d478d45117780000000018cda85fd79a6b2 <|
  consChunk 288 0x800000000027c75a7d4e567a80000000037f1cb79a1d12e680000000004117a58dd34f19 <|
  consChunk 288 0x80000000000000002944cc2880000000001a46b9cdfd76a6800000000244be67c40b0a4a <|
  0x80000000000b5a2ce8af831180000000000b5a4b52fb0568800000000000000003069ce2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3674` pass. -/
theorem node3674_first : firstCheck 3674 node3674 = true := by
  cega

/-- The fields `13` to `24` of the node `3674` pass. -/
theorem node3674_second : fieldsCheck 13 12 3674 node3674 = true := by
  cega

/-- The stored value of the node `3675`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3675 : ℕ :=
  consChunk 288 0x80000000000001a95f697bee80000000000001a8a9daebc67ffffffffffffe7a3262ecf4 <|
  consChunk 288 0x80000000000000eab4516a6b7ffffffffffffed5e93bb47e7ffffffffffffe94caf5b0fa <|
  consChunk 288 0x7fffffffffffff7f0cefcfdd8000000000000036701023d27fffffffffffff56f2fb20f8 <|
  consChunk 288 0x800000000000002c6de0f0327fffffffffffffb80f6e716a8000000000000062592ba22b <|
  consChunk 288 0x7fffffffffffffc7ade7c3247fffffffffffffdd8345127880000000000000384550011c <|
  consChunk 288 0x7ffffffffffffff043fc1fa88000000000000039e117f3d280000000000000119a8009eb <|
  consChunk 288 0x7ffffffffffffffadaecf1e4800000000000001f13fdaef97fffffffffffffd85330240a <|
  consChunk 288 0x7fffffffffffffeed5eab8c98000000000000000e66e575b7fffffffffffffe4d6d492b9 <|
  consChunk 288 0x800000060f3422ddf107960d800000060982e3a22d0bbd4c7ffffffffffffffe591165e7 <|
  consChunk 288 0x8000000190fa15946ad62a1780000002ae19b17b413abe2a80000004a389f4a0ae77e01c <|
  consChunk 288 0x800000000d0126b2fee8ea508000000079d8b59e5c398b0880000000ebb66e002ccb8e4b <|
  consChunk 288 0x800000001c98c73f06c63ec6800000002fac160560ade8fe800000004c3941523d76bbc4 <|
  consChunk 288 0x8000000008dad9f434f2fb5980000000126c98d6b033b2068000000009829fca4968c75d <|
  consChunk 288 0x800000000c39c8c01198a4528000000000a621954103a4d6800000000fbc4cd5d9564afb <|
  consChunk 288 0x8000000003963479245932fe8000000004d8480ddeb621fd8000000001926fd136e62034 <|
  consChunk 288 0x800000000027f22ff6db576480000000037fc14b1bcbb3b48000000000415ec9bbf1b9c5 <|
  consChunk 288 0x80000000000000002909111280000000001aae3ae872eb6780000000023e99b45ba85318 <|
  0x80000000000b55573b70bbc180000000000b55727a99c9d08000000000000000030498b4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3675` pass. -/
theorem node3675_first : firstCheck 3675 node3675 = true := by
  cega

/-- The fields `13` to `24` of the node `3675` pass. -/
theorem node3675_second : fieldsCheck 13 12 3675 node3675 = true := by
  cega

/-- The stored value of the node `3676`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3676 : ℕ :=
  consChunk 288 0x800000000000019db9ea9482800000000000019ae5ae350d7ffffffffffffe882adf7710 <|
  consChunk 288 0x80000000000000e61f6436157ffffffffffffedc172116097ffffffffffffe9d43a047b4 <|
  consChunk 288 0x7fffffffffffff81c1a75a0e800000000000003558f055767fffffffffffff5a38a0aff6 <|
  consChunk 288 0x800000000000002b6efdcd087fffffffffffffb9db4d2d4180000000000000601a925515 <|
  consChunk 288 0x7fffffffffffffc8f170c6b57fffffffffffffdea2f1025e8000000000000036d7680214 <|
  consChunk 288 0x7ffffffffffffff0ac469f4e8000000000000038e18ccc69800000000000001169fcc426 <|
  consChunk 288 0x7ffffffffffffffae0928620800000000000001e90847f347fffffffffffffd8c235937d <|
  consChunk 288 0x7fffffffffffffef58d7de038000000000000000f1fbd7ca7fffffffffffffe550893627 <|
  consChunk 288 0x800000060d4c4f0009deede080000006072d2d311a63b0ab7ffffffffffffffe42c757f9 <|
  consChunk 288 0x8000000191d7d4c94946714c80000002ae9c68d280c45a6c80000004a2f2c2a23ceec341 <|
  consChunk 288 0x800000000d08a159541f3f00800000007a2c91bda242de8f80000000ec7145258dd27a81 <|
  consChunk 288 0x800000001c81b0ee7d58aae5800000002f8e0cf8f9e88f07800000004c3de0fa736b5f2f <|
  consChunk 288 0x8000000008d762b6560161c380000000126bb2f7be96fc4280000000097d0a8b9cd43d55 <|
  consChunk 288 0x800000000c4af5f7d0d9640f8000000000a48094e3a3a4f1800000000fca83eb102234a2 <|
  consChunk 288 0x80000000039f1123cc13e95c8000000004e07053f926465f800000000198142b1adbbba5 <|
  consChunk 288 0x8000000000281838fdbe4def800000000380c6024a104cd7800000000041a1904e1fa892 <|
  consChunk 288 0x800000000000000028cef0c580000000001b14813241b3168000000002389e5f7baee156 <|
  0x80000000000b50798f91a07580000000000b5091abf767d4800000000000000003028c84

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3676` pass. -/
theorem node3676_first : firstCheck 3676 node3676 = true := by
  cega

/-- The fields `13` to `24` of the node `3676` pass. -/
theorem node3676_second : fieldsCheck 13 12 3676 node3676 = true := by
  cega

/-- The stored value of the node `3677`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3677 : ℕ :=
  consChunk 288 0x800000000000019218226fdf800000000000018d29e0f4ba7ffffffffffffe9618ecf0ed <|
  consChunk 288 0x80000000000000e187b789bf7ffffffffffffee247bcc35a7ffffffffffffea5bcd6b9f8 <|
  consChunk 288 0x7fffffffffffff847529dcb5800000000000003441c0de197fffffffffffff5d7f661949 <|
  consChunk 288 0x800000000000002a70bfb77d7fffffffffffffbba53d1751800000000000005dde5450e3 <|
  consChunk 288 0x7fffffffffffffca36473c107fffffffffffffdfc28a251c800000000000003569ca7046 <|
  consChunk 288 0x7ffffffffffffff115d979368000000000000037dfea9096800000000000001139587fcd <|
  consChunk 288 0x7ffffffffffffffae5b09c60800000000000001e0bb66ad27fffffffffffffd932163085 <|
  consChunk 288 0x7fffffffffffffefd94dd12b8000000000000000fd2e83de7fffffffffffffe5c946f02a <|
  consChunk 288 0x800000060b5daa189e6472fd8000000604d20705052b8b2b7ffffffffffffffe2c758602 <|
  consChunk 288 0x8000000192b2a4659272f43f80000002af1998c3641dc9e680000004a2540e0b5eaf3bd6 <|
  consChunk 288 0x800000000d103a69d0695f52800000007a812ad1d6c6576c80000000ed2b944520d94612 <|
  consChunk 288 0x800000001c6a2c46953a9464800000002f7045f8338d5946800000004c43670deaa7cc3f <|
  consChunk 288 0x8000000008d3e9799d96beba800000001269fb7145af962f800000000977273d0c224b69 <|
  consChunk 288 0x800000000c5bf30cd809b2f68000000000a2e48fba34e4d7800000000fd815cbd5e01298 <|
  consChunk 288 0x8000000003a83a70211eae628000000004e8954f19ebebe480000000019dc61457de3a4d <|
  consChunk 288 0x8000000000283904d0ef1d178000000003822bb3f21eaff4800000000041dfee6afd6355 <|
  consChunk 288 0x8000000000000000289660d680000000001b7941400a6609800000000232ceb1a901699a <|
  0x80000000000b4b940376426880000000000b4ba9056a3fde80000000000000000300786c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3677` pass. -/
theorem node3677_first : firstCheck 3677 node3677 = true := by
  cega

/-- The fields `13` to `24` of the node `3677` pass. -/
theorem node3677_second : fieldsCheck 13 12 3677 node3677 = true := by
  cega

/-- The stored value of the node `3678`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3678 : ℕ :=
  consChunk 288 0x800000000000018679aadfd3800000000000017f760424db7ffffffffffffea3fcf69f4d <|
  consChunk 288 0x80000000000000dcecf9c4e37ffffffffffffee87b5dfeba7ffffffffffffeae36eeed2e <|
  consChunk 288 0x7fffffffffffff8727c7b53680000000000000332a63cb8d7fffffffffffff60c79ca90e <|
  consChunk 288 0x8000000000000029731607377fffffffffffffbd6d62cc5e800000000000005ba4329d9d <|
  consChunk 288 0x7fffffffffffffcb7c75b1bb7fffffffffffffe0e21380bb8000000000000033fc680367 <|
  consChunk 288 0x7ffffffffffffff180c515998000000000000036dc220bcc800000000000001108956002 <|
  consChunk 288 0x7ffffffffffffffaea3a8457800000000000001d856cd4807fffffffffffffd9a2df19f1 <|
  consChunk 288 0x7ffffffffffffff05765378b800000000000000107f194a17fffffffffffffe6413af03b <|
  consChunk 288 0x80000006096899ca142d7cb5800000060271d390a51bde127ffffffffffffffe162ba619 <|
  consChunk 288 0x80000001938a9a8ef18eab2880000002af916dd24a3b1c1c80000004a1ae2854d4e6035d <|
  consChunk 288 0x800000000d17f33153306b3f800000007ad68ab2caab023080000000ede567cec0130e00 <|
  consChunk 288 0x800000001c5243efa09a9def800000002f52ce6985a8116d800000004c49dfa4ca9cc947 <|
  consChunk 288 0x8000000008d06e7d5ac8fd05800000001267766aff38fc5b800000000970f98091406f64 <|
  consChunk 288 0x800000000c6cbcf558be3a008000000000a14dca82a95033800000000fe500d58dbf6e2a <|
  consChunk 288 0x8000000003b1af941e12518c8000000004f0b62cb3059d5c8000000001a3846180d0b612 <|
  consChunk 288 0x80000000002854162ed305c8800000000383f35f973b286880000000004219cf7ed87a5b <|
  consChunk 288 0x8000000000000000285f570480000000001bdc204f6a425080000000022d2cf0b4b497ac <|
  0x80000000000b46a6e244afa480000000000b46b8d20ad700800000000000000002fe5c85

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3678` pass. -/
theorem node3678_first : firstCheck 3678 node3678 = true := by
  cega

/-- The fields `13` to `24` of the node `3678` pass. -/
theorem node3678_second : fieldsCheck 13 12 3678 node3678 = true := by
  cega

/-- The stored value of the node `3679`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3679 : ℕ :=
  consChunk 288 0x800000000000017ade363a498000000000000171c9c2bc677ffffffffffffeb1d74ed545 <|
  consChunk 288 0x80000000000000d84ee9ded87ffffffffffffeeeb241ab3e7ffffffffffffeb6b229eb52 <|
  consChunk 288 0x7fffffffffffff89d9c51f26800000000000003212bff97f7fffffffffffff641187b87a <|
  consChunk 288 0x800000000000002875f46c157fffffffffffffbf33dbb59480000000000000596bf7f858 <|
  consChunk 288 0x7fffffffffffffccc400cf5e7fffffffffffffe2018ec36f80000000000000328f378993 <|
  consChunk 288 0x7ffffffffffffff1ed1583aa8000000000000035d628bec98000000000000010d7b4100c <|
  consChunk 288 0x7ffffffffffffffaee24d18d800000000000001cfd8640507fffffffffffffda149bc54a <|
  consChunk 288 0x7ffffffffffffff0d335651c8000000000000001123143747fffffffffffffe6b88efdf5 <|
  consChunk 288 0x80000006076da2ef33c5830c80000006000d12e75c7663b87ffffffffffffffdfff937db <|
  consChunk 288 0x80000001945fda09fcade4db80000002b004269e6c82d02680000004a1017dbbaac61e88 <|
  consChunk 288 0x800000000d1fcd9fa43b1931800000007b2cc0b6c4313d0280000000ee9ed51a7aba0a5b <|
  consChunk 288 0x800000001c3a046d2cea884d800000002f35b679f2566cad800000004c515ad291430b32 <|
  consChunk 288 0x8000000008ccf1f4ea6ff5c180000000126429964f83a81480000000096a85b31d92f677 <|
  consChunk 288 0x800000000c7d5126d032281880000000009fbc7395399861800000000ff1449fbe29d124 <|
  consChunk 288 0x8000000003bb6ffc2316d1e48000000004f8d2148279bb258000000001a94e19c76251a5 <|
  consChunk 288 0x80000000002868e9ab82c63e8000000003861e1a567179d68000000000424f19870c8b82 <|
  consChunk 288 0x80000000000000002829c93e80000000001c3cb7af7b9ea0800000000227bb566732fb01 <|
  0x80000000000b41b2968cc1ab80000000000b41c17c5b9e92800000000000000002fc38e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3679` pass. -/
theorem node3679_first : firstCheck 3679 node3679 = true := by
  cega

/-- The fields `13` to `24` of the node `3679` pass. -/
theorem node3679_second : fieldsCheck 13 12 3679 node3679 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

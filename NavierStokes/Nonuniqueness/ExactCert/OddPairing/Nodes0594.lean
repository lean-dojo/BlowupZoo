/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0582
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4752` to `4759` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4752` to `4759`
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

* `node4752` to `node4759`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4752_first`, `_second` to `node4759_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4752`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4752 : ℕ :=
  consChunk 288 0x7fffffffffffe7c34d5b93ba7fffffffffffa856e1990fe780000000000045195e017ea9 <|
  consChunk 288 0x7ffffffffffff17589a5ea4280000000000018262f2e64cd8000000000000c68deaaf754 <|
  consChunk 288 0x8000000000000c08089b40bb7ffffffffffffa6ea80f64a6800000000000044f6e841a98 <|
  consChunk 288 0x7fffffffffffff20cd1490df80000000000001e4d4c0ee627ffffffffffff93b591b9f82 <|
  consChunk 288 0x8000000000000335baf252088000000000000206064495927ffffffffffff9220812a5fc <|
  consChunk 288 0x7ffffffffffffea921d4c0e77ffffffffffffd2611387afd7fffffffffffff3d8050ccf3 <|
  consChunk 288 0x7ffffffffffffe46b3d8e4177ffffffffffffce4fc8bd94480000000000001776ac390d6 <|
  consChunk 288 0x80000000000001a18218219f80000000000001ba4493bc6d800000000000021d18015f5b <|
  consChunk 288 0x8000000667d49c2b081ade8380000003bf59fbd609309cab7ffffffffffffe170918e2bf <|
  consChunk 288 0x80000000ea7ee20de12073408000000141890141bd557e08800000033958c4af08d851b1 <|
  consChunk 288 0x80000000090a973aaf7152b1800000004f695d6eb9f0c3a580000000a76a76f947544b03 <|
  consChunk 288 0x800000000e78183041a949fe8000000026322ccf7de72e8d800000003a00b3b850fc05dc <|
  consChunk 288 0x8000000005c79c152aebd141800000000c0c91efb84cb72c8000000004bb467a5b749bb4 <|
  consChunk 288 0x8000000005f3eb4d1107aa9e80000000000ceb5b53d88ecf8000000008c9a5e58542a517 <|
  consChunk 288 0x80000000032613cc137ce912800000000392417f51c2bdf78000000000d38f93ec93a74a <|
  consChunk 288 0x80000000001cb240672510fc800000000344c6a9de92fb5880000000002f7a4aecb8a640 <|
  consChunk 288 0x80000000000000d320773d408000000000325d9c17dd9a108000000001a24d03c20ab077 <|
  0x80000000001425530e0929938000000000143ce32118d4568000000000000000927742c9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4752` pass. -/
theorem node4752_first : firstCheck 4752 node4752 = true := by
  cega

/-- The fields `13` to `24` of the node `4752` pass. -/
theorem node4752_second : fieldsCheck 13 12 4752 node4752 = true := by
  cega

/-- The stored value of the node `4753`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4753 : ℕ :=
  consChunk 288 0x7fffffffffffe67bc98cc4e97fffffffffffa5522207b9328000000000004706e6409f53 <|
  consChunk 288 0x7ffffffffffff0e4c6573499800000000000192ffe954fd48000000000000d437e244d06 <|
  consChunk 288 0x8000000000000c92aadad6f77ffffffffffffa277e563e3780000000000004b51f961473 <|
  consChunk 288 0x7ffffffffffffef78171693f8000000000000216245b47777ffffffffffff907abad9130 <|
  consChunk 288 0x80000000000003492c5719468000000000000223532e4e557ffffffffffff8da64473d20 <|
  consChunk 288 0x7ffffffffffffeb5460193407ffffffffffffd060e065b7a7fffffffffffff287dc1136c <|
  consChunk 288 0x7ffffffffffffe4b766106d27ffffffffffffcb56ad4cbde800000000000018460624af9 <|
  consChunk 288 0x80000000000001b54b05472180000000000001d61f8cd608800000000000022b2439687f <|
  consChunk 288 0x8000000679bc53bd3bee606380000003c6b75069e44945bc7ffffffffffffe1b9cf86999 <|
  consChunk 288 0x80000000ec7c6ebf9e091fc980000001429c423a46c6864b800000033c3f0187c3d75384 <|
  consChunk 288 0x800000000928d4ba49a2061b800000004f9da8a8cb433ae580000000a80f49278231db81 <|
  consChunk 288 0x800000000e81244d76eae33680000000264712502a820da2800000003a8934c9ce837f7e <|
  consChunk 288 0x8000000005cdd6296b40fc00800000000c3475c29ca2a6508000000004c2b5839715eb47 <|
  consChunk 288 0x8000000005f9b33e8da9d40980000000000dd7d109f292ad8000000008c9b101671eae33 <|
  consChunk 288 0x800000000334607d4c02e244800000000395c30e9dede8528000000000d28bce97971ee6 <|
  consChunk 288 0x80000000001f7675d7c63c34800000000343d5ddb6003abe80000000002e22a793a2ab63 <|
  consChunk 288 0x80000000000000d8dd38e80e800000000031497c59f0e7848000000001a5105373573cbe <|
  0x80000000001441b098a7e76780000000001458fd2296e1de80000000000000009507a664

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4753` pass. -/
theorem node4753_first : firstCheck 4753 node4753 = true := by
  cega

/-- The fields `13` to `24` of the node `4753` pass. -/
theorem node4753_second : fieldsCheck 13 12 4753 node4753 = true := by
  cega

/-- The stored value of the node `4754`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4754 : ℕ :=
  consChunk 288 0x7fffffffffffe525553153707fffffffffffa230af03331980000000000049078a6cd1ad <|
  consChunk 288 0x7ffffffffffff04e131b16ab8000000000001a444be4b7d78000000000000e284bf9fa70 <|
  consChunk 288 0x8000000000000d2253a930b97ffffffffffff9dd999b89b780000000000005206b70cc19 <|
  consChunk 288 0x7ffffffffffffecc1cb793a7800000000000024ab11f70847ffffffffffff8d2004cf9dc <|
  consChunk 288 0x800000000000035d1da28e2e80000000000002420dff2d877ffffffffffff890d5b864d7 <|
  consChunk 288 0x7ffffffffffffec30653cc1a7ffffffffffffce4304415b77fffffffffffff12e1a23df5 <|
  consChunk 288 0x7ffffffffffffe515936244a7ffffffffffffc84910e20c180000000000001920510ce2c <|
  consChunk 288 0x80000000000001ca8f5a744e80000000000001f2715e2379800000000000023973fbba50 <|
  consChunk 288 0x800000068c12bb069da8260580000003ce4541f1c9b602207ffffffffffffe2141bc071b <|
  consChunk 288 0x80000000ee86fa30ac5896608000000143ba396f663e9c35800000033f37b978e546e842 <|
  consChunk 288 0x8000000009484399784822f1800000004fd4df60aede274e80000000a8b6d175cb90007b <|
  consChunk 288 0x800000000e8b2cd5feab607580000000265be82de43d9d27800000003b14b048f5be5737 <|
  consChunk 288 0x8000000005d4436e711974f6800000000c5cd1dba1f492558000000004ca9d078d2e4dd2 <|
  consChunk 288 0x8000000005ffe7fabea472ea80000000000ed954ed0bac508000000008c97934e5898f9c <|
  consChunk 288 0x800000000342f7860238c5f980000000039947e60c4c84c68000000000d19bc576119795 <|
  consChunk 288 0x80000000002259c37997e8ce800000000342c4702a8a6ec980000000002cc0bc5ecdd16c <|
  consChunk 288 0x80000000000000dec561c3f08000000000301d3554a8d09c8000000001a81cf8c1ed6f26 <|
  0x8000000000145e66505cb48f800000000014756a37059c31800000000000000097c52145

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4754` pass. -/
theorem node4754_first : firstCheck 4754 node4754 = true := by
  cega

/-- The fields `13` to `24` of the node `4754` pass. -/
theorem node4754_second : fieldsCheck 13 12 4754 node4754 = true := by
  cega

/-- The stored value of the node `4755`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4755 : ℕ :=
  consChunk 288 0x7fffffffffffe3bf7f6b0f137fffffffffff9ef1bdec101e8000000000004b1bea28b591 <|
  consChunk 288 0x7fffffffffffefb143d732bd8000000000001b6363a92ad58000000000000f1797b284fe <|
  consChunk 288 0x8000000000000db7225480d37ffffffffffff990e8d4c72580000000000005918673d9ea <|
  consChunk 288 0x7ffffffffffffe9e906d85d980000000000002829de41bc87ffffffffffff89a43df5fb0 <|
  consChunk 288 0x80000000000003719793fd38800000000000026241aa6e737ffffffffffff845596f56d1 <|
  consChunk 288 0x7ffffffffffffed2755ab2fa7ffffffffffffcc062fb6de37ffffffffffffefcaf174be6 <|
  consChunk 288 0x7ffffffffffffe586849a69d7ffffffffffffc5274693bdd80000000000001a05f12dbbf <|
  consChunk 288 0x80000000000001e15d91d1a1800000000000020f2e2503c780000000000002480f8be8e1 <|
  consChunk 288 0x800000069eda8828934a553880000003d6054267b6feb4017ffffffffffffe27ffac085c <|
  consChunk 288 0x80000000f09ee1595b3ed1968000000144e34f4d2ae7fbe5800000034243b113f66e0728 <|
  consChunk 288 0x800000000968eb0509afb3d080000000500f26c26593362180000000a9612c0aed308063 <|
  consChunk 288 0x800000000e96403a3a6f218c800000002670b5650519be0f800000003ba3320b80f4455a <|
  consChunk 288 0x8000000005dae5d1de184437800000000c859fcfa84541dc8000000004d300f736bb7742 <|
  consChunk 288 0x8000000006068f982493862f80000000000fefaf54a8f6048000000008c901b0f767bd20 <|
  consChunk 288 0x800000000351d35c620b110880000000039cd04221b56c1e8000000000d0c27738395d3a <|
  consChunk 288 0x80000000002559ce598278d28000000003419534457af52480000000002b5605342e5197 <|
  consChunk 288 0x80000000000000e4da3d10f880000000002edad7b0cb82378000000001ab7634b47e020d <|
  0x8000000000147b76311c7b0b800000000014922c2c9c4a7480000000000000009aa4b0e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4755` pass. -/
theorem node4755_first : firstCheck 4755 node4755 = true := by
  cega

/-- The fields `13` to `24` of the node `4755` pass. -/
theorem node4755_second : fieldsCheck 13 12 4755 node4755 = true := by
  cega

/-- The stored value of the node `4756`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4756 : ℕ :=
  consChunk 288 0x7fffffffffffe249d6a3d5ee7fffffffffff9b94832fabd88000000000004d44a75ff2a7 <|
  consChunk 288 0x7fffffffffffef0e2bfa3f4f8000000000001c8d9316c00a8000000000001011b1aff84c <|
  consChunk 288 0x8000000000000e51364160b27ffffffffffff9415b042c4e8000000000000608a61c6539 <|
  consChunk 288 0x7ffffffffffffe6ece28010680000000000002be0e6117a67ffffffffffff86062994d9b <|
  consChunk 288 0x8000000000000386a3b60c4b8000000000000283f921af2f7ffffffffffff7f7ecdbbb5f <|
  consChunk 288 0x7ffffffffffffee3a5d432cd7ffffffffffffc9a90bc89297ffffffffffffee5e9d9ff78 <|
  consChunk 288 0x7ffffffffffffe60af5c901a7ffffffffffffc1f1adf818280000000000001af74bdd3bb <|
  consChunk 288 0x80000000000001f9c3df0d05800000000000022c48fb1f34800000000000025700146228 <|
  consChunk 288 0x80000006b2167185ea2c1fff80000003ddf8cd84dcd47c247ffffffffffffe2fde9bddae <|
  consChunk 288 0x80000000f2c483412f0f6315800000014617f08ffb4149a5800000034563b3d1a153f915 <|
  consChunk 288 0x80000000098ad21639f829e580000000504ca63b3670586480000000aa0e76d316b0856e <|
  consChunk 288 0x800000000ea26dc80dfad0f980000000268581afa18f94e4800000003c34c6322888b0e9 <|
  consChunk 288 0x8000000005e1bf46cb7dd1f4800000000caed8ff88fcd7028000000004dbe55a6911a7f7 <|
  consChunk 288 0x80000000060db06a618c92488000000000111a8a77b321a18000000008c84dfb59b02aa3 <|
  consChunk 288 0x800000000360ee1b5faefdca8000000003a05c6737587d4a8000000000d0032dce648e08 <|
  consChunk 288 0x80000000002873f4139048b18000000003404b301cbe6bbc800000000029e42772f7d238 <|
  consChunk 288 0x80000000000000eb1d1ea45180000000002d84a76dc732208000000001af1f4df63c2f6a <|
  0x80000000001498e2391311b6800000000014af44d29229fb80000000000000009d8d55a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4756` pass. -/
theorem node4756_first : firstCheck 4756 node4756 = true := by
  cega

/-- The fields `13` to `24` of the node `4756` pass. -/
theorem node4756_second : fieldsCheck 13 12 4756 node4756 = true := by
  cega

/-- The stored value of the node `4757`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4757 : ℕ :=
  consChunk 288 0x7fffffffffffe0c3ea28101b7fffffffffff9818340f84958000000000004f8264b36812 <|
  consChunk 288 0x7fffffffffffee649fa6e8678000000000001dc326bf24ca8000000000001116e9d1b981 <|
  consChunk 288 0x8000000000000ef0adf13fd87ffffffffffff8eedf9bd5888000000000000686000096b5 <|
  consChunk 288 0x7ffffffffffffe3cc7fec9e680000000000002fd2683b71d7ffffffffffff82448cc3337 <|
  consChunk 288 0x800000000000039c4bef4fd880000000000002a73f5292837ffffffffffff7a88e676269 <|
  consChunk 288 0x7ffffffffffffef6aa45c4f17ffffffffffffc72a3e7bde67ffffffffffffece960919da <|
  consChunk 288 0x7ffffffffffffe6a3a236d187ffffffffffffbea8b89835880000000000001bf4c78f75a <|
  consChunk 288 0x8000000000000213d006733d8000000000000249b42397b780000000000002664f834c68 <|
  consChunk 288 0x80000006c5c923061421d79c80000003e6216209bf991be67ffffffffffffe38e5b3d11c <|
  consChunk 288 0x80000000f4f83ee4663304798000000147588ca6c9b6858d80000003489890f1660b77ef <|
  consChunk 288 0x8000000009adffa9bcc842a380000000508d87164c7b54df80000000aabed0583b7938cd <|
  consChunk 288 0x800000000eafc5930c2f91bd80000000269a552ebe8931f6800000003cc97868a6803ca2 <|
  consChunk 288 0x8000000005e8d1c268c677b7800000000cd8765d130f5e108000000004e54e443e58069d <|
  consChunk 288 0x80000000061550f45341fbc48000000000125974c9f47adc8000000008c761d73bbc105f <|
  consChunk 288 0x8000000003704175947b81678000000003a3ec9f473962288000000000cf6182e0a6a73b <|
  consChunk 288 0x80000000002ba552af2b6b4280000000033ee9943d407bbe8000000000286cec584c3f2d <|
  consChunk 288 0x80000000000000f18f6303b980000000002c1d1bb2d8a08d8000000001b31b8865073acb <|
  0x800000000014b6ac68150eed800000000014ccb5f88aa7ff8000000000000000a07ee09f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4757` pass. -/
theorem node4757_first : firstCheck 4757 node4757 = true := by
  cega

/-- The fields `13` to `24` of the node `4757` pass. -/
theorem node4757_second : fieldsCheck 13 12 4757 node4757 = true := by
  cega

/-- The stored value of the node `4758`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4758 : ℕ :=
  consChunk 288 0x7fffffffffffdf2d4bb3a1c97fffffffffff947c0860c98480000000000051d5c3f20710 <|
  consChunk 288 0x7fffffffffffedb474d318968000000000001f046952fbf580000000000012278e22075f <|
  consChunk 288 0x8000000000000f95a612464d7ffffffffffff89966dc53a68000000000000709c8d4b711 <|
  consChunk 288 0x7ffffffffffffe0870fc930f800000000000034009c928f17ffffffffffff7e5e3aac0da <|
  consChunk 288 0x80000000000003b29a183f6780000000000002cc1f23f09e7ffffffffffff7573e033e0d <|
  consChunk 288 0x7fffffffffffff0b9498b0077ffffffffffffc4886f541267ffffffffffffeb6b7f92023 <|
  consChunk 288 0x7ffffffffffffe7514677c647ffffffffffffbb4cef19cb280000000000001cfecbd5b36 <|
  consChunk 288 0x800000000000022f8f34823c800000000000026761369f9980000000000002760868c8d2 <|
  consChunk 288 0x80000006d9f5328c6c8b4e9e80000003ee807ab53188fbf37ffffffffffffe431b3ba5bb <|
  consChunk 288 0x80000000f73a70b5c91f50018000000148a5935860c93f97800000034be31715050c40f3 <|
  consChunk 288 0x8000000009d27a324384af8e8000000050d1f3cfddb45d1a80000000ab72564ea0b75599 <|
  consChunk 288 0x800000000ebe58487a65eeaf8000000026af3801ecd2f67a800000003d6153020a2b08f4 <|
  consChunk 288 0x8000000005f01f37a4096b76800000000d02702b0f5406038000000004ef3fbd129cf72b <|
  consChunk 288 0x80000000061d77d6d1413e8e800000000013abe459a4a1588000000008c6412950ac4095 <|
  consChunk 288 0x80000000037fc6a4d1f534578000000003a78136bac7c3e68000000000cee15deb87c327 <|
  consChunk 288 0x80000000002eead114863f8980000000033d73b1a51ad0b9800000000026f23d565d776e <|
  consChunk 288 0x80000000000000f8326f7f3280000000002aa6dc93432e2f8000000001b76e1af9e03370 <|
  0x800000000014d4d6beb86533800000000014ea816da86a138000000000000000a37946bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4758` pass. -/
theorem node4758_first : firstCheck 4758 node4758 = true := by
  cega

/-- The fields `13` to `24` of the node `4758` pass. -/
theorem node4758_second : fieldsCheck 13 12 4758 node4758 = true := by
  cega

/-- The stored value of the node `4759`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4759 : ℕ :=
  consChunk 288 0x7fffffffffffdd8590a5e8d67fffffffffff90bf3bf88173800000000000543f64e7d2f2 <|
  consChunk 288 0x7fffffffffffecfd84209f148000000000002051a2ad25ea8000000000001343e9d25524 <|
  consChunk 288 0x800000000000104038c9b1b37ffffffffffff840e21c1761800000000000079433ae4451 <|
  consChunk 288 0x7ffffffffffffdd1bd73d7f58000000000000386dac14da87ffffffffffff7a521d8711f <|
  consChunk 288 0x80000000000003c997afdd9080000000000002f2a371b37e7ffffffffffff703fd8fd9fc <|
  consChunk 288 0x7fffffffffffff2275ccbc3c7ffffffffffffc1c24acb1187ffffffffffffe9e54135e66 <|
  consChunk 288 0x7ffffffffffffe814a1ac5487ffffffffffffb7def5080ac80000000000001e15c14ee45 <|
  consChunk 288 0x800000000000024d0ddacf0e8000000000000285414152d6800000000000028635dff7b5 <|
  consChunk 288 0x80000006ee9d158e180c1d8a80000003f717883fa8eefcf47ffffffffffffe4e846e869e <|
  consChunk 288 0x80000000f98b70362a71ff918000000149ff721fd2967a23800000034f440f672c71bfc7 <|
  consChunk 288 0x8000000009f8478ecf3a5b0280000000511a1741aebc83fc80000000ac292420de286939 <|
  consChunk 288 0x800000000ece36f7fe0c8ba48000000026c431e3a5390490800000003dfc5e1f28633d94 <|
  consChunk 288 0x8000000005f7a99263ba933b800000000d2cbdc6d9fa4dce8000000004f9bda5cdf699de <|
  consChunk 288 0x8000000006262bbf5949c34e800000000015113a31f5c9ca8000000008c4efdd3a1b1d9c <|
  consChunk 288 0x80000000038f765b004bde168000000003ab1a78e2cdef7a8000000000ce86ebcbab5e7d <|
  consChunk 288 0x8000000000324126b5d643e380000000033becf0365804198000000000257622ef9ac3ca <|
  consChunk 288 0x80000000000000ff07b248ad80000000002924be49acf1d58000000001bc1a24f9ac22c0 <|
  0x800000000014f3633d1b031580000000001508a8ff4e60948000000000000000a67c5b57

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4759` pass. -/
theorem node4759_first : firstCheck 4759 node4759 = true := by
  cega

/-- The fields `13` to `24` of the node `4759` pass. -/
theorem node4759_second : fieldsCheck 13 12 4759 node4759 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

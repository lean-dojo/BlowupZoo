/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0646
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5264` to `5271` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5264` to `5271`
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

* `node5264` to `node5271`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5264_first`, `_second` to `node5271_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5264`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5264 : ℕ :=
  consChunk 288 0x800000000000000e5f6cf1d480000000000000414e011afa7fffffffffffff8d151f826c <|
  consChunk 288 0x800000000000000a2dc7047d7ffffffffffffff0e1898f597fffffffffffffed07c9ae38 <|
  consChunk 288 0x7ffffffffffffffa332c825a8000000000000006b3b39d437ffffffffffffff7b7062e8e <|
  consChunk 288 0x8000000000000002ffc71db87ffffffffffffffd10337f3180000000000000060c6068fa <|
  consChunk 288 0x7ffffffffffffffdac641a207ffffffffffffffdbdede7e88000000000000002f09f3075 <|
  consChunk 288 0x7fffffffffffffff48c6c8dd8000000000000002b4f1dd627fffffffffffffffffef5719 <|
  consChunk 288 0x7fffffffffffffff9e58599d8000000000000001994d1d937ffffffffffffffeaceaf10f <|
  consChunk 288 0x7ffffffffffffffed86f45e37fffffffffffffffaa0c7dde7ffffffffffffffe49ae3ee5 <|
  consChunk 288 0x80000000000cc1e642eba2c58000000001a6e44598c2f8657fffffffffffffffedba0b11 <|
  consChunk 288 0x800000000000080b5a1d4073800000000000806351c7466c8000000000003d47817d6af1 <|
  consChunk 288 0x8000000000001cd9b2671e0f80000000000006392da90aae8000000000001f23fc756aa7 <|
  consChunk 288 0x800000000000042517518c8b80000000000000dfa4e2f9868000000000000e701af51623 <|
  consChunk 288 0x800000000000006caa847f09800000000000005ee2307add800000000000001fdec31e75 <|
  consChunk 288 0x8000000000000048006384f58000000000000003027dc2de8000000000000121fa33eb71 <|
  consChunk 288 0x800000000000003dc86ecf4b8000000000000085834e1e48800000000000000bc3b7ac68 <|
  consChunk 288 0x800000000000000b56b1b318800000000000002651ccd3ab8000000000000010b4477a39 <|
  consChunk 288 0x80000000000000079e8350148000000000000005381cf8558000000000000046f7c86dda <|
  0x800000000000c3ff1b0792028000000000005752a13a672880000000000000004397785e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5264` pass. -/
theorem node5264_first : firstCheck 5264 node5264 = true := by
  cega

/-- The fields `13` to `24` of the node `5264` pass. -/
theorem node5264_second : fieldsCheck 13 12 5264 node5264 = true := by
  cega

/-- The stored value of the node `5265`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5265 : ℕ :=
  consChunk 288 0x800000000000000e2253a4d98000000000000040207788967fffffffffffff8ec8b97ec9 <|
  consChunk 288 0x8000000000000009fff0edef7ffffffffffffff123e3676d7fffffffffffffed5da4a2bf <|
  consChunk 288 0x7ffffffffffffffa4d7c4bb580000000000000069748cad37ffffffffffffff7dc0906ad <|
  consChunk 288 0x8000000000000002f26af30e7ffffffffffffffd1d8568008000000000000005f19e1cb4 <|
  consChunk 288 0x7ffffffffffffffdb6d846047ffffffffffffffdc7f259fd8000000000000002e38b159a <|
  consChunk 288 0x7fffffffffffffff4c020f798000000000000002a8e939a48000000000000000000a3c50 <|
  consChunk 288 0x7fffffffffffffff9fe8c97e8000000000000001922829e77ffffffffffffffeb2d9225c <|
  consChunk 288 0x7ffffffffffffffedd9a63bc7fffffffffffffffab8823e97ffffffffffffffe5149b85f <|
  consChunk 288 0x80000000000ca3e71c8a6d1a8000000001a40ebe2107576e7fffffffffffffffee0dbc13 <|
  consChunk 288 0x80000000000007f1e82a309e8000000000007ea8532919b68000000000003d091ed54d47 <|
  consChunk 288 0x8000000000001cb66b00a92e8000000000000618b71781638000000000001ea31e96daec <|
  consChunk 288 0x8000000000000413a8088db780000000000000da661d6e5d8000000000000e389b2255e8 <|
  consChunk 288 0x800000000000006a71d093b2800000000000005c5e9db547800000000000001efd050355 <|
  consChunk 288 0x80000000000000463b6a19208000000000000002ff36b817800000000000011c4638c833 <|
  consChunk 288 0x800000000000003c5471a0f380000000000000836e7ea431800000000000000b72aacb28 <|
  consChunk 288 0x800000000000000b3b233338800000000000002564143ba58000000000000010a75a4f3b <|
  consChunk 288 0x80000000000000077c91160780000000000000052e2d970a8000000000000045bb4d8ab3 <|
  0x800000000000c3a1bb56643b80000000000056ee1de807af800000000000000043449f9e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5265` pass. -/
theorem node5265_first : firstCheck 5265 node5265 = true := by
  cega

/-- The fields `13` to `24` of the node `5265` pass. -/
theorem node5265_second : fieldsCheck 13 12 5265 node5265 = true := by
  cega

/-- The stored value of the node `5266`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5266 : ℕ :=
  consChunk 288 0x800000000000000de5397cf0800000000000003ef7bb10737fffffffffffff907647dc27 <|
  consChunk 288 0x8000000000000009d21960b67ffffffffffffff165ee2b547fffffffffffffedb2d8e5b9 <|
  consChunk 288 0x7ffffffffffffffa6807f3d180000000000000067b1ca0ed7ffffffffffffff80121b9aa <|
  consChunk 288 0x8000000000000002e4fbf5ec7ffffffffffffffd2b1dbf618000000000000005d6b6373d <|
  consChunk 288 0x7ffffffffffffffdc17c2b897ffffffffffffffdd1c0e5ac8000000000000002d642c6a0 <|
  consChunk 288 0x7fffffffffffffff4f77f65680000000000000029ce49d7280000000000000000051c169 <|
  consChunk 288 0x7fffffffffffffffa149b31880000000000000018ae283bc7ffffffffffffffeb8a5b8fc <|
  consChunk 288 0x7ffffffffffffffee2bcd4607fffffffffffffffacd477257ffffffffffffffe58e54bcc <|
  consChunk 288 0x80000000000c86742fef80c58000000001a13deb46a2f3b77fffffffffffffffee81264b <|
  consChunk 288 0x80000000000007da8d8832398000000000007cff0c6984d38000000000003ccc6a380bb2 <|
  consChunk 288 0x8000000000001c92a090bddd80000000000005fae1ae8b088000000000001e297ef69957 <|
  consChunk 288 0x8000000000000403a5de90ab80000000000000d5cea847cf8000000000000e04c46b9010 <|
  consChunk 288 0x80000000000000684141f6b0800000000000005a31cb4084800000000000001e3b8159aa <|
  consChunk 288 0x80000000000000449dfe51fa8000000000000002fa1f8e94800000000000011721b3f10e <|
  consChunk 288 0x800000000000003b0e1d99b0800000000000008160e4cdd3800000000000000b32ff831b <|
  consChunk 288 0x800000000000000b1921574b80000000000000248a211d1380000000000000109cc49000 <|
  consChunk 288 0x80000000000000075b4576878000000000000005208e4aee80000000000000448fed1619 <|
  0x800000000000c344a8e0a6c0800000000000568a4a8939fb800000000000000042f25901

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5266` pass. -/
theorem node5266_first : firstCheck 5266 node5266 = true := by
  cega

/-- The fields `13` to `24` of the node `5266` pass. -/
theorem node5266_second : fieldsCheck 13 12 5266 node5266 = true := by
  cega

/-- The stored value of the node `5267`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5267 : ℕ :=
  consChunk 288 0x800000000000000da86f98c4800000000000003dd400165a7fffffffffffff921d991dbf <|
  consChunk 288 0x8000000000000009a47fee557ffffffffffffff1a76813a57fffffffffffffee0722e3c4 <|
  consChunk 288 0x7ffffffffffffffa829860e280000000000000065f41336c7ffffffffffffff8261773b1 <|
  consChunk 288 0x8000000000000002d792caf07ffffffffffffffd38d475dc8000000000000005bbd7cb42 <|
  consChunk 288 0x7ffffffffffffffdcc32d3c87ffffffffffffffddb5c26428000000000000002c8e733b2 <|
  consChunk 288 0x7fffffffffffffff53126ce7800000000000000290f33e04800000000000000000b7a6b7 <|
  consChunk 288 0x7fffffffffffffffa287bb1d8000000000000001838fae237ffffffffffffffebe52c6f5 <|
  consChunk 288 0x7ffffffffffffffee7d251807fffffffffffffffadfde9267ffffffffffffffe6076a5d5 <|
  consChunk 288 0x80000000000c6980b2674d8780000000019e71e6669cc55d7fffffffffffffffef0a20cd <|
  consChunk 288 0x80000000000007c54518d3d88000000000007b65618c4f878000000000003c91dae03afb <|
  consChunk 288 0x8000000000001c6e7435df2480000000000005df65ef23cb8000000000001db63d52e7ac <|
  consChunk 288 0x80000000000003f4e00bd5f080000000000000d1d904bfb88000000000000dd41d6497d4 <|
  consChunk 288 0x800000000000006618f8ffc08000000000000058562722ed800000000000001d99969b42 <|
  consChunk 288 0x80000000000000432490c0cb8000000000000002f4122e1180000000000001127b24b076 <|
  consChunk 288 0x8000000000000039f0b39ead800000000000007f5a071d26800000000000000b04515add <|
  consChunk 288 0x800000000000000af23a32628000000000000023c1fdcec58000000000000010947144b1 <|
  consChunk 288 0x80000000000000073a9ce43380000000000000051052f6e6800000000000004373538b7c <|
  0x800000000000c2e7cd158f61800000000000562715351a41800000000000000042a0af7e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5267` pass. -/
theorem node5267_first : firstCheck 5267 node5267 = true := by
  cega

/-- The fields `13` to `24` of the node `5267` pass. -/
theorem node5267_second : fieldsCheck 13 12 5267 node5267 = true := by
  cega

/-- The stored value of the node `5268`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5268 : ℕ :=
  consChunk 288 0x800000000000000d6c70fecb800000000000003cb5a79a167fffffffffffff93be535b86 <|
  consChunk 288 0x8000000000000009778577e57ffffffffffffff1e7ec06f37fffffffffffffee5a189fb3 <|
  consChunk 288 0x7ffffffffffffffa9cdae745800000000000000643d320377ffffffffffffff84a93ad5f <|
  consChunk 288 0x8000000000000002ca5419247ffffffffffffffd466db9718000000000000005a14a768d <|
  consChunk 288 0x7ffffffffffffffdd6d0e39a7ffffffffffffffde4c75c5d8000000000000002bbaa4d9e <|
  consChunk 288 0x7fffffffffffffff56b0966f8000000000000002852c44c4800000000000000001274963 <|
  consChunk 288 0x7fffffffffffffffa3b5396d80000000000000017c4d10207ffffffffffffffec3e2ef63 <|
  consChunk 288 0x7ffffffffffffffeecd40e447fffffffffffffffaf16a6267ffffffffffffffe67ee0491 <|
  consChunk 288 0x80000000000c4cf77dee0a1c80000000019baaec4c8e53067fffffffffffffffef99bb91 <|
  consChunk 288 0x80000000000007b1b6fad04680000000000079d760537ace8000000000003c59a59539b5 <|
  consChunk 288 0x8000000000001c4a2306571580000000000005c59a412a308000000000001d4798f314ee <|
  consChunk 288 0x80000000000003e6f38a301c80000000000000ce61c4b1628000000000000da5b132b374 <|
  consChunk 288 0x8000000000000063f9b4ff3c8000000000000056b6c3d366800000000000001d106106b0 <|
  consChunk 288 0x8000000000000041c5868a038000000000000002ee0f7336800000000000010e2c2e7051 <|
  consChunk 288 0x8000000000000038f0416842800000000000007d59e9f5fe800000000000000ae2a20e86 <|
  consChunk 288 0x800000000000000ac9111da1800000000000002306aa9cf380000000000000108dc594e6 <|
  consChunk 288 0x80000000000000071a93e72b8000000000000004ff18a11d80000000000000426142f3fa <|
  0x800000000000c28b1c77d94f80000000000055c47328b5ab8000000000000000424fab80

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5268` pass. -/
theorem node5268_first : firstCheck 5268 node5268 = true := by
  cega

/-- The fields `13` to `24` of the node `5268` pass. -/
theorem node5268_second : fieldsCheck 13 12 5268 node5268 = true := by
  cega

/-- The stored value of the node `5269`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5269 : ℕ :=
  consChunk 288 0x800000000000000d31c666c2800000000000003b9d22c2917fffffffffffff95580f398d <|
  consChunk 288 0x80000000000000094b95e3cd7ffffffffffffff22709325c7fffffffffffffeeab42ee85 <|
  consChunk 288 0x7ffffffffffffffab6740388800000000000000628f2b3057ffffffffffffff86e35f50e <|
  consChunk 288 0x8000000000000002bd683b377ffffffffffffffd53a763538000000000000005875e1b39 <|
  consChunk 288 0x7ffffffffffffffde1265aba7ffffffffffffffdee05f0a18000000000000002aec3ca3f <|
  consChunk 288 0x7fffffffffffffff5a2e0e96800000000000000279a978e58000000000000000018a278d <|
  consChunk 288 0x7fffffffffffffffa4e63d898000000000000001753b583a7ffffffffffffffec958f576 <|
  consChunk 288 0x7ffffffffffffffef1ba54a77fffffffffffffffb032a3967ffffffffffffffe6f39d5ba <|
  consChunk 288 0x80000000000c30bf85e1ac7b800000000198e94d272e83a07ffffffffffffffff01f8700 <|
  consChunk 288 0x800000000000079f4ce3a65380000000000078501cf7ff618000000000003c23b8d64f3a <|
  consChunk 288 0x8000000000001c25f86b9a0d80000000000005ac9666eff68000000000001cdb514e741f <|
  consChunk 288 0x80000000000003d95ee706c380000000000000cb2d2084728000000000000d784294f8f2 <|
  consChunk 288 0x8000000000000061e4ae99938000000000000055328e9097800000000000001c9385e66a <|
  consChunk 288 0x8000000000000040735f14eb8000000000000002e8958574800000000000010a010011c1 <|
  consChunk 288 0x8000000000000037fbcb496f800000000000007b612127ba800000000000000ac663a3ce <|
  consChunk 288 0x800000000000000aa06e7baa8000000000000022515efb6a80000000000000108766135c <|
  consChunk 288 0x8000000000000006fb271c7d8000000000000004ee6b2352800000000000004154af6bd4 <|
  0x800000000000c22e89816bf480000000000055625c33da37800000000000000041ff4e87

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5269` pass. -/
theorem node5269_first : firstCheck 5269 node5269 = true := by
  cega

/-- The fields `13` to `24` of the node `5269` pass. -/
theorem node5269_second : fieldsCheck 13 12 5269 node5269 = true := by
  cega

/-- The stored value of the node `5270`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5270 : ℕ :=
  consChunk 288 0x800000000000000cf8e7751d800000000000003a8ad3768c7fffffffffffff96ea7543cf <|
  consChunk 288 0x8000000000000009210fc4157ffffffffffffff2645cd2617fffffffffffffeefa392aa3 <|
  consChunk 288 0x7ffffffffffffffacf13b8ea80000000000000060ebc530b7ffffffffffffff890a993c2 <|
  consChunk 288 0x8000000000000002b0f241aa7ffffffffffffffd6047939480000000000000056e590920 <|
  consChunk 288 0x7ffffffffffffffdeb09318b7ffffffffffffffdf71aedf98000000000000002a264d10c <|
  consChunk 288 0x7fffffffffffffff5d6ad90b80000000000000026e816cb3800000000000000001ccbbac <|
  consChunk 288 0x7fffffffffffffffa62c427d80000000000000016e7741d97ffffffffffffffeceb74500 <|
  consChunk 288 0x7ffffffffffffffef67e4eaa7fffffffffffffffb16358047ffffffffffffffe764aabd2 <|
  consChunk 288 0x80000000000c14c10e3e12798000000001962d583cf915b27ffffffffffffffff08d235d <|
  consChunk 288 0x800000000000078d5accae5580000000000076cac7963cc68000000000003befcfd87b80 <|
  consChunk 288 0x8000000000001c023dfcd109800000000000059369e7887f8000000000001c6f271df841 <|
  consChunk 288 0x80000000000003cb9f138f7f80000000000000c7f612c23b8000000000000d4a92d343a3 <|
  consChunk 288 0x800000000000005fdb57a53e8000000000000053a4470608800000000000001c1454674e <|
  consChunk 288 0x800000000000003f200d728e8000000000000002e37b9e368000000000000105c40632d5 <|
  consChunk 288 0x8000000000000037013ba79d800000000000007970baae1d800000000000000aa642a5c1 <|
  consChunk 288 0x800000000000000a7a9b548a80000000000000219b4f13e480000000000000107f780364 <|
  consChunk 288 0x8000000000000006dc53358f8000000000000004df6a7772800000000000004048fa7c8c <|
  0x800000000000c1d2184d1e6c8000000000005500d1554c26800000000000000041af93eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5270` pass. -/
theorem node5270_first : firstCheck 5270 node5270 = true := by
  cega

/-- The fields `13` to `24` of the node `5270` pass. -/
theorem node5270_second : fieldsCheck 13 12 5270 node5270 = true := by
  cega

/-- The stored value of the node `5271`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5271 : ℕ :=
  consChunk 288 0x800000000000000cc2200d2780000000000000397ef0ce6f7fffffffffffff9875575a1b <|
  consChunk 288 0x8000000000000008f82f309f7ffffffffffffff29fa89a317fffffffffffffef46b9610f <|
  consChunk 288 0x7ffffffffffffffae6872e1f8000000000000005f541dff67ffffffffffffff8b1b8610d <|
  consChunk 288 0x8000000000000002a50836967ffffffffffffffd6c29525f800000000000000556687269 <|
  consChunk 288 0x7ffffffffffffffdf45e89c37ffffffffffffffe0008907e800000000000000296ad39c6 <|
  consChunk 288 0x7fffffffffffffff6052450e800000000000000263c2701d800000000000000001e2a348 <|
  consChunk 288 0x7fffffffffffffffa7927f31800000000000000168134cbd7ffffffffffffffed3ff8e92 <|
  consChunk 288 0x7ffffffffffffffefb1b98a07fffffffffffffffb2b409817ffffffffffffffe7d16af8c <|
  consChunk 288 0x80000000000bf8ea7acc6ccb8000000001937747e4948a337ffffffffffffffff0d952ef <|
  consChunk 288 0x800000000000077b4c79b9578000000000007543b60a0ce88000000000003bbd8b82ef19 <|
  consChunk 288 0x8000000000001bdf2c19300d800000000000057956375e3c8000000000001c015d2c1d7d <|
  consChunk 288 0x80000000000003bd4e27bcf080000000000000c4820b5bd78000000000000d1baaef8cae <|
  consChunk 288 0x800000000000005ddeff97cb8000000000000051ece2ab70800000000000001b8637d62a <|
  consChunk 288 0x800000000000003dc0734e2f8000000000000002de611c9480000000000001014af0e6f6 <|
  consChunk 288 0x8000000000000035f206af2d800000000000007789f47240800000000000000a7a316812 <|
  consChunk 288 0x800000000000000a5932fe0d8000000000000020df543ced80000000000000107457a537 <|
  consChunk 288 0x8000000000000006be14f79b8000000000000004d2c695d2800000000000003f3ae6b64c <|
  0x800000000000c175e0edd1fd800000000000549fe592f27c800000000000000041606a38

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5271` pass. -/
theorem node5271_first : firstCheck 5271 node5271 = true := by
  cega

/-- The fields `13` to `24` of the node `5271` pass. -/
theorem node5271_second : fieldsCheck 13 12 5271 node5271 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

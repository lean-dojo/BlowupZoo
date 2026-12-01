/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0932
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7552` to `7559` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7552` to `7559`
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

* `node7552` to `node7559`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7552_first`, `_second` to `node7559_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7552`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7552 : ℕ :=
  consChunk 288 0x7ffffffffffffd5b40ebd9d67ffffffffffffd38c7ac0eec800000000000023621222c6c <|
  consChunk 288 0x7fffffffffffff15432e58a8800000000000014116e341ee80000000000001ef8c843745 <|
  consChunk 288 0x80000000000000ce91696d327fffffffffffffae18e723f180000000000000d5d42924c7 <|
  consChunk 288 0x7fffffffffffffdc925d2585800000000000004b557ad2597fffffffffffff727f03ffd1 <|
  consChunk 288 0x800000000000004d71f7d7e0800000000000003b8d2f94447fffffffffffffc6757c1e14 <|
  consChunk 288 0x800000000000002d9dce3d877fffffffffffffbdd0a73cc87ffffffffffffffc525e6d14 <|
  consChunk 288 0x800000000000000ccd08d0107fffffffffffffdcdca5ba74800000000000002052a3c7de <|
  consChunk 288 0x800000000000002106daebe8800000000000001885daca13800000000000001e69fc5315 <|
  consChunk 288 0x8000000553a7b4b36a66f567800000060d226fc401229aa27ffffffffffffff7c10b918c <|
  consChunk 288 0x80000000de0f1ebb8072dd5180000001ab887e4bddd251b58000000380fba2a26ebf6a49 <|
  consChunk 288 0x800000000a9dc8711a951b25800000005d3f2bf052729215800000008ec85de737bfcbaa <|
  consChunk 288 0x8000000010f1758533834a6a8000000023d1689cbedcdf74800000004314006d72d82fef <|
  consChunk 288 0x8000000006d4d4671da43d7f8000000009dbe34a6f3314a18000000004d2e698df9e8377 <|
  consChunk 288 0x8000000006d2216ae5768c7280000000003dab28aa63d3408000000009bfadab5fbdbcb0 <|
  consChunk 288 0x8000000002c37cd577afc2938000000002101fafaf53bda68000000001c9a7ce8e5a7a26 <|
  consChunk 288 0x80000000004fcdef68af162f80000000034eed4d24238ea380000000004db36b2281242e <|
  consChunk 288 0x8000000000000001151c8c17800000000020390f7e7bf21080000000025ff1cfaa6b6f1f <|
  0x800000000009346fe2f91fb680000000000932ec7d5e0af2800000000000000006e782ef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7552` pass. -/
theorem node7552_first : firstCheck 7552 node7552 = true := by
  cega

/-- The fields `13` to `24` of the node `7552` pass. -/
theorem node7552_second : fieldsCheck 13 12 7552 node7552 = true := by
  cega

/-- The stored value of the node `7553`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7553 : ℕ :=
  consChunk 288 0x7ffffffffffffd6b721d40827ffffffffffffd4c2b40efbf8000000000000223b42de27d <|
  consChunk 288 0x7fffffffffffff1b6d35c3a88000000000000139f9d1ee4e80000000000001e4e3f2826a <|
  consChunk 288 0x80000000000000c9fa34ce847fffffffffffffb02574dff680000000000000d01ccc6c3d <|
  consChunk 288 0x7fffffffffffffdd91a8933a8000000000000049b6d0a9dd7fffffffffffff750673e044 <|
  consChunk 288 0x800000000000004b2df4f76e800000000000003a3d3145027fffffffffffffc8828631c9 <|
  consChunk 288 0x800000000000002cfb5420727fffffffffffffbf2a86667e7ffffffffffffffc261674b0 <|
  consChunk 288 0x800000000000000c19a095c67fffffffffffffdd0d475ccc800000000000001f7f78239e <|
  consChunk 288 0x800000000000001fd4f9f24d8000000000000018381fde9c800000000000001d88366c9b <|
  consChunk 288 0x80000005577ddbcd3a38fdfb800000061020c7ca961277697ffffffffffffff753e62b1b <|
  consChunk 288 0x80000000df6705bef0aaf56280000001adf1658911d8385b8000000384a2f109eb6a96c4 <|
  consChunk 288 0x800000000aa5834fbca1d139800000005d7ac8d3bde808f0800000008f609afa4b59e160 <|
  consChunk 288 0x80000000110e50355d573881800000002412dcca824122ef80000000435ca1b8d34b0c26 <|
  consChunk 288 0x8000000006dd81888b673dd68000000009dfca44ac1f1fe48000000004d97eaeace86b1e <|
  consChunk 288 0x8000000006dd761fa58c931080000000003ecab78003cca68000000009c282ab6ef472cb <|
  consChunk 288 0x8000000002cb4e510e4ebf2a800000000211770a9dde87eb8000000001cd12e5e5047ab6 <|
  consChunk 288 0x80000000005049933db255e68000000003505d05f3b7fcef80000000004c42bad0e548b9 <|
  consChunk 288 0x8000000000000001101b14e380000000002114a8a768ee0180000000026087a71a714889 <|
  0x8000000000093bc5dac319df8000000000093a4808eb4800800000000000000006d58dea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7553` pass. -/
theorem node7553_first : firstCheck 7553 node7553 = true := by
  cega

/-- The fields `13` to `24` of the node `7553` pass. -/
theorem node7553_second : fieldsCheck 13 12 7553 node7553 = true := by
  cega

/-- The stored value of the node `7554`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7554 : ℕ :=
  consChunk 288 0x7ffffffffffffd7b828165547ffffffffffffd5f5bdceb7680000000000002118061c081 <|
  consChunk 288 0x7fffffffffffff2187afcb3d8000000000000132e79f40db80000000000001da4a5c21d3 <|
  consChunk 288 0x80000000000000c56860f3a47fffffffffffffb22d9f535c80000000000000ca73ca2556 <|
  consChunk 288 0x7fffffffffffffde8c0ba6bd80000000000000481cda658f7fffffffffffff778dd0e797 <|
  consChunk 288 0x8000000000000048eec8ff318000000000000038ef5ce64c7fffffffffffffca8607150e <|
  consChunk 288 0x800000000000002c542c6d987fffffffffffffc085c398d07ffffffffffffffbf9716675 <|
  consChunk 288 0x800000000000000b67194ecb7fffffffffffffdd4077801c800000000000001eaf0c1d08 <|
  consChunk 288 0x800000000000001ea7cee3de8000000000000017e5009f8d800000000000001cad8d5443 <|
  consChunk 288 0x800000055b4ce08a777d14398000000613147d56e84b64d77ffffffffffffff6ebd2ebd9 <|
  consChunk 288 0x80000000e0c01f5e50efab6980000001b05aa0f4125a91498000000388477ee60c142385 <|
  consChunk 288 0x800000000aad2b915e23cdbd800000005db633144e9aa729800000008ff9ad9c3c3e96c6 <|
  consChunk 288 0x80000000112b7917860ca727800000002454495cc97829ba8000000043a4690134db0f3a <|
  consChunk 288 0x8000000006e626a9308b52e68000000009e3ee00775055828000000004e03a432c3d5aa4 <|
  consChunk 288 0x8000000006e8b02486f7262980000000003feea00b3e25a78000000009c53962dc6045f6 <|
  consChunk 288 0x8000000002d3316d9248a4b5800000000212db2b24cfe3508000000001d05929a3821c8f <|
  consChunk 288 0x800000000050b17baea33828800000000351eaca4f51d30480000000004acb24609303ac <|
  consChunk 288 0x80000000000000010b31904c800000000021f9ca69a5882d800000000261186a871a1239 <|
  0x8000000000094302473950c78000000000094189f2e6f07d800000000000000006c3b93d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7554` pass. -/
theorem node7554_first : firstCheck 7554 node7554 = true := by
  cega

/-- The fields `13` to `24` of the node `7554` pass. -/
theorem node7554_second : fieldsCheck 13 12 7554 node7554 = true := by
  cega

/-- The stored value of the node `7555`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7555 : ℕ :=
  consChunk 288 0x7ffffffffffffd8b721989387ffffffffffffd7259b5e58880000000000001ff85567faf <|
  consChunk 288 0x7fffffffffffff2792d0b8cc800000000000012be02e502280000000000001cfbfc74be1 <|
  consChunk 288 0x80000000000000c0dc015f767fffffffffffffb43166ee9b80000000000000c4d910ac17 <|
  consChunk 288 0x7fffffffffffffdf81abb11c8000000000000046875e3eab7fffffffffffff7a1528d4af <|
  consChunk 288 0x8000000000000046b4980ea98000000000000037a3b043157fffffffffffffcc80184667 <|
  consChunk 288 0x800000000000002ba87285917fffffffffffffc1e242f6477ffffffffffffffbcc882f30 <|
  consChunk 288 0x800000000000000ab5a41c537fffffffffffffdd766c7f31800000000000001de1544bf0 <|
  consChunk 288 0x800000000000001d7f800cfe80000000000000178caa3315800000000000001bd9bf4de9 <|
  consChunk 288 0x800000055f14d65b027211ff8000000615fdae8d75c98e497ffffffffffffff688f1e49d <|
  consChunk 288 0x80000000e21a74121c7407fc80000001b2c43aa57a8c3332800000038be95c1cfc7aba03 <|
  consChunk 288 0x800000000ab4c270ad7740c1800000005df17599cb67d5b68000000090939f87fb50a097 <|
  consChunk 288 0x800000001148f058a4008588800000002495ad73c4291ec48000000043eb5b35f842004d <|
  consChunk 288 0x8000000006eec359fdd68eff8000000009e85091819bdd038000000004e7199061577d23 <|
  consChunk 288 0x8000000006f3cff4203193fd80000000004117291e2b0f398000000009c7d5fb224aceaa <|
  consChunk 288 0x8000000002db24eb859ae1958000000002144c71fd6313a78000000001d379b9129b4077 <|
  consChunk 288 0x80000000005104c9a210d92e80000000035396a40e98b1988000000000494d74d1abb335 <|
  consChunk 288 0x8000000000000001065f9255800000000022e7fc49d88d9e800000000261a552bb58a3b0 <|
  0x8000000000094a25222d4a8b80000000000948b23568a44b800000000000000006b204b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7555` pass. -/
theorem node7555_first : firstCheck 7555 node7555 = true := by
  cega

/-- The fields `13` to `24` of the node `7555` pass. -/
theorem node7555_second : fieldsCheck 13 12 7555 node7555 = true := by
  cega

/-- The stored value of the node `7556`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7556 : ℕ :=
  consChunk 288 0x7ffffffffffffd9b40dad7db7ffffffffffffd8524f3727980000000000001edc2b3674b <|
  consChunk 288 0x7fffffffffffff2d8ec79a618000000000000124e369da5480000000000001c54443e870 <|
  consChunk 288 0x80000000000000bc552b1b9d7fffffffffffffb630cb5dfc80000000000000bf4c90dab9 <|
  consChunk 288 0x7fffffffffffffe072ae944e8000000000000044f6232ccf7fffffffffffff7c9c87893f <|
  consChunk 288 0x80000000000000447f84998980000000000000365a2c100a7fffffffffffffce70d53d35 <|
  consChunk 288 0x800000000000002af841bb427fffffffffffffc33fe6809f7ffffffffffffffb9f70f27b <|
  consChunk 288 0x800000000000000a0573e4c17fffffffffffffddaf59afec800000000000001d16486b66 <|
  consChunk 288 0x800000000000001c5c32d39380000000000000172f4e0872800000000000001b0c8bcd33 <|
  consChunk 288 0x8000000562d5b332775ff76c8000000618dc5ec07625aba27ffffffffffffff62b5e0e36 <|
  consChunk 288 0x80000000e376021cf3cc9f9980000001b52e2cf36f76c60e800000038f887fa44045d965 <|
  consChunk 288 0x800000000abc488d0300e236800000005e2c960c3601a15980000000912e72fc0cb379f1 <|
  consChunk 288 0x800000001166b4d5820256a58000000024d705ba0c97bce380000000443179689a19511d <|
  consChunk 288 0x8000000006f7571dd5d875458000000009ecf311f68743b08000000004ee1c5dc4e1604a <|
  consChunk 288 0x8000000006fed5b217a63054800000000042449c6d5287048000000009ca5bd72b12efd5 <|
  consChunk 288 0x8000000002e32734c9c4acda800000000215cb3493d56e438000000001d6738e67ca1b3c <|
  consChunk 288 0x80000000005142b99528eeb480000000035560634130a40e800000000047ca89ae76a3c1 <|
  consChunk 288 0x800000000000000101a4b0f5800000000023deb0d70337b18000000002622f70af1a5098 <|
  0x800000000009512e4b21dfc68000000000094fc0b0383659800000000000000006a07013

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7556` pass. -/
theorem node7556_first : firstCheck 7556 node7556 = true := by
  cega

/-- The fields `13` to `24` of the node `7556` pass. -/
theorem node7556_second : fieldsCheck 13 12 7556 node7556 = true := by
  cega

/-- The stored value of the node `7557`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7557 : ℕ :=
  consChunk 288 0x7ffffffffffffdaaee9dedb47ffffffffffffd97bd9d776a80000000000001dc383ea4d4 <|
  consChunk 288 0x7fffffffffffff337bb2d830800000000000011df150deef80000000000001bad7f9be57 <|
  consChunk 288 0x80000000000000b7d3fd66d47fffffffffffffb82bc82db780000000000000b9ce47b529 <|
  consChunk 288 0x7fffffffffffffe15f373676800000000000004368f6bcd47fffffffffffff7f23efb43b <|
  consChunk 288 0x80000000000000424fb3965f800000000000003512d491117fffffffffffffd05856922e <|
  consChunk 288 0x800000000000002a43b7f2327fffffffffffffc49e8b509e7ffffffffffffffb7240327a <|
  consChunk 288 0x800000000000000956bc5a637fffffffffffffddeb6c75ad800000000000001c4de42508 <|
  consChunk 288 0x800000000000001b3e0d35fd8000000000000016cd20b4b8800000000000001a45b5cf39 <|
  consChunk 288 0x80000005668f4a9a82153f4e800000061bb0719b9cea66eb7ffffffffffffff5d32e1be9 <|
  consChunk 288 0x80000000e4d2bc7848df7c2180000001b798603ef6f9f697800000039324c3544f485172 <|
  consChunk 288 0x800000000ac3bdd06c033a29800000005e679406c5a2d1428000000091ca21efd804e0a6 <|
  consChunk 288 0x800000001184c407012b101a8000000025184c0b91e7c72a800000004476c010f94dc281 <|
  consChunk 288 0x8000000006ffe16578b1fc638000000009f1d5966775d7d78000000004f541fd4525ec33 <|
  consChunk 288 0x800000000709c11a0ed86d5c8000000000437741a7fccec18000000009cccd77044f809a <|
  consChunk 288 0x8000000002eb364f9c819bbf80000000021757b9b080541c8000000001d9456f33014dcb <|
  consChunk 288 0x8000000000516aac3af6677480000000035747957d4d49628000000000464356ce3325b6 <|
  consChunk 288 0x8000000000000000fd008402800000000024dd46e22ae7f3800000000262b7aa2257a1f6 <|
  0x800000000009581dbc20081480000000000956b55da30a828000000000000000068efb2c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7557` pass. -/
theorem node7557_first : firstCheck 7557 node7557 = true := by
  cega

/-- The fields `13` to `24` of the node `7557` pass. -/
theorem node7557_second : fieldsCheck 13 12 7557 node7557 = true := by
  cega

/-- The stored value of the node `7558`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7558 : ℕ :=
  consChunk 288 0x7ffffffffffffdba7b1521f77ffffffffffffdaa239246ed80000000000001cae5e67fa7 <|
  consChunk 288 0x7fffffffffffff39599899d9800000000000011709feaa9880000000000001b07b311e43 <|
  consChunk 288 0x80000000000000b358a7ff637fffffffffffffba22526f4d80000000000000b45e451f24 <|
  consChunk 288 0x7fffffffffffffe24762acaa8000000000000041dfb1957e7fffffffffffff81ab555310 <|
  consChunk 288 0x8000000000000040254fbb3d8000000000000033cdb178727fffffffffffffd236ae281c <|
  consChunk 288 0x80000000000000298af7fe887fffffffffffffc5fe07d4e37ffffffffffffffb450a408d <|
  consChunk 288 0x8000000000000008a9b09ca17fffffffffffffde2aca0385800000000000001b8826f9b2 <|
  consChunk 288 0x800000000000001a253665578000000000000016665883c3800000000000001985053e17 <|
  consChunk 288 0x800000056a41504faba4bd61800000061e79ad3f817761d87ffffffffffffff580758a84 <|
  consChunk 288 0x80000000e6308c31b0a834ab80000001ba02aca3b00b39e08000000396bde612c5ca2d4b <|
  consChunk 288 0x800000000acb217dccea972c800000005ea2699e709daf0a8000000092669f1631482386 <|
  consChunk 288 0x8000000011a31a394183d20680000000255977b61506254c8000000044bb2758df889e3f <|
  consChunk 288 0x800000000708618f43d1094d8000000009f6f756f6d35bf18000000004fc89614c551c0c <|
  consChunk 288 0x80000000071491892b6b73be800000000044af5a5548b1e38000000009cf2c8e003ad4d0 <|
  consChunk 288 0x8000000002f34fe2b1bbc146800000000218f239422e23b68000000001dbedec571ec96b <|
  consChunk 288 0x8000000000517c2b7ebcf9858000000003594b89d2c3cc2f800000000044b8e76a3b0052 <|
  consChunk 288 0x8000000000000000f872a52a800000000025e30b202c13898000000002633ebcc9f9f579 <|
  0x8000000000095ef38e33b7e08000000000095d9056f8e3198000000000000000067da5c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7558` pass. -/
theorem node7558_first : firstCheck 7558 node7558 = true := by
  cega

/-- The fields `13` to `24` of the node `7558` pass. -/
theorem node7558_second : fieldsCheck 13 12 7558 node7558 = true := by
  cega

/-- The stored value of the node `7559`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7559 : ℕ :=
  consChunk 288 0x7ffffffffffffdc9e5cbdf167ffffffffffffdbc56868f8680000000000001b9cbc13afc <|
  consChunk 288 0x7fffffffffffff3f2864c58380000000000001102dac6f8a80000000000001a62e53ff2f <|
  consChunk 288 0x80000000000000aee36d8d217fffffffffffffbc1457ee2c80000000000000aefcae089d <|
  consChunk 288 0x7fffffffffffffe32b46c5c980000000000000405a399bf27fffffffffffff84329b55d4 <|
  consChunk 288 0x800000000000003e008b03be80000000000000328acd06dd7fffffffffffffd40be5399f <|
  consChunk 288 0x8000000000000028ce2b331f7fffffffffffffc75e2b84fa7ffffffffffffffb17e49e7c <|
  consChunk 288 0x8000000000000007fe81c17f7fffffffffffffde6d8e5450800000000000001ac5134c81 <|
  consChunk 288 0x800000000000001911d656558000000000000015fb2c0c428000000000000018ca4712ad <|
  consChunk 288 0x800000056deb61dd7ec12b7d800000062137c2dc93f528e17ffffffffffffff53345aba8 <|
  consChunk 288 0x80000000e78f53f0f86a7c5f80000001bc6cdf32dd48111a800000039a5393e2a297ef90 <|
  consChunk 288 0x800000000ad27264248a6e13800000005edd0d1f15909324800000009303d8762071ee4f <|
  consChunk 288 0x8000000011c1b3023aa2ff2480000000259a7e472d68ccdd8000000044fea46011e8861c <|
  consChunk 288 0x800000000710d6eae0da462c8000000009fc57046e9f0d97800000000503f146ffeb92b0 <|
  consChunk 288 0x80000000071f46205599a705800000000045ed1f3c135d2b8000000009d17a45e08ed470 <|
  consChunk 288 0x8000000002fb714a1d699a5680000000021a9adf5f65cd278000000001de6b721bd6ef87 <|
  consChunk 288 0x80000000005176eaddfa48f680000000035b6b60a3e088788000000000432c5a2062d17a <|
  consChunk 288 0x8000000000000000f3faafea800000000026ef39cbb680c1800000000263c54757f2f9a1 <|
  0x80000000000965afd916e5918000000000096451b4366f838000000000000000066c6faf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7559` pass. -/
theorem node7559_first : firstCheck 7559 node7559 = true := by
  cega

/-- The fields `13` to `24` of the node `7559` pass. -/
theorem node7559_second : fieldsCheck 13 12 7559 node7559 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

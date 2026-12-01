/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0565
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4616` to `4623` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4616` to `4623`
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

* `node4616` to `node4623`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4616_first`, `_second` to `node4623_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4616`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4616 : ℕ :=
  consChunk 288 0x7ffffffffffff98502e5ba477ffffffffffff510b42ba6e78000000000000bc74454761a <|
  consChunk 288 0x7ffffffffffffcf2363f7de8800000000000026a1869145680000000000002cf3e2807c3 <|
  consChunk 288 0x80000000000001015cb915517fffffffffffff66b4b72a90800000000000022515b226a4 <|
  consChunk 288 0x7fffffffffffff7af331329880000000000001308f3f9ebd7ffffffffffffef842daf1b2 <|
  consChunk 288 0x8000000000000039cf20b49a800000000000008e4c08c02e7fffffffffffff4ff04404d7 <|
  consChunk 288 0x800000000000003ad4d9d8bd7fffffffffffff9c104fee43800000000000000b01d80af4 <|
  consChunk 288 0x8000000000000012356d58fe7fffffffffffff67612c5c9a800000000000008fb05e7dea <|
  consChunk 288 0x8000000000000004cb73902f8000000000000000cfdb3d5e80000000000000393501e81c <|
  consChunk 288 0x80000002edfc4977f9b1ec4480000002bd5b5e43dddf5eef7ffffffffffffff96bef026c <|
  consChunk 288 0x8000000082964c841737c65880000001026c86a2843ef7f08000000229d6b2a68004feaf <|
  consChunk 288 0x8000000006627a12574508808000000041cdd6e65fe299d48000000062a30f6f080c27aa <|
  consChunk 288 0x800000000c269f552f11a5298000000013a852d39aeff70780000000235d0c42f0a5bed9 <|
  consChunk 288 0x8000000003ea92f8f83163b080000000074c4f60d7092a89800000000475c46ab06b150c <|
  consChunk 288 0x8000000003824e8d3900569580000000003366f38a31509e8000000004f6db10517be51b <|
  consChunk 288 0x80000000026a08fb91406f5f800000000209269e9cc130668000000000b6e013c1730718 <|
  consChunk 288 0x80000000001d9bcfbdff7ab3800000000274a4946017c3be800000000025bb214330a51b <|
  consChunk 288 0x800000000000000a09d43d0680000000000826215e0f54a58000000000d6dd8cdfb9557e <|
  0x80000000000a1f2c4d6984ef80000000000a28a6adee4343800000000000000018f7bab0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4616` pass. -/
theorem node4616_first : firstCheck 4616 node4616 = true := by
  cega

/-- The fields `13` to `24` of the node `4616` pass. -/
theorem node4616_second : fieldsCheck 13 12 4616 node4616 = true := by
  cega

/-- The stored value of the node `4617`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4617 : ℕ :=
  consChunk 288 0x7ffffffffffff97e2774c3037ffffffffffff4f37cb871698000000000000bef2c658b03 <|
  consChunk 288 0x7ffffffffffffceb4f4f4e24800000000000026ef16b493d80000000000002cee3401919 <|
  consChunk 288 0x8000000000000100f91a236c7fffffffffffff66cd3c29a28000000000000225cd5e13a6 <|
  consChunk 288 0x7fffffffffffff7b6fb0235280000000000001337b0adfb57ffffffffffffef4739db01e <|
  consChunk 288 0x8000000000000039192b4bbc800000000000008f1f6e57477fffffffffffff50faa4b29d <|
  consChunk 288 0x800000000000003cbc200b3f7fffffffffffff99f2a0dc76800000000000000beb6f41e6 <|
  consChunk 288 0x8000000000000012979e432e7fffffffffffff6690830383800000000000009115c8fe9f <|
  consChunk 288 0x8000000000000005fad6949380000000000000012b958b018000000000000036ef80f930 <|
  consChunk 288 0x80000002ef8d98bf704e87e580000002bbd3694a278ae12d7ffffffffffffff9b334b4eb <|
  consChunk 288 0x8000000082d67252ab53ea6b8000000102cf83c870336578800000022b76c1e01f501510 <|
  consChunk 288 0x80000000066383094b3462f18000000041f4d4d5abc3ed108000000063055aa6541d7c8b <|
  consChunk 288 0x800000000c36bcae2bdb89848000000013bc7621ee14ea8180000000235e57e584a402b7 <|
  consChunk 288 0x8000000003eda1dfdc4bc6f980000000074a31eca2d19444800000000479aa074b63c461 <|
  consChunk 288 0x8000000003858c88d51c033c800000000033218e92389fd68000000004f580e824363324 <|
  consChunk 288 0x80000000026e0c4e83c1aceb80000000020aa55ee3f83c368000000000b99808e1dcb4a0 <|
  consChunk 288 0x80000000001e0c3191b80957800000000272b536fe860e56800000000025e345227ec8e4 <|
  consChunk 288 0x800000000000000a3bc5bfab800000000007e0cf4dae66f08000000000d65da2b85b2644 <|
  0x80000000000a2e326b75508b80000000000a37c7f26bba83800000000000000019389937

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4617` pass. -/
theorem node4617_first : firstCheck 4617 node4617 = true := by
  cega

/-- The fields `13` to `24` of the node `4617` pass. -/
theorem node4617_second : fieldsCheck 13 12 4617 node4617 = true := by
  cega

/-- The stored value of the node `4618`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4618 : ℕ :=
  consChunk 288 0x7ffffffffffff977aaba54ce7ffffffffffff4d66206fdf48000000000000c171ae31e14 <|
  consChunk 288 0x7ffffffffffffce485097f058000000000000273af344ad580000000000002ce4393c4df <|
  consChunk 288 0x8000000000000100841c23547fffffffffffff66f2d2cb408000000000000226581ea7f3 <|
  consChunk 288 0x7fffffffffffff7c01f651828000000000000136531b7e7d7ffffffffffffef0a3332e22 <|
  consChunk 288 0x800000000000003866cff1c4800000000000008feb0928a27fffffffffffff521827d88d <|
  consChunk 288 0x800000000000003ea3f1b8d07fffffffffffff97cecbe257800000000000000ce0a6b2fe <|
  consChunk 288 0x8000000000000012fd22e7657fffffffffffff65d98b537d8000000000000092774941bd <|
  consChunk 288 0x80000000000000073ed1094980000000000000017eecae0e80000000000000349e23d2f6 <|
  consChunk 288 0x80000002f12e4f1f4ed2170f80000002ba588c0aa6ae030a7ffffffffffffffa02c8ae4b <|
  consChunk 288 0x800000008318470347ce40b68000000103337ae4685df40b800000022d1ba532513d3cac <|
  consChunk 288 0x8000000006648bba35f492a680000000421bd1c4f5e9dff4800000006368fc1621a06aab <|
  consChunk 288 0x800000000c46da6bb2dc70f88000000013d13a9500c8356580000000235feeec21eb1f71 <|
  consChunk 288 0x8000000003f0bb4f710f1ff780000000074802352caf4ef380000000047d71d2d1a945fd <|
  consChunk 288 0x800000000388f3fce2a9f031800000000032d62082dbb8788000000004f442cef761ab64 <|
  consChunk 288 0x800000000271e5aec7bd4a6c80000000020c2bc98d67a16e8000000000bc697eb86595e9 <|
  consChunk 288 0x80000000001e79591598f801800000000270c2c4e94bf3a980000000002615a2e7cb670d <|
  consChunk 288 0x800000000000000a6ec0f3718000000000079b0ec289166b8000000000d5ed035e64d2e7 <|
  0x80000000000a3d4255ae222d80000000000a46f34e8d1fd78000000000000000197a000f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4618` pass. -/
theorem node4618_first : firstCheck 4618 node4618 = true := by
  cega

/-- The fields `13` to `24` of the node `4618` pass. -/
theorem node4618_second : fieldsCheck 13 12 4618 node4618 = true := by
  cega

/-- The stored value of the node `4619`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4619 : ℕ :=
  consChunk 288 0x7ffffffffffff9718e221c907ffffffffffff4b9646d259a8000000000000c3f0f3d78eb <|
  consChunk 288 0x7ffffffffffffcddd82d15fb80000000000002785146343a80000000000002cd5e387ae1 <|
  consChunk 288 0x80000000000000fffd97ce637fffffffffffff6725a2fbca8000000000000226b52cc949 <|
  consChunk 288 0x7fffffffffffff7caa6e291b800000000000013916aaf1337ffffffffffffeecd1fa4060 <|
  consChunk 288 0x8000000000000037b854bc1b8000000000000090aebbd5977fffffffffffff5348c631e7 <|
  consChunk 288 0x80000000000000408b990bf07fffffffffffff95a50a928c800000000000000de18291c7 <|
  consChunk 288 0x800000000000001365c8f5287fffffffffffff653ceaf3f18000000000000093d4d00c79 <|
  consChunk 288 0x8000000000000008978694248000000000000001c97079d98000000000000032417cdda7 <|
  consChunk 288 0x80000002f2de50b95f2f6ad680000002b8eabb25ad51889d7ffffffffffffffa5a6592de <|
  consChunk 288 0x80000000835bc19208c2299c80000001039856411d6b00e1800000022ec52c9a50c95198 <|
  consChunk 288 0x80000000066593983a68c4e9800000004242c63929ebee608000000063cde8bf9970f6ca <|
  consChunk 288 0x800000000c56f48db05b49468000000013e69e9f3aca2df8800000002361cf8eed5f4223 <|
  consChunk 288 0x8000000003f3ded9aab73717800000000745c0c980bca9238000000004811affdd85d9e8 <|
  consChunk 288 0x80000000038c84d0bc9e932f80000000003284e7bb5ab6238000000004f3212a28abd2a3 <|
  consChunk 288 0x80000000027593389890e3c580000000020db9d013b9fecb8000000000bf538c7c5ad08c <|
  consChunk 288 0x80000000001ee2a7d8d4bafd80000000026ece21e56373448000000000265271ac4f5a05 <|
  consChunk 288 0x800000000000000aa2cbfe5d800000000007555493cc5e798000000000d58c975056ee40 <|
  0x80000000000a4c5c0338aba080000000000a5628b9e77dc4800000000000000019bbefbf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4619` pass. -/
theorem node4619_first : firstCheck 4619 node4619 = true := by
  cega

/-- The fields `13` to `24` of the node `4619` pass. -/
theorem node4619_second : fieldsCheck 13 12 4619 node4619 = true := by
  cega

/-- The stored value of the node `4620`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4620 : ℕ :=
  consChunk 288 0x7ffffffffffff96bd2dd38f87ffffffffffff49c83ff66f18000000000000c670920743a <|
  consChunk 288 0x7ffffffffffffcd7494938df800000000000027cd75673ae80000000000002cc32779b8a <|
  consChunk 288 0x80000000000000ff659012057fffffffffffff6765c3f1b38000000000000226e3ebd91c <|
  consChunk 288 0x7fffffffffffff7d696dfb72800000000000013bc50f60cd7ffffffffffffee9002e09f2 <|
  consChunk 288 0x80000000000000370e14e31280000000000000916a6686437fffffffffffff548c5b3cd4 <|
  consChunk 288 0x8000000000000042726dc8347fffffffffffff93758e4722800000000000000eee1091e3 <|
  consChunk 288 0x8000000000000013d14f8c3c7fffffffffffff64bb34726580000000000000952e4b6bff <|
  consChunk 288 0x800000000000000a0516792480000000000000020aa81125800000000000002fda291bfd <|
  consChunk 288 0x80000002f49d9a08229b90f480000002b78a04677b941e927ffffffffffffffab9c7e4ef <|
  consChunk 288 0x8000000083a0de2d2bdccc048000000103fe074d8d96e7fe80000002307337087ad245b5 <|
  consChunk 288 0x8000000006669a67c29ebda9800000004269adfbf3dedd3d8000000064341ab16b716dbb <|
  consChunk 288 0x800000000c6708220da144e88000000013fca1ea514b2448800000002363f9b96b435fa7 <|
  consChunk 288 0x8000000003f70c16b63413ee8000000007436ecae8d77aa6800000000484a51cb915d856 <|
  consChunk 288 0x8000000003903f0f8c9b8ea28000000000322e268067eddc8000000004f21ca175abb184 <|
  consChunk 288 0x800000000279136a43468ef680000000020f4f68b98587608000000000c2554c51e1f4be <|
  consChunk 288 0x80000000001f47815f0c85f280000000026cd84139266f6f80000000002699e21acb218d <|
  consChunk 288 0x800000000000000ad7ed2f6c80000000000710156837848d8000000000d53d57a7b59906 <|
  0x80000000000a5b7f6b65d84580000000000a65682c38c451800000000000000019fe68cb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4620` pass. -/
theorem node4620_first : firstCheck 4620 node4620 = true := by
  cega

/-- The fields `13` to `24` of the node `4620` pass. -/
theorem node4620_second : fieldsCheck 13 12 4620 node4620 = true := by
  cega

/-- The stored value of the node `4621`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4621 : ℕ :=
  consChunk 288 0x7ffffffffffff96679d39bbb7ffffffffffff47fc081faa38000000000000c8f0881211c <|
  consChunk 288 0x7ffffffffffffcd0d8b12f508000000000000281415a757e80000000000002cabfdb9bb3 <|
  consChunk 288 0x80000000000000febc3c70db7fffffffffffff67b3383a128000000000000226e3f466c5 <|
  consChunk 288 0x7fffffffffffff7e3f3365bc800000000000013e5dc351527ffffffffffffee52ddcf5a0 <|
  consChunk 288 0x80000000000000366886297b80000000000000921de648937fffffffffffff55e29ed4a1 <|
  consChunk 288 0x800000000000004457d9ab037fffffffffffff91407d45c18000000000000010066aaa09 <|
  consChunk 288 0x80000000000000143f64b3497fffffffffffff6454e36edc800000000000009683a61d80 <|
  consChunk 288 0x800000000000000b879c1cbb8000000000000002420f991f800000000000002d68d1f0c2 <|
  consChunk 288 0x80000002f66c3e2d1f2ea73380000002b6368b1f072c855f7ffffffffffffffb20b018a4 <|
  consChunk 288 0x8000000083e79e83fb0cf457800000010464877374b3b803800000023225b2f732e454d0 <|
  consChunk 288 0x800000000667a0400e207fcf800000004290881d35f62c0280000000649b90fb71cc916a <|
  consChunk 288 0x800000000c771339e86ecdaf8000000014134562eb4c6c028000000023666f21f73e3d12 <|
  consChunk 288 0x8000000003fa42a8a654ad138000000007410de1bce1bd578000000004881013a9358161 <|
  consChunk 288 0x80000000039422ebe8946f62800000000031d220a502f33d8000000004f1362657ed928c <|
  consChunk 288 0x80000000027c652187ef2b08800000000210ec91c91ceb3c8000000000c56ddf24f4a40f <|
  consChunk 288 0x80000000001fa7498a3f0a6d80000000026ae2280de71f08800000000026ec1d0dde9fc2 <|
  consChunk 288 0x800000000000000b0e2affc2800000000006cbc4e2aea3338000000000d5004fd528c6f5 <|
  0x80000000000a6aac867b219e80000000000a74b19e2fea8380000000000000001a416bad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4621` pass. -/
theorem node4621_first : firstCheck 4621 node4621 = true := by
  cega

/-- The fields `13` to `24` of the node `4621` pass. -/
theorem node4621_second : fieldsCheck 13 12 4621 node4621 = true := by
  cega

/-- The stored value of the node `4622`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4622 : ℕ :=
  consChunk 288 0x7ffffffffffff96183a46aab7ffffffffffff4631968469a8000000000000cb70d9ce744 <|
  consChunk 288 0x7ffffffffffffcca867d05aa80000000000002858f872d3b80000000000002c9062f9f63 <|
  consChunk 288 0x80000000000000fe020862797fffffffffffff680dee02728000000000000226b5137608 <|
  consChunk 288 0x7fffffffffffff7f2be3e7668000000000000140e06539b17ffffffffffffee15ae98951 <|
  consChunk 288 0x8000000000000035c838697e8000000000000092c9152f177fffffffffffff574b25c044 <|
  consChunk 288 0x80000000000000463b580e9c7fffffffffffff8f05f2dad480000000000000112ab6a23c <|
  consChunk 288 0x8000000000000014afa5b4b77fffffffffffff640a5cc4878000000000000097d4c7b16e <|
  consChunk 288 0x800000000000000d1f2eecf780000000000000026f18bb3f800000000000002aee2d0d00 <|
  consChunk 288 0x80000002f84a60520cd18e7180000002b4f07fb3ee7246237ffffffffffffffb8ee263cc <|
  consChunk 288 0x80000000843008e77f1c3cec8000000104cbd73dfa8faa108000000233dc9bab9dbdad62 <|
  consChunk 288 0x800000000668a57bb498c2938000000042b756459a2c4f158000000065044e8b5ec0201d <|
  consChunk 288 0x800000000c8714a7ab24d01080000000142a8af9e7390b3f8000000023693302b038b7a4 <|
  consChunk 288 0x8000000003fd823cbd8b094e80000000073ea016a924314480000000048b5c1a01bc9d6f <|
  consChunk 288 0x80000000039830b7eede36ae8000000000317119e186fa268000000004f06eed8c4190c5 <|
  consChunk 288 0x80000000027f878bb9e40d468000000002129152e75e655c8000000000c89c6a16280721 <|
  consChunk 288 0x8000000000200163baad8a8e800000000268ecea5c21a0018000000000274942411e4590 <|
  consChunk 288 0x800000000000000b458c13e080000000000688d587d814888000000000d4d69cc291ede4 <|
  0x80000000000a79e34e51aeb080000000000a84050a0bd8cf80000000000000001a84f8dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4622` pass. -/
theorem node4622_first : firstCheck 4622 node4622 = true := by
  cega

/-- The fields `13` to `24` of the node `4622` pass. -/
theorem node4622_second : fieldsCheck 13 12 4622 node4622 = true := by
  cega

/-- The stored value of the node `4623`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4623 : ℕ :=
  consChunk 288 0x7ffffffffffff95cf0b5df5d7ffffffffffff4468de34f698000000000000cdf18e9b8ed <|
  consChunk 288 0x7ffffffffffffcc4529720f78000000000000289c2431fab80000000000002c705711d61 <|
  consChunk 288 0x80000000000000fd378776a77fffffffffffff6875c3b1458000000000000226573e199c <|
  consChunk 288 0x7fffffffffffff802f92b32980000000000001434caede507ffffffffffffedd87153950 <|
  consChunk 288 0x80000000000000352dcf29e580000000000000936bcb2a137fffffffffffff58c5694d88 <|
  consChunk 288 0x80000000000000481c70c2da7fffffffffffff8cc60281ff80000000000000125b226de4 <|
  consChunk 288 0x800000000000001521a261b17fffffffffffff63dbf2bf7c80000000000000992195627b <|
  consChunk 288 0x800000000000000ecbe1a7e18000000000000002912df89b80000000000000286afa6e5c <|
  consChunk 288 0x80000002fa382999ec93ccf580000002b3b8145c2c68a2837ffffffffffffffc0424453d <|
  consChunk 288 0x80000000847a2670f4542520800000010533fc063d8abe71800000023597f3c44b0dcafc <|
  consChunk 288 0x800000000669aa9bcfec910a8000000042de1b82d7afd4aa80000000656e5834b6f7636d <|
  consChunk 288 0x800000000c970b952ae115d5800000001442752918f0340f80000000236c4984e56369fe <|
  consChunk 288 0x800000000400ca8a150fcec080000000073c27998874fb8780000000048e899211a1988e <|
  consChunk 288 0x80000000039c68d381c8eb498000000000310b55170f80938000000004efc85c6e558abf <|
  consChunk 288 0x8000000002827a0c840b69198000000002143dbc2fc75f778000000000cbe00dfa3cbdc6 <|
  consChunk 288 0x80000000002055331eefb250800000000266f9a32b11207f800000000027b167515e6032 <|
  consChunk 288 0x800000000000000b7e173ce680000000000647b91adcc6488000000000d4c1693fe66335 <|
  0x80000000000a8923beb0140b80000000000a93626bf4f21480000000000000001ac910c9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4623` pass. -/
theorem node4623_first : firstCheck 4623 node4623 = true := by
  cega

/-- The fields `13` to `24` of the node `4623` pass. -/
theorem node4623_second : fieldsCheck 13 12 4623 node4623 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

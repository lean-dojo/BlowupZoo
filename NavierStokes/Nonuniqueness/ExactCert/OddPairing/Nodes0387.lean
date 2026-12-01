/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0375
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3096` to `3103` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3096` to `3103`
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

* `node3096` to `node3103`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3096_first`, `_second` to `node3103_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3096`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3096 : ℕ :=
  consChunk 288 0x7ffffffffff7dd0fd696cfec7ffffffffff7584aefb291c2800000000001173865d664a5 <|
  consChunk 288 0x7ffffffffffc475b288c35ab800000000003d1ab81934384800000000004d6f01aae2926 <|
  consChunk 288 0x80000000000244c6f8f9127e7ffffffffffe9a9b204d6935800000000001e0c45ad04377 <|
  consChunk 288 0x7ffffffffffebfbcedadecd5800000000000f50922b8eb517ffffffffffea5501eca69f8 <|
  consChunk 288 0x8000000000008eeff33872bd800000000000c357616714707fffffffffff5f26ba897a2a <|
  consChunk 288 0x8000000000003fcfb9f7f4c57fffffffffff14aeb4861ed180000000000041d51da48ec2 <|
  consChunk 288 0x7fffffffffffcea06c9123367fffffffffffd160cee463f38000000000008e89df78bd87 <|
  consChunk 288 0x8000000000003a8b1d0e16fa8000000000003c6a72384b32800000000000a9f24048f15b <|
  consChunk 288 0x800000fbe0c9dc2050b2aa4080000066e3fd802963d28ce0800000000000049339e75505 <|
  consChunk 288 0x80000022af809131832eace0800000256bcf75acfdcdc8088000005cb798eb71813e43d0 <|
  consChunk 288 0x80000001d7da8d56781c4cf78000000aeec924da21d0500480000010c548aac6b1bac92c <|
  consChunk 288 0x80000002a6b08215cb5a4c0280000003d531de2f706e2f2c8000000711650c1b81ab6b34 <|
  consChunk 288 0x80000000a4e322424279b60980000001313ca678707781f7800000008883ac102ef9c3a9 <|
  consChunk 288 0x80000000e6c6372072d1812b80000000055590c7e0f01675800000011ac3f40c9a083aad <|
  consChunk 288 0x80000000633c901e7b36116180000000496fadd26401a63d8000000016bc9945a5c357a1 <|
  consChunk 288 0x80000000036e6779c5b2d844800000007188dc1694edeaa68000000007b8dce182d56d20 <|
  consChunk 288 0x8000000000005d7bf077d80f800000000083b7287595078d800000002f4a9a4e91652579 <|
  0x80000000008a39fbf6dd3c9b80000000008ccfbb45bf83df8000000000000009548214fd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3096` pass. -/
theorem node3096_first : firstCheck 3096 node3096 = true := by
  cega

/-- The fields `13` to `24` of the node `3096` pass. -/
theorem node3096_second : fieldsCheck 13 12 3096 node3096 = true := by
  cega

/-- The stored value of the node `3097`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3097 : ℕ :=
  consChunk 288 0x7ffffffffff93a412178e9447ffffffffff9ae3041606c897fffffffffff8ac768dc48a2 <|
  consChunk 288 0x7ffffffffffcda9cc3525a6e800000000002f684949bafa4800000000003f7a18e39c131 <|
  consChunk 288 0x800000000001e3ad04d01f897ffffffffffecb4799b867c580000000000165631174a0d2 <|
  consChunk 288 0x7ffffffffffed6028dabb739800000000000b63a235390747ffffffffffeec403454aa6c <|
  consChunk 288 0x80000000000065cf8644614a800000000000a6c308a825fe7fffffffffff85ed6374b1e2 <|
  consChunk 288 0x80000000000036bc5a6749b07fffffffffff36e18b5673c78000000000004637005a1c9e <|
  consChunk 288 0x7fffffffffffc8e52ec9cc2b7fffffffffffe988ebd401f58000000000007c2345db77c7 <|
  consChunk 288 0x8000000000002be6205f4e8f80000000000037afce6008e0800000000000915bb8b1e281 <|
  consChunk 288 0x800000fb1c03827402e1ad008000006690a83cf0a428ca20800000000000051c9c46d23e <|
  consChunk 288 0x800000229db9ee065d555c78800000255a57bf1762eae0008000005ca546bb12ceaef2a0 <|
  consChunk 288 0x80000001d6c065b86bb7d44b8000000ae7feb5c95446e12a80000010c1b2d0bc8e7f1884 <|
  consChunk 288 0x80000002a56285b0d41dfcd680000003d2e766f8fb0d48d1800000071007080832a44a22 <|
  consChunk 288 0x80000000a4c7ff4f3d2d7cb780000001309b48644b025e3480000000890ede74dc5d95e6 <|
  consChunk 288 0x80000000e6a13d3b70d82e5580000000054e9014d8a687a98000000119e7ec88dec61df6 <|
  consChunk 288 0x8000000062caa92e0c684fee80000000497b33b64a2d8fd78000000016ce589c660ac130 <|
  consChunk 288 0x8000000003612161ff950fcf8000000071787da3503c572d8000000007ad7929b1c56614 <|
  consChunk 288 0x8000000000005c806c7c6e588000000000855a351d122080800000002f2fbca4509b82b5 <|
  0x80000000008c0eec5be32b6580000000008eab115683f948800000000000000942f57936

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3097` pass. -/
theorem node3097_first : firstCheck 3097 node3097 = true := by
  cega

/-- The fields `13` to `24` of the node `3097` pass. -/
theorem node3097_second : fieldsCheck 13 12 3097 node3097 = true := by
  cega

/-- The stored value of the node `3098`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3098 : ℕ :=
  consChunk 288 0x7ffffffffffa988e6bef34967ffffffffffc02e7f967f2fd7ffffffffffe022851035a7d <|
  consChunk 288 0x7ffffffffffd6ea6ceb9142e8000000000021b83e011a9ee80000000000317b6d499519e <|
  consChunk 288 0x800000000001822cb4b9ce317ffffffffffefc6f9cdf2019800000000000ea5ae7c655b5 <|
  consChunk 288 0x7ffffffffffeed0f3e438db4800000000000779356cd7e1f7fffffffffff332fa1449e54 <|
  consChunk 288 0x8000000000003ce0317b45b780000000000089f815b9b2347fffffffffffac910d3adfd7 <|
  consChunk 288 0x8000000000002d9876d233cb7fffffffffff5961083deca18000000000004a4036017bb9 <|
  consChunk 288 0x7fffffffffffc37907540f5080000000000001616bc4868a800000000000698c39dce0fe <|
  consChunk 288 0x8000000000001d5fe41ed1b280000000000032d408625b538000000000007882092ea97b <|
  consChunk 288 0x800000fa3ea73346ad1b4880800000663abc55e90a0e109080000000000005aaa493c29e <|
  consChunk 288 0x800000228830a2bdcbac8ca08000002543b6dbb5ed5f4b388000005c8641e3a52ad2cb20 <|
  consChunk 288 0x80000001d54f6c24c46ecf358000000ae01ab5de257ec2d280000010bb8e33eaab03b21c <|
  consChunk 288 0x80000002a3dd75a933185b0880000003d01e4aba97f0ce1e800000070db154f1d764d731 <|
  consChunk 288 0x80000000a4911973bbc2c02a800000012fd7ad08f68f0d5280000000896bc7ab93e731ea <|
  consChunk 288 0x80000000e65599c2c696b07b800000000547176bb0bf6ecc8000000118f71494a9e9a57e <|
  consChunk 288 0x800000006253e220de25e0ac8000000049786b925a5954df8000000016dc9898080b1a92 <|
  consChunk 288 0x800000000352a6c837d6228e8000000071550320f4ffcce18000000007a21037fe7a4573 <|
  consChunk 288 0x8000000000005b73a7d18a6b80000000008714d3dd0ef37d800000002f0fa3ce4a004ff1 <|
  0x80000000008dc510d5d9e09980000000009066b7e47ea27f800000000000000932b55f9f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3098` pass. -/
theorem node3098_first : firstCheck 3098 node3098 = true := by
  cega

/-- The fields `13` to `24` of the node `3098` pass. -/
theorem node3098_second : fieldsCheck 13 12 3098 node3098 = true := by
  cega

/-- The stored value of the node `3099`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3099 : ℕ :=
  consChunk 288 0x7ffffffffffbf6a6baa223ef7ffffffffffe543afa2772a77ffffffffffc7ec025ba3252 <|
  consChunk 288 0x7ffffffffffe02e83e14f8bf8000000000014178c6ce9b2c800000000002380964935d40 <|
  consChunk 288 0x80000000000120a4c391c9097fffffffffff2de10c94ca28800000000000701f1d59933b <|
  consChunk 288 0x7fffffffffff04c8440fd0f0800000000000394fe821f4197fffffffffff79db02581d4b <|
  consChunk 288 0x8000000000001449223732388000000000006d1343186c3b7fffffffffffd2ef27eded56 <|
  consChunk 288 0x800000000000246b51c2c9187fffffffffff7c0ac175dbc28000000000004defe536696f <|
  consChunk 288 0x7fffffffffffbe5dbc9fccb780000000000018d4c43717cb80000000000056d7a2c52dd9 <|
  consChunk 288 0x8000000000000f04a27f18de8000000000002ddeb331e18e8000000000005f7e9c7b4771 <|
  consChunk 288 0x800000f94e05739689d91e8080000065e40b79ea25edd420800000000000063e0b4a1546 <|
  consChunk 288 0x800000226f93eb2db34cf7588000002528b8a58cc58028188000005c5c5d75061f3606f0 <|
  consChunk 288 0x80000001d393cc49da5512918000000ad751a8dad2f33e3480000010b3359e666595acac <|
  consChunk 288 0x80000002a22e5ff39734412880000003cce9d63cdb9b5f49800000070a89c333f73a74e3 <|
  consChunk 288 0x80000000a4421a81d41aff9a800000012ef6dcbd2d48436880000000899dbd444b8a12db <|
  consChunk 288 0x80000000e5e8b7f343557fef80000000053f06264799d3ae8000000117f6cc9acdd457f2 <|
  consChunk 288 0x8000000061d9924cf8aadc9f800000004968e938dcb7db2c8000000016e7a20a2e7a1e53 <|
  consChunk 288 0x80000000034332eaf845de018000000071215f8a2da9830b80000000079689c4587276bb <|
  consChunk 288 0x8000000000005a569af2fefd800000000088e4f764970639800000002eeaebb9713ef6cf <|
  0x80000000008f5bfd48e7db158000000000920246656867ea80000000000000092242cb46

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3099` pass. -/
theorem node3099_first : firstCheck 3099 node3099 = true := by
  cega

/-- The fields `13` to `24` of the node `3099` pass. -/
theorem node3099_second : fieldsCheck 13 12 3099 node3099 = true := by
  cega

/-- The stored value of the node `3100`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3100 : ℕ :=
  consChunk 288 0x7ffffffffffd5342e1044c69800000000000a006d08909827ffffffffffb01e2b4fe4402 <|
  consChunk 288 0x7ffffffffffe96d3dc33e7bb800000000000692b83a7ab6a800000000001596c33df6548 <|
  consChunk 288 0x800000000000bf71407ba13b7fffffffffff5f6ac04fe5697ffffffffffff71e9567e7df <|
  consChunk 288 0x7fffffffffff1d12a837d8797ffffffffffffba8c4876f237fffffffffffc00139848883 <|
  consChunk 288 0x7fffffffffffec2fe4ddf8998000000000005030a41864317ffffffffffff8e684c4656e <|
  consChunk 288 0x8000000000001b3c0a8fb2bc7fffffffffff9ebcff69132c8000000000005145c0007d6a <|
  consChunk 288 0x7fffffffffffb994909fba068000000000002fceaba5ade580000000000044180b8286ce <|
  consChunk 288 0x80000000000000dfecbdcdcd80000000000028d7449c5dc9800000000000466a74fe35da <|
  consChunk 288 0x800000f84f0a533d68810a80800000658e2d0a333bb873c080000000000006d76142acd9 <|
  consChunk 288 0x800000225486f009ec24b9b0800000250a1e6322cbd56c108000005c29547cfe23549a10 <|
  consChunk 288 0x80000001d1996baf18c6c7508000000acdd3f0680c0e0b9680000010a9000e5111c9f0bc <|
  consChunk 288 0x80000002a0612f93cdd2a58480000003c95c2dfc89e7f4958000000706b4498643cfac60 <|
  consChunk 288 0x80000000a3de8dcef734ef58800000012dfd84c90c825cd48000000089a84885ea919188 <|
  consChunk 288 0x80000000e55fdce2419eb5518000000005363d30f2cf9c1e8000000116ebe7cbeb68db8a <|
  consChunk 288 0x80000000615cd9a1c021b48480000000494e3870bb1660248000000016efbe35359d4fc5 <|
  consChunk 288 0x800000000332ff8ed528fe058000000070e0731c5d0ce46480000000078acd6c1281ddd1 <|
  consChunk 288 0x800000000000592a4666c71a80000000008ac8868b1bda22800000002ec222f0670f0079 <|
  0x800000000090d359fec5006d8000000000937d690c94177a8000000000000009111c5452

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3100` pass. -/
theorem node3100_first : firstCheck 3100 node3100 = true := by
  cega

/-- The fields `13` to `24` of the node `3100` pass. -/
theorem node3100_second : fieldsCheck 13 12 3100 node3100 = true := by
  cega

/-- The stored value of the node `3101`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3101 : ℕ :=
  consChunk 288 0x7ffffffffffead271a94c98f800000000002e4403fd2b26b7ffffffffff98cd12f76314e <|
  consChunk 288 0x7fffffffffff29e1007229427fffffffffff935c3a36899e8000000000007caaae565fd7 <|
  consChunk 288 0x8000000000005eeb1b4499867fffffffffff90dcc7b7e39e7fffffffffff7fc356a08230 <|
  consChunk 288 0x7fffffffffff35d3662fc2097fffffffffffbed45a47ff918000000000000563bbecb09c <|
  consChunk 288 0x7fffffffffffc4b83a8032b3800000000000336b7ed88a448000000000001e577997f53a <|
  consChunk 288 0x800000000000121196260f327fffffffffffc156ea80532d8000000000005441fd3a4b77 <|
  consChunk 288 0x7fffffffffffb51e46bf6876800000000000463c2bf996e9800000000000315f886e288a <|
  consChunk 288 0x7ffffffffffff2fca1654d0b80000000000023c50703f94b8000000000002d5e091336b7 <|
  consChunk 288 0x800000f746324bc09f7b0ec0800000653a7bffd11e9893f080000000000007770ed8ac31 <|
  consChunk 288 0x80000022379f58edcdf2e16880000024e89cd83703fa43108000005beec5bdb3eaeea5f0 <|
  consChunk 288 0x80000001cf6bca1a6668adab8000000ac3cd630413a02a74800000109d3fd0515d67d71c <|
  consChunk 288 0x800000029e80947c93354cf780000003c586230c492f7cdb800000070252aa7015d5f1c7 <|
  consChunk 288 0x80000000a369d62754f22c9d800000012cefee484b3296af80000000898f1930ba5479ab <|
  consChunk 288 0x80000000e4c018d4bc06fa8b80000000052c9f8b1e9655608000000115daa2c9b6c03e85 <|
  consChunk 288 0x8000000060dea035d4b7528a800000004929d815ae8893768000000016f5363799da799a <|
  consChunk 288 0x800000000322440c19168f6e80000000709502b5c29ba98880000000077ec33f3ce9db48 <|
  consChunk 288 0x80000000000057efb11ca65e80000000008cbd6bcba08072800000002e95ca021c96b51c <|
  0x8000000000922ae35bae3867800000000094d7e08918cfbd8000000000000008ff4991b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3101` pass. -/
theorem node3101_first : firstCheck 3101 node3101 = true := by
  cega

/-- The fields `13` to `24` of the node `3101` pass. -/
theorem node3101_second : fieldsCheck 13 12 3101 node3101 = true := by
  cega

/-- The stored value of the node `3102`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3102 : ℕ :=
  consChunk 288 0x80000000000003247b81c6ee8000000000051ef58265b9667ffffffffff820b8f8ad9a5c <|
  consChunk 288 0x7fffffffffffbb8c3246155a7ffffffffffec0c2226d34cc7fffffffffffa287c85ec3fd <|
  consChunk 288 0x7fffffffffffff67bcae8db17fffffffffffc208a92d39f57fffffffffff0a721ab365e9 <|
  consChunk 288 0x7fffffffffff4eef977b73c97fffffffffff83065ffd365280000000000049c6d71b960e <|
  consChunk 288 0x7fffffffffff9e03f445c23080000000000016de2961292b8000000000004323ffa65820 <|
  consChunk 288 0x80000000000008f2b89369517fffffffffffe3b8b518ad4780000000000056e55167cabc <|
  consChunk 288 0x7fffffffffffb0fb2a43e5fa8000000000005c0bb15c8cbe8000000000001ebf9f1d187c <|
  consChunk 288 0x7fffffffffffe564e45315268000000000001eaf0c3aed7580000000000014712215f3d5 <|
  consChunk 288 0x800000f63781696b4768c04080000064ea15b887a49b97b0800000000000081d53ef7302 <|
  consChunk 288 0x80000022196420748177938080000024c4daa2bc8a3f35008000005bae30011d9df0a070 <|
  consChunk 288 0x80000001cd15e43d4dd8fba58000000ab964f9a0f020a668800000109041b7d45fcce7e0 <|
  consChunk 288 0x800000029c95f088264921c180000003c1770f72ad5bcb6e80000006fd8425eda1b191bd <|
  consChunk 288 0x80000000a2e724e88f4912c0800000012bd1f7343231251d800000008955f84ccd01b404 <|
  consChunk 288 0x80000000e40e39e3b956e41680000000052212c225694d918000000114c69cd94a942487 <|
  consChunk 288 0x80000000605f96cb3afd8e398000000048fd35bb7b3f7d268000000016f8527e1d19e1c0 <|
  consChunk 288 0x8000000003113479cab642df800000007041afcfe2ca81d38000000007725445e7574407 <|
  consChunk 288 0x80000000000056a7e6d74f2f80000000008ec1a2bcc97c14800000002e6653412046e555 <|
  0x800000000093626b991bc91b8000000000961183bf8d3a508000000000000008ecd219bf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3102` pass. -/
theorem node3102_first : firstCheck 3102 node3102 = true := by
  cega

/-- The fields `13` to `24` of the node `3102` pass. -/
theorem node3102_second : fieldsCheck 13 12 3102 node3102 = true := by
  cega

/-- The stored value of the node `3103`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3103 : ℕ :=
  consChunk 288 0x800000000001541a388e50128000000000074e503fb2087c7ffffffffff6beb2aa5f9734 <|
  consChunk 288 0x8000000000004b57bb74db427ffffffffffdf20ace9d82507ffffffffffecbbd2c51e13a <|
  consChunk 288 0x7fffffffffffa138aa66c67d7ffffffffffff2c19b4487977ffffffffffe9789ed1875df <|
  consChunk 288 0x7fffffffffff684c9d5ceae37fffffffffff486fa3dfd76c8000000000008cf1edebe84c <|
  consChunk 288 0x7fffffffffff7832d46131517ffffffffffffaa1ea111c44800000000000672fcdf31cf7 <|
  consChunk 288 0x7fffffffffffffe5ff2090ee80000000000005c3c19edfd98000000000005930e7018c4d <|
  consChunk 288 0x7fffffffffffad2b1513bfeb800000000000712d15b203218000000000000c49305a251c <|
  consChunk 288 0x7fffffffffffd8221865af00800000000000199c21a841a77ffffffffffffbbabe3d137d <|
  consChunk 288 0x800000f5267cc4d92bd9f380800000649dd99886bf0ec95080000000000008ca48b2439f <|
  consChunk 288 0x80000021fa4ca989cc9d1e70800000249f6ee6b8d9864cb88000005b68ef08b29bda9460 <|
  consChunk 288 0x80000001caa218910477cb548000000aaebc941d2c63967880000010824c75bcea9a7fac <|
  consChunk 288 0x800000029aa94950a724ae8f80000003bd3cba3abc34282980000006f865372c24cd260f <|
  consChunk 288 0x80000000a2597251cce4c218800000012aa70d9378ee9b00800000008900bb1badc82480 <|
  consChunk 288 0x80000000e34ebfef512c0d298000000005167f657643d4a88000000113b2d394a2392d52 <|
  consChunk 288 0x800000005fe03843e95b04788000000048c9a9e1e7484f6a8000000016f95a39298dbe00 <|
  consChunk 288 0x80000000030000fbbd3ffc69800000006fe8f119a7f92b078000000007656afb8268f04c <|
  consChunk 288 0x8000000000005553f6a185c3800000000090d341fb0d4d78800000002e3422db4d25c605 <|
  0x80000000009479d6d86d287e8000000000972a3bdc9d49198000000000000008d9c51aea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3103` pass. -/
theorem node3103_first : firstCheck 3103 node3103 = true := by
  cega

/-- The fields `13` to `24` of the node `3103` pass. -/
theorem node3103_second : fieldsCheck 13 12 3103 node3103 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

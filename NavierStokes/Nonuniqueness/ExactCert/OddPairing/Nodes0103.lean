/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0091
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `824` to `831` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `824` to `831`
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

* `node0824` to `node0831`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0824_first`, `_second` to `node0831_first`, `_second`: the two tests of a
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

/-- The stored value of the node `824`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0824 : ℕ :=
  consChunk 288 0x80000000000011611d876c5580000000000051da285674147fffffffffffb500c6303eac <|
  consChunk 288 0x8000000000000e5829b5ad0e7fffffffffffef47a1c1565a7fffffffffffea674aca3ce6 <|
  consChunk 288 0x7ffffffffffff77e03a3ac4e800000000000082114eb35bc7ffffffffffff92c056dc866 <|
  consChunk 288 0x8000000000000204f6371c157ffffffffffffd0ed7fcc1f280000000000006b2a5f9269b <|
  consChunk 288 0x7ffffffffffffea3f4d47f477ffffffffffffddad427154380000000000005d27235978e <|
  consChunk 288 0x7fffffffffffffae529726138000000000000407747291eb80000000000000caf088dd17 <|
  consChunk 288 0x7fffffffffffffa05ac302ba80000000000002d3dd0a6e167fffffffffffff98f29a54ef <|
  consChunk 288 0x7ffffffffffffe45c2ef6ac67ffffffffffffdf37dd2aa427ffffffffffffe52f35192ef <|
  consChunk 288 0x8000000002fd8f4733d3c0cd8000000005341df1f0f2a0447ffffffffffffeb0e2c6848f <|
  consChunk 288 0x8000000000db66857514835f80000000002c9d9b08be7cc1800000000068587f62224ffe <|
  consChunk 288 0x80000000001f4c57e4a639df80000000005d0849c47fc5898000000000e5b1e91de599fd <|
  consChunk 288 0x80000000002f90f4c022072680000000001fd6c8c75f4b8880000000000df17c360ad6e0 <|
  consChunk 288 0x800000000001e5a1bfa6ef6880000000003a083f02e2a5bc8000000000107b7f656e9989 <|
  consChunk 288 0x80000000001078487526952880000000000d2028eac29ae380000000000c3446c75ed90a <|
  consChunk 288 0x80000000001de2f723124a1680000000000eda02fa1d760e80000000000a3b17c8f4f421 <|
  consChunk 288 0x8000000000163a3c9ed6d93d800000000005eee81e22a3f580000000000867ed3cebfb10 <|
  consChunk 288 0x80000000000008a30e24397f80000000001a54c55d361a5e800000000001be015c1fd9e3 <|
  0x8000000000010cef51596c15800000000001bf178b70801980000000000000026e02c405

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `824` pass. -/
theorem node0824_first : firstCheck 824 node0824 = true := by
  cega

/-- The fields `13` to `24` of the node `824` pass. -/
theorem node0824_second : fieldsCheck 13 12 824 node0824 = true := by
  cega

/-- The stored value of the node `825`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0825 : ℕ :=
  consChunk 288 0x80000000000011f70d05da50800000000000535f9eb8258b7fffffffffffb28953e8e3a7 <|
  consChunk 288 0x8000000000000ee95f712c7d7fffffffffffef143b2f9ed07fffffffffffe9cf08156140 <|
  consChunk 288 0x7ffffffffffff7374cbed9f28000000000000845d0f9a1ec7ffffffffffff9263a10c80b <|
  consChunk 288 0x800000000000021410177bfa7ffffffffffffd11a452dbec80000000000006e1734d53e0 <|
  consChunk 288 0x7ffffffffffffea5535498ce7ffffffffffffdcea3be636d800000000000060cc58b9ab9 <|
  consChunk 288 0x7fffffffffffffa30a97aa0280000000000004176b5b3dd980000000000000dee2847061 <|
  consChunk 288 0x7fffffffffffff9140594e4980000000000002f2546066607fffffffffffff993881e0e4 <|
  consChunk 288 0x7ffffffffffffe361ee947ad7ffffffffffffde436e33f377ffffffffffffe53d730d136 <|
  consChunk 288 0x800000000302b5c8961e2ff4800000000536359da66653a97ffffffffffffe996fec55dd <|
  consChunk 288 0x8000000000d7bb7ec3cede4080000000002a8dbfdd69953780000000006bbf7c35801cdc <|
  consChunk 288 0x80000000002003e77f76ee84800000000060be4f405c2d658000000000e73adc83cbdc69 <|
  consChunk 288 0x80000000002fd3375911656080000000001dc93fd293f7f480000000000f3c0b79711f90 <|
  consChunk 288 0x800000000001d58440eccefc80000000003b4114276de37f80000000000f32b20c762b97 <|
  consChunk 288 0x800000000010adf4574c2cd380000000000d837a4b7f66bb80000000000c78541de3b1be <|
  consChunk 288 0x80000000001dee8de48304db80000000000ece823684c5188000000000092a3fa0ff9397 <|
  consChunk 288 0x800000000015733d25ecdaec800000000006d2b7c199f9eb8000000000087bb3a4f47c2a <|
  consChunk 288 0x80000000000008d8ebf0903580000000001ad94656ab2e77800000000001ca9e6edce0db <|
  0x8000000000010aa9e130104a800000000001c34a15a2341c800000000000000274d06b31

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `825` pass. -/
theorem node0825_first : firstCheck 825 node0825 = true := by
  cega

/-- The fields `13` to `24` of the node `825` pass. -/
theorem node0825_second : fieldsCheck 13 12 825 node0825 = true := by
  cega

/-- The stored value of the node `826`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0826 : ℕ :=
  consChunk 288 0x80000000000012927bf0b5db80000000000054eb4e19aaf87fffffffffffb000a1df4860 <|
  consChunk 288 0x8000000000000f7eeaa7562c7fffffffffffeedf397570df7fffffffffffe934be12b402 <|
  consChunk 288 0x7ffffffffffff6ec5c33006a800000000000086ac49e4a1a7ffffffffffff9223834ef34 <|
  consChunk 288 0x8000000000000225461ae21c7ffffffffffffd14681621bb800000000000070f51cdc3b2 <|
  consChunk 288 0x7ffffffffffffea898d2ad3d7ffffffffffffdc1dd8f851f8000000000000648e7ee1b3a <|
  consChunk 288 0x7fffffffffffff9557439bf28000000000000427fa60a48880000000000000f3b1cf267d <|
  consChunk 288 0x7fffffffffffff808e9aeaa98000000000000310ea049fd07fffffffffffff9918a89fa7 <|
  consChunk 288 0x7ffffffffffffe249c025ccb7ffffffffffffdd5d6f6a3047ffffffffffffe55b8cf6993 <|
  consChunk 288 0x800000000307b9a4e5c6b1a28000000005380d280976beaf7ffffffffffffe810c8aeb51 <|
  consChunk 288 0x8000000000d3f6458983e7f880000000002890e5ebe3509580000000006f2e1235e6e2c8 <|
  consChunk 288 0x800000000020bac6ab29dbc180000000006475198a1dcdbf8000000000e890cba0ad0b1c <|
  consChunk 288 0x80000000002ff5c297a7838d80000000001bc9a3c87c4455800000000010b45fc12e808a <|
  consChunk 288 0x800000000001c5527e1778f080000000003c59bcbb20d21480000000000df91deb7e609f <|
  consChunk 288 0x800000000010dac4771624f080000000000de0c623dc7eaf80000000000cd76f94272e0c <|
  consChunk 288 0x80000000001dd7f2c3116cb180000000000ec1dc65116e2c80000000000832354ac544d7 <|
  consChunk 288 0x8000000000149d2d38f29344800000000007bda7ba033763800000000008996a1ffa23ba <|
  consChunk 288 0x8000000000000910026ea42480000000001b537019583e81800000000001efa232fa1801 <|
  0x8000000000010875bd7e80d6800000000001c768df29625680000000000000027b864deb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `826` pass. -/
theorem node0826_first : firstCheck 826 node0826 = true := by
  cega

/-- The fields `13` to `24` of the node `826` pass. -/
theorem node0826_second : fieldsCheck 13 12 826 node0826 = true := by
  cega

/-- The stored value of the node `827`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0827 : ℕ :=
  consChunk 288 0x80000000000013339b1e2794800000000000567d832d76467fffffffffffad663635e4be <|
  consChunk 288 0x8000000000001018d7dce4a67fffffffffffeea86ef0cd7b7fffffffffffe89866d17f51 <|
  consChunk 288 0x7ffffffffffff69d047cf8c6800000000000088ff4a1ce6e7ffffffffffff91ffccf7b83 <|
  consChunk 288 0x8000000000000238baf639c27ffffffffffffd16fd1e1d0a800000000000073c1f3f84fe <|
  consChunk 288 0x7ffffffffffffeadd753c6167ffffffffffffdb4779f34018000000000000686c640f1b3 <|
  consChunk 288 0x7fffffffffffff8512df3bd280000000000004393f1d27388000000000000109506f56e1 <|
  consChunk 288 0x7fffffffffffff6e3ae3239d800000000000032f714078bf7fffffffffffff988a1e2325 <|
  consChunk 288 0x7ffffffffffffe113011019e7ffffffffffffdc8879890ea7ffffffffffffe5884c5da09 <|
  consChunk 288 0x80000000030c988c8ef0d22a800000000539a1d142b394887ffffffffffffe67cc9219aa <|
  consChunk 288 0x8000000000d01803e16a1905800000000026a7c2eb6126d4800000000072a3445c46b924 <|
  consChunk 288 0x80000000002170c86e7c6a7380000000006829f0ce22ef198000000000e9b27329fba942 <|
  consChunk 288 0x80000000002ff84918383c31800000000019daeff1f8d7cc80000000001259ddd9d17efb <|
  consChunk 288 0x800000000001b51ee87ce48680000000003d4ff4c55c98e480000000000cd01513f75edc <|
  consChunk 288 0x800000000010fed6cdcc4d0080000000000e371e1c960c4d80000000000d519f13464dbd <|
  consChunk 288 0x80000000001d9f5b86aa173680000000000eb4126c096cd28000000000075514069197d5 <|
  consChunk 288 0x800000000013b9bcf988b8e9800000000008ad300dfae285800000000008c0ef9af5144d <|
  consChunk 288 0x80000000000009485bdddeb480000000001bc18d97957ed48000000000022c8575414497 <|
  0x80000000000106529d2dc45e800000000001cb72e4dbaf19800000000000000282352909

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `827` pass. -/
theorem node0827_first : firstCheck 827 node0827 = true := by
  cega

/-- The fields `13` to `24` of the node `827` pass. -/
theorem node0827_second : fieldsCheck 13 12 827 node0827 = true := by
  cega

/-- The stored value of the node `828`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0828 : ℕ :=
  consChunk 288 0x80000000000013da975ce72f80000000000058168eae1a3c7fffffffffffaab997e1896f <|
  consChunk 288 0x80000000000010b72f0ec5cd7fffffffffffee6faef647957fffffffffffe7f9fee2fcde <|
  consChunk 288 0x7ffffffffffff6491b495f9880000000000008b56521aa487ffffffffffff91f85519a93 <|
  consChunk 288 0x800000000000024e8ff23beb7ffffffffffffd193c910dd88000000000000767b6a08637 <|
  consChunk 288 0x7ffffffffffffeb5205224557ffffffffffffda6679330a980000000000006c648cf0dc2 <|
  consChunk 288 0x7fffffffffffff7219fcf990800000000000044b57bffe34800000000000011faf3a3de2 <|
  consChunk 288 0x7fffffffffffff5a3bc28ba1800000000000034db9bb680d7fffffffffffff97839b5a0a <|
  consChunk 288 0x7ffffffffffffdfbd42456d97ffffffffffffdbc72aaf7297ffffffffffffe5c24a5c7e8 <|
  consChunk 288 0x8000000003114f9005c6d75a80000000053af1a7d7908f6d7ffffffffffffe4dc7861dad <|
  consChunk 288 0x8000000000cc21b19198a86a800000000024d31933ddb1a68000000000761e449793cafa <|
  consChunk 288 0x80000000002225b78038b9ae80000000006bd9eb4f1037998000000000ea9eef84e6caff <|
  consChunk 288 0x80000000002fdaa060408afc800000000018002065b9c4728000000000142bbfea98a273 <|
  consChunk 288 0x800000000001a4fc36ff5acd80000000003e21b9045fe2e880000000000bb8cf10475e6b <|
  consChunk 288 0x8000000000111a5f622ed94880000000000e859d10b3a9ee80000000000de6a4dddfd5a0 <|
  consChunk 288 0x80000000001d4568353fb2e480000000000ea525d07df07c80000000000694b89a6a13b2 <|
  consChunk 288 0x800000000012cac4dbe6c5a08000000000099ec32074a8dd800000000008f200475f2896 <|
  consChunk 288 0x8000000000000982032e33e380000000001c21f80ec057f7800000000002807b1590a515 <|
  0x800000000001044040a826b1800000000001cf6713f77126800000000000000288d7a139

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `828` pass. -/
theorem node0828_first : firstCheck 828 node0828 = true := by
  cega

/-- The fields `13` to `24` of the node `828` pass. -/
theorem node0828_second : fieldsCheck 13 12 828 node0828 = true := by
  cega

/-- The stored value of the node `829`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0829 : ℕ :=
  consChunk 288 0x800000000000148799609fb580000000000059b6c59052217fffffffffffa7fa4e6be696 <|
  consChunk 288 0x8000000000001159f38af6ef7fffffffffffee34cdd54bdf7fffffffffffe759856c7387 <|
  consChunk 288 0x7ffffffffffff5f079ae309c80000000000008db19a666b97ffffffffffff920cfa54852 <|
  consChunk 288 0x8000000000000266e4c275f57ffffffffffffd1afef0997a8000000000000791f0332139 <|
  consChunk 288 0x7ffffffffffffebe848fd0067ffffffffffffd97a2b4657a80000000000007075329b4e2 <|
  consChunk 288 0x7fffffffffffff5c4bcd1ef5800000000000045e62f80c558000000000000136bdcee48e <|
  consChunk 288 0x7fffffffffffff44892467cb800000000000036b8f9332e27fffffffffffff95fb876fd8 <|
  consChunk 288 0x7ffffffffffffde484c2e8747ffffffffffffdb1c22e224a7ffffffffffffe607ee50d7e <|
  consChunk 288 0x800000000315db47b6b448bb80000000053bfb6491ea582b7ffffffffffffe33189d0b28 <|
  consChunk 288 0x8000000000c8142434893ef680000000002313adc7e9742a8000000000799e6d6d838179 <|
  consChunk 288 0x800000000022d957a36ad8fa80000000006f81f6106164e98000000000eb55af53bdccd9 <|
  consChunk 288 0x80000000002f9cc61f6e71368000000000163c26d26876cb800000000016291716768554 <|
  consChunk 288 0x80000000000194fd30c3607d80000000003ecd48798f4c9c80000000000ab46841799b21 <|
  consChunk 288 0x8000000000112da7c17d54a680000000000ecb69ee8b658a80000000000e95fd696b4732 <|
  consChunk 288 0x80000000001ccb20313a713b80000000000e9518c3db6f84800000000005f2bda07ab59d <|
  consChunk 288 0x800000000011d2419c16713480000000000a8fd59786baee8000000000092c357a7bc42b <|
  consChunk 288 0x80000000000009bd040b185f80000000001c731c8bf61229800000000002ea732a9824b2 <|
  0x800000000001023e782af03f800000000001d3443ccdb16d80000000000000028f5dfe26

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `829` pass. -/
theorem node0829_first : firstCheck 829 node0829 = true := by
  cega

/-- The fields `13` to `24` of the node `829` pass. -/
theorem node0829_second : fieldsCheck 13 12 829 node0829 = true := by
  cega

/-- The stored value of the node `830`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0830 : ℕ :=
  consChunk 288 0x800000000000153ac6c5e2088000000000005b5e821c1b487fffffffffffa527e090ae8d <|
  consChunk 288 0x80000000000012012494c53e7fffffffffffedf79ffdd74b7fffffffffffe6b6fb5e40a8 <|
  consChunk 288 0x7ffffffffffff592fbb956be8000000000000901158258197ffffffffffff923d979a0d3 <|
  consChunk 288 0x8000000000000281d7ad44817ffffffffffffd1c1baf5b1680000000000007baa21e2d42 <|
  consChunk 288 0x7ffffffffffffeca138fdb847ffffffffffffd881df3afe08000000000000749c46caf8f <|
  consChunk 288 0x7fffffffffffff438a2ecc108000000000000472800e1a64800000000000014e6a66a75d <|
  consChunk 288 0x7fffffffffffff2d1c9916708000000000000388bbb4fb567fffffffffffff93e7ff3498 <|
  consChunk 288 0x7ffffffffffffdcb421839e57ffffffffffffda8a02932ea7ffffffffffffe6576ab3b1b <|
  consChunk 288 0x80000000031a381556fac62180000000053cbe215a47ec8a7ffffffffffffe17dec07f38 <|
  consChunk 288 0x8000000000c3f02a5c5a69848000000000216a3cea1b46bf80000000007d232fa5e09241 <|
  consChunk 288 0x8000000000238b68b9769e6e8000000000731ee49e98f7b08000000000ebd659e1967977 <|
  consChunk 288 0x80000000002f3ee86a6506e580000000001491de543cdabe80000000001850c9d4e43f5c <|
  consChunk 288 0x800000000001853475b81e8080000000003f5122bdc1bba5800000000009c3e14345c325 <|
  consChunk 288 0x800000000011390eca9ca6b380000000000f07bad9b6a33d80000000000f5eded7357884 <|
  consChunk 288 0x80000000001c31ecf0259bd980000000000e83ee23cc7ad380000000000570784d92bf98 <|
  consChunk 288 0x800000000010d24fcd658f4280000000000b7de6e12f74ec8000000000096f06344d3b2a <|
  consChunk 288 0x80000000000009f96ae6b13880000000001cb38113108b8c800000000003691ed0b51223 <|
  0x800000000001004d267923e0800000000001d7090bdf0599800000000000000295c681f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `830` pass. -/
theorem node0830_first : firstCheck 830 node0830 = true := by
  cega

/-- The fields `13` to `24` of the node `830` pass. -/
theorem node0830_second : fieldsCheck 13 12 830 node0830 = true := by
  cega

/-- The stored value of the node `831`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0831 : ℕ :=
  consChunk 288 0x80000000000015f443f219598000000000005d0e25cc33f77fffffffffffa241d1f8960d <|
  consChunk 288 0x80000000000012acbeadcbd17fffffffffffedb7f8739f257fffffffffffe61261f43707 <|
  consChunk 288 0x7ffffffffffff5307f763ae780000000000009275c65c1e37ffffffffffff9289efc5a86 <|
  consChunk 288 0x800000000000029f85f386257ffffffffffffd1c6867862e80000000000007e1a1887649 <|
  consChunk 288 0x7ffffffffffffed7dac658a07ffffffffffffd77cdf11bb3800000000000078d77d68a59 <|
  consChunk 288 0x7fffffffffffff27b98ecd408000000000000487cf234d9d8000000000000166a18474c3 <|
  consChunk 288 0x7fffffffffffff13f1bed1bc80000000000003a5046e37a37fffffffffffff913ede0351 <|
  consChunk 288 0x7ffffffffffffdb0101248c97ffffffffffffda136a9ec957ffffffffffffe6aeb8a020f <|
  consChunk 288 0x80000000031e6270418fafbd80000000053d38fb5f16ca737ffffffffffffdfc3c74709e <|
  consChunk 288 0x8000000000bfb6ab46cac1f780000000001fd76fde1bfd6f800000000080abf7c428a0b8 <|
  consChunk 288 0x8000000000243baadfd8b788800000000076ad8529c786788000000000ec20af7c09e010 <|
  consChunk 288 0x80000000002ec16f24b1e62880000000001304003f28750680000000001aa18f0d6c321a <|
  consChunk 288 0x80000000000175b44a1f5b6d80000000003fac048dd5d0f3800000000008e81de0be2d11 <|
  consChunk 288 0x8000000000113d0888f881d580000000000f39d854a8482d800000000010403a448e513f <|
  consChunk 288 0x80000000001b7b9320112b9980000000000e71a96bc79af68000000000050ef5386c9360 <|
  consChunk 288 0x80000000000fcd26c7befbb680000000000c668a23643e66800000000009b9c854c96e6c <|
  consChunk 288 0x8000000000000a374505329780000000001ce1c9947fe7e9800000000003faf49030e8d3 <|
  0x800000000000fe6c41c2e562800000000001dab406e8e89a80000000000000029c0f6833

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `831` pass. -/
theorem node0831_first : firstCheck 831 node0831 = true := by
  cega

/-- The fields `13` to `24` of the node `831` pass. -/
theorem node0831_second : fieldsCheck 13 12 831 node0831 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

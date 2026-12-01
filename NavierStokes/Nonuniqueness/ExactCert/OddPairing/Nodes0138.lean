/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0126
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1104` to `1111` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1104` to `1111`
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

* `node1104` to `node1111`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1104_first`, `_second` to `node1111_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1104`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1104 : ℕ :=
  consChunk 288 0x8000000000000167175944948000000000000586aac6e34b7ffffffffffff9fe85c12e16 <|
  consChunk 288 0x80000000000000ac8daf3aa27ffffffffffffe8d294a673c7ffffffffffffe942142f72a <|
  consChunk 288 0x7fffffffffffffa27dbd56808000000000000049136da85f7fffffffffffff0cf81e21d3 <|
  consChunk 288 0x8000000000000044a263fb177ffffffffffffff1d21dd10d80000000000000ad6bd5da09 <|
  consChunk 288 0x8000000000000004b08172147fffffffffffffca4c36e64e8000000000000070e4829b36 <|
  consChunk 288 0x7fffffffffffffcf48c0a6638000000000000053b873563e7ffffffffffffffeff7df827 <|
  consChunk 288 0x8000000000000009266364757ffffffffffffff6d43ef8ad7fffffffffffffdb81771714 <|
  consChunk 288 0x80000000000000009be07a7b7ffffffffffffff8cbe284597fffffffffffffbdb13bb204 <|
  consChunk 288 0x80000000000392e1057d673980000000000656996d3d40ec800000000000000da8281445 <|
  consChunk 288 0x800000000000d340d01d4624800000000000fe437a5c7ed48000000000016e17c70a17e0 <|
  consChunk 288 0x800000000000ce5fde6d0325800000000000fe99ae3de6e7800000000000b950b0d069d8 <|
  consChunk 288 0x800000000000a4e70f5b74ab800000000000869300f1d0f080000000000058bd023d83f8 <|
  consChunk 288 0x800000000000026891ca28b0800000000000c9f2a478bbde800000000000381123b34042 <|
  consChunk 288 0x800000000000293d949a15e58000000000000ee0cd7768c4800000000000cfc610cd09fb <|
  consChunk 288 0x80000000000098ba6df75ece800000000000058483169a2d800000000000725858119dc9 <|
  consChunk 288 0x8000000000000e50e96ea69c8000000000004660f82e992080000000000015d3f6ab1330 <|
  consChunk 288 0x800000000000009f4f68e74580000000000036188ac12a8780000000000038c14dab564d <|
  0x80000000000054216c8419588000000000004dcd0cfc11d48000000000000001919e351d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1104` pass. -/
theorem node1104_first : firstCheck 1104 node1104 = true := by
  cega

/-- The fields `13` to `24` of the node `1104` pass. -/
theorem node1104_second : fieldsCheck 13 12 1104 node1104 = true := by
  cega

/-- The stored value of the node `1105`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1105 : ℕ :=
  consChunk 288 0x800000000000015d6f09851780000000000005623cf2b36f7ffffffffffffa26fe008ff3 <|
  consChunk 288 0x80000000000000a835a470517ffffffffffffe970830051b7ffffffffffffe9d60d91435 <|
  consChunk 288 0x7fffffffffffffa4dd2a63cf800000000000004746b26bb17fffffffffffff13785b365c <|
  consChunk 288 0x80000000000000430e229de07ffffffffffffff23f4a10bb80000000000000a8d7a3fbe9 <|
  consChunk 288 0x80000000000000049fc4459c7fffffffffffffcba5e1a67e800000000000006dd8316ce1 <|
  consChunk 288 0x7fffffffffffffd0a8074d588000000000000051a7d5963b7ffffffffffffffedddb46b3 <|
  consChunk 288 0x80000000000000090aaa05dd7ffffffffffffff701e2594c7fffffffffffffdc73238ac9 <|
  consChunk 288 0x8000000000000000a88bceb67ffffffffffffff8de8d68d17fffffffffffffbf59c82524 <|
  consChunk 288 0x8000000000037417fba65b2480000000000621ca6d349681800000000000000d54c9efb6 <|
  consChunk 288 0x800000000000cc465966ec2b800000000000f58203b4043480000000000161c5af0d965a <|
  consChunk 288 0x800000000000c7bb91342370800000000000f6a51dede266800000000000b331722a200b <|
  consChunk 288 0x800000000000a0a74a86095780000000000082bb22b5af1a80000000000055f1de7a6f98 <|
  consChunk 288 0x80000000000002568b47ac4b800000000000c38cb589dd6e800000000000359f379d7af9 <|
  consChunk 288 0x8000000000002887576480638000000000000e2472e9b4a7800000000000ca8396d5b0a9 <|
  consChunk 288 0x80000000000094d9ff1459c8800000000000055e4c0e41638000000000006e785f230a16 <|
  consChunk 288 0x8000000000000d791050f18080000000000044be26926a5d800000000000156d984f01f9 <|
  consChunk 288 0x800000000000009b2a52e19380000000000033f67c627cdb8000000000003769c53637f8 <|
  0x800000000000536571ce2a1e8000000000004c9beaa6fbeb800000000000000191caa151

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1105` pass. -/
theorem node1105_first : firstCheck 1105 node1105 = true := by
  cega

/-- The fields `13` to `24` of the node `1105` pass. -/
theorem node1105_second : fieldsCheck 13 12 1105 node1105 = true := by
  cega

/-- The stored value of the node `1106`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1106 : ℕ :=
  consChunk 288 0x8000000000000154119f7f5f800000000000053ee9c289877ffffffffffffa4e41cb5909 <|
  consChunk 288 0x80000000000000a400d210ba7ffffffffffffea09acd4ff57ffffffffffffea657dc80c2 <|
  consChunk 288 0x7fffffffffffffa7285e327c800000000000004588db90da7fffffffffffff19c6fbf963 <|
  consChunk 288 0x800000000000004183bb0e567ffffffffffffff2a577d7a180000000000000a465924e0d <|
  consChunk 288 0x80000000000000048c0818817fffffffffffffccf5e3b646800000000000006ae285c805 <|
  consChunk 288 0x7fffffffffffffd1fd0ab548800000000000004fa4f4a4ae7ffffffffffffffebe94770a <|
  consChunk 288 0x8000000000000008edfc82b97ffffffffffffff7310931fb7fffffffffffffdd5de2a309 <|
  consChunk 288 0x8000000000000000b2bb9e127ffffffffffffff8f1dbd1f27fffffffffffffc0f79d2b2c <|
  consChunk 288 0x800000000003564997cdb4ce800000000005ee6015cbf04e800000000000000d02f6d1d9 <|
  consChunk 288 0x800000000000c57c60bf747a800000000000ed0e440271cd80000000000155cbada3402b <|
  consChunk 288 0x800000000000c14950330ce6800000000000eee45920245d800000000000ad454f71696e <|
  consChunk 288 0x8000000000009c7b59e4e8db8000000000007ef664a9d1bb800000000000533c1c83ea04 <|
  consChunk 288 0x80000000000002450dbd5ee9800000000000bd5284dd563780000000000033463526651b <|
  consChunk 288 0x80000000000027cf6eb84ca48000000000000d714f7b3d5c800000000000c558efe5ced9 <|
  consChunk 288 0x8000000000009109d5a6c3e08000000000000538c65fe4438000000000006ab543073f13 <|
  consChunk 288 0x8000000000000cad52636b86800000000000431f1b0d3efe8000000000001507f5056d2b <|
  consChunk 288 0x8000000000000097250e381a80000000000031e9d2c806468000000000003615f645ec30 <|
  0x80000000000052aa213624058000000000004b70653d3921800000000000000191f93aae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1106` pass. -/
theorem node1106_first : firstCheck 1106 node1106 = true := by
  cega

/-- The fields `13` to `24` of the node `1106` pass. -/
theorem node1106_second : fieldsCheck 13 12 1106 node1106 = true := by
  cega

/-- The stored value of the node `1107`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1107 : ℕ :=
  consChunk 288 0x800000000000014afda8ca55800000000000051ca894dcb27ffffffffffffa745a8471d2 <|
  consChunk 288 0x800000000000009feed46ff77ffffffffffffea9e2cde1517ffffffffffffeaf07d6a42a <|
  consChunk 288 0x7fffffffffffffa95f5e43228000000000000043d9a6432c7fffffffffffff1fe4e4b3ba <|
  consChunk 288 0x80000000000000400338b1367ffffffffffffff30478f26d80000000000000a0152528a8 <|
  consChunk 288 0x80000000000000047520603c7fffffffffffffce3c91be2880000000000000680333d5a1 <|
  consChunk 288 0x7fffffffffffffd347d6f971800000000000004daf9f215d7ffffffffffffffea15f5b5a <|
  consChunk 288 0x8000000000000008d09c8f887ffffffffffffff761cf2f587fffffffffffffde41f218b8 <|
  consChunk 288 0x8000000000000000ba8b993b7ffffffffffffff905e49a107fffffffffffffc28ade5909 <|
  consChunk 288 0x800000000003397689b87e5f800000000005bc46f55a9584800000000000000cb286d83a <|
  consChunk 288 0x800000000000bede1188d3cf800000000000e4e99b3d82708000000000014a21ed734b27 <|
  consChunk 288 0x800000000000bb087880a14a800000000000e752c652c944800000000000a78da8de0e2c <|
  consChunk 288 0x8000000000009864dd5a99fb8000000000007b42703ad092800000000000509ce5811366 <|
  consChunk 288 0x8000000000000234157cbd8e800000000000b7415f987ff48000000000003104d6d871e6 <|
  consChunk 288 0x8000000000002715b4eb19b98000000000000cc6d7ca08e4800000000000c04747cbdf5b <|
  consChunk 288 0x8000000000008d4ab95e271c8000000000000513f4c45ed3800000000000670d8a91a94f <|
  consChunk 288 0x8000000000000bed0bec9aac8000000000004183cf15523180000000000014a2d2cb3b5c <|
  consChunk 288 0x80000000000000933e8472bf8000000000002ff1c90be48080000000000034c6299b3b38 <|
  0x80000000000051f0176e272f8000000000004a4a94b0bb0e80000000000000019228cf4c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1107` pass. -/
theorem node1107_first : firstCheck 1107 node1107 = true := by
  cega

/-- The fields `13` to `24` of the node `1107` pass. -/
theorem node1107_second : fieldsCheck 13 12 1107 node1107 = true := by
  cega

/-- The stored value of the node `1108`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1108 : ℕ :=
  consChunk 288 0x800000000000014231349cda80000000000004fb70a68aa87ffffffffffffa9951c183c8 <|
  consChunk 288 0x800000000000009bfee3d01e7ffffffffffffeb2e23e029b7ffffffffffffeb772b1a2ca <|
  consChunk 288 0x7fffffffffffffab828a44fd800000000000004238b353837fffffffffffff25d34c0c03 <|
  consChunk 288 0x800000000000003e8c7d0b0a7ffffffffffffff35c6169fb800000000000009be59c8a87 <|
  consChunk 288 0x80000000000000045b0f2b907fffffffffffffcf7a3b534c800000000000006539c06278 <|
  consChunk 288 0x7fffffffffffffd4889a27b3800000000000004bc78ad4ba7ffffffffffffffe860bd0cc <|
  consChunk 288 0x8000000000000008b2b49c5a7ffffffffffffff794330ede7fffffffffffffdf1f8bc9bd <|
  consChunk 288 0x8000000000000000c01b78997ffffffffffffff91aaafddf7fffffffffffffc413c16ba9 <|
  consChunk 288 0x8000000000031d996649fca28000000000058b7265c748e5800000000000000c6361142d <|
  consChunk 288 0x800000000000b868dce99f43800000000000dd12bff86c028000000000013ec42533d041 <|
  consChunk 288 0x800000000000b4f7e7ebef18800000000000dfeddc9e726a800000000000a20a01f6460b <|
  consChunk 288 0x80000000000094645dfca3f0800000000000779e2da838c28000000000004e1454a05422 <|
  consChunk 288 0x80000000000002239f5dc3f1800000000000b15780cc9fd98000000000002eda08851510 <|
  consChunk 288 0x800000000000265a3ab24d798000000000000c248f347959800000000000bb4ef5f07af1 <|
  consChunk 288 0x800000000000899cf8b96e7080000000000004efd7dde20e800000000000638019d852a8 <|
  consChunk 288 0x8000000000000b379fe413628000000000003fec601bc2b9800000000000143e11dfb108 <|
  consChunk 288 0x800000000000008f75a9d2cb8000000000002e0d905f2387800000000000337a90f6bc38 <|
  0x8000000000005137dd05d5ad800000000000492a765916f780000000000000019258b108

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1108` pass. -/
theorem node1108_first : firstCheck 1108 node1108 = true := by
  cega

/-- The fields `13` to `24` of the node `1108` pass. -/
theorem node1108_second : fieldsCheck 13 12 1108 node1108 = true := by
  cega

/-- The stored value of the node `1109`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1109 : ℕ :=
  consChunk 288 0x8000000000000139a9bd15ee80000000000004db38f1e66e7ffffffffffffabd31614fc5 <|
  consChunk 288 0x80000000000000982fc173647ffffffffffffebb9b9f94477ffffffffffffebf9ad0528d <|
  consChunk 288 0x7fffffffffffffad92aacc0e8000000000000040a57f9e0f7fffffffffffff2b93ccfc8f <|
  consChunk 288 0x800000000000003d1f39e2557ffffffffffffff3ad92994d8000000000000097d5e4deb8 <|
  consChunk 288 0x80000000000000043e0dc9867fffffffffffffd0af2a7fb08000000000000062857680ab <|
  consChunk 288 0x7fffffffffffffd5bfaa02098000000000000049ec505e017ffffffffffffffe6c86c483 <|
  consChunk 288 0x8000000000000008945507ad7ffffffffffffff7c81016d77fffffffffffffdff6e51d89 <|
  consChunk 288 0x8000000000000000c390c23f7ffffffffffffff9301bbecc7fffffffffffffc59291189f <|
  consChunk 288 0x80000000000302a69a3e76478000000000055bdce3f62d5f800000000000000c157eb3b0 <|
  consChunk 288 0x800000000000b21c92eff04d800000000000d585a7dd4fe380000000000133b1b366f80d <|
  consChunk 288 0x800000000000af15fb6c2c1f800000000000d8b545333d328000000000009cb7e8150db4 <|
  consChunk 288 0x80000000000090793b9db8318000000000007409e0a4ee158000000000004ba166d674bb <|
  consChunk 288 0x8000000000000213a7eaac82800000000000ab942724774a8000000000002cc4eb45e8a5 <|
  consChunk 288 0x800000000000259d4bc88f0a8000000000000b8a09b6eb02800000000000b66f6ea297d6 <|
  consChunk 288 0x80000000000086006117808980000000000004cc6e1e653c800000000000600c3e99c391 <|
  consChunk 288 0x8000000000000a8c7772c4758000000000003e59122fcd5280000000000013d9b1349323 <|
  consChunk 288 0x800000000000008bc97cdd268000000000002c3c4ec08837800000000000323345c5632a <|
  0x800000000000508121797788800000000000480fc4bb3e7280000000000000019289a16e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1109` pass. -/
theorem node1109_first : firstCheck 1109 node1109 = true := by
  cega

/-- The fields `13` to `24` of the node `1109` pass. -/
theorem node1109_second : fieldsCheck 13 12 1109 node1109 = true := by
  cega

/-- The stored value of the node `1110`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1110 : ℕ :=
  consChunk 288 0x80000000000001316435792580000000000004bbf83019bc7ffffffffffffae0037d7012 <|
  consChunk 288 0x80000000000000947fc0a6f77ffffffffffffec411e087407ffffffffffffec783073494 <|
  consChunk 288 0x7fffffffffffffaf90e82051800000000000003f1f655dc17fffffffffffff31285ff616 <|
  consChunk 288 0x800000000000003bbaf5f9a97ffffffffffffff3f8b4ebee8000000000000093e49be333 <|
  consChunk 288 0x80000000000000041e8911887fffffffffffffd1dba3e346800000000000005fe56af907 <|
  consChunk 288 0x7fffffffffffffd6ed80a6f280000000000000481d6dd4c77ffffffffffffffe54d758d5 <|
  consChunk 288 0x8000000000000008757684777ffffffffffffff7fd1f9c9d7fffffffffffffe0c82efa1d <|
  consChunk 288 0x8000000000000000c516dc517ffffffffffffff9460f47647fffffffffffffc707aaf0bd <|
  consChunk 288 0x800000000002e88db838a9c28000000000052d86ea1d73cc800000000000000bc8ea5808 <|
  consChunk 288 0x800000000000abfaf7667495800000000000ce3c077f30fc80000000000128ecf1e3391f <|
  consChunk 288 0x800000000000a960aabff7a5800000000000d1aa8200e252800000000000979342e56e4a <|
  consChunk 288 0x8000000000008ca1d7dce0308000000000007086f68aa535800000000000494224df6c3b <|
  consChunk 288 0x80000000000002042ac1837f800000000000a5f77302d9198000000000002ac4cf97f460 <|
  consChunk 288 0x80000000000024df6628b28c8000000000000af6eb3e1c55800000000000b1a7642e8772 <|
  consChunk 288 0x80000000000082745176676b80000000000004a9b42cdabb8000000000005cb1a6905599 <|
  consChunk 288 0x80000000000009eb01d0db158000000000003cca4972f0508000000000001375cc4ddd68 <|
  consChunk 288 0x80000000000000883905ea248000000000002a7d21e5605680000000000030f04c6c660b <|
  0x8000000000004fca8e7a2ae780000000000046fa158b1c5b800000000000000192bd44c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1110` pass. -/
theorem node1110_first : firstCheck 1110 node1110 = true := by
  cega

/-- The fields `13` to `24` of the node `1110` pass. -/
theorem node1110_second : fieldsCheck 13 12 1110 node1110 = true := by
  cega

/-- The stored value of the node `1111`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1111 : ℕ :=
  consChunk 288 0x80000000000001295d399703800000000000049da4fb59b57ffffffffffffb01d23c071c <|
  consChunk 288 0x8000000000000090ece9645e7ffffffffffffecc483594917ffffffffffffecf2e7885ca <|
  consChunk 288 0x7fffffffffffffb17eab7d19800000000000003da5a5fa327fffffffffffff36933d1b11 <|
  consChunk 288 0x800000000000003a5f1b37cc7ffffffffffffff43ea1e08a800000000000009010284ef2 <|
  consChunk 288 0x8000000000000003fd1247b47fffffffffffffd2ffe76b60800000000000005d588c9714 <|
  consChunk 288 0x7fffffffffffffd812b0f9b180000000000000465a4fae977ffffffffffffffe3f16d820 <|
  consChunk 288 0x8000000000000008560121157ffffffffffffff8330227a87fffffffffffffe193964e40 <|
  consChunk 288 0x8000000000000000c4dd70007ffffffffffffff95c504a4e7fffffffffffffc87378dfe9 <|
  consChunk 288 0x800000000002cf3bd505af988000000000050074a0e1e179800000000000000b7dbbc88a <|
  consChunk 288 0x800000000000a606f0e24a9d800000000000c72e4c2c41e68000000000011e79f4823cfa <|
  consChunk 288 0x800000000000a3d5b9f9d471800000000000cad031e4e1298000000000009296fae5adec <|
  consChunk 288 0x80000000000088dbf344e3648000000000006d17934e3db780000000000046f3fc84c726 <|
  consChunk 288 0x80000000000001f5225806c8800000000000a08215fb4a1b80000000000028d926a5b0ca <|
  consChunk 288 0x80000000000024212646c44b8000000000000a6ae4620682800000000000acf50ee54fa8 <|
  consChunk 288 0x8000000000007ef7e2f060be8000000000000487a5c0c0ac800000000000597042461efd <|
  consChunk 288 0x8000000000000952b447d2378000000000003b407c32d6e68000000000001312930cf496 <|
  consChunk 288 0x8000000000000084c356baaf80000000000028cf257afd6e8000000000002fb19b83bd48 <|
  0x8000000000004f147f933a8480000000000045e958c8d718800000000000000192f35688

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1111` pass. -/
theorem node1111_first : firstCheck 1111 node1111 = true := by
  cega

/-- The fields `13` to `24` of the node `1111` pass. -/
theorem node1111_second : fieldsCheck 13 12 1111 node1111 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

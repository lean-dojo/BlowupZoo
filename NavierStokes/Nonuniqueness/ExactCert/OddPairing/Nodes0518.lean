/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0506
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4144` to `4151` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4144` to `4151`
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

* `node4144` to `node4151`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4144_first`, `_second` to `node4151_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4144`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4144 : ℕ :=
  consChunk 288 0x7ffffffffffffccf8e75e25e7ffffffffffffc7ca78f9b6b8000000000000373cd281c8f <|
  consChunk 288 0x7ffffffffffffe3c745be318800000000000021ed25e996480000000000002924a37e8f0 <|
  consChunk 288 0x8000000000000115c2ab8f697fffffffffffff8c0804cdff800000000000015ab9b8389f <|
  consChunk 288 0x7fffffffffffffaeefe74eef8000000000000092eabeac687fffffffffffff2f7b7a6566 <|
  consChunk 288 0x800000000000005ec5d303088000000000000041371a310f7fffffffffffff957bf91f8b <|
  consChunk 288 0x800000000000001e351a04ec7fffffffffffffa7b2073d757fffffffffffffef6d4847ff <|
  consChunk 288 0x80000000000000144e3b41247fffffffffffffc86fa4809f8000000000000040fb7fd7bc <|
  consChunk 288 0x8000000000000031c9357037800000000000000daf30b8e280000000000000405410f613 <|
  consChunk 288 0x800000048dedcb2409aac4c6800000045f2f6e6a9d1e52c47ffffffffffffff62f2c6283 <|
  consChunk 288 0x80000001bd2a65c4f41f825b8000000281e8948f52aeef5380000003cb4fe5815f7b6bdf <|
  consChunk 288 0x8000000015b31448dcd3085280000000bf84413e730c56f0800000013b650ab7c2f36768 <|
  consChunk 288 0x80000000265ef5b70d6e350c800000004ac69d67b3c80fa1800000007f59d01cb575badf <|
  consChunk 288 0x8000000005e42442a1b6faac80000000151ff21a6d571a57800000000c4375f4c31c53ea <|
  consChunk 288 0x800000000cb8831dd47689aa800000000098de3044a361cc80000000106664d11f86a665 <|
  consChunk 288 0x8000000005edcd0a5ed6423f80000000066a171b1095b4338000000002a2ee66f8ef6b2d <|
  consChunk 288 0x8000000000a741d353b069098000000006fc76903e1aa0ba8000000000e3152280d9c112 <|
  consChunk 288 0x80000000000000000fec37e4800000000074c65b750dc17b8000000004322efe5c48fea2 <|
  0x8000000000051c3e589a94f38000000000051bc415eaf5308000000000000000014e150a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4144` pass. -/
theorem node4144_first : firstCheck 4144 node4144 = true := by
  cega

/-- The fields `13` to `24` of the node `4144` pass. -/
theorem node4144_second : fieldsCheck 13 12 4144 node4144 = true := by
  cega

/-- The stored value of the node `4145`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4145 : ℕ :=
  consChunk 288 0x7ffffffffffffccacd01418a7ffffffffffffc76fbe4566780000000000003799946394d <|
  consChunk 288 0x7ffffffffffffe3adec3c9fa800000000000022133508b0f8000000000000295af7dca21 <|
  consChunk 288 0x8000000000000116281ae7f47fffffffffffff8bc9893557800000000000015b97b4c17e <|
  consChunk 288 0x7fffffffffffffaf09b69fcf8000000000000092e270900e7fffffffffffff2f67e1f75a <|
  consChunk 288 0x800000000000005ed3d39bdd8000000000000041d52aca347fffffffffffff958e0e46a7 <|
  consChunk 288 0x800000000000001e108bd0e67fffffffffffffa75e1ddd617fffffffffffffef089ac26b <|
  consChunk 288 0x800000000000001475b19f5e7fffffffffffffc85074cac680000000000000415a60acb8 <|
  consChunk 288 0x8000000000000031f6350ce7800000000000000db9e0bf338000000000000040937c23a4 <|
  consChunk 288 0x8000000498dada96d1dc4381800000046a10a6e900fc95267ffffffffffffff63594a567 <|
  consChunk 288 0x80000001c0280a16cecb9e4e8000000286e873b05f6ded8c80000003d3c5ba8c9ce0bd34 <|
  consChunk 288 0x8000000015c6e105bf34bbb180000000c04e5a40939a5a2d800000013d221da986b8d09e <|
  consChunk 288 0x80000000265f595670fc5e0a800000004adb2dd880495b62800000007faec3dd545408ab <|
  consChunk 288 0x8000000005faf078a28b2ebd80000000151a48bfe3dac887800000000c3f7070b607f3c9 <|
  consChunk 288 0x800000000cc812df10ac242c80000000009d110de9221d94800000001066d7f61818c9b4 <|
  consChunk 288 0x8000000005ee7861b97443e180000000067b126eb84e82ad80000000029ec8c5322c5d78 <|
  consChunk 288 0x8000000000a9475f7225074a80000000070403387905717b8000000000e6e1dfc7bc1039 <|
  consChunk 288 0x8000000000000000101a4a6f80000000007593e4be14af3b80000000043632cb52b1ea56 <|
  0x8000000000052464318da79080000000000523e9a76964d580000000000000000150d05f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4145` pass. -/
theorem node4145_first : firstCheck 4145 node4145 = true := by
  cega

/-- The fields `13` to `24` of the node `4145` pass. -/
theorem node4145_second : fieldsCheck 13 12 4145 node4145 = true := by
  cega

/-- The stored value of the node `4146`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4146 : ℕ :=
  consChunk 288 0x7ffffffffffffcc62e527fc37ffffffffffffc7173f4b66d800000000000037f43adff06 <|
  consChunk 288 0x7ffffffffffffe396157ec8f8000000000000223791856548000000000000298f64faeec <|
  consChunk 288 0x80000000000001167d7e242e7fffffffffffff8b91b2e1aa800000000000015c6218cf86 <|
  consChunk 288 0x7fffffffffffffaf2790cbf28000000000000092d27fc9a47fffffffffffff2f601ed6a2 <|
  consChunk 288 0x800000000000005edea84aa2800000000000004270d696f37fffffffffffff95a493aab6 <|
  consChunk 288 0x800000000000001dec6c955a7fffffffffffffa70d6193897fffffffffffffeea57fc434 <|
  consChunk 288 0x80000000000000149a42e2607fffffffffffffc8320367d68000000000000041b55ca672 <|
  consChunk 288 0x800000000000003220845c45800000000000000dc1e36b278000000000000040d059fa1f <|
  consChunk 288 0x80000004a3ba984e0171a5848000000474e79dc1c68722387ffffffffffffff63e0a6d4e <|
  consChunk 288 0x80000001c31a3b360216419a800000028bdb1bbf0e44bcf780000003dc2c8a617c61acde <|
  consChunk 288 0x8000000015d9ea6f2cde988b80000000c111ec3069f2823a800000013ed59f5fdd0808ab <|
  consChunk 288 0x80000000265e958617599644800000004aed26cdff1a80c2800000007fff2a12c883a610 <|
  consChunk 288 0x800000000611c2b559b1d2dd8000000015143318668d45c2800000000c3b171cd4310959 <|
  consChunk 288 0x800000000cd77919aa3be73e8000000000a1501746d46fe580000000106715e42b38d8ae <|
  consChunk 288 0x8000000005ef2a3697940f2e80000000068bdcbc6d9dc70880000000029ab3923ec448ff <|
  consChunk 288 0x8000000000ab33e34e84ec3a80000000070b70633f9c0c548000000000ea9960e88e2cd1 <|
  consChunk 288 0x80000000000000001048502c8000000000764986a642b6c180000000043a132ce78bb73d <|
  0x8000000000052c81b90db4368000000000052c06ea4fc36e800000000000000001538b56

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4146` pass. -/
theorem node4146_first : firstCheck 4146 node4146 = true := by
  cega

/-- The fields `13` to `24` of the node `4146` pass. -/
theorem node4146_second : fieldsCheck 13 12 4146 node4146 = true := by
  cega

/-- The stored value of the node `4147`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4147 : ℕ :=
  consChunk 288 0x7ffffffffffffcc1b2eea96d7ffffffffffffc6c1055793e8000000000000384cbcce434 <|
  consChunk 288 0x7ffffffffffffe37fc4e49918000000000000225a3688f55800000000000029c1e46d570 <|
  consChunk 288 0x8000000000000116c2ccfd277fffffffffffff8b60897a77800000000000015d18c76ff4 <|
  consChunk 288 0x7fffffffffffffaf4969541b8000000000000092bafa80e77fffffffffffff2f642957ea <|
  consChunk 288 0x800000000000005ee65bc22080000000000000430a0a10767fffffffffffff95bf78179d <|
  consChunk 288 0x800000000000001dc8c85e3a7fffffffffffffa6bfd8e71a7fffffffffffffee440afed8 <|
  consChunk 288 0x8000000000000014bbe98e027fffffffffffffc81453f32e80000000000000420c63d54d <|
  consChunk 288 0x8000000000000032481349b2800000000000000dc73cc2ad80000000000000410a9ab138 <|
  consChunk 288 0x80000004ae8cb039c62dfda6800000047fb404305e67fcee7ffffffffffffff648839064 <|
  consChunk 288 0x80000001c600e1a2d26b26048000000290c0616d3ddb9bf580000003e4840e75a3e3fd89 <|
  consChunk 288 0x8000000015ec315c13a2ea0280000000c1cefa9385541ec680000001407f87da5ba43b0c <|
  consChunk 288 0x80000000265cb2c6717bcd41800000004afc93f84252d42980000000804b0d13dde02dd6 <|
  consChunk 288 0x8000000006289967e439989380000000150db768acb05eed800000000c366d63ef94f470 <|
  consChunk 288 0x800000000ce6b714618da2328000000000a59a50edea5857800000001067230d660a971b <|
  consChunk 288 0x8000000005efe37ea2a895c280000000069c745ffb55c9f4800000000296af7438c0c12d <|
  consChunk 288 0x8000000000ad060a2293a7a8800000000712be1c167fbb858000000000ee3a2c8311fb47 <|
  consChunk 288 0x8000000000000000107647b6800000000076e66fedc0897e80000000043dd01d18741c69 <|
  0x800000000005349695153f8a800000000005341b849878548000000000000000015645e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4147` pass. -/
theorem node4147_first : firstCheck 4147 node4147 = true := by
  cega

/-- The fields `13` to `24` of the node `4147` pass. -/
theorem node4147_second : fieldsCheck 13 12 4147 node4147 = true := by
  cega

/-- The stored value of the node `4148`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4148 : ℕ :=
  consChunk 288 0x7ffffffffffffcbd5b2ca8037ffffffffffffc66d16b1b3d800000000000038a313ec01a <|
  consChunk 288 0x7ffffffffffffe36afbcb87f8000000000000227b21742fb800000000000029f2724461b <|
  consChunk 288 0x8000000000000116f81775db7fffffffffffff8b360b2b27800000000000015dbbbeeb2b <|
  consChunk 288 0x7fffffffffffffaf6f2a59ea80000000000000929bfe62927fffffffffffff2f73e57be0 <|
  consChunk 288 0x800000000000005eeb03290a8000000000000043a0b3c40f7fffffffffffff95de9df541 <|
  consChunk 288 0x800000000000001da5b11b8e7fffffffffffffa6758334d27fffffffffffffede45287fd <|
  consChunk 288 0x8000000000000014da9f1fa67fffffffffffffc7f763920280000000000000425f6914a1 <|
  consChunk 288 0x80000000000000326cd5c4f7800000000000000dc9ef929680000000000000414233d58b <|
  consChunk 288 0x80000004b95071f0bff07e15800000048a753696bdbcc4347ffffffffffffff654f6dffd <|
  consChunk 288 0x80000001c8dbb72c51e8fbb2800000029597dd039737917b80000003eccbad63ed92a970 <|
  consChunk 288 0x8000000015fdb39160da770880000000c2856f373f0c86da80000001421fa9e35267d95d <|
  consChunk 288 0x800000002659b2558fc92e13800000004b0973f586a01fdf80000000809263a0d0ec98ec <|
  consChunk 288 0x80000000063f72cdc1674b91800000001506d7b8a500cf0c800000000c31742a892d7059 <|
  consChunk 288 0x800000000cf5cc590bd558598000000000a9eeffd02acea280000000106700e32285b1a8 <|
  consChunk 288 0x8000000005f0a45eeb7ee41a8000000006acd78056cc91ba800000000292bcc20af14688 <|
  consChunk 288 0x8000000000aebd2620dcccd8800000000719eb8d5fe112328000000000f1c359ddb022dd <|
  consChunk 288 0x800000000000000010a42fa78000000000776a55b36fe0228000000004416923491dcd07 <|
  0x8000000000053ca1ef0434b68000000000053c269fa3240c800000000000000001590013

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4148` pass. -/
theorem node4148_first : firstCheck 4148 node4148 = true := by
  cega

/-- The fields `13` to `24` of the node `4148` pass. -/
theorem node4148_second : fieldsCheck 13 12 4148 node4148 = true := by
  cega

/-- The stored value of the node `4149`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4149 : ℕ :=
  consChunk 288 0x7ffffffffffffcb927361d107ffffffffffffc61b76adafc800000000000038f73ccb9b7 <|
  consChunk 288 0x7ffffffffffffe357b9927598000000000000229a51d905480000000000002a210d03b9b <|
  consChunk 288 0x80000000000001171d85dc7d7fffffffffffff8b122ca960800000000000015e4b18ab5e <|
  consChunk 288 0x7fffffffffffffaf98b48831800000000000009275b8ba7d7fffffffffffff2f8f22dbaf <|
  consChunk 288 0x800000000000005eecbe2e9e800000000000004434c40efa7fffffffffffff9601db286a <|
  consChunk 288 0x800000000000001d833ed9aa7fffffffffffffa62e58ca8e7fffffffffffffed866f1a6d <|
  consChunk 288 0x8000000000000014f65bc17b7fffffffffffffc7db28dee18000000000000042ae61c318 <|
  consChunk 288 0x80000000000000328ec39cbf800000000000000dc9fd248e800000000000004177202d07 <|
  consChunk 288 0x80000004c404e7f9df438b6480000004952a51d86f65b4b87ffffffffffffff6635c6ad8 <|
  consChunk 288 0x80000001cbaa530c73e1cc55800000029a60f9df86d21a2080000003f5028ff534978375 <|
  consChunk 288 0x80000000160e6c950a6b8b6580000000c335210da07198fc8000000143b5bcd69e2fe427 <|
  consChunk 288 0x8000000026559047fe8625e2800000004b13bbfa1296d20e8000000080d51638feea5302 <|
  consChunk 288 0x8000000006564cf496c9c7bb8000000014ff931fb0d826af800000000c2c2a8f651ca4e3 <|
  consChunk 288 0x800000000d04b729d214dee68000000000ae4da1885601ff800000001066aec4b44c13eb <|
  consChunk 288 0x8000000005f16c77f67d2d2e8000000006bd04138bb6af4d80000000028edbb78bc773a1 <|
  consChunk 288 0x8000000000b059102eeb71a7800000000720f738ffed7f838000000000f53474a7096ccf <|
  consChunk 288 0x800000000000000010d2069a800000000077d558750c5347800000000444dd6d8eb41eeb <|
  0x80000000000544a2a1dfe3b980000000000544271674aa8a8000000000000000015bb9cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4149` pass. -/
theorem node4149_first : firstCheck 4149 node4149 = true := by
  cega

/-- The fields `13` to `24` of the node `4149` pass. -/
theorem node4149_second : fieldsCheck 13 12 4149 node4149 = true := by
  cega

/-- The stored value of the node `4150`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4150 : ℕ :=
  consChunk 288 0x7ffffffffffffcb51711b8477ffffffffffffc5cc265aaa680000000000003949362ab0d <|
  consChunk 288 0x7ffffffffffffe345fc06fad800000000000022b7c8ffcac80000000000002a4db51606b <|
  consChunk 288 0x80000000000001173353c27c7fffffffffffff8af4db2f5c800000000000015ec7038a3a <|
  consChunk 288 0x7fffffffffffffafc5e10c058000000000000092486333a77fffffffffffff2fb5a0de4e <|
  consChunk 288 0x800000000000005eebb4af5e8000000000000044c62c7f3a7fffffffffffff9628fbc030 <|
  consChunk 288 0x800000000000001d618e649e7fffffffffffffa5ea4ca43e7fffffffffffffed2a7b9f8f <|
  consChunk 288 0x80000000000000150f1689817fffffffffffffc7bf95850a8000000000000042f94509bd <|
  consChunk 288 0x8000000000000032add77bf4800000000000000dc76591748000000000000041a95e59ee <|
  consChunk 288 0x80000004cea8fed0ca947852800000049fd257289eaacf007ffffffffffffff673ad3f90 <|
  consChunk 288 0x80000001ce6c3defeca4cac7800000029f1b1036eaa5b56780000003fd27c443ea6d3464 <|
  consChunk 288 0x80000000161e5703abe0d0dc80000000c3dddf5618869c858000000145416caff4f084bf <|
  consChunk 288 0x80000000265046bde8b6f091800000004b1b5d8c3a917e1980000000811307a657d7d417 <|
  consChunk 288 0x80000000066d25c63bc1231a8000000014f7e7aa11b9fcf2800000000c268f0b09e0fd7c <|
  consChunk 288 0x800000000d13753a89263a218000000000b2b5d43c76fb728000000010662b56aaa825b8 <|
  consChunk 288 0x8000000005f23b44b56129a28000000006ccf7eed9185e5e80000000028b0ca51e958f25 <|
  consChunk 288 0x8000000000b1d9ea54be5ac8800000000727df526aed361f8000000000f88d4628e1b6aa <|
  consChunk 288 0x800000000000000010ffcb2980000000007827d3d451ae6d8000000004482bfd20e76b92 <|
  0x8000000000054c977e68da598000000000054c1bb9cd1dcf8000000000000000015e730f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4150` pass. -/
theorem node4150_first : firstCheck 4150 node4150 = true := by
  cega

/-- The fields `13` to `24` of the node `4150` pass. -/
theorem node4150_second : fieldsCheck 13 12 4150 node4150 = true := by
  cega

/-- The stored value of the node `4151`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4151 : ℕ :=
  consChunk 288 0x7ffffffffffffcb12ab4dd167ffffffffffffc57f25ac2c380000000000003998ffd33aa <|
  consChunk 288 0x7ffffffffffffe335c025523800000000000022d38911dd980000000000002a786bdb869 <|
  consChunk 288 0x800000000000011739c6f6c37fffffffffffff8ade0000de800000000000015f2fb9b5ce <|
  consChunk 288 0x7fffffffffffffaff68536bd8000000000000092143de9847fffffffffffff2fe71657c0 <|
  consChunk 288 0x800000000000005ee81265d9800000000000004554defbf77fffffffffffff9653c6e363 <|
  consChunk 288 0x800000000000001d40be9df87fffffffffffffa5a94f6d9a7fffffffffffffecd094185a <|
  consChunk 288 0x800000000000001524c637c97fffffffffffffc7a499360a8000000000000043400ad98c <|
  consChunk 288 0x8000000000000032ca0d4252800000000000000dc2289e8f8000000000000041d8ee86cb <|
  consChunk 288 0x80000004d93bb332a59d378080000004aa6c568b4af58e687ffffffffffffff685e2bd41 <|
  consChunk 288 0x80000001d1210991132f8c3f80000002a3c5838c113c621d80000004053a675e8e2eef46 <|
  consChunk 288 0x80000000162d6e1e1493199880000000c47f7ea2cc44a0e78000000146c26ce2c867243e <|
  consChunk 288 0x800000002649d17e8df8d3ea800000004b204d1111340bef80000000814c1edf392417f6 <|
  consChunk 288 0x800000000683fb1c8bc7774c8000000014efd46b1992eeaa800000000c20a0ae295b758e <|
  consChunk 288 0x800000000d22048556d1d74e8000000000b72732f37efe3d80000000106575f5fa577717 <|
  consChunk 288 0x8000000005f310776e4073068000000006dcb0df99eb6490800000000287500fa1442ecc <|
  consChunk 288 0x8000000000b33fd2e76d43f980000000072ea2269c15c3218000000000fbcd9016fa257e <|
  consChunk 288 0x8000000000000000112d7bf080000000007862246025c10980000000044b53dc642af6be <|
  0x800000000005547f900eb64f8000000000055403951ba432800000000000000001612bd6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4151` pass. -/
theorem node4151_first : firstCheck 4151 node4151 = true := by
  cega

/-- The fields `13` to `24` of the node `4151` pass. -/
theorem node4151_second : fieldsCheck 13 12 4151 node4151 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0661
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5384` to `5391` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5384` to `5391`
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

* `node5384` to `node5391`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5384_first`, `_second` to `node5391_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5384`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5384 : ℕ :=
  consChunk 288 0x800000000000000249ae6ad18000000000000008c34c99837fffffffffffffeaa9a71b79 <|
  consChunk 288 0x800000000000000175561a8b7ffffffffffffffdbc7472d87ffffffffffffffd53c6710f <|
  consChunk 288 0x7fffffffffffffff2cc8121280000000000000010faed1627ffffffffffffffecb520126 <|
  consChunk 288 0x800000000000000070aab2117fffffffffffffff93f64a6e8000000000000000e5c0e8b3 <|
  consChunk 288 0x7fffffffffffffffa92046f47fffffffffffffffac17c7f480000000000000006f459fa5 <|
  consChunk 288 0x7fffffffffffffffe48df3c48000000000000000657b3bbf8000000000000000008adf08 <|
  consChunk 288 0x7ffffffffffffffff0bb643480000000000000003c33de0a7fffffffffffffffcfa96403 <|
  consChunk 288 0x7fffffffffffffffd56fa1317ffffffffffffffff466e0457fffffffffffffffbfabc960 <|
  consChunk 288 0x800000000004c5073611fe718000000000c2f580154010a67ffffffffffffffffcb99bd9 <|
  consChunk 288 0x80000000000004a27f775ba18000000000002006603805018000000000002afb0d0fbc16 <|
  consChunk 288 0x8000000000000f90dc26cc47800000000000009c8cb7c45a80000000000005c0a48e42f3 <|
  consChunk 288 0x80000000000000c1f6b0fd05800000000000003e1df9212580000000000003168e91bd9a <|
  consChunk 288 0x80000000000000095fcaa4c68000000000000005a9fa9d318000000000000003d45fe765 <|
  consChunk 288 0x80000000000000039063e2a880000000000000020f817e908000000000000022908291d2 <|
  consChunk 288 0x800000000000000402c86b848000000000000019299725c880000000000000009ad47f17 <|
  consChunk 288 0x8000000000000003cbe8393d8000000000000001ea0136f7800000000000000a9c2e2ab7 <|
  consChunk 288 0x8000000000000001184ce5ae8000000000000002259bd832800000000000000b1ae01a74 <|
  0x8000000000009d5750bf8e4680000000000034d6e1fe0c51800000000000000028cc5925

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5384` pass. -/
theorem node5384_first : firstCheck 5384 node5384 = true := by
  cega

/-- The fields `13` to `24` of the node `5384` pass. -/
theorem node5384_second : fieldsCheck 13 12 5384 node5384 = true := by
  cega

/-- The stored value of the node `5385`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5385 : ℕ :=
  consChunk 288 0x8000000000000002414bf8448000000000000008a0677e1a7fffffffffffffeaf35d1eca <|
  consChunk 288 0x80000000000000016fbba4517ffffffffffffffdc4feb70d7ffffffffffffffd5e24ee7a <|
  consChunk 288 0x7fffffffffffffff2ff5255780000000000000010bc5ef117ffffffffffffffecfeb046a <|
  consChunk 288 0x80000000000000006efdf0527fffffffffffffff9592edca8000000000000000e25d1f90 <|
  consChunk 288 0x7fffffffffffffffaa6a0cac7fffffffffffffffad59f84d80000000000000006da2016b <|
  consChunk 288 0x7fffffffffffffffe4f39eed800000000000000063f8cb728000000000000000008924a8 <|
  consChunk 288 0x7ffffffffffffffff0f4bc4380000000000000003b5074ce7fffffffffffffffd0646aa7 <|
  consChunk 288 0x7fffffffffffffffd612ba037ffffffffffffffff495ef9c7fffffffffffffffc0a04ddb <|
  consChunk 288 0x800000000004bbfede87a2738000000000c1bf20abe69e697ffffffffffffffffcc4493f <|
  consChunk 288 0x800000000000049f8e1291348000000000001fb39055bd3e8000000000002ad5a675f1a6 <|
  consChunk 288 0x8000000000000f7b98b7f0808000000000000099416222de80000000000005ade5aa3117 <|
  consChunk 288 0x80000000000000bf64f97916800000000000003de3e49ff7800000000000030d5c510940 <|
  consChunk 288 0x800000000000000930876b3780000000000000058420d88f8000000000000003c9799e83 <|
  consChunk 288 0x800000000000000373a0510680000000000000020d707ab28000000000000021ecc7dd78 <|
  consChunk 288 0x8000000000000003e3d3205e8000000000000018dd950e99800000000000000093bd121a <|
  consChunk 288 0x8000000000000003c5e017cb8000000000000001da7c7dc8800000000000000a8e6415e6 <|
  consChunk 288 0x800000000000000114120b12800000000000000222b6afa3800000000000000af29ae1eb <|
  0x8000000000009d0ea83a5b6c80000000000034a1675aef56800000000000000028a4d0f6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5385` pass. -/
theorem node5385_first : firstCheck 5385 node5385 = true := by
  cega

/-- The fields `13` to `24` of the node `5385` pass. -/
theorem node5385_second : fieldsCheck 13 12 5385 node5385 = true := by
  cega

/-- The stored value of the node `5386`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5386 : ℕ :=
  consChunk 288 0x8000000000000002387efc3580000000000000087d85df007fffffffffffffeb3c96d588 <|
  consChunk 288 0x800000000000000169ca087c7ffffffffffffffdcddb63757ffffffffffffffd68d64afb <|
  consChunk 288 0x7fffffffffffffff3370d4e6800000000000000107c97fba7ffffffffffffffed4d3181a <|
  consChunk 288 0x80000000000000006d2f48ce7fffffffffffffff976a74c68000000000000000deb62055 <|
  consChunk 288 0x7fffffffffffffffabde53047fffffffffffffffae94dc5380000000000000006bcd2a57 <|
  consChunk 288 0x7fffffffffffffffe57b9ea28000000000000000626245e08000000000000000009d2528 <|
  consChunk 288 0x7ffffffffffffffff11a00e180000000000000003a5004317fffffffffffffffd11a8b43 <|
  consChunk 288 0x7fffffffffffffffd6bb7ad57ffffffffffffffff4b0e3fa7fffffffffffffffc1a2b84d <|
  consChunk 288 0x800000000004b31bf45d911d8000000000c08a6a07220c817ffffffffffffffffcdec7a3 <|
  consChunk 288 0x800000000000049c2aa009838000000000001f64838e1df58000000000002aae1d8769b5 <|
  consChunk 288 0x8000000000000f660bb7570680000000000000965dbaf79d800000000000059c81061497 <|
  consChunk 288 0x80000000000000bd16f0a7a5800000000000003d9f1216138000000000000304e99c6b75 <|
  consChunk 288 0x800000000000000901d29194800000000000000562f16c4a8000000000000003be201484 <|
  consChunk 288 0x80000000000000035aff317580000000000000020b95fd2d80000000000000215ebd817b <|
  consChunk 288 0x8000000000000003c9e5afc5800000000000001892467a9780000000000000008d434a21 <|
  consChunk 288 0x8000000000000003bd49de508000000000000001cd51383f800000000000000a829ccf9b <|
  consChunk 288 0x80000000000000010fe82ad580000000000000021e332f91800000000000000acd12398f <|
  0x8000000000009cc66189464e800000000000346c503c36878000000000000000287d5cd0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5386` pass. -/
theorem node5386_first : firstCheck 5386 node5386 = true := by
  cega

/-- The fields `13` to `24` of the node `5386` pass. -/
theorem node5386_second : fieldsCheck 13 12 5386 node5386 = true := by
  cega

/-- The stored value of the node `5387`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5387 : ℕ :=
  consChunk 288 0x80000000000000022f65f83a80000000000000085ac447807fffffffffffffeb853a7994 <|
  consChunk 288 0x8000000000000001639978767ffffffffffffffdd6f111677ffffffffffffffd73bf8cde <|
  consChunk 288 0x7fffffffffffffff3726aa67800000000000000103c0e0a87ffffffffffffffed9f4bd29 <|
  consChunk 288 0x80000000000000006b47e35a7fffffffffffffff996e2f008000000000000000daddb6d2 <|
  consChunk 288 0x7fffffffffffffffad726fdb7fffffffffffffffafc91b97800000000000000069d37248 <|
  consChunk 288 0x7fffffffffffffffe61dd9a4800000000000000060bd6c24800000000000000000c1d397 <|
  consChunk 288 0x7ffffffffffffffff12fac6b80000000000000003939c51f7fffffffffffffffd1cc52fb <|
  consChunk 288 0x7fffffffffffffffd7682d697ffffffffffffffff4bc2fbe7fffffffffffffffc2af2522 <|
  consChunk 288 0x800000000004aa5c489c5c238000000000bf575fe1e96b657ffffffffffffffffd057276 <|
  consChunk 288 0x800000000000049882bfa0a68000000000001f190fcff3ab8000000000002a84ec6a2890 <|
  consChunk 288 0x8000000000000f503ff2809a8000000000000093eb9a408e800000000000058c73ce87a9 <|
  consChunk 288 0x80000000000000bb0e2b8cb4800000000000003d5c83603d80000000000002fd35f064f1 <|
  consChunk 288 0x8000000000000008d3a6c15280000000000000054b57f1be8000000000000003b52d0775 <|
  consChunk 288 0x80000000000000034799be2980000000000000020a7b11958000000000000020e87fc71e <|
  consChunk 288 0x8000000000000003b66dd53d8000000000000018479365f48000000000000000893ccd71 <|
  consChunk 288 0x8000000000000003b2c153728000000000000001c303c78d800000000000000a791a70c2 <|
  consChunk 288 0x80000000000000010bcefbea800000000000000218849fee800000000000000aaa48dd6b <|
  0x8000000000009c7e4880a50d80000000000034377c8c108b8000000000000000285614bb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5387` pass. -/
theorem node5387_first : firstCheck 5387 node5387 = true := by
  cega

/-- The fields `13` to `24` of the node `5387` pass. -/
theorem node5387_second : fieldsCheck 13 12 5387 node5387 = true := by
  cega

/-- The stored value of the node `5388`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5388 : ℕ :=
  consChunk 288 0x8000000000000002263636de80000000000000083856ce297fffffffffffffebcd187b90 <|
  consChunk 288 0x80000000000000015d5436d57ffffffffffffffde0133f317ffffffffffffffd7eb1119b <|
  consChunk 288 0x7fffffffffffffff3af32cb48000000000000000ffb923397ffffffffffffffedf2a67e4 <|
  consChunk 288 0x800000000000000069578a3c7fffffffffffffff9b84b24d8000000000000000d6f2f809 <|
  consChunk 288 0x7fffffffffffffffaf13e5ab7fffffffffffffffb0f7b95d800000000000000067ca602b <|
  consChunk 288 0x7fffffffffffffffe6cc529f80000000000000005f144a90800000000000000000ee9ae2 <|
  consChunk 288 0x7ffffffffffffffff13d595d8000000000000000381a4def7fffffffffffffffd27a9d14 <|
  consChunk 288 0x7fffffffffffffffd815bba07ffffffffffffffff4bf6e827fffffffffffffffc3bec62f <|
  consChunk 288 0x800000000004a1ba505418398000000000be261977768e737ffffffffffffffffd32087d <|
  consChunk 288 0x8000000000000494c8cb7d9a8000000000001ed06f3024018000000000002a5ad327966b <|
  consChunk 288 0x8000000000000f3a5296b5968000000000000091daf9fe09800000000000057d78dde94d <|
  consChunk 288 0x80000000000000b93e29c776800000000000003d26b4c8f680000000000002f61b0029de <|
  consChunk 288 0x8000000000000008a5fe6b8c80000000000000053f9b2dec8000000000000003b094d43c <|
  consChunk 288 0x80000000000000033910113780000000000000020a8ebf018000000000000020870267bd <|
  consChunk 288 0x8000000000000003a94689908000000000000017fd5ecbcb800000000000000088e6ef50 <|
  consChunk 288 0x8000000000000003a75ea5d08000000000000001bb32488b800000000000000a71b481e0 <|
  consChunk 288 0x800000000000000107c6369a80000000000000021268deea800000000000000a899059b9 <|
  0x8000000000009c36461a80da8000000000003402de3147e08000000000000000282f02db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5388` pass. -/
theorem node5388_first : firstCheck 5388 node5388 = true := by
  cega

/-- The fields `13` to `24` of the node `5388` pass. -/
theorem node5388_second : fieldsCheck 13 12 5388 node5388 = true := by
  cega

/-- The stored value of the node `5389`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5389 : ℕ :=
  consChunk 288 0x80000000000000021d2fe3398000000000000008167cfe0f7fffffffffffffec13f6d74b <|
  consChunk 288 0x8000000000000001572d27197ffffffffffffffde90c496f7ffffffffffffffd8971423e <|
  consChunk 288 0x7fffffffffffffff3eabc5eb8000000000000000fbc21aa67ffffffffffffffee446e11b <|
  consChunk 288 0x80000000000000006771259f7fffffffffffffff9d8f80e08000000000000000d31b5416 <|
  consChunk 288 0x7fffffffffffffffb0ac801d7fffffffffffffffb221e004800000000000000065cbdfc8 <|
  consChunk 288 0x7fffffffffffffffe776424180000000000000005d72f9a28000000000000000011943c7 <|
  consChunk 288 0x7ffffffffffffffff14c148a80000000000000003700c5aa7fffffffffffffffd3266542 <|
  consChunk 288 0x7fffffffffffffffd8c060f47ffffffffffffffff4c3b6ee7fffffffffffffffc4c96800 <|
  consChunk 288 0x800000000004992e552626a38000000000bcf6bb6889a9407ffffffffffffffffd5d0e48 <|
  consChunk 288 0x800000000000049124201cb68000000000001e8967bb48d58000000000002a30aa219cf2 <|
  consChunk 288 0x8000000000000f246c070c2f800000000000009000f2856f800000000000056f13254ba9 <|
  consChunk 288 0x80000000000000b78c78acdd800000000000003cff6c9f5d80000000000002ef50b4de4f <|
  consChunk 288 0x800000000000000878e0dd9880000000000000053cd3add88000000000000003afe1f18a <|
  consChunk 288 0x80000000000000032d63104080000000000000020b9e17d380000000000000203152d944 <|
  consChunk 288 0x8000000000000003a0183f3b8000000000000017b39f20a480000000000000008ba0d175 <|
  consChunk 288 0x80000000000000039c1ec2b98000000000000001b4a564be800000000000000a6b87fd29 <|
  consChunk 288 0x800000000000000103cd947580000000000000020c8196ff800000000000000a69c80d3c <|
  0x8000000000009bee55e8855380000000000033ce723b8c078000000000000000280828bc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5389` pass. -/
theorem node5389_first : firstCheck 5389 node5389 = true := by
  cega

/-- The fields `13` to `24` of the node `5389` pass. -/
theorem node5389_second : fieldsCheck 13 12 5389 node5389 = true := by
  cega

/-- The stored value of the node `5390`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5390 : ℕ :=
  consChunk 288 0x8000000000000002148fefa68000000000000007f57371df7fffffffffffffec599e8103 <|
  consChunk 288 0x80000000000000015154a06f7ffffffffffffffdf1a93b237ffffffffffffffd93c94984 <|
  consChunk 288 0x7fffffffffffffff422817dc8000000000000000f7eadb787ffffffffffffffee91f32d3 <|
  consChunk 288 0x800000000000000065a696a17fffffffffffffff9f71b4e78000000000000000cf7a6028 <|
  consChunk 288 0x7fffffffffffffffb2272ffe7fffffffffffffffb348a49d800000000000000063f094cc <|
  consChunk 288 0x7fffffffffffffffe80bc11880000000000000005be4f56a800000000000000001382ead <|
  consChunk 288 0x7ffffffffffffffff1646507800000000000000035fb93007fffffffffffffffd3d09395 <|
  consChunk 288 0x7fffffffffffffffd9647f4e7ffffffffffffffff4d1a04d7fffffffffffffffc5c73f14 <|
  consChunk 288 0x80000000000490b02be7ced58000000000bbc96eec2f59997ffffffffffffffffd7f6fda <|
  consChunk 288 0x800000000000048dafcc84408000000000001e4299ca04f88000000000002a074248bb28 <|
  consChunk 288 0x8000000000000f0eb75ad0d4800000000000008e243fa7e98000000000000560ae17af6f <|
  consChunk 288 0x80000000000000b5d70adaa4800000000000003ce084c19a80000000000002e87efac539 <|
  consChunk 288 0x80000000000000084c74125880000000000000053bd84c3d8000000000000003b0793155 <|
  consChunk 288 0x800000000000000321c1cf6f80000000000000020cbebec4800000000000001fdad6380f <|
  consChunk 288 0x80000000000000039702171280000000000000176a7c52a780000000000000008ef6b7c8 <|
  consChunk 288 0x80000000000000039190429e8000000000000001addf6f27800000000000000a650be208 <|
  consChunk 288 0x8000000000000000ffe4d04b8000000000000002071e67d9800000000000000a49d194ce <|
  0x8000000000009ba676fc3058800000000000339a3838416e800000000000000027e18602

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5390` pass. -/
theorem node5390_first : firstCheck 5390 node5390 = true := by
  cega

/-- The fields `13` to `24` of the node `5390` pass. -/
theorem node5390_second : fieldsCheck 13 12 5390 node5390 = true := by
  cega

/-- The stored value of the node `5391`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5391 : ℕ :=
  consChunk 288 0x80000000000000020c82de208000000000000007d56644027fffffffffffffec9de7fe84 <|
  consChunk 288 0x80000000000000014bedf2fc7ffffffffffffffdf9c4e19e7ffffffffffffffd9d910680 <|
  consChunk 288 0x7fffffffffffffff454ab68b8000000000000000f43e70137ffffffffffffffeed93f6fb <|
  consChunk 288 0x80000000000000006404d90d7fffffffffffffffa1163da58000000000000000cc2a228f <|
  consChunk 288 0x7fffffffffffffffb374978f7fffffffffffffffb46ccfd78000000000000000624a87b5 <|
  consChunk 288 0x7fffffffffffffffe88134db80000000000000005a729fb9800000000000000001446555 <|
  consChunk 288 0x7ffffffffffffffff18c777a800000000000000035153fd37fffffffffffffffd479cd4a <|
  consChunk 288 0x7fffffffffffffffd9ff68c67ffffffffffffffff4ef6a347fffffffffffffffc6b29886 <|
  consChunk 288 0x8000000000048839033b99a38000000000ba9e582bd7fa897ffffffffffffffffd940682 <|
  consChunk 288 0x800000000000048a8230c0f88000000000001dfadb95e91880000000000029df4dd8218a <|
  consChunk 288 0x8000000000000ef95a181b4b800000000000008c121493748000000000000551c8e71619 <|
  consChunk 288 0x80000000000000b3fef3028d800000000000003cc2995e4f80000000000002e157d856ce <|
  consChunk 288 0x800000000000000820fe5b5180000000000000053535c3738000000000000003af779a7e <|
  consChunk 288 0x800000000000000313d298aa80000000000000020ccb0bb1800000000000001f77cdadc5 <|
  consChunk 288 0x80000000000000038a49d01680000000000000172254d2b280000000000000009010d307 <|
  consChunk 288 0x800000000000000387ed73838000000000000001a5cdebc8800000000000000a5c9d8dc8 <|
  consChunk 288 0x8000000000000000fc0ba62480000000000000020252c6fc800000000000000a28f5a04c <|
  0x8000000000009b5eb977da84800000000000336638d58c4b800000000000000027bb133e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5391` pass. -/
theorem node5391_first : firstCheck 5391 node5391 = true := by
  cega

/-- The fields `13` to `24` of the node `5391` pass. -/
theorem node5391_second : fieldsCheck 13 12 5391 node5391 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

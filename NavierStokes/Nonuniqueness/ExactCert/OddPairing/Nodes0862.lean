/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0850
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6896` to `6903` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6896` to `6903`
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

* `node6896` to `node6903`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6896_first`, `_second` to `node6903_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6896`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6896 : ℕ :=
  consChunk 288 0x7ffffffffffffd94bf1deb067ffffffffffff9d0b6ff62a780000000000000fbbeb99432 <|
  consChunk 288 0x7ffffffffffffe2a1e8ef120800000000000015bdbbe6cfe80000000000002daf8615b9a <|
  consChunk 288 0x80000000000000ff644cecc67fffffffffffff153de3f5fc80000000000000b314b4780a <|
  consChunk 288 0x7fffffffffffff6cc49d01dd800000000000007b2341227c7fffffffffffff687602d8cf <|
  consChunk 288 0x800000000000006d30a9cb7680000000000000541e89d2ee7fffffffffffffd86b43a371 <|
  consChunk 288 0x7ffffffffffffff932b98d527fffffffffffffad7622c9dc800000000000001ca3e70206 <|
  consChunk 288 0x7ffffffffffffffe487b02df7fffffffffffffbb1d6113c68000000000000034838d9c27 <|
  consChunk 288 0x800000000000002da195dbed800000000000001c82350ac0800000000000002f2e134248 <|
  consChunk 288 0x800000000b8aeba1b924b7dc8000000001c1305703d9b8ae8000000000000010cdcd2c61 <|
  consChunk 288 0x80000000012b4842be26622e80000000021274439a830d9e8000000003391b3755685380 <|
  consChunk 288 0x80000000001a2b8fe1b040ed80000000006d3ef74631a0b28000000000d345a63108199b <|
  consChunk 288 0x800000000019b378531f38ca80000000002ba2015d14699480000000004bd4bf4014f5c9 <|
  consChunk 288 0x800000000006f716ab47cab180000000001139e771b99d29800000000008123421604d16 <|
  consChunk 288 0x800000000008ee95f6ed5f368000000000013ba5954f028d80000000000a4e3f3e2be2ae <|
  consChunk 288 0x8000000000035904c4ecc08b800000000003a7ce665ac81a800000000002e5dfa6fe46a6 <|
  consChunk 288 0x80000000000096a83b3018b78000000000051c146c411d46800000000000a0d12b830e52 <|
  consChunk 288 0x8000000000000047f7fa87d5800000000000c2118df1ae4f800000000001d95a98b1178c <|
  0x8000000000017887b86539828000000000010a6a85c87a3980000000000000004e62f4e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6896` pass. -/
theorem node6896_first : firstCheck 6896 node6896 = true := by
  cega

/-- The fields `13` to `24` of the node `6896` pass. -/
theorem node6896_second : fieldsCheck 13 12 6896 node6896 = true := by
  cega

/-- The stored value of the node `6897`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6897 : ℕ :=
  consChunk 288 0x7ffffffffffffd9257ac53d97ffffffffffff9c2a53f59e680000000000000fb178e7d64 <|
  consChunk 288 0x7ffffffffffffe25bd3f5244800000000000015d021b8cf880000000000002e20f32af61 <|
  consChunk 288 0x80000000000001013ca604797fffffffffffff1221042ce880000000000000b372e2fe5d <|
  consChunk 288 0x7fffffffffffff69f094559f800000000000007b1c78e79f7fffffffffffff67285748c3 <|
  consChunk 288 0x800000000000006d9bf4cea7800000000000005519d7b74a7fffffffffffffd89c525583 <|
  consChunk 288 0x7ffffffffffffff8d85824147fffffffffffffac67a3aaf8800000000000001db9750e64 <|
  consChunk 288 0x7ffffffffffffffd93f529067fffffffffffffbaf13d144880000000000000351fd2bcf7 <|
  consChunk 288 0x800000000000002dba499a34800000000000001d47f9bff9800000000000002fca18d29a <|
  consChunk 288 0x800000000bb57c8c57ae4a808000000001cb30e2a7561d7d80000000000000113689076b <|
  consChunk 288 0x8000000001308a0a327de048800000000219aa272201414980000000034754066a097514 <|
  consChunk 288 0x80000000001a78fe4e76df1a80000000006f3f7195349c238000000000d617dd1f9ca946 <|
  consChunk 288 0x80000000001a0abc1ba1999b80000000002c6a34a8a4d49580000000004cdc370ef30613 <|
  consChunk 288 0x800000000007119861559f35800000000011944969ab896f80000000000835d147ca4733 <|
  consChunk 288 0x800000000009170eee29cc63800000000001451b9f5afd7b80000000000a678c7c7db4f5 <|
  consChunk 288 0x8000000000035f4dd2ef5ec2800000000003b5506b41b044800000000002f6115e19c212 <|
  consChunk 288 0x8000000000009bb4872c33ec80000000000534a8611da485800000000000a6a3634d3bd3 <|
  consChunk 288 0x8000000000000049ad029190800000000000c7d7042d4048800000000001dd609fa92e92 <|
  0x8000000000017a55c6b111ef8000000000010d20c6338ed980000000000000004f6bfd7b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6897` pass. -/
theorem node6897_first : firstCheck 6897 node6897 = true := by
  cega

/-- The fields `13` to `24` of the node `6897` pass. -/
theorem node6897_second : fieldsCheck 13 12 6897 node6897 = true := by
  cega

/-- The stored value of the node `6898`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6898 : ℕ :=
  consChunk 288 0x7ffffffffffffd90247bc7627ffffffffffff9b4b34cdc9480000000000000fa3be3ad78 <|
  consChunk 288 0x7ffffffffffffe2163956e1a800000000000015e0795f00f80000000000002e91e8fc9b1 <|
  consChunk 288 0x800000000000010309dfc8557fffffffffffff0efdbcb2a880000000000000b3bd24aafe <|
  consChunk 288 0x7fffffffffffff670f178298800000000000007b0566cfbe7fffffffffffff65dfc8cbef <|
  consChunk 288 0x800000000000006dfd9a943d800000000000005616522e8e7fffffffffffffd8d507102b <|
  consChunk 288 0x7ffffffffffffff87ae5d4d67fffffffffffffab57bb4b8d800000000000001ed7687bcd <|
  consChunk 288 0x7ffffffffffffffcd73a84257fffffffffffffbacce724da8000000000000035bd73453e <|
  consChunk 288 0x800000000000002dce29d434800000000000001e13b4368480000000000000306764e1be <|
  consChunk 288 0x800000000be0cf4d406846cd8000000001d573e0cfcfd6b08000000000000011a1abb0f8 <|
  consChunk 288 0x800000000135e8b6a6325a53800000000220fc535fcdf06b800000000355dc01796ef97d <|
  consChunk 288 0x80000000001ac71496d521cc8000000000714ac1a4819eb68000000000d8f49e0f86d3f5 <|
  consChunk 288 0x80000000001a63925a88f35e80000000002d363234cf000d80000000004de79fc5d04de7 <|
  consChunk 288 0x8000000000072c9453d403b3800000000011f0985c2c6bcc80000000000859e75461f0f9 <|
  consChunk 288 0x8000000000094040550716af8000000000014ee11e7aff8580000000000a81218f46af11 <|
  consChunk 288 0x80000000000365a4301f7036800000000003c30e7c526958800000000003069408a3cdd9 <|
  consChunk 288 0x800000000000a0ed75daf1d88000000000054db3659eda0b800000000000acbabb3f5fdb <|
  consChunk 288 0x800000000000004b6dfa2b7d800000000000cdc820115b09800000000001e1768bbc566d <|
  0x8000000000017c2934d52eb48000000000010fe2c986340880000000000000005079997c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6898` pass. -/
theorem node6898_first : firstCheck 6898 node6898 = true := by
  cega

/-- The fields `13` to `24` of the node `6898` pass. -/
theorem node6898_second : fieldsCheck 13 12 6898 node6898 = true := by
  cega

/-- The stored value of the node `6899`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6899 : ℕ :=
  consChunk 288 0x7ffffffffffffd8e28b38e557ffffffffffff9a6e52652da80000000000000f928e138fa <|
  consChunk 288 0x7ffffffffffffe1d12ad94e9800000000000015eea3cff3080000000000002f024f38cbf <|
  consChunk 288 0x8000000000000104cb14500e7fffffffffffff0bd43ea48080000000000000b3f25f39af <|
  consChunk 288 0x7fffffffffffff641fea58c2800000000000007add2b35007fffffffffffff649ccf2bd4 <|
  consChunk 288 0x800000000000006e5502a0fa800000000000005713e0e1ac7fffffffffffffd915bad1b3 <|
  consChunk 288 0x7ffffffffffffff81a4daf837fffffffffffffaa4685244d800000000000001ffe015cca <|
  consChunk 288 0x7ffffffffffffffc11f9da447fffffffffffffbab0d34c5180000000000000365c6c7ea4 <|
  consChunk 288 0x800000000000002ddcf2d945800000000000001ee5924506800000000000003105ef63b3 <|
  consChunk 288 0x800000000c0ce93dfe475b8a8000000001dffba566754c3780000000000000120f424b22 <|
  consChunk 288 0x80000000013b6536d1d012638000000002286b8dc86ffa1a800000000364b5b5725fe5a4 <|
  consChunk 288 0x80000000001b15d417b613858000000000736140099548748000000000dbdc3913ecf3f2 <|
  consChunk 288 0x80000000001abe0d8a09c49880000000002e06170c54bb0e80000000004ef71c4d9b878e <|
  consChunk 288 0x800000000007480d600321c08000000000124ee37ceb6d7e8000000000087e7788fdec2a <|
  consChunk 288 0x8000000000096a2eab8394c980000000000158f8804e7fb880000000000a9b03a57b21d8 <|
  consChunk 288 0x8000000000036c0a0c336d94800000000003d109fb21790a800000000003176a02c13217 <|
  consChunk 288 0x800000000000a654782fd4798000000000056738555aeece800000000000b31a3c55f185 <|
  consChunk 288 0x800000000000004d3b40c792800000000000d3e62f558454800000000001e59d8d6beff7 <|
  0x8000000000017e019925781880000000000112b0178e2ff38000000000000000518be237

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6899` pass. -/
theorem node6899_first : firstCheck 6899 node6899 = true := by
  cega

/-- The fields `13` to `24` of the node `6899` pass. -/
theorem node6899_second : fieldsCheck 13 12 6899 node6899 = true := by
  cega

/-- The stored value of the node `6900`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6900 : ℕ :=
  consChunk 288 0x7ffffffffffffd8c67124a5b7ffffffffffff9993e6ceb1d80000000000000f7dc13f208 <|
  consChunk 288 0x7ffffffffffffe18cb420d46800000000000015fa88147c980000000000002f72144e181 <|
  consChunk 288 0x80000000000001067fb11ddb7fffffffffffff08a49b9aa580000000000000b411d0b577 <|
  consChunk 288 0x7fffffffffffff6122a6fa5c800000000000007aa32147f37fffffffffffff635f9510e6 <|
  consChunk 288 0x800000000000006ea1bf810680000000000000581266dd087fffffffffffffd95e90a8e9 <|
  consChunk 288 0x7ffffffffffffff7b69f41a17fffffffffffffa93403c78980000000000000212d97d951 <|
  consChunk 288 0x7ffffffffffffffb43cb4bd87fffffffffffffba9d58cbc28000000000000036fcb87d9a <|
  consChunk 288 0x800000000000002de6659700800000000000001fbdaee65c8000000000000031a5c23705 <|
  consChunk 288 0x800000000c39d1d107fddf798000000001eacb1785cb6e4e80000000000000127f6b4d04 <|
  consChunk 288 0x800000000141010328c3d5e380000000022ff95d6e70c5c4800000000373e4c875f11295 <|
  consChunk 288 0x80000000001b6547a89fc8af800000000075838b0f7f9ba08000000000decf67aaef71a1 <|
  consChunk 288 0x80000000001b1a552592d30080000000002eda248143d7ca8000000000500b03e8b9f685 <|
  consChunk 288 0x8000000000076406177ec593800000000012af49016df986800000000008a389839f56e3 <|
  consChunk 288 0x80000000000994e3c7126fbd8000000000016363c4efe65d80000000000ab5417e4ac8be <|
  consChunk 288 0x80000000000372853f6ac7fe800000000003df44163bbf918000000000032899086169c0 <|
  consChunk 288 0x800000000000abeaa14da9b8800000000005813cbe7ad0e0800000000000b9c4b0d9fc63 <|
  consChunk 288 0x800000000000004f153937fd800000000000da324bf75767800000000001e9d7980e0f81 <|
  0x8000000000017fdf3c456f0080000000000115893bfe3351800000000000000052a2f1a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6900` pass. -/
theorem node6900_first : firstCheck 6900 node6900 = true := by
  cega

/-- The fields `13` to `24` of the node `6900` pass. -/
theorem node6900_second : fieldsCheck 13 12 6900 node6900 = true := by
  cega

/-- The stored value of the node `6901`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6901 : ℕ :=
  consChunk 288 0x7ffffffffffffd8ae20551057ffffffffffff98bc27ce82c80000000000000f653562dca <|
  consChunk 288 0x7ffffffffffffe148dbcd7c280000000000001604121be6880000000000002fe12c2091b <|
  consChunk 288 0x80000000000001082768b1ed7fffffffffffff056eca037080000000000000b41aff7958 <|
  consChunk 288 0x7fffffffffffff5e16c46200800000000000007a56d567807fffffffffffff62280526f9 <|
  consChunk 288 0x800000000000006ee387aad8800000000000005911c298367fffffffffffffd9af7ee2ec <|
  consChunk 288 0x7ffffffffffffff75008c1767fffffffffffffa82024ee6380000000000000226698ff21 <|
  consChunk 288 0x7ffffffffffffffa6c3335617fffffffffffffba92b72e9880000000000000379e4df420 <|
  consChunk 288 0x800000000000002dea45e74d80000000000000209c1534c7800000000000003246f67dca <|
  consChunk 288 0x800000000c67923adc466f098000000001f5e593d7625f0b8000000000000012f2543479 <|
  consChunk 288 0x800000000146be056eec9f46800000000237a7e75e94ac658000000003836dc8370c1ac7 <|
  consChunk 288 0x80000000001bb581d77a380e800000000077b27a3eaf680a8000000000e1cf38c85966c7 <|
  consChunk 288 0x80000000001b78a19096350180000000002fb2b98c00fecf80000000005123d82ebafeeb <|
  consChunk 288 0x8000000000078080d43c4b6680000000001311f367a33d1c800000000008c92a14724399 <|
  consChunk 288 0x800000000009c06ddcef447b8000000000016e249e37fbd180000000000acff18877c9b6 <|
  consChunk 288 0x800000000003791e939cc57e800000000003edbdd5d651db8000000000033a2993dd1f04 <|
  consChunk 288 0x800000000000b1b0b7a056418000000000059bc866bdb034800000000000c0bcb86e0047 <|
  consChunk 288 0x8000000000000050fc49d165800000000000e0ad61bb8786800000000001ee273c27a2e8 <|
  0x80000000000181c20d568c48800000000001186e3e5c5183800000000000000053bee259

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6901` pass. -/
theorem node6901_first : firstCheck 6901 node6901 = true := by
  cega

/-- The fields `13` to `24` of the node `6901` pass. -/
theorem node6901_second : fieldsCheck 13 12 6901 node6901 = true := by
  cega

/-- The stored value of the node `6902`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6902 : ℕ :=
  consChunk 288 0x7ffffffffffffd899bda21aa7ffffffffffff97e74a18f2180000000000000f48ca02741 <|
  consChunk 288 0x7ffffffffffffe105a5e6a838000000000000160b302e2b08000000000000304f8d3f59f <|
  consChunk 288 0x8000000000000109c2128a417fffffffffffff0232b037b080000000000000b40d97a5c5 <|
  consChunk 288 0x7fffffffffffff5afba463a38000000000000079f7ee9ba97fffffffffffff60f5e67d52 <|
  consChunk 288 0x800000000000006f1a250e39800000000000005a11ce8f327fffffffffffffda0862c615 <|
  consChunk 288 0x7ffffffffffffff6e6ca68cb7fffffffffffffa70aca7d848000000000000023a97f83fe <|
  consChunk 288 0x7ffffffffffffff98aa8a11b7fffffffffffffba9121a58a800000000000003841209855 <|
  consChunk 288 0x800000000000002de85781ae800000000000002180c72c738000000000000032e9ae7e7f <|
  consChunk 288 0x800000000c9634c415cf84138000000002014eba09934b4e800000000000001368340cf1 <|
  consChunk 288 0x80000000014c9e6959e4a27380000000023f79a9dbdd949a80000000039355cadd4011b6 <|
  consChunk 288 0x80000000001c0699785bebc8800000000079ef05f99e48078000000000e4dceac1f5bbc4 <|
  consChunk 288 0x80000000001bd934778f3bc08000000000309045d3f11ef880000000005242320893ed9f <|
  consChunk 288 0x8000000000079d7fde9c026380000000001377141f7439ec800000000008ef68ec59ed80 <|
  consChunk 288 0x800000000009ecdd9c0b38b4800000000001793ca50cdd1c80000000000aeb2e658c05c5 <|
  consChunk 288 0x8000000000037fe07297b939800000000003fc78337726108000000000034c25a36b0641 <|
  consChunk 288 0x800000000000b7a7599ebd46800000000005b6e4568626ba800000000000c804ecfd198f <|
  consChunk 288 0x8000000000000052f0dc8eb9800000000000e7583fcd3b79800000000001f28f63bd1b53 <|
  0x80000000000183aa8a91698c8000000000011b6008bcee3c800000000000000054dfcfb6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6902` pass. -/
theorem node6902_first : firstCheck 6902 node6902 = true := by
  cega

/-- The fields `13` to `24` of the node `6902` pass. -/
theorem node6902_second : fieldsCheck 13 12 6902 node6902 = true := by
  cega

/-- The stored value of the node `6903`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6903 : ℕ :=
  consChunk 288 0x7ffffffffffffd8896fff87d7ffffffffffff971585a6c1980000000000000f285c9a6bd <|
  consChunk 288 0x7ffffffffffffe0c3171715c8000000000000160fcf8192c800000000000030bd2d2c9e8 <|
  consChunk 288 0x800000000000010b4f8023807ffffffffffffefef03405ff80000000000000b3e93d2978 <|
  consChunk 288 0x7fffffffffffff57d0a638a68000000000000079860fce277fffffffffffff5fc9023db2 <|
  consChunk 288 0x800000000000006f455eae7a800000000000005b126248807fffffffffffffda691abee2 <|
  consChunk 288 0x7ffffffffffffff67b25a56f7fffffffffffffa5f3d6a4fa8000000000000024f6ca0244 <|
  consChunk 288 0x7ffffffffffffff89e9de8427fffffffffffffba98ce57928000000000000038e5220943 <|
  consChunk 288 0x800000000000002de05a2f3980000000000000226bc6cdd180000000000000338e0d4fbc <|
  consChunk 288 0x800000000cc5c3e9cf12e76a80000000020d0a304c41e2108000000000000013e143f061 <|
  consChunk 288 0x800000000152a460598bda4f800000000247712528f1e3298000000003a3a1f6c93330cd <|
  consChunk 288 0x80000000001c58a5462b109380000000007c3a285cfdbb028000000000e7f9bb42471ce7 <|
  consChunk 288 0x80000000001c3c4f5220ebed800000000031733921f149cc80000000005366a9c16f0296 <|
  consChunk 288 0x800000000007bb059db6c09a800000000013dedcb8e0908f8000000000091655a1c22be4 <|
  consChunk 288 0x80000000000a1a43bd38403b80000000000184ad99e148f380000000000b0712933eaf32 <|
  consChunk 288 0x80000000000386d543cd14438000000000040b74379724c88000000000035e97282475e7 <|
  consChunk 288 0x800000000000bdcf2ef33217800000000005d2999d66042b800000000000cfa0113f9f1f <|
  consChunk 288 0x8000000000000054f35f3698800000000000ee33b34eab87800000000001f712ff4d63cd <|
  0x80000000000185989dd10b698000000000011e5e8858a0be80000000000000005605d5c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6903` pass. -/
theorem node6903_first : firstCheck 6903 node6903 = true := by
  cega

/-- The fields `13` to `24` of the node `6903` pass. -/
theorem node6903_second : fieldsCheck 13 12 6903 node6903 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

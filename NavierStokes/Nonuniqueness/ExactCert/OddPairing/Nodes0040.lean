/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0028
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `320` to `327` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `320` to `327`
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

* `node0320` to `node0327`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0320_first`, `_second` to `node0327_first`, `_second`: the two tests of a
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

/-- The stored value of the node `320`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0320 : ℕ :=
  consChunk 288 0x8000000000000005ca941e68800000000000001f4e70c58e7fffffffffffffd4212f765e <|
  consChunk 288 0x7ffffffffffffff7d6906416800000000000000d0c66460680000000000000093f90130f <|
  consChunk 288 0x7ffffffffffffff9c2cd30328000000000000000e9ae841a8000000000000000292cbf71 <|
  consChunk 288 0x8000000000000000674a2a1a7ffffffffffffffc630732268000000000000006d8c9872a <|
  consChunk 288 0x8000000000000003c9af87d57ffffffffffffffdeb7437137ffffffffffffffedde10536 <|
  consChunk 288 0x8000000000000002608f0e107ffffffffffffffb80c5b6898000000000000000915a2a6b <|
  consChunk 288 0x80000000000000009a28c8d37ffffffffffffffe19a1e6508000000000000002b80384a0 <|
  consChunk 288 0x7ffffffffffffffbc03e116e8000000000000000c17fbb197ffffffffffffffe48c8448b <|
  consChunk 288 0x8000000001f50bb5f44db9108000000004367a549c3d06ff7fffffffffffffff5cc4cc0a <|
  consChunk 288 0x80000000009b7d1c9a7c8564800000000078946756fd1af98000000000118edfcff3e718 <|
  consChunk 288 0x800000000001ee559f7a7c5480000000000b7a9082e564bd80000000002b9901e1ee5450 <|
  consChunk 288 0x80000000000702944762c975800000000030cd2e4a6470a680000000003f18f73300741f <|
  consChunk 288 0x8000000000163be2f6b6f2a0800000000011c78b25a556aa800000000001b1b7269a973c <|
  consChunk 288 0x80000000000c72f0835f9f978000000000234f02b2bb79388000000000101d9363a367c6 <|
  consChunk 288 0x800000000002b43b42556b5d80000000000c0ea7eccbf8bb800000000008837503b89384 <|
  consChunk 288 0x800000000012b2fc4cc8ef5e8000000000038a793d99f5d48000000000127586268922e9 <|
  consChunk 288 0x8000000000000000255bb0b280000000000887a5370af34f80000000000f09a5216b756c <|
  0x8000000000006c029576dcf68000000000006c20bd5ee76f800000000000000002d39ef4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `320` pass. -/
theorem node0320_first : firstCheck 320 node0320 = true := by
  cega

/-- The fields `13` to `24` of the node `320` pass. -/
theorem node0320_second : fieldsCheck 13 12 320 node0320 = true := by
  cega

/-- The stored value of the node `321`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0321 : ℕ :=
  consChunk 288 0x800000000000000591a2e649800000000000001ecd203cf57fffffffffffffd4bc657741 <|
  consChunk 288 0x7ffffffffffffff815760920800000000000000cd5eb1f928000000000000009330b8a2f <|
  consChunk 288 0x7ffffffffffffff9c70b48f88000000000000000f45e801a800000000000000003a9a625 <|
  consChunk 288 0x80000000000000004e5d5e747ffffffffffffffc8b37a9558000000000000006b42e09e2 <|
  consChunk 288 0x8000000000000003cc15a0c07ffffffffffffffe00d45e1b7ffffffffffffffec921987d <|
  consChunk 288 0x80000000000000024607f6b07ffffffffffffffb8fd1e99a80000000000000007dd75b98 <|
  consChunk 288 0x800000000000000095c727187ffffffffffffffe444931118000000000000002a7abb773 <|
  consChunk 288 0x7ffffffffffffffbc7ea8bdc8000000000000000bb0bd5507ffffffffffffffe2866f36b <|
  consChunk 288 0x8000000001f22c5f7812ce1e800000000437fba6d92f498c7fffffffffffffff67b4e195 <|
  consChunk 288 0x80000000009b0c8298ca47af80000000007ab9eac07227ce800000000011025125da9cdc <|
  consChunk 288 0x800000000002101ab601982d80000000000c3b9ca1452597800000000029e4cb1e4f409f <|
  consChunk 288 0x8000000000067606ee39636f80000000002fbe21e29c080e8000000000402e7d3dd23305 <|
  consChunk 288 0x8000000000162a305360af25800000000012c51f22fcea9c800000000001ace2fd97d082 <|
  consChunk 288 0x80000000000c5a25e5c5aadb800000000022e3ccf7df5ebf8000000000107956e5d4f9e0 <|
  consChunk 288 0x80000000000251d4d8339ec180000000000c0556eacaea65800000000007e04e90f843aa <|
  consChunk 288 0x800000000012c09a79434be7800000000003f1d19797892b80000000001322228c26a12b <|
  consChunk 288 0x8000000000000000257d622780000000000822b3a7d9206980000000000f1fd360026b8c <|
  0x8000000000006c42e00ded168000000000006c5e99006216800000000000000002d636c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `321` pass. -/
theorem node0321_first : firstCheck 321 node0321 = true := by
  cega

/-- The fields `13` to `24` of the node `321` pass. -/
theorem node0321_second : fieldsCheck 13 12 321 node0321 = true := by
  cega

/-- The stored value of the node `322`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0322 : ℕ :=
  consChunk 288 0x80000000000000055959166b800000000000001e4a6dadf27fffffffffffffd55a535523 <|
  consChunk 288 0x7ffffffffffffff8537a8df9800000000000000c9ece6b1a800000000000000925319bbf <|
  consChunk 288 0x7ffffffffffffff9cd7e101e8000000000000000fe3bbef87fffffffffffffffe02d2865 <|
  consChunk 288 0x800000000000000036449fb97ffffffffffffffcb2fae52780000000000000068e9092f6 <|
  consChunk 288 0x8000000000000003ccf36afb7ffffffffffffffe1682f9b87ffffffffffffffeb5f1b0dc <|
  consChunk 288 0x80000000000000022b8e55127ffffffffffffffb9fb8a23a80000000000000006a202f35 <|
  consChunk 288 0x800000000000000090755bf57ffffffffffffffe6dd2cf19800000000000000296d1c033 <|
  consChunk 288 0x7ffffffffffffffbd181bdd58000000000000000b39fc4d57ffffffffffffffe0a1024be <|
  consChunk 288 0x8000000001ef4229953cd2c88000000004396d5948317cdb7fffffffffffffff72f42786 <|
  consChunk 288 0x80000000009a934248310a2680000000007ce359f3fcecf78000000000108255ca7e6b8b <|
  consChunk 288 0x80000000000232d1f1c9ba6880000000000d0845cd10a74c80000000002837e56e176800 <|
  consChunk 288 0x800000000005f41399511e0c80000000002ea3306b2a648f80000000004135ce7fb84bed <|
  consChunk 288 0x800000000016184159a26525800000000013c5df5fa76573800000000001af39a4a914aa <|
  consChunk 288 0x80000000000c3cc5c9bde4c280000000002271a53f83951c800000000010ccbb122779ee <|
  consChunk 288 0x800000000001ff78d357ec1080000000000bfd15237e76058000000000074191f35a1a7a <|
  consChunk 288 0x800000000012c37fe1f585f08000000000045e4cf1428c0d800000000013cc86eed45085 <|
  consChunk 288 0x8000000000000000259ffd6c800000000007bb9b2a6fbc0680000000000f2a494e7f6287 <|
  0x8000000000006c820ffe9ac28000000000006c9b537e59d9800000000000000002d8c877

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `322` pass. -/
theorem node0322_first : firstCheck 322 node0322 = true := by
  cega

/-- The fields `13` to `24` of the node `322` pass. -/
theorem node0322_second : fieldsCheck 13 12 322 node0322 = true := by
  cega

/-- The stored value of the node `323`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0323 : ℕ :=
  consChunk 288 0x8000000000000005216068d1800000000000001dc5fa406d7fffffffffffffd5fb5911bf <|
  consChunk 288 0x7ffffffffffffff89052d938800000000000000c675d66488000000000000009165047b2 <|
  consChunk 288 0x7ffffffffffffff9d64d467a80000000000000010732d4907fffffffffffffffbef3034d <|
  consChunk 288 0x80000000000000001ef6af567ffffffffffffffcda5da148800000000000000667dcc7b3 <|
  consChunk 288 0x8000000000000003cc6959447ffffffffffffffe2c828f967ffffffffffffffea43bf530 <|
  consChunk 288 0x80000000000000021145750c7ffffffffffffffbb05c48c180000000000000005643ebdf <|
  consChunk 288 0x80000000000000008a2fdc307ffffffffffffffe9619e0178000000000000002857f44e8 <|
  consChunk 288 0x7ffffffffffffffbdcf950578000000000000000ab42c53e7ffffffffffffffdedd43e1a <|
  consChunk 288 0x8000000001ec4db9d311277e80000000043ad007a5cdee2e7fffffffffffffff7e73453e <|
  consChunk 288 0x80000000009a114f091316c280000000007f107e37d0bf138000000000100f484b0d14c4 <|
  consChunk 288 0x80000000000256683ebff09180000000000de021d25c1f7980000000002692902f870575 <|
  consChunk 288 0x8000000000057d411493f66780000000002d7d2162c8a8058000000000422e6a62f511ab <|
  consChunk 288 0x800000000016060d97b17416800000000014c8fb26863041800000000001b8ad2117e89f <|
  consChunk 288 0x80000000000c1afa276e3ac3800000000021f8d043c2d1438000000000111760218c5631 <|
  consChunk 288 0x800000000001bd4d66b5272b80000000000bf5e128b2f146800000000006a81be63463b5 <|
  consChunk 288 0x800000000012bb838ce78bec800000000004cf047d109642800000000014740df2516f11 <|
  consChunk 288 0x800000000000000025c389eb80000000000753194af159c080000000000f2907db606aa3 <|
  0x8000000000006cc038a5ec9d8000000000006cd7002e99b9800000000000000002db5401

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `323` pass. -/
theorem node0323_first : firstCheck 323 node0323 = true := by
  cega

/-- The fields `13` to `24` of the node `323` pass. -/
theorem node0323_second : fieldsCheck 13 12 323 node0323 = true := by
  cega

/-- The stored value of the node `324`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0324 : ℕ :=
  consChunk 288 0x8000000000000004e99c965c800000000000001d3fa4566a7fffffffffffffd69f9bde82 <|
  consChunk 288 0x7ffffffffffffff8cbdb18a6800000000000000c2fb9be81800000000000000906841eae <|
  consChunk 288 0x7ffffffffffffff9e182bb6380000000000000010f3bfb147fffffffffffffffa0159b2d <|
  consChunk 288 0x80000000000000000875ac327ffffffffffffffd01599822800000000000000640175df0 <|
  consChunk 288 0x8000000000000003ca8aaf1b7ffffffffffffffe42d2bec67ffffffffffffffe93fa2c04 <|
  consChunk 288 0x8000000000000001f747f1b27ffffffffffffffbc1a8d8998000000000000000424eacb5 <|
  consChunk 288 0x800000000000000082f657c87ffffffffffffffebd042ffd800000000000000273baa09d <|
  consChunk 288 0x7ffffffffffffffbea40502c8000000000000000a1ffee6d7ffffffffffffffdd3ba7729 <|
  consChunk 288 0x8000000001e9513e02f85fc880000000043c26a8006e461f7fffffffffffffff8a202a0b <|
  consChunk 288 0x80000000009985a2e7cc3edc800000000081400b0b4227ec80000000000fa93cf8ddfc03 <|
  consChunk 288 0x8000000000027ad400d7823780000000000ec30d4d92c1cf800000000024f4af48b60c97 <|
  consChunk 288 0x800000000005121846ba4ad280000000002c4d26361eac1b8000000000431869953f697e <|
  consChunk 288 0x800000000015f38cb18491a2800000000015cd6a97e14049800000000001c92a6daa8ef4 <|
  consChunk 288 0x80000000000bf4e8b19ea3a7800000000021797efb4afd3380000000001158d05736fc33 <|
  consChunk 288 0x8000000000018b5edd576abe80000000000befb859e2e4b380000000000614b56e916ea6 <|
  consChunk 288 0x800000000012a898c6297c1d800000000005431720918014800000000015181e55df1424 <|
  consChunk 288 0x800000000000000025e80f37800000000006e9f7f9d17b2d80000000000f1c2b608a9f40 <|
  0x8000000000006cfd9b3637ba8000000000006d11e03c45e4800000000000000002ddd946

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `324` pass. -/
theorem node0324_first : firstCheck 324 node0324 = true := by
  cega

/-- The fields `13` to `24` of the node `324` pass. -/
theorem node0324_second : fieldsCheck 13 12 324 node0324 = true := by
  cega

/-- The stored value of the node `325`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0325 : ℕ :=
  consChunk 288 0x8000000000000004b2332701800000000000001cb78fe3847fffffffffffffd746fe16ab <|
  consChunk 288 0x7ffffffffffffff9061bd144800000000000000bf7d3d7ff8000000000000008f5b1aa38 <|
  consChunk 288 0x7ffffffffffffff9ef06a8878000000000000001165c824f7fffffffffffffff8389cd63 <|
  consChunk 288 0x7ffffffffffffffff2d070e77ffffffffffffffd27d33a6d8000000000000006176119a0 <|
  consChunk 288 0x8000000000000003c75bcfff7ffffffffffffffe596fb8d67ffffffffffffffe85371b69 <|
  consChunk 288 0x8000000000000001dda6bc307ffffffffffffffbd395320c80000000000000002e491d2b <|
  consChunk 288 0x80000000000000007acbd7b77ffffffffffffffee2836e2d8000000000000002618645f3 <|
  consChunk 288 0x7ffffffffffffffbf93e6ab9800000000000000097e65c8a7ffffffffffffffdbbbfca49 <|
  consChunk 288 0x8000000001e64ff3c4fdcedd80000000043d75e4b4c798d97fffffffffffffff95e5f5f8 <|
  consChunk 288 0x800000000098ee80cc8ad9b98000000000836fd77c0ad8e480000000000f4ffa38b2b663 <|
  consChunk 288 0x800000000002a013c3fbd75280000000000fb1272a815dff8000000000235df04ed269de <|
  consChunk 288 0x800000000004b317d48d64fe80000000002b14ba22b3a8b9800000000043f45d9e2f4c97 <|
  consChunk 288 0x800000000015e0b6a0b623cb800000000016d1f662d5299f800000000001e0969dda218b <|
  consChunk 288 0x80000000000bcab5e30370c3800000000020f3d4f8e28e308000000000119088f0e7934f <|
  consChunk 288 0x80000000000169a50db57b1e80000000000bea96f0190630800000000005881b0f45514f <|
  consChunk 288 0x8000000000128acc0a3bd352800000000005b9ab217c3ccf800000000015b82982bdd463 <|
  consChunk 288 0x8000000000000000260d950b8000000000068109610c554e80000000000f03e9bfd5bce8 <|
  0x8000000000006d3a9f2bd7178000000000006d4c5b1c9057800000000000000002e0582e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `325` pass. -/
theorem node0325_first : firstCheck 325 node0325 = true := by
  cega

/-- The fields `13` to `24` of the node `325` pass. -/
theorem node0325_second : fieldsCheck 13 12 325 node0325 = true := by
  cega

/-- The stored value of the node `326`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0326 : ℕ :=
  consChunk 288 0x80000000000000047b850177800000000000001c2e1fb4d97fffffffffffffd7f125b377 <|
  consChunk 288 0x7ffffffffffffff93f455872800000000000000bbf6fc85c8000000000000008e38afcf2 <|
  consChunk 288 0x7ffffffffffffff9fea3333380000000000000011ca5735b7fffffffffffffff6922cd95 <|
  consChunk 288 0x7fffffffffffffffde211ba87ffffffffffffffd4d9c0fb28000000000000005edf3c8c1 <|
  consChunk 288 0x8000000000000003c2d3f1157ffffffffffffffe705276467ffffffffffffffe780c8e2f <|
  consChunk 288 0x8000000000000001c46a32d87ffffffffffffffbe622031780000000000000001a38ff73 <|
  consChunk 288 0x800000000000000071b651717fffffffffffffff0694098680000000000000024ee10117 <|
  consChunk 288 0x7ffffffffffffffc09d4929d80000000000000008d08ae827ffffffffffffffda5d7d101 <|
  consChunk 288 0x8000000001e34d73f35caf1e80000000043ec315384657587fffffffffffffffa1ad6d6a <|
  consChunk 288 0x80000000009849ddf7f692148000000000859d47f452d5ac80000000000f030269fb80e6 <|
  consChunk 288 0x800000000002c62ac44dfa2e800000000010aaba2148f49c800000000021cdf8837b1951 <|
  consChunk 288 0x80000000000460a93fdcd841800000000029d573acf1121a800000000044c316175f7a58 <|
  consChunk 288 0x800000000015cd83f18b2f33800000000017d54a83977ee9800000000001fecd23408faf <|
  consChunk 288 0x80000000000b9c893adc790680000000002067f2b8f200f2800000000011be08f75a73da <|
  consChunk 288 0x800000000001580744b0692180000000000be6782c652a9e8000000000050304fa632f8f <|
  consChunk 288 0x800000000012623ddbc7f56380000000000631ed9f722d4f80000000001653a7a9af04ad <|
  consChunk 288 0x80000000000000002634234c8000000000061922ffecede780000000000ee08f2af09a91 <|
  0x8000000000006d77b5fe68da8000000000006d86e23ff04f800000000000000002e2d0a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `326` pass. -/
theorem node0326_first : firstCheck 326 node0326 = true := by
  cega

/-- The fields `13` to `24` of the node `326` pass. -/
theorem node0326_second : fieldsCheck 13 12 326 node0326 = true := by
  cega

/-- The stored value of the node `327`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0327 : ℕ :=
  consChunk 288 0x8000000000000004461b15ab800000000000001ba3e113c47fffffffffffffd89d8fddae <|
  consChunk 288 0x7ffffffffffffff977a2aa2b800000000000000b8633f83b8000000000000008cfa03f1f <|
  consChunk 288 0x7ffffffffffffffa100e56c98000000000000001222fb21e7fffffffffffffff509d3e24 <|
  consChunk 288 0x7fffffffffffffffca890e047ffffffffffffffd7279414e8000000000000005c419deb1 <|
  consChunk 288 0x8000000000000003bce1d1237ffffffffffffffe87719b307ffffffffffffffe6c9de85f <|
  consChunk 288 0x8000000000000001ab950b3b7ffffffffffffffbf9568396800000000000000006226062 <|
  consChunk 288 0x800000000000000067bdc7137fffffffffffffff2939f14c80000000000000023bc70ae9 <|
  consChunk 288 0x7ffffffffffffffc1bdeece88000000000000000817bf4447ffffffffffffffd91ef5dfc <|
  consChunk 288 0x8000000001e04ceae72f1c3c80000000044013106e61695e7fffffffffffffffad5de2da <|
  consChunk 288 0x80000000009795db7d6d7a5f800000000087c5d1d015b7c880000000000ec1ae7d340877 <|
  consChunk 288 0x800000000002ed1c14e1a83a800000000011b0190addf3d0800000000020449118c57f46 <|
  consChunk 288 0x8000000000041b1a7d22d0db80000000002890d2b401eb4380000000004585590525966a <|
  consChunk 288 0x800000000015b9edf234af61800000000018d61044a8230b800000000002239fda396e0c <|
  consChunk 288 0x80000000000b6a918e730a8580000000001fd6017473ffc8800000000011e0e29e496c77 <|
  consChunk 288 0x800000000001565d9bb3f5d580000000000be3569cfd0a0f800000000004862dec68cd3d <|
  consChunk 288 0x8000000000122f1ccc247163800000000006ab104cb7e88c800000000016ea1275fe189c <|
  consChunk 288 0x8000000000000000265bc204800000000005b318f2e3f9f180000000000eb27a3f498275 <|
  0x8000000000006db568009e968000000000006dc1de8d9b1c800000000000000002e5428c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `327` pass. -/
theorem node0327_first : firstCheck 327 node0327 = true := by
  cega

/-- The fields `13` to `24` of the node `327` pass. -/
theorem node0327_second : fieldsCheck 13 12 327 node0327 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

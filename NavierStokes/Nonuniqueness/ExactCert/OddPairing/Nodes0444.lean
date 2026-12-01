/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0432
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3552` to `3559` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3552` to `3559`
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

* `node3552` to `node3559`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3552_first`, `_second` to `node3559_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3552`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3552 : ℕ :=
  consChunk 288 0x80000000000006ec844aff3e80000000000008878613b9dc7ffffffffffff74011483b3f <|
  consChunk 288 0x80000000000002b030850eae7ffffffffffffca23869d21b7ffffffffffffb41c515d47b <|
  consChunk 288 0x7ffffffffffffe1291c4556280000000000000c651e9f98b7ffffffffffffdcc86d86758 <|
  consChunk 288 0x8000000000000074579b7a247fffffffffffff0e7fde5cf9800000000000016b64989f67 <|
  consChunk 288 0x7fffffffffffff55a2f9b98a7fffffffffffff692349d67180000000000000ae1a4baf51 <|
  consChunk 288 0x7fffffffffffffad50f425d5800000000000009ceac9c88d800000000000000c2a79c744 <|
  consChunk 288 0x7fffffffffffffe55ed44789800000000000007149439f5b7fffffffffffffa24db57553 <|
  consChunk 288 0x7fffffffffffffb7f029f6707fffffffffffffe34fe23ea57fffffffffffff9686880e4d <|
  consChunk 288 0x800000061ba392bc5ea6493e800000066fe7aef568877cd18000000000000012ffa5c177 <|
  consChunk 288 0x80000001009dd664dcc7655680000001f38939bd131c537c80000004133e52690602d93d <|
  consChunk 288 0x800000000bff0bb79f2633658000000068dd9a9da44462a580000000a094194d5fa416b1 <|
  consChunk 288 0x8000000013fe9f81a0de4552800000002bd1e8cf6f4ce061800000004e744cff9d4d8bab <|
  consChunk 288 0x80000000083e8aafec480511800000000a7a68ab7643c2708000000005651d80f5d60f68 <|
  consChunk 288 0x8000000007d90510a5920b0880000000005c2a09a94c7170800000000a1be19b783759f9 <|
  consChunk 288 0x8000000003eb0bb10ffbd28b80000000028e5cc9dd49002f8000000002365fd2a7eea2dc <|
  consChunk 288 0x80000000005017a184b1e72f8000000003d91660ed7d6a728000000000499059f8c6ad05 <|
  consChunk 288 0x8000000000000000cf5fb52180000000003e3be3cd564b3680000000024d6cf33940d89b <|
  0x80000000000ccb0911d908ed80000000000ccdf6cd1b88ca800000000000000005f0c82c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3552` pass. -/
theorem node3552_first : firstCheck 3552 node3552 = true := by
  cega

/-- The fields `13` to `24` of the node `3552` pass. -/
theorem node3552_second : fieldsCheck 13 12 3552 node3552 = true := by
  cega

/-- The stored value of the node `3553`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3553 : ℕ :=
  consChunk 288 0x80000000000006e3c8f013ad800000000000087a0ab358b97ffffffffffff74ec8902dc9 <|
  consChunk 288 0x80000000000002ad3c8da9347ffffffffffffca495be45927ffffffffffffb45d14f6026 <|
  consChunk 288 0x7ffffffffffffe151cfd14c880000000000000c50e7e9f377ffffffffffffdcfd72316ac <|
  consChunk 288 0x800000000000007445d994247fffffffffffff0ed1701f9b800000000000016a84358241 <|
  consChunk 288 0x7fffffffffffff56eacd2c677fffffffffffff69ac4b63a880000000000000ad2ab6a521 <|
  consChunk 288 0x7fffffffffffffade9e2ddb6800000000000009c02286d32800000000000000cbd0221f0 <|
  consChunk 288 0x7fffffffffffffe61775975580000000000000712d0effe57fffffffffffffa2e8511e38 <|
  consChunk 288 0x7fffffffffffffb82c33aed37fffffffffffffe3c061d0c17fffffffffffff968913d081 <|
  consChunk 288 0x800000061d8c35475eb68c6d8000000670de71ad8994c54080000000000000133e8cf04b <|
  consChunk 288 0x8000000101d18193f5180a3880000001f5ba2c5c27cbe77a8000000416179513f6f879a2 <|
  consChunk 288 0x800000000c01be24aec74abc8000000068f0b050acb3953080000000a10112c286f58553 <|
  consChunk 288 0x80000000142141157b0839d0800000002c133ef9efb68f95800000004ea147ba5242248b <|
  consChunk 288 0x8000000008463a3b15c41eb5800000000a7d36c2b0755e9c80000000056d34a03548a081 <|
  consChunk 288 0x8000000007ddda8ade49aed380000000005d988d6b324e38800000000a174072250191ba <|
  consChunk 288 0x8000000003f4818e3b33c3c480000000028f54698db4170f800000000235f73a65178cd3 <|
  consChunk 288 0x80000000004ea36981458a228000000003df5c1849d389a18000000000482af067182102 <|
  consChunk 288 0x8000000000000000cbaec26480000000003f3e2a6ed2e80480000000024dc14e8240642b <|
  0x80000000000cc9f3b8d86b5380000000000cccd7f3962d33800000000000000005e12f47

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3553` pass. -/
theorem node3553_first : firstCheck 3553 node3553 = true := by
  cega

/-- The fields `13` to `24` of the node `3553` pass. -/
theorem node3553_second : fieldsCheck 13 12 3553 node3553 = true := by
  cega

/-- The stored value of the node `3554`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3554 : ℕ :=
  consChunk 288 0x80000000000006daff2a345c800000000000086c884252947ffffffffffff75d8587be6a <|
  consChunk 288 0x80000000000002aa484dd23e7ffffffffffffca6fca7f5317ffffffffffffb49edcc5fa7 <|
  consChunk 288 0x7ffffffffffffe17af44af8980000000000000c3cb08cfe97ffffffffffffdd326d8a87e <|
  consChunk 288 0x8000000000000074350862a67fffffffffffff0f25cba26680000000000001699a01ca16 <|
  consChunk 288 0x7fffffffffffff582f3314907fffffffffffff6a37e59dfe80000000000000ac40e4aa83 <|
  consChunk 288 0x7fffffffffffffae8877eff0800000000000009b18014990800000000000000d4e4a17a5 <|
  consChunk 288 0x7fffffffffffffe6ce2cab4f80000000000000710888a5897fffffffffffffa3820e280b <|
  consChunk 288 0x7fffffffffffffb8638f29c47fffffffffffffe4358931527fffffffffffff968db8c0dd <|
  consChunk 288 0x800000061f6bc094d75632978000000671cc6d74e1343cc580000000000000137644dd1d <|
  consChunk 288 0x800000010305d172d8e565ff80000001f7e9bd3f75e3a4448000000418ea90bfa60fac06 <|
  consChunk 288 0x800000000c044f300143f9ed80000000690338a3f153ad5880000000a16ea1868f8ff953 <|
  consChunk 288 0x8000000014443bc95c09d850800000002c541e52ce57f34b800000004eccc5adc6f47631 <|
  consChunk 288 0x80000000084dd8816ebe67b9800000000a80664c0a77a6b78000000005757a7505a36e8a <|
  consChunk 288 0x8000000007e27c0508c7052d80000000005f111263ba0910800000000a12a599f34f5440 <|
  consChunk 288 0x8000000003fdc61f6057fcfe800000000290541ab420f1608000000002354afd0bfbf513 <|
  consChunk 288 0x80000000004d1cd566689d728000000003e5cb069afb2bd9800000000046cf083a343552 <|
  consChunk 288 0x8000000000000000c80fd70880000000004030c2370c7d8780000000024e34e8ddee57b9 <|
  0x80000000000cc8d50a28610d80000000000ccbafd8b7ae7b800000000000000005d1b135

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3554` pass. -/
theorem node3554_first : firstCheck 3554 node3554 = true := by
  cega

/-- The fields `13` to `24` of the node `3554` pass. -/
theorem node3554_second : fieldsCheck 13 12 3554 node3554 = true := by
  cega

/-- The stored value of the node `3555`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3555 : ℕ :=
  consChunk 288 0x80000000000006d226ceae73800000000000085efe848a8b7ffffffffffff76c485ef524 <|
  consChunk 288 0x80000000000002a753774ab97ffffffffffffca96d6bff8b7ffffffffffffb4e1ab6719a <|
  consChunk 288 0x7ffffffffffffe1a48940bb880000000000000c287817b917ffffffffffffdd676194c42 <|
  consChunk 288 0x800000000000007424ecee267fffffffffffff0f7d401a498000000000000168a5df604a <|
  consChunk 288 0x7fffffffffffff597021142f7fffffffffffff6ac61801ca80000000000000ab5c975a2a <|
  consChunk 288 0x7fffffffffffffaf2c7eee1c800000000000009a2c731468800000000000000dde357433 <|
  consChunk 288 0x7fffffffffffffe782c18dba8000000000000070dba68cd67fffffffffffffa41ae98a82 <|
  consChunk 288 0x7fffffffffffffb8966e55f07fffffffffffffe4af03e0f97fffffffffffff9694c4e5b4 <|
  consChunk 288 0x800000062141f0fe4cd7a02f8000000672b16466f6d3db0f8000000000000013a6dfcdfc <|
  consChunk 288 0x80000001043ab06b08a1703380000001fa17c4a4b3e00325800000041bb708c4d8baf839 <|
  consChunk 288 0x800000000c06be2e81ab59078000000069152e9432272f2180000000a1dcba5ed25f5578 <|
  consChunk 288 0x8000000014678a13cf73a3d0800000002c947a04eff76e82800000004ef6bd7bb56f7eac <|
  consChunk 288 0x80000000085564ff13fbdb23800000000a83f6de320c6e4b80000000057dee14e05f4f90 <|
  consChunk 288 0x8000000007e6ea2df26bb4a880000000006093d300ceab3c800000000a0e1389296e12f5 <|
  consChunk 288 0x800000000406d49a5890322b8000000002915c28515f9e968000000002345aee57c0a9e2 <|
  consChunk 288 0x80000000004b853833e293d38000000003ec60c225f49b438000000000457d52c5eecf0f <|
  consChunk 288 0x8000000000000000c482a1ec80000000004112879721f73b80000000024ec889df54a5f2 <|
  0x80000000000cc7accb6a294f80000000000cca7e41f683fa800000000000000005c24dce

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3555` pass. -/
theorem node3555_first : firstCheck 3555 node3555 = true := by
  cega

/-- The fields `13` to `24` of the node `3555` pass. -/
theorem node3555_second : fieldsCheck 13 12 3555 node3555 = true := by
  cega

/-- The stored value of the node `3556`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3556 : ℕ :=
  consChunk 288 0x80000000000006c93f75910480000000000008516cfd7fa37ffffffffffff77b11830027 <|
  consChunk 288 0x80000000000002a45d91c1df7ffffffffffffcabe87db4997ffffffffffffb52586bcb99 <|
  consChunk 288 0x7ffffffffffffe1ce904118f80000000000000c143d4e2e37ffffffffffffdd9c5298f27 <|
  consChunk 288 0x8000000000000074153fa8297fffffffffffff0fd83061298000000000000167a796bb01 <|
  consChunk 288 0x7fffffffffffff5aad9ea0ba7fffffffffffff6b56e478e780000000000000aa7d7d5da0 <|
  consChunk 288 0x7fffffffffffffafd5cc787780000000000000993f916ab2800000000000000e6cad2da6 <|
  consChunk 288 0x7fffffffffffffe834fba1ca8000000000000070a657cd097fffffffffffffa4b2e3c716 <|
  consChunk 288 0x7fffffffffffffb8c50bd25a7fffffffffffffe52c79b6cf7fffffffffffff969e8c4a76 <|
  consChunk 288 0x80000006230e9fbb3f16ed4e80000006738d35eab68e57bd8000000000000013d07694c9 <|
  consChunk 288 0x8000000105700fc382cab77880000001fc4426120003af65800000041e7cd584fd922050 <|
  consChunk 288 0x800000000c090afa02eb6a2c8000000069269148dcbecf0880000000a24b57643a082895 <|
  consChunk 288 0x80000000148b2772b6e0cac7800000002cd44773171a6a38800000004f1f297cad4e612a <|
  consChunk 288 0x80000000085cdf2a1229d730800000000a87e8b005a2933e8000000005868edff53cc7b6 <|
  consChunk 288 0x8000000007eb26115d93636e8000000000622106bd7c5642800000000a098d3f2552145d <|
  consChunk 288 0x80000000040fa88c2b33559c8000000002926cdaa38787e58000000002332749e2f25731 <|
  consChunk 288 0x800000000049dde7a9f8aa248000000003f31ae840c2a8c6800000000044366560f305d2 <|
  consChunk 288 0x8000000000000000c106d351800000000041e25e944b711f80000000024f7cf5f9c0e866 <|
  0x80000000000cc67ae2a63b9f80000000000cc9431530d458800000000000000005b304ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3556` pass. -/
theorem node3556_first : firstCheck 3556 node3556 = true := by
  cega

/-- The fields `13` to `24` of the node `3556` pass. -/
theorem node3556_second : fieldsCheck 13 12 3556 node3556 = true := by
  cega

/-- The stored value of the node `3557`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3557 : ℕ :=
  consChunk 288 0x80000000000006c04899a2d38000000000000843d311a72f7ffffffffffff789e17e76b0 <|
  consChunk 288 0x80000000000002a16611a9377ffffffffffffcae6e65a5b17ffffffffffffb56a7636d63 <|
  consChunk 288 0x7ffffffffffffe1f90bbf44080000000000000bfffe978157ffffffffffffddd145ec895 <|
  consChunk 288 0x800000000000007405b3e4757fffffffffffff103706f42980000000000001669ee61b2b <|
  consChunk 288 0x7fffffffffffff5be7bc44907fffffffffffff6bea4e710280000000000000a9a33c9d96 <|
  consChunk 288 0x7fffffffffffffb084387cd98000000000000098516a5a9b800000000000000ef99c869c <|
  consChunk 288 0x7fffffffffffffe8e4a3fae18000000000000070688a8d877fffffffffffffa549ffc096 <|
  consChunk 288 0x7fffffffffffffb8efa8029a7fffffffffffffe5ad918aa27fffffffffffff96ab64b1d3 <|
  consChunk 288 0x8000000624d1cbadbbf803e480000006745fe736248b36848000000000000013f32664e8 <|
  consChunk 288 0x8000000106a5ea6d5707c16480000001fe6ed4a82a1cd41c80000004213beb6f59dbae24 <|
  consChunk 288 0x800000000c0b36206dd7d07c800000006937659272e5401580000000a2ba7a15b8f01cc2 <|
  consChunk 288 0x8000000014af10df70468615800000002d137f1621fa7b20800000004f460901dce783ee <|
  consChunk 288 0x8000000008644670548c82d6800000000a8c3cdae38902f480000000058f5ca494e14e21 <|
  consChunk 288 0x8000000007ef3132ea2a5073800000000063b8ddf7c2f358800000000a0516793b645596 <|
  consChunk 288 0x8000000004183df9178535e980000000029386762e3dcc79800000000231b0c7f5e0b84a <|
  consChunk 288 0x80000000004828370321e0ca8000000003f9f72be3b9279b800000000042fab71c85b56b <|
  consChunk 288 0x8000000000000000bd9c1cd98000000000429f31614ecd0580000000025052f35461ed58 <|
  0x80000000000cc53f53c946e680000000000cc7fe56298678800000000000000005a3d667

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3557` pass. -/
theorem node3557_first : firstCheck 3557 node3557 = true := by
  cega

/-- The fields `13` to `24` of the node `3557` pass. -/
theorem node3557_second : fieldsCheck 13 12 3557 node3557 = true := by
  cega

/-- The stored value of the node `3558`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3558 : ℕ :=
  consChunk 288 0x80000000000006b741be8f238000000000000836302e703a7ffffffffffff798b8d35578 <|
  consChunk 288 0x800000000000029e6c73160a7ffffffffffffcb0ffa4223a7ffffffffffffb5b080c0eb6 <|
  consChunk 288 0x7ffffffffffffe223fdc8c1c80000000000000bebba7e7887ffffffffffffde064082d1d <|
  consChunk 288 0x8000000000000073f6006ec47fffffffffffff109a28134080000000000001658b933754 <|
  consChunk 288 0x7fffffffffffff5d1e8983c77fffffffffffff6c80598c6780000000000000a8cd7df8cb <|
  consChunk 288 0x7fffffffffffffb13797b2928000000000000097620cf72c800000000000000f84edf911 <|
  consChunk 288 0x7fffffffffffffe99187cdbb80000000000000702232ed347fffffffffffffa5e0411af9 <|
  consChunk 288 0x7fffffffffffffb9168578be7fffffffffffffe631f40b0f7fffffffffffff96bba06f46 <|
  consChunk 288 0x80000006268b99eef93661dc800000067529a386911b392480000000000000140f0e821d <|
  consChunk 288 0x8000000107dc45ae846c7a5c800000020097d408e81dae338000000423f45be44c4f0fd7 <|
  consChunk 288 0x800000000c0d40ec12ed6dc0800000006947b62bf94f121180000000a32a2bc91d5025cb <|
  consChunk 288 0x8000000014d344e9dbd4d47e800000002d521caf0aa2c314800000004f6b608b0fb414bd <|
  consChunk 288 0x80000000086b9a3786d13a20800000000a90f5679075bbd580000000059857a8e019e49b <|
  consChunk 288 0x8000000007f30d935ba6ce538000000000655b7d9120f06f800000000a00b3bae2ad9150 <|
  consChunk 288 0x800000000420916642500f25800000000294a93bb7f85bc980000000022ff89eaf7463af <|
  consChunk 288 0x8000000000466575ee5ce290800000000400f358efbe276c800000000041caa210ddcf26 <|
  consChunk 288 0x8000000000000000ba42317d80000000004347f12aa5e8c88000000002514b4b26176d42 <|
  0x80000000000cc3fa3e93881d80000000000cc6b0247781c780000000000000000594c219

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3558` pass. -/
theorem node3558_first : firstCheck 3558 node3558 = true := by
  cega

/-- The fields `13` to `24` of the node `3558` pass. -/
theorem node3558_second : fieldsCheck 13 12 3558 node3558 = true := by
  cega

/-- The stored value of the node `3559`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3559 : ℕ :=
  consChunk 288 0x80000000000006ae2a950446800000000000082883f043a57ffffffffffff7a797d6f15d <|
  consChunk 288 0x800000000000029b7052def67ffffffffffffcb39c9585477ffffffffffffb5f7aacf1cb <|
  consChunk 288 0x7ffffffffffffe24f66d3b5e80000000000000bd77028b487ffffffffffffde3b4597d96 <|
  consChunk 288 0x8000000000000073e5e763f57fffffffffffff1101e5015680000000000001646d7b7f1b <|
  consChunk 288 0x7fffffffffffff5e520b93407fffffffffffff6d190836a880000000000000a7fbf7fd57 <|
  consChunk 288 0x7fffffffffffffb1efb5c2758000000000000096718f848080000000000000100e889533 <|
  consChunk 288 0x7fffffffffffffea3b7a7676800000000000006fd35158337fffffffffffffa675aa7e08 <|
  consChunk 288 0x7fffffffffffffb939e571f47fffffffffffffe6b94e2c457fffffffffffff96cf897fc2 <|
  consChunk 288 0x80000006283c4deaaad128d08000000675eab3efc6d097658000000000000014244e4123 <|
  consChunk 288 0x8000000109132f7df56e04468000000202bf35925cf4108b8000000426a64fb36b2d55fc <|
  consChunk 288 0x800000000c0f2d430465b8cf80000000695792aebf91116680000000a39a7c5d555f42cb <|
  consChunk 288 0x8000000014f7c372b139d446800000002d901ebf631ee39f800000004f8f38e286bab7be <|
  consChunk 288 0x800000000872d9defe491009800000000a9615227f68b55f8000000005a180980f8c3142 <|
  consChunk 288 0x8000000007f6bd9ec6c9524c80000000006708fb6d3260f08000000009fc6a271b15c247 <|
  consChunk 288 0x8000000004289fcb2f1e147c800000000295d5693d709e3480000000022e006f14e60f06 <|
  consChunk 288 0x80000000004496f398afed1a8000000004080d4b3eac94b2800000000040a667c7d64cc3 <|
  consChunk 288 0x8000000000000000b6f8c591800000000043db996504f4db80000000025266c73a7ee1a3 <|
  0x80000000000cc2ac31955fb480000000000cc5590d04273b80000000000000000585c7da

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3559` pass. -/
theorem node3559_first : firstCheck 3559 node3559 = true := by
  cega

/-- The fields `13` to `24` of the node `3559` pass. -/
theorem node3559_second : fieldsCheck 13 12 3559 node3559 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

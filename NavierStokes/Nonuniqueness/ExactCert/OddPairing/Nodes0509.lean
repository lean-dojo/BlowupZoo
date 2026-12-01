/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0497
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4072` to `4079` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4072` to `4079`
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

* `node4072` to `node4079`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4072_first`, `_second` to `node4079_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4072`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4072 : ℕ :=
  consChunk 288 0x7ffffffffffffef943d6f81b7ffffffffffffee505fab7478000000000000112d42a52dd <|
  consChunk 288 0x7fffffffffffff5d43a2d37380000000000000bb3719950580000000000000daa5f19c9e <|
  consChunk 288 0x8000000000000070448bf3eb7fffffffffffffd2f77a1e1a8000000000000083c04bdefd <|
  consChunk 288 0x7fffffffffffffd88374a42580000000000000430b891e557fffffffffffffa5d6e1c83f <|
  consChunk 288 0x800000000000002d3f9fdd1c800000000000000f98f69dc17fffffffffffffcbe13428b2 <|
  consChunk 288 0x8000000000000016272a05b57fffffffffffffdd225d10b380000000000000042f285e32 <|
  consChunk 288 0x800000000000000071e60f037fffffffffffffe434d6de568000000000000012ee9c9e09 <|
  consChunk 288 0x8000000000000013595185367fffffffffffffff6f936bf18000000000000019ef231a71 <|
  consChunk 288 0x8000000147229574233e46fa800000013469bb5d295e12ae7fffffffffffffffeed132e3 <|
  consChunk 288 0x800000008f9e25f6e174633180000000c39708c4d7566688800000011a047d9087189aad <|
  consChunk 288 0x80000000085cc9b73821bd008000000047776ce910fc3944800000006cbbe2e856492dfb <|
  consChunk 288 0x8000000012c5d96c0aea129c8000000021c3b9896d1f00c2800000003416d8046fe4b679 <|
  consChunk 288 0x8000000000fd41f146ce9194800000000b7577c5c1c3138480000000068ca8dc28c65102 <|
  consChunk 288 0x800000000517fa0b97613df380000000001f37e42b6947da8000000008abe97a0d420d4a <|
  consChunk 288 0x80000000036424e157937f198000000001760dce91bc76dd80000000023476ff67fef61f <|
  consChunk 288 0x80000000001202f261b3f9528000000002e413d5c0460a4f80000000000cfaaf3469be3d <|
  consChunk 288 0x800000000000000003f903d280000000000ef1f4a771415a8000000001a1373abdc2e799 <|
  0x80000000000269206b09f99a80000000000268d747b259c18000000000000000008b1c04

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4072` pass. -/
theorem node4072_first : firstCheck 4072 node4072 = true := by
  cega

/-- The fields `13` to `24` of the node `4072` pass. -/
theorem node4072_second : fieldsCheck 13 12 4072 node4072 = true := by
  cega

/-- The stored value of the node `4073`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4073 : ℕ :=
  consChunk 288 0x7ffffffffffffef10f057e8b7ffffffffffffedc22edb4bb800000000000011b7bfbe9b1 <|
  consChunk 288 0x7fffffffffffff585348f8d080000000000000c0f66bef1a80000000000000e16cae0e9a <|
  consChunk 288 0x80000000000000739129bb777fffffffffffffd1a0a694b68000000000000087b158ed98 <|
  consChunk 288 0x7fffffffffffffd76bdfce4d8000000000000044f00bf52a7fffffffffffffa33e8ae880 <|
  consChunk 288 0x800000000000002e7c48c617800000000000001024698b977fffffffffffffca733c2bbe <|
  consChunk 288 0x8000000000000016adab0c6d7fffffffffffffdc20e8d13b80000000000000043286df07 <|
  consChunk 288 0x80000000000000008fae556b7fffffffffffffe37bb009c980000000000000138e8b15e0 <|
  consChunk 288 0x8000000000000013e7777aac7fffffffffffffff8407f262800000000000001aaa50d887 <|
  consChunk 288 0x80000001519c66a5969d9077800000013e561f525de12bc87fffffffffffffffdb81030e <|
  consChunk 288 0x80000000940bd36ec13eba3280000000c9b778b20f30621e8000000122f78cd1aa730f68 <|
  consChunk 288 0x80000000089b72e1b8fe64a7800000004994236497b6bf278000000070061adac50642ef <|
  consChunk 288 0x8000000013478d2e7297c3da8000000022b3f1108369d63f800000003595c50d75ea644e <|
  consChunk 288 0x8000000001071756959b8c27800000000bc180d6c52ba0d38000000006b88a52f7253ba7 <|
  consChunk 288 0x80000000053cd59e9eabe1ef80000000001fb894246955118000000008e5708c0dd947e9 <|
  consChunk 288 0x800000000379d8fd2d57d8c78000000001833a217d867309800000000240e45fd594c3d3 <|
  consChunk 288 0x8000000000130d1a0c6aeb018000000002f8df323edff03580000000000dece007893188 <|
  consChunk 288 0x8000000000000000041a8b6280000000000fe529b89034888000000001ad8b0003bf2a53 <|
  0x80000000000273f1b0b6074080000000000273a77c7f5b298000000000000000008dba1b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4073` pass. -/
theorem node4073_first : firstCheck 4073 node4073 = true := by
  cega

/-- The fields `13` to `24` of the node `4073` pass. -/
theorem node4073_second : fieldsCheck 13 12 4073 node4073 = true := by
  cega

/-- The stored value of the node `4074`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4074 : ℕ :=
  consChunk 288 0x7ffffffffffffee8ca2a7c087ffffffffffffed32d8e1c8280000000000001243621cd27 <|
  consChunk 288 0x7fffffffffffff535c17bfa780000000000000c6bf02cab280000000000000e83f9d999a <|
  consChunk 288 0x8000000000000076e03dea2f7fffffffffffffd04882f28a800000000000008ba6bcb546 <|
  consChunk 288 0x7fffffffffffffd654cd7f8c8000000000000046d47548c07fffffffffffffa0a5573639 <|
  consChunk 288 0x800000000000002fb81f74238000000000000010b1fb98927fffffffffffffc906290842 <|
  consChunk 288 0x8000000000000017323226227fffffffffffffdb1f00ce76800000000000000433c6c1f0 <|
  consChunk 288 0x8000000000000000af7e25d97fffffffffffffe2c3b406088000000000000014304a9fcb <|
  consChunk 288 0x800000000000001475d6251c7fffffffffffffff9a56d756800000000000001b6589163a <|
  consChunk 288 0x800000015c2f02f5a75d7bf680000001485aeceea12916547fffffffffffffffc6c6743d <|
  consChunk 288 0x800000009880ac2863448b5180000000cfe3bdbe5425389d800000012bfe30f7ec0a6e89 <|
  consChunk 288 0x8000000008da402a79fbc7b1800000004bb27ba4247fedfc80000000735468caec953924 <|
  consChunk 288 0x8000000013c8b5b684095e788000000023a3b7491ce67f7d800000003714fc4e745354f1 <|
  consChunk 288 0x80000000011124e08fad06ae800000000c0cf79c78d44eef8000000006e420c55c8dbf41 <|
  consChunk 288 0x800000000561add10b4348ca80000000002034968749db1b80000000091e897dfcda4f86 <|
  consChunk 288 0x80000000038f4fc44960574d8000000001909c5e413fd91280000000024d0af943abc969 <|
  consChunk 288 0x8000000000141fc5504a6a4d80000000030da40e7ed5b56e80000000000eeb1dc08de762 <|
  consChunk 288 0x8000000000000000043c7ba1800000000010df9279261b1f8000000001b9e522d74cac9c <|
  0x8000000000027eb784ef951a8000000000027e6c427e918a80000000000000000090594e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4074` pass. -/
theorem node4074_first : firstCheck 4074 node4074 = true := by
  cega

/-- The fields `13` to `24` of the node `4074` pass. -/
theorem node4074_second : fieldsCheck 13 12 4074 node4074 = true := by
  cega

/-- The stored value of the node `4075`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4075 : ℕ :=
  consChunk 288 0x7ffffffffffffee07631f9577ffffffffffffeca26d14027800000000000012d01b23556 <|
  consChunk 288 0x7fffffffffffff4e5eb9e1e280000000000000cc9024711e80000000000000ef1df25d3e <|
  consChunk 288 0x800000000000007a314308bb7fffffffffffffceef42a431800000000000008f9fe447c9 <|
  consChunk 288 0x7fffffffffffffd53e744ac78000000000000048b86c8a947fffffffffffff9e0bb8ac22 <|
  consChunk 288 0x8000000000000030f2e6519d800000000000001141a59d8b7fffffffffffffc79a431170 <|
  consChunk 288 0x8000000000000017b49a80af7fffffffffffffda1ccdadf5800000000000000432d73b28 <|
  consChunk 288 0x8000000000000000d15c98007fffffffffffffe20d090eaf8000000000000014d3cc966f <|
  consChunk 288 0x8000000000000015045813e87fffffffffffffffb28642fd800000000000001c20adc836 <|
  consChunk 288 0x8000000166d9bdaef45a40de800000015277887b13ca13647fffffffffffffffb09e9805 <|
  consChunk 288 0x800000009cfc4c534c6de53180000000d61b5cbc0038c08a800000013517c8e421b9f5a9 <|
  consChunk 288 0x8000000009192a552f8508d6800000004dd239be46d08ff08000000076a67996f80acdca <|
  consChunk 288 0x8000000014494037b8c246a2800000002492eb75997f0cf68000000038944e619516170b <|
  consChunk 288 0x80000000011b6b01c5b98d9d800000000c57d0627e14429380000000070f657ada01a444 <|
  consChunk 288 0x8000000005867e2887ae7abc800000000020ac77348862898000000009572ba5849cebb4 <|
  consChunk 288 0x8000000003a485c2aaac033c80000000019e342e7c36f2a0800000000258e8c172b0e428 <|
  consChunk 288 0x8000000000153b202ae86c538000000003225fab6ab1efd780000000000ff5e55ee387e5 <|
  consChunk 288 0x8000000000000000045ed2cb800000000011e11a6c29c4ad8000000001c643f200fa6d96 <|
  0x8000000000028973b0134e9e8000000000028927620faa4280000000000000000092f997

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4075` pass. -/
theorem node4075_first : firstCheck 4075 node4075 = true := by
  cega

/-- The fields `13` to `24` of the node `4075` pass. -/
theorem node4075_second : fieldsCheck 13 12 4075 node4075 = true := by
  cega

/-- The stored value of the node `4076`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4076 : ℕ :=
  consChunk 288 0x7ffffffffffffed81419e8397ffffffffffffec10fbf323e8000000000000135ddb14d44 <|
  consChunk 288 0x7fffffffffffff495be65b3980000000000000d2690986e680000000000000f606cf147a <|
  consChunk 288 0x800000000000007d83aa9f077fffffffffffffcd951ca39a80000000000000939c327592 <|
  consChunk 288 0x7fffffffffffffd4290e1350800000000000004a9b939d4c7fffffffffffff9b7228abfa <|
  consChunk 288 0x80000000000000322c5c2df88000000000000011d35f9b7f7fffffffffffffc62fd6ef40 <|
  consChunk 288 0x800000000000001834bd67997fffffffffffffd91a7a91c880000000000000042fa6c9f5 <|
  consChunk 288 0x8000000000000000f550f0d87fffffffffffffe157d76a0d80000000000000157901478b <|
  consChunk 288 0x800000000000001592e6babf7fffffffffffffffcc9c8c99800000000000001cdb9f3fab <|
  consChunk 288 0x80000001719c0d55552913f0800000015cab767978a82ac87fffffffffffffff990669e5 <|
  consChunk 288 0x80000000a17e62eb39f66b8780000000dc5df220a6a311f3800000013e43d350bcf62395 <|
  consChunk 288 0x8000000009582b8ff6d41121800000004ff32d4c1b6a9ac28000000079fc09c2557a6b04 <|
  consChunk 288 0x8000000014c91e6ed42c3d2f800000002581740725963174800000003a139578d3e527a9 <|
  consChunk 288 0x800000000125ea4098078d57800000000ca202bc73e9ac5f80000000073a537dad33284c <|
  consChunk 288 0x8000000005ab434f80fb11898000000000212101fe66f14480000000098f50e0e8376341 <|
  consChunk 288 0x8000000003b978c4cd924cc08000000001ac01539bc2a0728000000002647cc8b83aa6f9 <|
  consChunk 288 0x8000000000165f7126bcad118000000003371004a28df63e8000000000110dce1ab4a0eb <|
  consChunk 288 0x800000000000000004818f1d800000000012e9b8c6374de18000000001d2a6173819e2ab <|
  0x800000000002942893df321580000000000293db3cf3b7b2800000000000000000959af1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4076` pass. -/
theorem node4076_first : firstCheck 4076 node4076 = true := by
  cega

/-- The fields `13` to `24` of the node `4076` pass. -/
theorem node4076_second : fieldsCheck 13 12 4076 node4076 = true := by
  cega

/-- The stored value of the node `4077`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4077 : ℕ :=
  consChunk 288 0x7ffffffffffffecfa4eed55c7ffffffffffffeb7e96f4036800000000000013ec914a501 <|
  consChunk 288 0x7fffffffffffff44545e4ec180000000000000d848df709980000000000000fcf949d9df <|
  consChunk 288 0x8000000000000080d6deb55a7fffffffffffffcc3a4adf3180000000000000979b01883d <|
  consChunk 288 0x7fffffffffffffd314d77b86800000000000004c7d87c7a37fffffffffffff98d926c124 <|
  consChunk 288 0x8000000000000033643cef8d8000000000000012672100297fffffffffffffc4c734d7f9 <|
  consChunk 288 0x8000000000000018b272a0687fffffffffffffd8183487e180000000000000042a234af2 <|
  consChunk 288 0x80000000000000011b62a1b07fffffffffffffe0a448ecfd80000000000000161fd84050 <|
  consChunk 288 0x8000000000000016216ad0d57fffffffffffffffe8a03059800000000000001d963ca1f9 <|
  consChunk 288 0x800000017c7578cf17faf37e8000000166f64a6fef56e19d7fffffffffffffff7ffad616 <|
  consChunk 288 0x80000000a606a78f4a4c82aa80000000e2ab25405de2216b800000014781ddb090002e39 <|
  consChunk 288 0x8000000009973eb378abc46c8000000052152b4829d34020800000007d54dd0b38c3b87f <|
  consChunk 288 0x8000000015484455aa54982e80000000266f3aeb4fccbe62800000003b92b057047267d3 <|
  consChunk 288 0x800000000130a331e4d0d6af800000000ceb87e32a856b58800000000764e6b866c2fb4f <|
  consChunk 288 0x8000000005cffa899affdd448000000000219322ee09e6c38000000009c6f4562c50f573 <|
  consChunk 288 0x8000000003ce273775bbab588000000001ba039eaae0914680000000026fc6aa32098ccd <|
  consChunk 288 0x8000000000178d045f1fefda80000000034bb3788240aa4180000000001233773b0c8cf0 <|
  consChunk 288 0x800000000000000004a4aed4800000000013f963a46a912a8000000001df0a6ce1034cfe <|
  0x8000000000029ed8a8cae2448000000000029e8a4ba55c43800000000000000000983d57

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4077` pass. -/
theorem node4077_first : firstCheck 4077 node4077 = true := by
  cega

/-- The fields `13` to `24` of the node `4077` pass. -/
theorem node4077_second : fieldsCheck 13 12 4077 node4077 = true := by
  cega

/-- The stored value of the node `4078`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4078 : ℕ :=
  consChunk 288 0x7ffffffffffffec729c4f8597ffffffffffffeaeb500a4b28000000000000147c2ca42cf <|
  consChunk 288 0x7fffffffffffff3f48e8537d80000000000000de2ecd8df78000000000000103f47213e7 <|
  consChunk 288 0x80000000000000842a455ca57fffffffffffffcadf08d925800000000000009b9ba737d3 <|
  consChunk 288 0x7fffffffffffffd2020e7862800000000000004e5de4073e7fffffffffffff964135a4d1 <|
  consChunk 288 0x80000000000000349a4346618000000000000012fce0ff1c7fffffffffffffc360aea123 <|
  consChunk 288 0x80000000000000192d9177587fffffffffffffd7162957168000000000000004223a635c <|
  consChunk 288 0x80000000000000014398fe477fffffffffffffdff287cc1f8000000000000016c840b7b7 <|
  consChunk 288 0x8000000000000016afcd0085800000000000000006977727800000000000001e5064db6a <|
  consChunk 288 0x80000001876580a0db08dfa9800000017157921ada70615d7fffffffffffffff65790082 <|
  consChunk 288 0x80000000aa94ce54fb31368780000000e90298f56934d1808000000150d16f88d4bd8c80 <|
  consChunk 288 0x8000000009d65e5e00fd365b80000000543806bdf2533b3d8000000080b0b45a74a95d3b <|
  consChunk 288 0x8000000015c6a5685a42487480000000275c29264cfa3ce2800000003d117c528ae9e321 <|
  consChunk 288 0x80000000013b966f3527549d800000000d3458c47c41e65c80000000078f1ae9b8e69828 <|
  consChunk 288 0x8000000005f4a10a1549986580000000002203c17a45b35b8000000009fe10f6e10a7cb0 <|
  consChunk 288 0x8000000003e28f6bd574e18e8000000001c83ae2bdc3878480000000027ac5e57b5f7c05 <|
  consChunk 288 0x800000000018c4160de52d22800000000360485cdd9e96758000000000136774ae71a824 <|
  consChunk 288 0x800000000000000004c8303280000000001510040f07ad2e8000000001eb6fc92377ff4d <|
  0x800000000002a985c7610079800000000002a93666b1fbeb8000000000000000009ae0c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4078` pass. -/
theorem node4078_first : firstCheck 4078 node4078 = true := by
  cega

/-- The fields `13` to `24` of the node `4078` pass. -/
theorem node4078_second : fieldsCheck 13 12 4078 node4078 = true := by
  cega

/-- The stored value of the node `4079`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4079 : ℕ :=
  consChunk 288 0x7ffffffffffffebea3af0e157ffffffffffffea57390f29c8000000000000150c9c1df0e <|
  consChunk 288 0x7fffffffffffff3a3a4a1c5780000000000000e419fc3a5a800000000000010af7585330 <|
  consChunk 288 0x80000000000000877d45883f7fffffffffffffc98391c5fb800000000000009f9d7a0e00 <|
  consChunk 288 0x7fffffffffffffd0f0f0521580000000000000503c444d397fffffffffffff93aad71c6e <|
  consChunk 288 0x8000000000000035ce2b09dc80000000000000139496ebd97fffffffffffffc1fc9509c9 <|
  consChunk 288 0x8000000000000019a5f248807fffffffffffffd61485e783800000000000000417da31ce <|
  consChunk 288 0x80000000000000016dfab6cb7fffffffffffffdf42bcf5f980000000000000177229ffd7 <|
  consChunk 288 0x80000000000000173df6c37280000000000000002687e058800000000000001f09f7dc05 <|
  consChunk 288 0x80000001926b89434d547d9a800000017bcec19d316d5b177fffffffffffffff497ebefd <|
  consChunk 288 0x80000000af287c489dc6bfd780000000ef63dd18bdb1a158800000015a31f6d66adf439f <|
  consChunk 288 0x800000000a15841c534bdaf580000000565b89e95a0098e280000000840f44482d7a746e <|
  consChunk 288 0x8000000016443217c945cf8f80000000284822b465213410800000003e8fcfb64b0aa06a <|
  consChunk 288 0x800000000146c48a6dd52cbd800000000d7c6c34cfc90aa28000000007b8eaaa6011ca4a <|
  consChunk 288 0x8000000006193352223049a3800000000022739ef2206cd3800000000a34a01dd931f9e8 <|
  consChunk 288 0x8000000003f6aeeac672836a8000000001d6a6e4d47d003080000000028579478ef5d591 <|
  consChunk 288 0x80000000001a04c1e36e3e85800000000374cc98c14458d6800000000014aa3ef9194e6d <|
  consChunk 288 0x800000000000000004ec11758000000000162d6dee29daab8000000001f7d4ca6527f02f <|
  0x800000000002b430cbbe754a800000000002b3e06a38e4318000000000000000009d8538

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4079` pass. -/
theorem node4079_first : firstCheck 4079 node4079 = true := by
  cega

/-- The fields `13` to `24` of the node `4079` pass. -/
theorem node4079_second : fieldsCheck 13 12 4079 node4079 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

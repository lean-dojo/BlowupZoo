/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0579
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4728` to `4735` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4728` to `4735`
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

* `node4728` to `node4735`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4728_first`, `_second` to `node4735_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4728`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4728 : ℕ :=
  consChunk 288 0x7ffffffffffff8fabc311de27fffffffffffd67f14a8261280000000000027c0641e320b <|
  consChunk 288 0x7ffffffffffff9958e16cb1f80000000000008d5fac382f98000000000000115e74957cc <|
  consChunk 288 0x80000000000003cf60f684d17ffffffffffffe87c313dde07fffffffffffffa340ba706a <|
  consChunk 288 0x8000000000000110f65996677ffffffffffffff5fa4517467ffffffffffffc4ac7670250 <|
  consChunk 288 0x80000000000001ce6dfb8168800000000000008adc2f75777ffffffffffffdc4f3d7009d <|
  consChunk 288 0x7ffffffffffffec87331b9587ffffffffffffea6b2b43fac8000000000000083525e43b7 <|
  consChunk 288 0x7ffffffffffffeacbe9be5977fffffffffffffce2016872e80000000000000d4f9b30543 <|
  consChunk 288 0x80000000000000f31d17305a7fffffffffffffe366b985db80000000000000f760f434fc <|
  consChunk 288 0x8000000521e4d52afd6ff81b800000033b7aad7ede25cd477ffffffffffffe897dc61c15 <|
  consChunk 288 0x80000000c69dcd4085edaa8d80000001309f18eb8b0724958000000302774a7dd589eb62 <|
  consChunk 288 0x8000000007508f5b65213a11800000004cbbe952123a6f19800000009a2d01fc51178c83 <|
  consChunk 288 0x800000000e572224e1b8703a8000000023f9cbd7a09cdea5800000003034f1056a8172c3 <|
  consChunk 288 0x80000000055c6f4c17ecfbb38000000009087fc97a469f3780000000046e81210ddd9a22 <|
  consChunk 288 0x8000000005b722f6afc4475880000000000c14cc084df96b800000000868a3c513088c40 <|
  consChunk 288 0x800000000241c998c481809b8000000003404e6cdde7f3e08000000000f25ae20b085183 <|
  consChunk 288 0x8000000000042ab4a138df0880000000032539055cdba3788000000000406db2c55d61ed <|
  consChunk 288 0x800000000000007141ab40ae8000000000299873d06167cd800000000198c9176acf68eb <|
  0x800000000011d0c20ec52cc0800000000011ea31f7a3722c800000000000000061348fe6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4728` pass. -/
theorem node4728_first : firstCheck 4728 node4728 = true := by
  cega

/-- The fields `13` to `24` of the node `4728` pass. -/
theorem node4728_second : fieldsCheck 13 12 4728 node4728 = true := by
  cega

/-- The stored value of the node `4729`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4729 : ℕ :=
  consChunk 288 0x7ffffffffffff8a61ad8b8657fffffffffffd558208a5d21800000000000287ec4aefa92 <|
  consChunk 288 0x7ffffffffffff9678ce0ee90800000000000093163d335b4800000000000014b6f0b0411 <|
  consChunk 288 0x800000000000040209602e467ffffffffffffe6fd583401e7fffffffffffffb2ef20b86d <|
  consChunk 288 0x800000000000010a9dfb160a7ffffffffffffff8bc6691b87ffffffffffffc373c636cf5 <|
  consChunk 288 0x80000000000001da3c4611fb80000000000000919205092a7ffffffffffffda584df8e4b <|
  consChunk 288 0x7ffffffffffffebfc3e54b8f7ffffffffffffea04d9fe897800000000000007bfdaca43c <|
  consChunk 288 0x7ffffffffffffea3f423bf097fffffffffffffbd48d5c01480000000000000d7c3b625fe <|
  consChunk 288 0x80000000000000f38957f4477fffffffffffffeed14c6ec580000000000001024cd5b658 <|
  consChunk 288 0x800000052c59c4a54c4ad4d9800000033f9f74cd89d467fb7ffffffffffffe7f9c6a83b7 <|
  consChunk 288 0x80000000c7c3dd41dcd2c29d800000013119cd8a447b286a8000000304685f354614cd42 <|
  consChunk 288 0x80000000075ab5ae1d6571e6800000004ccb8d9e07ea91a5800000009aacebde7910ec5e <|
  consChunk 288 0x800000000e5476fa421ad82280000000241581dc449eb3d9800000003084e5d8f78e0bff <|
  consChunk 288 0x80000000055fd3a72325e96f800000000920e16dad1850ef80000000046f1536e6cc0875 <|
  consChunk 288 0x8000000005b821674f00ff1d80000000000b87972f1a40fd800000000870a0a31ff1d6ca <|
  consChunk 288 0x800000000246c846dfa088aa800000000343ae87a54146578000000000f101f8e4743ba1 <|
  consChunk 288 0x800000000003dd26df970540800000000328c5681761741880000000004027a998ff6288 <|
  consChunk 288 0x800000000000007422c856ac80000000002b0c1f286d73a6800000000197e582bdccffca <|
  0x800000000011e702d115d8fa800000000012007ee49a8854800000000000000062c47928

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4729` pass. -/
theorem node4729_first : firstCheck 4729 node4729 = true := by
  cega

/-- The fields `13` to `24` of the node `4729` pass. -/
theorem node4729_second : fieldsCheck 13 12 4729 node4729 = true := by
  cega

/-- The stored value of the node `4730`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4730 : ℕ :=
  consChunk 288 0x7ffffffffffff84b3ae31bc37fffffffffffd4244b9056858000000000002944d94a49fb <|
  consChunk 288 0x7ffffffffffff936edc76ba2800000000000099177c6b498800000000000018535466f92 <|
  consChunk 288 0x80000000000004372f59c5de7ffffffffffffe5696e0fa5a7fffffffffffffc4a9790b86 <|
  consChunk 288 0x80000000000001035e6c613e7ffffffffffffffc7b446acb7ffffffffffffc22db79ff56 <|
  consChunk 288 0x80000000000001e64556987e8000000000000098d692733c7ffffffffffffd84bf2f0669 <|
  consChunk 288 0x7ffffffffffffeb7636f671e7ffffffffffffe9965d74ddd80000000000000743116e3a2 <|
  consChunk 288 0x7ffffffffffffe9b4f06d9ca7fffffffffffffab5ca4589f80000000000000dac8db2007 <|
  consChunk 288 0x80000000000000f43c519e467ffffffffffffffae9dd2e58800000000000010d5a302fbd <|
  consChunk 288 0x800000053704af5943f40b668000000343dbf9dab66bec697ffffffffffffe75ea84444f <|
  consChunk 288 0x80000000c8efa71be9fe48d98000000131977f212c6cdfbe80000003065d54aafa7f9fab <|
  consChunk 288 0x800000000765623fcc8b7c2b800000004cdbbe422eb9203c800000009b2d630ee5cc474f <|
  consChunk 288 0x800000000e51f722dc8e65c7800000002430c60c307486478000000030d698a752e72a81 <|
  consChunk 288 0x800000000563467ffc57ec2a800000000939f0f31b866e5280000000046fcd4d327aac20 <|
  consChunk 288 0x8000000005b92982e146ace880000000000b0191e9d0943f80000000087846e06786f414 <|
  consChunk 288 0x80000000024c211f536f5f158000000003470ed7d4cac11e8000000000efac3827febd7e <|
  consChunk 288 0x800000000003a1377565908780000000032c24526d88186780000000003fde31dde5f51c <|
  consChunk 288 0x800000000000007718f09d9a80000000002c7352f1cbc2ac8000000001970e99e003b031 <|
  0x800000000011fd720861841780000000001216f841a75569800000000000000064584edb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4730` pass. -/
theorem node4730_first : firstCheck 4730 node4730 = true := by
  cega

/-- The fields `13` to `24` of the node `4730` pass. -/
theorem node4730_second : fieldsCheck 13 12 4730 node4730 = true := by
  cega

/-- The stored value of the node `4731`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4731 : ℕ :=
  consChunk 288 0x7ffffffffffff7e9d0a63d7f7fffffffffffd2e30f8832358000000000002a12fcccbfc0 <|
  consChunk 288 0x7ffffffffffff90391ae9c8380000000000009f66a18c1c780000000000001c36ddba10d <|
  consChunk 288 0x800000000000046eec54be037ffffffffffffe3bf98ff2347fffffffffffffd88d68b160 <|
  consChunk 288 0x80000000000000fb2be46ccc800000000000000148a7f4e07ffffffffffffc0d999b4cfc <|
  consChunk 288 0x80000000000001f28b4d0b2080000000000000a0b0caef947ffffffffffffd6298d14b6c <|
  consChunk 288 0x7ffffffffffffeaf5c23c5007ffffffffffffe91f1ab86ed800000000000006bea055de6 <|
  consChunk 288 0x7ffffffffffffe92d5b8d0b77fffffffffffff9853c1d47580000000000000de0c6e9c45 <|
  consChunk 288 0x80000000000000f53f4494048000000000000007b31b4bd6800000000000011888171c9f <|
  consChunk 288 0x8000000541e78a47677878d68000000348310ba18b00b3727ffffffffffffe6c7058f1f0 <|
  consChunk 288 0x80000000ca216ca107a37ae28000000132186ebeb3f3b316800000030856a3977bf4382d <|
  consChunk 288 0x8000000007709b7ce1b16e09800000004cec8cc98ee140da800000009bae7e89e264cb9b <|
  consChunk 288 0x800000000e4fa7c99351b55180000000244b9c81d55c9cfc80000000312a185c51f9df23 <|
  consChunk 288 0x800000000566c8f0e7e0b732800000000953b03987119838800000000470abe37f456a9f <|
  consChunk 288 0x8000000005ba3e509a937fc680000000000a83995af7722280000000087f95f7fa91b62a <|
  consChunk 288 0x800000000251d6c0374dd3fb80000000034a6f781ef6692c8000000000ee58e9f3c72e33 <|
  consChunk 288 0x80000000000378ed4bf7baa380000000032f54726fff8a0480000000003f905fcdd1c2c2 <|
  consChunk 288 0x800000000000007a24ca9d1780000000002dcbdf5eede745800000000196466be93c50ad <|
  0x80000000001214111b8297218000000000122d9f5eb0987d800000000000000065efff09

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4731` pass. -/
theorem node4731_first : firstCheck 4731 node4731 = true := by
  cega

/-- The fields `13` to `24` of the node `4731` pass. -/
theorem node4731_second : fieldsCheck 13 12 4731 node4731 = true := by
  cega

/-- The stored value of the node `4732`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4732 : ℕ :=
  consChunk 288 0x7ffffffffffff7818fe2ba707fffffffffffd193e4042a058000000000002ae98b991b58 <|
  consChunk 288 0x7ffffffffffff8cd59e14a9e8000000000000a606e64c87480000000000002064cc63296 <|
  consChunk 288 0x80000000000004a9595034997ffffffffffffe1ff007b07d7fffffffffffffeeb87e8141 <|
  consChunk 288 0x80000000000000f1fac5e7ac8000000000000007365413517ffffffffffffbf76c489bae <|
  consChunk 288 0x80000000000001ff0fded40a80000000000000a927de022c7ffffffffffffd3f086e9722 <|
  consChunk 288 0x7ffffffffffffea7b86316e27ffffffffffffe89e747867e800000000000006325b232b3 <|
  consChunk 288 0x7ffffffffffffe8a8f376b0e7fffffffffffff8426f29f9080000000000000e191e00f58 <|
  consChunk 288 0x80000000000000f69bc72f8e80000000000000152fa5ef608000000000000123d57fbf1d <|
  consChunk 288 0x800000054d045071fa33e5aa800000034c9f7771124aff207ffffffffffffe63364e957d <|
  consChunk 288 0x80000000cb5970c7b34807d680000001329ce07ec1ba53fe800000030a54c9d782838fca <|
  consChunk 288 0x80000000077c67f27f714d03800000004cfe0bf103dac30b800000009c305556ed07abe8 <|
  consChunk 288 0x800000000e4d8e7439e7b134800000002466092fe4256a9680000000317f73f64fa4d85e <|
  consChunk 288 0x80000000056a5c1e06435afa80000000096e20d577543fa1800000000471b3bb0dba5081 <|
  consChunk 288 0x8000000005bb62e36e3f47d380000000000a0e8574f8491d8000000008868d776bd7f750 <|
  consChunk 288 0x800000000257ebb19fa1803580000000034dd08460d157768000000000ed0774a68a88c0 <|
  consChunk 288 0x8000000000036649d730e3c080000000033254985ec4be9f80000000003f3d37a3cf832b <|
  consChunk 288 0x800000000000007d47020cb380000000002f13a708d57ef98000000001958f07c8ab7873 <|
  0x8000000000122ae17b0afd338000000000124475949bcec98000000000000000678b7661

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4732` pass. -/
theorem node4732_first : firstCheck 4732 node4732 = true := by
  cega

/-- The fields `13` to `24` of the node `4732` pass. -/
theorem node4732_second : fieldsCheck 13 12 4732 node4732 = true := by
  cega

/-- The stored value of the node `4733`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4733 : ℕ :=
  consChunk 288 0x7ffffffffffff7122c39911a7fffffffffffd0363ecf1eab8000000000002bc8e32f8516 <|
  consChunk 288 0x7ffffffffffff894286da0438000000000000acfb8052488800000000000024e05b55dd6 <|
  consChunk 288 0x80000000000004e68e8996017ffffffffffffe026cf1f036800000000000000747e44416 <|
  consChunk 288 0x80000000000000e7bfc2c495800000000000000e55d188a57ffffffffffffbe049d5e98b <|
  consChunk 288 0x800000000000020bd431631180000000000000b2433961937ffffffffffffd1a057e4690 <|
  consChunk 288 0x7ffffffffffffea0827e16ba7ffffffffffffe813cc39a6a8000000000000059e119bcf9 <|
  consChunk 288 0x7ffffffffffffe82831b7f017fffffffffffff6ecfa21ac780000000000000e55cc38050 <|
  consChunk 288 0x80000000000000f85bbe5c3580000000000000236215108e800000000000012f41368604 <|
  consChunk 288 0x80000005585cfdaeb96d119f80000003512805bb5db7b22c7ffffffffffffe5a44dbc516 <|
  consChunk 288 0x80000000cc97f61384143e24800000013325196afe7a2d33800000030c5846a89fe5eacb <|
  consChunk 288 0x800000000788ce36a9067bff800000004d104efa8ed2806c800000009cb2fd5d1f758539 <|
  consChunk 288 0x800000000e4bb0dede0a1b238000000024800f87b6cf93608000000031d6b9ebccf8d8c4 <|
  consChunk 288 0x80000000056e01326c7823a980000000098943e44b0a548e800000000472e7c4705bb49e <|
  consChunk 288 0x8000000005bc9a4f75311d94800000000009a32a5e19d29380000000088d2ce3e0ab3f57 <|
  consChunk 288 0x80000000025e6252ecc6016f80000000035132163330f5f28000000000ebb75afbb1305d <|
  consChunk 288 0x8000000000036b46d7a2f59180000000033523af4f0e9bac80000000003ee3afe01710a2 <|
  consChunk 288 0x80000000000000808047f7f980000000003048a4633bcb5b800000000194ea7a49bce89e <|
  0x80000000001241e4a0a638de8000000000125b7c44aaaa998000000000000000692aa02e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4733` pass. -/
theorem node4733_first : firstCheck 4733 node4733 = true := by
  cega

/-- The fields `13` to `24` of the node `4733` pass. -/
theorem node4733_second : fieldsCheck 13 12 4733 node4733 = true := by
  cega

/-- The stored value of the node `4734`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4734 : ℕ :=
  consChunk 288 0x7ffffffffffff69b593639b87fffffffffffcec993f6c9ea8000000000002cb1622e4c34 <|
  consChunk 288 0x7ffffffffffff857e02d85dc8000000000000b447a0adb40800000000000029acc03d99a <|
  consChunk 288 0x8000000000000526a3735f587ffffffffffffde3632d51d98000000000000022585b0136 <|
  consChunk 288 0x80000000000000dc6fdfd5238000000000000016b86cd58f7ffffffffffffbc8296d820c <|
  consChunk 288 0x8000000000000218d8d9674b80000000000000bc0a8982bd7ffffffffffffcf3884f05fc <|
  consChunk 288 0x7ffffffffffffe99c4b3e9197ffffffffffffe77e824ccd0800000000000005018fc25f9 <|
  consChunk 288 0x7ffffffffffffe7ab99ac94c7fffffffffffff5847ebdfdb80000000000000e970d25e04 <|
  consChunk 288 0x80000000000000fa895caf7080000000000000324cf39f10800000000000013ac9e2516f <|
  consChunk 288 0x8000000563f38c7328478ee68000000355cb797a37ed2d767ffffffffffffe51a4831d90 <|
  consChunk 288 0x80000000cddd3d8abb57d97c8000000133b15db0a61a7747800000030e6197adb8465726 <|
  consChunk 288 0x800000000795d4d76e40813a800000004d2369101ce59f06800000009d368a9d8c82c8ef <|
  consChunk 288 0x800000000e4a14d9c2fdbb9c800000002499b2473080e5e080000000322ff7bec6362857 <|
  consChunk 288 0x800000000571b95e23b6e14a8000000009a519ef8c872de48000000004744b095e1c48dd <|
  consChunk 288 0x8000000005bde7a45a821233800000000009425aca1f95c880000000089373aa4d9cbdca <|
  consChunk 288 0x8000000002653cc8d26b86b28000000003549442698b018c8000000000ea683801ea474d <|
  consChunk 288 0x80000000000389d4109b8c40800000000337c0b8b145ec2f80000000003e82b69221c41e <|
  consChunk 288 0x8000000000000083d152e2e380000000003168ecd3e40f4f8000000001945acdbaebba5b <|
  0x800000000012591c0e61e46480000000001272b4d7bee28380000000000000006b01f42c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4734` pass. -/
theorem node4734_first : firstCheck 4734 node4734 = true := by
  cega

/-- The fields `13` to `24` of the node `4734` pass. -/
theorem node4734_second : fieldsCheck 13 12 4734 node4734 = true := by
  cega

/-- The stored value of the node `4735`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4735 : ℕ :=
  consChunk 288 0x7ffffffffffff61cc9e7aa3e7fffffffffffcd4d5565e3ef8000000000002da368c13757 <|
  consChunk 288 0x7ffffffffffff81864761a0c8000000000000bbee79360e080000000000002ecd3147f55 <|
  consChunk 288 0x8000000000000569aef5b2c97ffffffffffffdc2c5b40d028000000000000040068617e7 <|
  consChunk 288 0x80000000000000d00056f68580000000000000206f68674b7ffffffffffffbaf02d214e6 <|
  consChunk 288 0x80000000000002261e00a22c80000000000000c685b8a13b7ffffffffffffccb89e23b77 <|
  consChunk 288 0x7ffffffffffffe93894d36657ffffffffffffe6ddf4716f88000000000000045c9f0f30b <|
  consChunk 288 0x7ffffffffffffe733b79e3bf7fffffffffffff408a8af93280000000000000edd1eb4937 <|
  consChunk 288 0x80000000000000fd2f28382c8000000000000041f2a9ebe180000000000001466e16695d <|
  consChunk 288 0x800000056fc9f719b1ab0f2d800000035a8a925068fbef867ffffffffffffe495ddad47e <|
  consChunk 288 0x80000000cf298675249c0a5b800000013441ef93074aad918000000310713764e9fc70d4 <|
  consChunk 288 0x8000000007a38254ed6ea37a800000004d376cd9df2ae76c800000009dbb0efe5caf8bb7 <|
  consChunk 288 0x800000000e48c0325c3aaf708000000024b2f3789711180d80000000328b39d64c23c137 <|
  consChunk 288 0x80000000057585d58644fc868000000009c1a2e5db75a527800000000475e097de951e31 <|
  consChunk 288 0x8000000005bf4dee29d8ba82800000000008ecea66a7b494800000000899611e6495f853 <|
  consChunk 288 0x80000000026c7cef4f27582b800000000357f7180a9a74b38000000000e919b86560269e <|
  consChunk 288 0x800000000003c3d4615e35ff80000000033a2acc17f5614f80000000003e19390c8da5f0 <|
  consChunk 288 0x80000000000000873adeeebb80000000003272b1a3716c1a800000000193e20b8174f9e7 <|
  0x80000000001270894e00dbaa8000000000128a20bda8987380000000000000006ce46491

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4735` pass. -/
theorem node4735_first : firstCheck 4735 node4735 = true := by
  cega

/-- The fields `13` to `24` of the node `4735` pass. -/
theorem node4735_second : fieldsCheck 13 12 4735 node4735 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

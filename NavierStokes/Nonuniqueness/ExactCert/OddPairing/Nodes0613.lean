/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0601
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4904` to `4911` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4904` to `4911`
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

* `node4904` to `node4911`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4904_first`, `_second` to `node4911_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4904`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4904 : ℕ :=
  consChunk 288 0x7ffffffffff75bc0d1b24c487ffffffffff1334d80d3ee4580000000000a24a8b351f30a <|
  consChunk 288 0x7ffffffffffc59226dcdf09b8000000000056ca92fc504ff8000000000059a4315ff7e6a <|
  consChunk 288 0x8000000000025e4febd193ec7ffffffffffed4be31349f658000000000031d4cd323a527 <|
  consChunk 288 0x7fffffffffff701b1e0038db8000000000017bf26e24bf797ffffffffffe2b467653486b <|
  consChunk 288 0x800000000000f586f7fe60b1800000000000b8774b5433537ffffffffffef779e27203d6 <|
  consChunk 288 0x800000000000437ee2b9e93d7fffffffffff23bb44cacd8f7fffffffffffe42f7c7505ac <|
  consChunk 288 0x800000000000211485eac1d77fffffffffff6c8de1d47f228000000000007b22e2c9ee5c <|
  consChunk 288 0x8000000000006483cf7aceb18000000000001cf8f6d24e128000000000009a2e15bf75f2 <|
  consChunk 288 0x800000674328d048f3fea9b08000002b95308573837846607ffffffffffffa7296fb7d86 <|
  consChunk 288 0x8000000dcc2bcc70ceab52be8000000f7d944abc27bd7150800000254e5b999403cfad78 <|
  consChunk 288 0x80000000ceb11ba0d308471b800000043e095f649ff8bbae8000000707f81ecefb3bcbe8 <|
  consChunk 288 0x80000000febd0f2bc8e5cef1800000018c3c6bdfcc9eef2880000002f05e8a717fadfc1b <|
  consChunk 288 0x8000000047e0b31c6e87bbf180000000788457de846f6c168000000047fcd7c50ab5cbe6 <|
  consChunk 288 0x80000000661bdc68d6b015fd8000000000651b4e4f52836a80000000655fb5b3d4419dbe <|
  consChunk 288 0x800000002075dc87814a972d8000000020e9a4c648c69a15800000000abfcd8da6c3dd26 <|
  consChunk 288 0x80000000014a32effa3ad0a68000000031c81461a841b696800000000139c3a517477323 <|
  consChunk 288 0x8000000000002fb0e0a2452680000000003da7f5ef1df0ad8000000012a5ad4ebde19bb6 <|
  0x800000000045a3efd660b54a80000000004316f46f4f0f738000000000000006c08ed3c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4904` pass. -/
theorem node4904_first : firstCheck 4904 node4904 = true := by
  cega

/-- The fields `13` to `24` of the node `4904` pass. -/
theorem node4904_second : fieldsCheck 13 12 4904 node4904 = true := by
  cega

/-- The stored value of the node `4905`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4905 : ℕ :=
  consChunk 288 0x7ffffffffff7225049ae14627ffffffffff0cb90c9d5050480000000000a705c1e6a9c6f <|
  consChunk 288 0x7ffffffffffc4145f5dbf741800000000005921a31d36c4e800000000005bf4ed4cd1630 <|
  consChunk 288 0x8000000000026e1f63880b2f7ffffffffffeccf04b57900780000000000332aee658cdba <|
  consChunk 288 0x7fffffffffff6d26e7de826e80000000000186670b7f560a7ffffffffffe1f080f837acd <|
  consChunk 288 0x800000000000fc3def7477e4800000000000bd14836ceecc7ffffffffffef05c1c85a5fe <|
  consChunk 288 0x8000000000004541dbddc57c7fffffffffff1e1481154c717fffffffffffe2fd77271665 <|
  consChunk 288 0x800000000000226a6aceb9b57fffffffffff685e7c7b8ddd8000000000007e077dad27b0 <|
  consChunk 288 0x8000000000006720ed73848d8000000000001d98c09ed5de8000000000009e254ce587ad <|
  consChunk 288 0x80000069bda1677b8cccf2908000002cdf9add81d2a81af87ffffffffffffa7ac66fcef9 <|
  consChunk 288 0x8000000e1a3cda66c30e78668000000fc8df5f39336a76a880000025f9902ae659973ce0 <|
  consChunk 288 0x80000000d217912f6e58aa578000000457869fa5816839c380000007259726dec03f5006 <|
  consChunk 288 0x800000010516ddba9e7e65458000000194300d8becdcc5eb80000002fdcc1093036a8928 <|
  consChunk 288 0x80000000490d40eb02a28d1c800000007abda36883b7896b80000000484af07bf2fe3f5b <|
  consChunk 288 0x8000000067d12ed38c04669a80000000006b6dfd90e55e288000000068328794964d23e0 <|
  consChunk 288 0x8000000021658eb44bea199b80000000215dd7606d0ef4f5800000000accca430431450a <|
  consChunk 288 0x800000000153c6261e91d5df8000000032bfabdad2081cb580000000014629813b4eb167 <|
  consChunk 288 0x80000000000031101606896780000000003d73ae92001eb18000000012e79fef435b2927 <|
  0x80000000004680ff49a46e9e800000000043e923697805398000000000000006d9a9fd60

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4905` pass. -/
theorem node4905_first : firstCheck 4905 node4905 = true := by
  cega

/-- The fields `13` to `24` of the node `4905` pass. -/
theorem node4905_second : fieldsCheck 13 12 4905 node4905 = true := by
  cega

/-- The stored value of the node `4906`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4906 : ℕ :=
  consChunk 288 0x7ffffffffff6eabc9ed224447ffffffffff0664f1552508280000000000abb1955b30be3 <|
  consChunk 288 0x7ffffffffffc2a4796812df3800000000005b6945d35f143800000000005e32a5e961c94 <|
  consChunk 288 0x8000000000027d66e2c158047ffffffffffec572d3624296800000000003479116bcfda6 <|
  consChunk 288 0x7fffffffffff6a7674224e7f800000000001909fd3cb68d17ffffffffffe1322e69604d4 <|
  consChunk 288 0x80000000000102d184a776a6800000000000c1843161d4537ffffffffffee96c43d64889 <|
  consChunk 288 0x80000000000046f2af985ff57fffffffffff18a358e431e87fffffffffffe1c1e5991383 <|
  consChunk 288 0x80000000000023c52773e4f77fffffffffff643eea03775280000000000080cb05989703 <|
  consChunk 288 0x80000000000069ab3b350d138000000000001e2fb66d2842800000000000a1f7bdf0288a <|
  consChunk 288 0x8000006c1d25c433ce8a72908000002e232addc753bd79187ffffffffffffa853c21d0f4 <|
  consChunk 288 0x8000000e64793219d3df7184800000100f530307ee4dfea08000002698f9aabab933edd0 <|
  consChunk 288 0x80000000d5300cd6d2e07535800000046feeb79c673b27678000000740dd35ceb0377f2a <|
  consChunk 288 0x800000010b2eb7eadaa6b7d9800000019bb2b93bbcbe0276800000030a45d33b5394c363 <|
  consChunk 288 0x800000004a20e620789413a3800000007cd7dc59969f9b1a8000000048769dded1efa40a <|
  consChunk 288 0x800000006961be205409cc808000000000723aaa734e3b20800000006aeeabf6118766be <|
  consChunk 288 0x8000000022514444e702404d8000000021c6462c33c8220a800000000ad5f8bdb0b2e824 <|
  consChunk 288 0x80000000015d026ddaf0ba678000000033a4246002e86bab800000000152eca4abd95d54 <|
  consChunk 288 0x80000000000032762d81414f80000000003d109dc8833ec980000000132588022889a3fc <|
  0x80000000004750d2e92bca33800000000044ae56ce6bbd7f8000000000000006f2b01f33

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4906` pass. -/
theorem node4906_first : firstCheck 4906 node4906 = true := by
  cega

/-- The fields `13` to `24` of the node `4906` pass. -/
theorem node4906_second : fieldsCheck 13 12 4906 node4906 = true := by
  cega

/-- The stored value of the node `4907`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4907 : ℕ :=
  consChunk 288 0x7ffffffffff6b55b5d0852a97ffffffffff004192a8ef31280000000000b0483346cef79 <|
  consChunk 288 0x7ffffffffffc144c3d28dc73800000000005d9e2f08e0736800000000006059e6449ca0b <|
  consChunk 288 0x8000000000028c0e4fe98c397ffffffffffebe52c5c3926e8000000000035bd63811f199 <|
  consChunk 288 0x7fffffffffff6811011f0b028000000000019a8e15a0b1d77ffffffffffe07a82e40fe96 <|
  consChunk 288 0x80000000000109384ce4b223800000000000c5beecc57d4c7ffffffffffee2b355235c04 <|
  consChunk 288 0x800000000000488efffc2dcb7fffffffffff1370cbfcfaa07fffffffffffe07cf877c501 <|
  consChunk 288 0x8000000000002524181683017fffffffffff6034200d50c28000000000008368952c5953 <|
  consChunk 288 0x8000000000006c1f916455458000000000001ebc7df30450800000000000a59ec4a36243 <|
  consChunk 288 0x8000006e5e355dbfd861b8008000002f5e46f3cd21cb4b687ffffffffffffa924005be3a <|
  consChunk 288 0x8000000eaa6fe0d6184f57f080000010507863d734d39644800000272b8791b5526a1b20 <|
  consChunk 288 0x80000000d7f49a37a351e66f80000004871df50cd8a3f79d80000007599879d8e8e4de68 <|
  consChunk 288 0x8000000110fbb7f2b82c1c5180000001a2b87f372421340b8000000315b63f14ef3b89bc <|
  consChunk 288 0x800000004b19a1fc37fca6d3800000007ecfd2a9e62f12c580000000487eb718171431d3 <|
  consChunk 288 0x800000006acaaded40c10fc28000000000798794901f0794800000006d903c5125f9fcee <|
  consChunk 288 0x800000002337da281c18ea71800000002222181d77030ac2800000000adb3d17b5768434 <|
  consChunk 288 0x800000000165d42729f59e80800000003473e08946610da08000000001600abb23c4f8c6 <|
  consChunk 288 0x80000000000033e2db12ff0d80000000003c7f3df3397c2080000000135f05c295c8c94b <|
  0x80000000004812bd12b4efe780000000004565e70fd1c3fe80000000000000070b9c7bc4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4907` pass. -/
theorem node4907_first : firstCheck 4907 node4907 = true := by
  cega

/-- The fields `13` to `24` of the node `4907` pass. -/
theorem node4907_second : fieldsCheck 13 12 4907 node4907 = true := by
  cega

/-- The stored value of the node `4908`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4908 : ℕ :=
  consChunk 288 0x7ffffffffff682849373a47a7fffffffffefa58507f3b41c80000000000b4c384d847790 <|
  consChunk 288 0x7ffffffffffbff79d4478915800000000005fbcf5af334758000000000062671eeb76016 <|
  consChunk 288 0x80000000000299fce3b0ae107ffffffffffeb79d6c5649e98000000000036f600a2df35f <|
  consChunk 288 0x7fffffffffff65fdd1f881f0800000000001a422931814c67ffffffffffdfca9aac40ead <|
  consChunk 288 0x8000000000010f6875fdf936800000000000c9bd1d393a1b7ffffffffffedc3a9a913a55 <|
  consChunk 288 0x8000000000004a146cfd19317fffffffffff0e860ff221a37fffffffffffdf2ef4d06cd8 <|
  consChunk 288 0x800000000000268689049a787fffffffffff5c4359cabd1480000000000085db2a5349b8 <|
  consChunk 288 0x8000000000006e7aab614adb8000000000001f3daab622cf800000000000a91395678b4a <|
  consChunk 288 0x800000707d4b8aceb09ffbe0800000308f4a9a3f49f66dd07ffffffffffffaa2139208e8 <|
  consChunk 288 0x8000000eebaff8f108d58ef0800000108bd9fe1f69e60d0080000027b02cd4ff44c7aa18 <|
  consChunk 288 0x80000000da5f708acf1d0af7800000049cf07ceeb0ade94f800000076f981821391eb6be <|
  consChunk 288 0x800000011674ea78b337bc8b80000001a9357f75d66de5388000000320081242f137d4c9 <|
  consChunk 288 0x800000004bf57f4b8862475b8000000080a257c132101bcb80000000486239149aeace83 <|
  consChunk 288 0x800000006c09356a11bfd4e88000000000815aaee6a67f81800000007013436c7108a735 <|
  consChunk 288 0x8000000024182240ab1ee3158000000022707aef79a0c6cc800000000adc7e88cc1b6074 <|
  consChunk 288 0x80000000016e271f3332fcae80000000352d4ecf8322d62c80000000016d80b911b2e412 <|
  consChunk 288 0x8000000000003555c87f3b8680000000003bc06be2c8319a800000001393b87833e14b48 <|
  0x800000000048c611b6c247fb8000000000460f2e4b73d8358000000000000007246a2f79

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4908` pass. -/
theorem node4908_first : firstCheck 4908 node4908 = true := by
  cega

/-- The fields `13` to `24` of the node `4908` pass. -/
theorem node4908_second : fieldsCheck 13 12 4908 node4908 = true := by
  cega

/-- The stored value of the node `4909`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4909 : ℕ :=
  consChunk 288 0x7ffffffffff65292747aaa497fffffffffef4b2d55e1a4e880000000000b91d33ed26604 <|
  consChunk 288 0x7ffffffffffbebf71a29eea88000000000061c21727338fd800000000006456a984390fc <|
  consChunk 288 0x800000000002a719445db6747ffffffffffeb1604e31948f800000000003820f542cc70d <|
  consChunk 288 0x7fffffffffff64442395a1ff800000000001ad4d91715c587ffffffffffdf239a23d9bc8 <|
  consChunk 288 0x8000000000011557cf419ee0800000000000cd77032989ec7ffffffffffed60ba4c9ae42 <|
  consChunk 288 0x8000000000004b8096b73ef57fffffffffff09ec84e6dc6e7fffffffffffddd835c8e4d8 <|
  consChunk 288 0x80000000000027ebb5be2cc57fffffffffff587215a79950800000000000881dac13611d <|
  consChunk 288 0x80000000000070b9285e34948000000000001fb1bf8c88ad800000000000ac4f46b9f60f <|
  consChunk 288 0x8000007276e4c19cba7a61e080000031b48857d03407d7f07ffffffffffffab4efb890d0 <|
  consChunk 288 0x8000000f27c93da24135ccc080000010c1045bee4f8ec2a48000002825e1c0ca49acb348 <|
  consChunk 288 0x80000000dc6afdcaad79819080000004b1427b0383bd0af48000000782ac81c15c5036d8 <|
  consChunk 288 0x800000011b915b4958db5a4e80000001af1df8f94c9fa839800000032926802f70380f4f <|
  consChunk 288 0x800000004cb2985077d8f20480000000824c41ba47096da2800000004820498747a8cd4c <|
  consChunk 288 0x800000006d1aa4a1d8d68afa800000000089b98b4adeeb18800000007273c250f81151c4 <|
  consChunk 288 0x8000000024f0e41ea954bc5d8000000022b0a4d9cbb5f626800000000ad9a768018676df <|
  consChunk 288 0x800000000175e6c44bc56b2e8000000035ceecce8c96178480000000017b4ad795e42c0b <|
  consChunk 288 0x80000000000036ce9504ea2e80000000003ad56ae6becb418000000013c33eb48a29a126 <|
  0x8000000000496a26d0203493800000000046a988be7e6c1380000000000000073d142f2a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4909` pass. -/
theorem node4909_first : firstCheck 4909 node4909 = true := by
  cega

/-- The fields `13` to `24` of the node `4909` pass. -/
theorem node4909_second : fieldsCheck 13 12 4909 node4909 = true := by
  cega

/-- The stored value of the node `4910`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4910 : ℕ :=
  consChunk 288 0x7ffffffffff625e0ec37c92f7fffffffffeef5b0c689f97e80000000000bd4eb0fc3a41b <|
  consChunk 288 0x7ffffffffffbd9eb73a580db8000000000063a9fb0eb2eeb800000000006624ccd7709fd <|
  consChunk 288 0x800000000002b349a3a7a7a77ffffffffffeaba91e2e74e280000000000393c4037ce100 <|
  consChunk 288 0x7fffffffffff62eb212ceefa800000000001b5feea773c5c7ffffffffffde86acabd6940 <|
  consChunk 288 0x8000000000011afbd3d5c5c7800000000000d0e4c15e20987ffffffffffed03042fdd441 <|
  consChunk 288 0x8000000000004cd11fae3dad7fffffffffff05ada97d619d7fffffffffffdc792e2d3759 <|
  consChunk 288 0x8000000000002952c81f1d337fffffffffff54c611fda4ba8000000000008a2af0ed7873 <|
  consChunk 288 0x80000000000072d78cea93e1800000000000201730a12a78800000000000af4adb32a646 <|
  consChunk 288 0x8000007447842b4e20a9f1e080000032cc4bf6cf961aa4907ffffffffffffacb0316f833 <|
  consChunk 288 0x8000000f5e4cda50c59e1bec80000010ef86dc1905ba0df8800000288ba5ebe33f863fb8 <|
  consChunk 288 0x80000000de11f25febced6ce80000004c3f054acc6b1669e8000000792a7cc40db13e8ee <|
  consChunk 288 0x80000001204823224a2bb40980000001b46659f4bdf50ddc8000000330fd572270b3bf5f <|
  consChunk 288 0x800000004d4f1acacbe960f48000000083ca6ecfcbb5fca28000000047b839d9043cd96b <|
  consChunk 288 0x800000006dfc69f4c29ff0c4800000000092a94548598b038000000074adb5be5995f8f7 <|
  consChunk 288 0x8000000025c0dddf5dac879a8000000022e1d64e156faab2800000000ad2a527745db68f <|
  consChunk 288 0x80000000017cfe5f35439e558000000036574aa2d38d4a8f8000000001896490985d918c <|
  consChunk 288 0x800000000000384cd521788d800000000039bfe892bf9fc98000000013ed36960a03ab5a <|
  0x800000000049fe54da092681800000000047345537def0ec800000000000000755954b95

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4910` pass. -/
theorem node4910_first : firstCheck 4910 node4910 = true := by
  cega

/-- The fields `13` to `24` of the node `4910` pass. -/
theorem node4910_second : fieldsCheck 13 12 4910 node4910 = true := by
  cega

/-- The stored value of the node `4911`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4911 : ℕ :=
  consChunk 288 0x7ffffffffff5fccd2d57dba17fffffffffeea5b161ef2e7780000000000c15139b6ca3d6 <|
  consChunk 288 0x7ffffffffffbc97eba651dc1800000000006570f775efe1d8000000000067cdc14ef69f6 <|
  consChunk 288 0x800000000002be73df26f3847ffffffffffea685a81d62bc800000000003a45d4f21cc82 <|
  consChunk 288 0x7fffffffffff61f9d8574515800000000001be261f95f1d47ffffffffffddf5035ab5dcc <|
  consChunk 288 0x8000000000012049b6891982800000000000d3fe675c96667ffffffffffecab2797b34ff <|
  consChunk 288 0x8000000000004e03af24cd4c7fffffffffff01d30df629157fffffffffffdb1269d06adc <|
  consChunk 288 0x8000000000002abad7928f427fffffffffff5145489fe4b78000000000008bfdc5d29f25 <|
  consChunk 288 0x80000000000074d2451fea90800000000000206c65f66756800000000000b1ff4c031ce7 <|
  consChunk 288 0x80000075ebb9948a4c1ae0a080000033d4dcf950470291707ffffffffffffae470802f58 <|
  consChunk 288 0x8000000f8ece27c0a876387c8000001116f4858f7b7cbb5080000028e0824714161679e0 <|
  consChunk 288 0x80000000df4f4d7b12a0608e80000004d4d6e0afb1843a38800000079f5e0f4afdd35d14 <|
  consChunk 288 0x80000001249076de02e79bb280000001b90351be10c35dd6800000033779286e40b4d656 <|
  consChunk 288 0x800000004dc94c1cab8e943a800000008519c95115e678e68000000047298a2883344174 <|
  consChunk 288 0x800000006eac17cf3f333c6880000000009c2e6b202a10898000000076bd1c56f39a37a4 <|
  consChunk 288 0x800000002686c555ab5937208000000023035bbe2eaa0094800000000ac76858ca5f2eb0 <|
  consChunk 288 0x800000000183594f4dd35b878000000036c50e5ebb6f1d6f800000000197c89865f9ba21 <|
  consChunk 288 0x80000000000039d0125f68e980000000003881fe813bb8b28000000014113e1da8301df4 <|
  0x80000000004a81f7461f6abe800000000047aef58b2d3b5180000000000000076de83069

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4911` pass. -/
theorem node4911_first : firstCheck 4911 node4911 = true := by
  cega

/-- The fields `13` to `24` of the node `4911` pass. -/
theorem node4911_second : fieldsCheck 13 12 4911 node4911 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

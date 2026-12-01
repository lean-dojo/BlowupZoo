/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0554
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4528` to `4535` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4528` to `4535`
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

* `node4528` to `node4535`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4528_first`, `_second` to `node4535_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4528`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4528 : ℕ :=
  consChunk 288 0x7fffffffffffff4a7ffccbe07fffffffffffff9c150068ac7fffffffffffff83afc9c25d <|
  consChunk 288 0x80000000000000174a7a22657fffffffffffffc1379207638000000000000028de8c4cc0 <|
  consChunk 288 0x8000000000000029dbe2232c7fffffffffffffec7d1002cb800000000000003abff9911b <|
  consChunk 288 0x8000000000000002da729dbc7fffffffffffffe30681aa548000000000000013d52da55e <|
  consChunk 288 0x800000000000001e7d5485ad800000000000000a974e05907fffffffffffffeee4d4672d <|
  consChunk 288 0x80000000000000024ff021bf80000000000000063c68dcfe80000000000000131c78c712 <|
  consChunk 288 0x8000000000000018655b1331800000000000001400e16fc37fffffffffffffffd6ca7469 <|
  consChunk 288 0x8000000000000009ebcf58e180000000000000028068a282800000000000000b94d9b27b <|
  consChunk 288 0x800000035036b5ab1b2169e180000003f9602b2f63fdf8018000000000000014a3b8ee6e <|
  consChunk 288 0x8000000089499611dc3631b88000000101a64f5d1171d904800000020eb1db947316b143 <|
  consChunk 288 0x80000000068da3ccba574cbb800000003be66e8bfd66e877800000005bba4fca1ca4e35c <|
  consChunk 288 0x800000000a836b8b9ccd2bb68000000014c015d7d6d0a65a8000000027c7bf63daf139a1 <|
  consChunk 288 0x8000000003d9fa14ab708d3d8000000006d0ca60311de267800000000312c09229becfa6 <|
  consChunk 288 0x8000000003f2826a5b578fcf80000000002a095bd114f3a68000000005edfba6c5450e55 <|
  consChunk 288 0x8000000001c6c6641b7a78e88000000001e1f4dfc7484db38000000000d1b056f8fab876 <|
  consChunk 288 0x8000000000155aee100eba328000000002562bb00712000f80000000005f5da409ad80d5 <|
  consChunk 288 0x8000000000000001f25ec02b800000000015d3b4f49ced2f80000000012f4e317a8d399f <|
  0x800000000009e09583b4322c800000000009dda04e280ab880000000000000000992e6fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4528` pass. -/
theorem node4528_first : firstCheck 4528 node4528 = true := by
  cega

/-- The fields `13` to `24` of the node `4528` pass. -/
theorem node4528_second : fieldsCheck 13 12 4528 node4528 = true := by
  cega

/-- The stored value of the node `4529`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4529 : ℕ :=
  consChunk 288 0x7fffffffffffff365bd2813a7fffffffffffff80c7f3f0157fffffffffffff9f93b59bd2 <|
  consChunk 288 0x800000000000000e7a0806c07fffffffffffffc9bfb41527800000000000003481f37610 <|
  consChunk 288 0x800000000000002e5a646df27fffffffffffffea2d33e4f580000000000000422e700cb6 <|
  consChunk 288 0x8000000000000000ee01dc837fffffffffffffe5eeeb566780000000000000112e231433 <|
  consChunk 288 0x800000000000002073c844eb800000000000000c328b49287fffffffffffffebbbb3196d <|
  consChunk 288 0x800000000000000227115b49800000000000000540f51861800000000000001305e78eaa <|
  consChunk 288 0x8000000000000018b1a7669d800000000000001320ee8991800000000000000149eede29 <|
  consChunk 288 0x800000000000000aa9e1ea478000000000000001db1ff5b0800000000000000d89497eef <|
  consChunk 288 0x800000034cbba19fd629bf9080000003f43b15bfc631439c8000000000000015042cf179 <|
  consChunk 288 0x8000000088e245726695f5ea8000000101209280190d91c8800000020d73450630e42489 <|
  consChunk 288 0x80000000068a2f44c69808fa800000003bd2de6dfa3f8cf2800000005b7fa8fc46cc65d9 <|
  consChunk 288 0x800000000a7a66ba2ce7aa858000000014abcd3bbf8c73b18000000027aafb372b5048dd <|
  consChunk 288 0x8000000003d6fefbb95e9d738000000006d131edca9d581a800000000312a11e6c9c805d <|
  consChunk 288 0x8000000003ef2496aa8b884a800000000029caf1ff6b2eeb8000000005eca847922aff56 <|
  consChunk 288 0x8000000001c4c08d61a458c58000000001e1aa6154f4f3608000000000cfb4b00bae9c3d <|
  consChunk 288 0x800000000014cd8e9729b6d2800000000254d66ee9a9a9dd80000000005eb022831b41ef <|
  consChunk 288 0x8000000000000001fb9fecdc80000000001621ed8b7cb64b80000000012f6671b88f1a0b <|
  0x800000000009dbccbcb945c0800000000009d8c74ba303f5800000000000000009aeae1b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4529` pass. -/
theorem node4529_first : firstCheck 4529 node4529 = true := by
  cega

/-- The fields `13` to `24` of the node `4529` pass. -/
theorem node4529_second : fieldsCheck 13 12 4529 node4529 = true := by
  cega

/-- The stored value of the node `4530`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4530 : ℕ :=
  consChunk 288 0x7fffffffffffff22297ac4347fffffffffffff654af598487fffffffffffffbbb97c70ec <|
  consChunk 288 0x80000000000000059b5528817fffffffffffffd24e69d32080000000000000402449680f <|
  consChunk 288 0x8000000000000032d3bb49ce7fffffffffffffe7dd2e68fa8000000000000049a196716d <|
  consChunk 288 0x7ffffffffffffffefc9ebb3b7fffffffffffffe8e17e53ac800000000000000e8522c080 <|
  consChunk 288 0x8000000000000022631b826b800000000000000dcf6ad8e77fffffffffffffe88fb58fb9 <|
  consChunk 288 0x8000000000000001fb9dc77880000000000000044813a1ce8000000000000012ebd78e5b <|
  consChunk 288 0x8000000000000018f814fd56800000000000001237af6ff68000000000000002c04e1b3c <|
  consChunk 288 0x800000000000000b6027d7e98000000000000001335d56d9800000000000000f81e30ba2 <|
  consChunk 288 0x80000003494c7b1afb7604f680000003ef1c627ba9044ecb80000000000000155e5611ec <|
  consChunk 288 0x80000000887cf0ebe7530cc180000001009ecdfa44f7998e800000020c3eaaba36442d8d <|
  consChunk 288 0x800000000686d4d13fa6303d800000003bc067c767bc0198800000005b46b5f4b77bd7ce <|
  consChunk 288 0x800000000a71a237fd114537800000001497dac687f6a44780000000278eaf980b4dcc3e <|
  consChunk 288 0x8000000003d41623446309aa8000000006d1cae5f8530575800000000312a4ce3b96aca4 <|
  consChunk 288 0x8000000003ebc9c005d228dc8000000000298d1f683d08c08000000005eb4b119d244a93 <|
  consChunk 288 0x8000000001c2c0d2bb37359b8000000001e162f6be451c8f8000000000cdc484378f10a8 <|
  consChunk 288 0x8000000000144bbbdd239de2800000000253a4a09810beda80000000005df95d65e6fa45 <|
  consChunk 288 0x8000000000000002050d507280000000001668f1ed32bc4a80000000012f7ab600bb4910 <|
  0x800000000009d6e6348ae4b3800000000009d3d056940e28800000000000000009cab489

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4530` pass. -/
theorem node4530_first : firstCheck 4530 node4530 = true := by
  cega

/-- The fields `13` to `24` of the node `4530` pass. -/
theorem node4530_second : fieldsCheck 13 12 4530 node4530 = true := by
  cega

/-- The stored value of the node `4531`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4531 : ℕ :=
  consChunk 288 0x7fffffffffffff0dea187de37fffffffffffff499f0137b57fffffffffffffd8206dc0f4 <|
  consChunk 288 0x7ffffffffffffffcaebe32b67fffffffffffffdae34a6722800000000000004bc4c2cad7 <|
  consChunk 288 0x800000000000003747934de67fffffffffffffe58d2acaec800000000000005118ed9f71 <|
  consChunk 288 0x7ffffffffffffffd06696b917fffffffffffffebde3bbb81800000000000000bda2028f5 <|
  consChunk 288 0x80000000000000244b04f811800000000000000f6dd8a4587fffffffffffffe561358ca8 <|
  consChunk 288 0x8000000000000001cdd98433800000000000000351bbcbc88000000000000012ce4fbdc1 <|
  consChunk 288 0x800000000000001938928fcd800000000000001144e73dee800000000000000439d11c28 <|
  consChunk 288 0x800000000000000c0e55d91d80000000000000008968dace80000000000000117e466f51 <|
  consChunk 288 0x8000000345e9a119f6afd4f380000003ea04702f95aa157c8000000000000015b1ff53f4 <|
  consChunk 288 0x800000008819ac30a6e327ef8000000100211becfa4f1fbc800000020b14449a955ce445 <|
  consChunk 288 0x80000000068395a11d57e37a800000003baf15c9d2c8a54d800000005b0f88f414391528 <|
  consChunk 288 0x800000000a6921ae76382e7b80000000148442f9e7917449800000002772e413ccb56d52 <|
  consChunk 288 0x8000000003d13fb7ab9c8db18000000006d29645d6a3bf16800000000312cce55a007a89 <|
  consChunk 288 0x8000000003e872f87c96b9b5800000000029502c1e52c4ee8000000005e9e4d0b32ddef8 <|
  consChunk 288 0x8000000001c0c7bfdfcae1d08000000001e11ebc26a36aef8000000000cbe05599b9de58 <|
  consChunk 288 0x800000000013d5641b105dee800000000252973a0798331980000000005d399634b9f4fb <|
  consChunk 288 0x80000000000000020ea7bd71800000000016a86769abd55980000000012f89fea2d821a3 <|
  0x800000000009d1e1e1a997c9800000000009cebb64f34982800000000000000009e6fae3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4531` pass. -/
theorem node4531_first : firstCheck 4531 node4531 = true := by
  cega

/-- The fields `13` to `24` of the node `4531` pass. -/
theorem node4531_second : fieldsCheck 13 12 4531 node4531 = true := by
  cega

/-- The stored value of the node `4532`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4532 : ℕ :=
  consChunk 288 0x7ffffffffffffef99eb6ed507fffffffffffff2dc4f9563c7ffffffffffffff4c7f02ca7 <|
  consChunk 288 0x7ffffffffffffff3b48f1c9f7fffffffffffffe37e005624800000000000005762a9e549 <|
  consChunk 288 0x800000000000003bb5a791947fffffffffffffe33d4f3a158000000000000058940492d4 <|
  consChunk 288 0x7ffffffffffffffb0b7e52397fffffffffffffeee52c3fc180000000000000092d027dc4 <|
  consChunk 288 0x80000000000000262b43a2eb80000000000000110dc15d7e7fffffffffffffe23086aaa0 <|
  consChunk 288 0x80000000000000019e0f0ff280000000000000025dde99eb8000000000000012ad5a752f <|
  consChunk 288 0x8000000000000019731027e380000000000000104856e4248000000000000005b661cb53 <|
  consChunk 288 0x800000000000000cb4264ce47fffffffffffffffdd8aba8380000000000000137e139a3c <|
  consChunk 288 0x8000000342934e63021181e780000003e4f3776ebfd383b98000000000000015fef84386 <|
  consChunk 288 0x8000000087b882f86af60d8880000000ffa78a05df2f2cc88000000209f4320e3749d23d <|
  consChunk 288 0x80000000068072404f538249800000003b9eee1df6d47d84800000005ada2d226bc85b5d <|
  consChunk 288 0x800000000a60e79410719058800000001471083eec2673c28000000027579c4ae1336658 <|
  consChunk 288 0x8000000003ce7be64001790c8000000006d393f51f6761438000000003131a3a5eafa345 <|
  consChunk 288 0x8000000003e521035eeb43ca80000000002914529d6523c08000000005e8759293de3f4f <|
  consChunk 288 0x8000000001bed5b5275c0a448000000001e0ddce1ef4b9ef8000000000ca0865e9e77fb3 <|
  consChunk 288 0x8000000000136a6ed0afe5cb800000000251aee858fdf3c980000000005c71303470dcc4 <|
  consChunk 288 0x800000000000000218700a9e800000000016dff749c42db380000000012f934915aeb31e <|
  0x800000000009ccbfd2336ff0800000000009c9888455021980000000000000000a0381c9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4532` pass. -/
theorem node4532_first : firstCheck 4532 node4532 = true := by
  cega

/-- The fields `13` to `24` of the node `4532` pass. -/
theorem node4532_second : fieldsCheck 13 12 4532 node4532 = true := by
  cega

/-- The stored value of the node `4533`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4533 : ℕ :=
  consChunk 288 0x7ffffffffffffee5484913107fffffffffffff11bda572608000000000000011af831b1f <|
  consChunk 288 0x7fffffffffffffeaad0523aa7fffffffffffffec1e4836ca8000000000000062fd5e509e <|
  consChunk 288 0x80000000000000401dbec00d7fffffffffffffe0edbdd16280000000000000601275f487 <|
  consChunk 288 0x7ffffffffffffff90bf7efb97ffffffffffffff1f65d61e280000000000000067da7ad9b <|
  consChunk 288 0x8000000000000028039cd3e08000000000000012af13e5e57fffffffffffffdefdf8cd09 <|
  consChunk 288 0x80000000000000016c8ce96580000000000000016c670f908000000000000012890356f7 <|
  consChunk 288 0x8000000000000019a78143f9800000000000000f41bea3a3800000000000000735eca753 <|
  consChunk 288 0x800000000000000d515a47977fffffffffffffff300d1aad800000000000001580eaa1b8 <|
  consChunk 288 0x800000033f49928abc51a93c80000003dfe984df39f9a5c5800000000000001645138ea1 <|
  consChunk 288 0x8000000087597692f07c933d80000000ff32158ef6edfcdf8000000208de7398f444c6ea <|
  consChunk 288 0x80000000067d6a72e47ed79c800000003b8fef9dba0c00cb800000005aa6a4c8ff745605 <|
  consChunk 288 0x800000000a58f4e74885e69a80000000145e2a6cdcc986b280000000273cd71150a398c8 <|
  consChunk 288 0x8000000003cbcad584ca6d808000000006d4c28d82d3ce848000000003138d1a19c766d7 <|
  consChunk 288 0x8000000003e1d43c3ce45ec2800000000028d9c0ba9a5db18000000005e6fc78cd0bb742 <|
  consChunk 288 0x8000000001bceaddb4e662a08000000001e0a0442d2b7d868000000000c83cb293141480 <|
  consChunk 288 0x8000000000130abaf7cbc1ee800000000250ec013d596e8d80000000005ba0b0f20d1a0a <|
  consChunk 288 0x8000000000000002226713128000000000170f4da744537b80000000012f9588c4a300aa <|
  0x800000000009c78015396ef1800000000009c437c33e689980000000000000000a2049de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4533` pass. -/
theorem node4533_first : firstCheck 4533 node4533 = true := by
  cega

/-- The fields `13` to `24` of the node `4533` pass. -/
theorem node4533_second : fieldsCheck 13 12 4533 node4533 = true := by
  cega

/-- The stored value of the node `4534`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4534 : ℕ :=
  consChunk 288 0x7ffffffffffffed0e7af6ba97ffffffffffffef589b741be800000000000002ed6b9f614 <|
  consChunk 288 0x7fffffffffffffe19854a55d7ffffffffffffff4c3eaee70800000000000006e944f603e <|
  consChunk 288 0x80000000000000447fa585ce7fffffffffffffde9e969aa2800000000000006793e28d54 <|
  consChunk 288 0x7ffffffffffffff707f1ae197ffffffffffffff511dd0d928000000000000003cbe9906e <|
  consChunk 288 0x8000000000000029d3d91709800000000000001451c231027fffffffffffffdbc9dbd77b <|
  consChunk 288 0x800000000000000139a2a68280000000000000007d3b8023800000000000001261553adf <|
  consChunk 288 0x8000000000000019d5dedbcb800000000000000e30e058f28000000000000008b861bae2 <|
  consChunk 288 0x800000000000000de5b9e0ad7ffffffffffffffe813dcb528000000000000017866b2afc <|
  consChunk 288 0x800000033c0c54608055edd580000003dae67d222b2b8c20800000000000001684259f11 <|
  consChunk 288 0x8000000086fc7dc1b132e52380000000fec0ab0fba2820408000000207d2eb29dea74a49 <|
  consChunk 288 0x80000000067a7d3b69b0e59f800000003b82128650a81061800000005a74e97a4682fb2b <|
  consChunk 288 0x800000000a51493c409f20c880000000144ba6e0eddf5c378000000027228e9b2f5a0930 <|
  consChunk 288 0x8000000003c92c9effb7f7f28000000006d61f675d3d97bf80000000031425475a61d4a1 <|
  consChunk 288 0x8000000003de8c9505392fcd800000000028a09b89d42e1c8000000005e577c17ec2088b <|
  consChunk 288 0x8000000001bb0734e016c6c38000000001e0662c874e50a68000000000c67cfd52a659ba <|
  consChunk 288 0x800000000012b61c317cfaea8000000002504e8149baa58e80000000005ac8ba3a314bf4 <|
  consChunk 288 0x80000000000000022c8db65c800000000017361adc7f006180000000012f8fa514f41877 <|
  0x800000000009c222a1728306800000000009bec917d97f1e80000000000000000a3d53c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4534` pass. -/
theorem node4534_first : firstCheck 4534 node4534 = true := by
  cega

/-- The fields `13` to `24` of the node `4534` pass. -/
theorem node4534_second : fieldsCheck 13 12 4534 node4534 = true := by
  cega

/-- The stored value of the node `4535`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4535 : ℕ :=
  consChunk 288 0x7ffffffffffffebc7dc27ce97ffffffffffffed929d58a13800000000000004c3d324334 <|
  consChunk 288 0x7fffffffffffffd876b1663c7ffffffffffffffd6eb4e9ed800000000000007a26f2aa8b <|
  consChunk 288 0x8000000000000048db27b4307fffffffffffffdc4ffa1dd9800000000000006f17e9f87d <|
  consChunk 288 0x7ffffffffffffff4ff8ae72a7ffffffffffffff837b4a2ad800000000000000117a3f244 <|
  consChunk 288 0x800000000000002b9bc0b56f8000000000000015f5c16a627fffffffffffffd89483c2b7 <|
  consChunk 288 0x8000000000000001059e2da07fffffffffffffff903f8ddc8000000000000012365898a6 <|
  consChunk 288 0x8000000000000019fe28d15a800000000000000d15821428800000000000000a3db4bd28 <|
  consChunk 288 0x800000000000000e7113be9d7ffffffffffffffdd16f8e1080000000000000198e332229 <|
  consChunk 288 0x8000000338db5d1ff651d42680000003d5ea296574afb6b68000000000000016bc038f7b <|
  consChunk 288 0x8000000086a186d8a649bf1e80000000fe5329851789cc218000000206d162ef7c4975f6 <|
  consChunk 288 0x800000000677a90a84dbe38c800000003b754a1349fbc102800000005a44ee1a28e38e14 <|
  consChunk 288 0x800000000a49e3192ec29a2d800000001439791ec97db8f9800000002708b9a6ab278f3f <|
  consChunk 288 0x8000000003c6a14bee0700238000000006d7a6e8d7d991fb800000000314e216f6a8c320 <|
  consChunk 288 0x8000000003db49ab2695991a8000000000286905388d06f18000000005e3e5045c291505 <|
  consChunk 288 0x8000000001b92a997efbf1a38000000001e02f89eab5e0fe8000000000c4c8deede8756d <|
  consChunk 288 0x8000000000126c57e819600180000000024fd618481bba77800000000059e9fee5b22593 <|
  consChunk 288 0x800000000000000236e4d8938000000000175417564d121e80000000012f807d43942522 <|
  0x800000000009bca7829b5845800000000009b93c8d54507a80000000000000000a5aa023

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4535` pass. -/
theorem node4535_first : firstCheck 4535 node4535 = true := by
  cega

/-- The fields `13` to `24` of the node `4535` pass. -/
theorem node4535_second : fieldsCheck 13 12 4535 node4535 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

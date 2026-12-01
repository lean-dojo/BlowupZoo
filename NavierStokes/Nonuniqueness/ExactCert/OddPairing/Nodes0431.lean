/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0419
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3448` to `3455` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3448` to `3455`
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

* `node3448` to `node3455`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3448_first`, `_second` to `node3455_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3448`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3448 : ℕ :=
  consChunk 288 0x80000000000008bfb4ca4a328000000000000d3d30cda9047ffffffffffff21d01665712 <|
  consChunk 288 0x80000000000003ed65471bb87ffffffffffffc5b99be3e3c7ffffffffffffb588192d8c8 <|
  consChunk 288 0x7ffffffffffffe2c4757c16e80000000000001116f542b337ffffffffffffcf8d33ff0a6 <|
  consChunk 288 0x80000000000000b9c93c40b07ffffffffffffe9a87e0f410800000000000014fbe1f2d84 <|
  consChunk 288 0x7fffffffffffff57f23ca5177fffffffffffff5b5722e713800000000000012af07ce34d <|
  consChunk 288 0x7fffffffffffffe78f85789d800000000000009f54c002128000000000000020d0b2e7db <|
  consChunk 288 0x8000000000000004980a13e38000000000000092e9f0f6ba7fffffffffffff72a22d9075 <|
  consChunk 288 0x7fffffffffffffb407cbc6b7800000000000000af97912a07fffffffffffff681e8effe1 <|
  consChunk 288 0x80000004a75b1c2a91ee42d48000000551a2d9892b5d2936800000000000001b2207eac9 <|
  consChunk 288 0x8000000094a86cb5e170ce3f800000010d94d2a332e70a7e800000028c8721cbecc9ca12 <|
  consChunk 288 0x8000000007ba7f9a2936ca07800000004bafd74454acb7fc80000000766d804f015f18f5 <|
  consChunk 288 0x800000000e07412ca93bf0c280000000159db8b52396dfc18000000029d05ebd019af654 <|
  consChunk 288 0x8000000004ee16403138b6e880000000096cdb00e2c8e6cb8000000004519d3305b40ba8 <|
  consChunk 288 0x80000000039582a39d718bdd800000000013d92e3fef89cb8000000006170c5c0e45748e <|
  consChunk 288 0x80000000026ac65182ca82a780000000024ae6ef9087d7b58000000000b99de811955933 <|
  consChunk 288 0x80000000001643c3958cab36800000000380d83e29c22f798000000000438d46885291c6 <|
  consChunk 288 0x80000000000000057afb15e980000000000801161a5396a0800000000107eead4bbff3fc <|
  0x80000000000c6b46fb1f953f80000000000c7470ad10902d8000000000000000117ab8c1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3448` pass. -/
theorem node3448_first : firstCheck 3448 node3448 = true := by
  cega

/-- The fields `13` to `24` of the node `3448` pass. -/
theorem node3448_second : fieldsCheck 13 12 3448 node3448 = true := by
  cega

/-- The stored value of the node `3449`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3449 : ℕ :=
  consChunk 288 0x80000000000008bfe89e25698000000000000d327333810b7ffffffffffff227cdec93c6 <|
  consChunk 288 0x80000000000003ea107b4caf7ffffffffffffc5bb5e4c9597ffffffffffffb53e38872da <|
  consChunk 288 0x7ffffffffffffe292bf823738000000000000111aee673f57ffffffffffffcf802f49944 <|
  consChunk 288 0x80000000000000b932cfcbce7ffffffffffffe9d08bc1248800000000000014f016897eb <|
  consChunk 288 0x7fffffffffffff558c291b9d7fffffffffffff5b4bd76413800000000000012bbf767693 <|
  consChunk 288 0x7fffffffffffffe81d0e5d5c800000000000009f2c4bf321800000000000001fdb63700c <|
  consChunk 288 0x8000000000000003919f78e98000000000000090c6532c207fffffffffffff72953127da <|
  consChunk 288 0x7fffffffffffffb2d5ecce86800000000000000c0c42042b7fffffffffffff6771d4b635 <|
  consChunk 288 0x80000004ac41bdaf4ad048d680000005560a9bc22e16f7608000000000000019abd8c09f <|
  consChunk 288 0x80000000958ab5b543d18482800000010f9b47c491eace558000000290c29befccf8cf50 <|
  consChunk 288 0x8000000007ca5608d7fb1254800000004c2d45336d3a41bc8000000076e86b5d57cf3fec <|
  consChunk 288 0x800000000e0c7aff797030d88000000015bc5285ced65927800000002a2eba08060ee093 <|
  consChunk 288 0x8000000004f568e5e38273b180000000097f87a51bb52d78800000000455d5c8cc6363ed <|
  consChunk 288 0x80000000039c1d6ca5428861800000000013e7f871d188ca80000000062977c0d56f45bc <|
  consChunk 288 0x80000000026759613753d5d580000000024bf8af864a2c018000000000bac1d60d24252a <|
  consChunk 288 0x800000000016e1dabd314be58000000003888dd407aa92c3800000000043ea2630c2cc6f <|
  consChunk 288 0x8000000000000005610c91158000000000079b7b6846418e80000000010d2b72de98b5a5 <|
  0x80000000000c6e3703c919f180000000000c774974206d828000000000000000114c8b88

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3449` pass. -/
theorem node3449_first : firstCheck 3449 node3449 = true := by
  cega

/-- The fields `13` to `24` of the node `3449` pass. -/
theorem node3449_second : fieldsCheck 13 12 3449 node3449 = true := by
  cega

/-- The stored value of the node `3450`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3450 : ℕ :=
  consChunk 288 0x80000000000008c0053e70fa8000000000000d27be0a6f0b7ffffffffffff2329d6fc561 <|
  consChunk 288 0x80000000000003e6bc9cc2dd7ffffffffffffc5bcc1d848d7ffffffffffffb4f597a8b1b <|
  consChunk 288 0x7ffffffffffffe2617cf80be8000000000000111e86f7daa7ffffffffffffcf74978243b <|
  consChunk 288 0x80000000000000b8927ca6497ffffffffffffe9f884bc252800000000000014e56b25398 <|
  consChunk 288 0x7fffffffffffff532b19e9c67fffffffffffff5b40be0a8f800000000000012c779914e9 <|
  consChunk 288 0x7fffffffffffffe89609aa18800000000000009f1041f7e8800000000000001ee2878439 <|
  consChunk 288 0x800000000000000281c51d26800000000000008ea3ca39027fffffffffffff728c425ae9 <|
  consChunk 288 0x7fffffffffffffb1a0208bb6800000000000000d0d961fdf7fffffffffffff66d9f478f4 <|
  consChunk 288 0x80000004b12455f692700f7c800000055a6b7b9120a54a5b8000000000000018316646fc <|
  consChunk 288 0x80000000966dabce7a1006c68000000111a37b786943cbef8000000294fe10eadc55eb9b <|
  consChunk 288 0x8000000007da29153086f7ac800000004caa0f844ef2ab048000000077629f02d9ccb10b <|
  consChunk 288 0x800000000e11897e571c95a18000000015db5b78b6181964800000002a8d9e7ab735d56d <|
  consChunk 288 0x8000000004fcbf0cbd31e3bc800000000991e7291320cdd2800000000459e4a126c7b34d <|
  consChunk 288 0x8000000003a2e54defadf5b7800000000013f7c22c1802fb80000000063c0e590cf2e8dc <|
  consChunk 288 0x800000000263e05d214f8ff680000000024d073666bc24e38000000000bbf76c79061dfb <|
  consChunk 288 0x80000000001784a4af67091880000000039000dc7dbfa9b88000000000444b368e60e3ff <|
  consChunk 288 0x8000000000000005479ca5e080000000000738450eae686e8000000001128cbb57a533ce <|
  0x80000000000c711d17271da180000000000c7a187b3f1f5e8000000000000000111ec243

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3450` pass. -/
theorem node3450_first : firstCheck 3450 node3450 = true := by
  cega

/-- The fields `13` to `24` of the node `3450` pass. -/
theorem node3450_second : fieldsCheck 13 12 3450 node3450 = true := by
  cega

/-- The stored value of the node `3451`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3451 : ℕ :=
  consChunk 288 0x80000000000008c009cd22518000000000000d1d0fdbac2e7ffffffffffff23d710c6775 <|
  consChunk 288 0x80000000000003e3692e06cc7ffffffffffffc5bdd64fa597ffffffffffffb4ae440b0ae <|
  consChunk 288 0x7ffffffffffffe230bcceeeb80000000000001121bbcabce7ffffffffffffcf6a70d56dc <|
  consChunk 288 0x80000000000000b7e87ab57c7ffffffffffffea2065d03ee800000000000014dbd46c4a7 <|
  consChunk 288 0x7fffffffffffff50d002ae937fffffffffffff5b35d6a90d800000000000012d18cdb591 <|
  consChunk 288 0x7fffffffffffffe8fac957e4800000000000009f001cd401800000000000001de69d6348 <|
  consChunk 288 0x800000000000000168ff6469800000000000008c83284db67fffffffffffff728760c3d2 <|
  consChunk 288 0x7fffffffffffffb0676b1c9c800000000000000dfd23be4f7fffffffffffff6656d5186d <|
  consChunk 288 0x80000004b602c1a99ecba842800000055ec56030a10ae7c18000000000000016b3a46c14 <|
  consChunk 288 0x8000000097514cad693e02828000000113ad64cd7c62046180000002993966fe34d35902 <|
  consChunk 288 0x8000000007e9f7c0eb340bd7800000004d262ed2b149c82b8000000077dc19edb0f9d1a6 <|
  consChunk 288 0x800000000e166f76e22ec16a8000000015fad44db11ad66e800000002aed0915693fd9a2 <|
  consChunk 288 0x80000000050418d29ebb64a48000000009a3f5d808f61f3580000000045dc9d504e106d7 <|
  consChunk 288 0x8000000003a9da5da947921080000000001408caa96cfdb680000000064ece7494f3a910 <|
  consChunk 288 0x8000000002605e5ba838705280000000024e127fbe6cd9658000000000bd3e643b604b89 <|
  consChunk 288 0x8000000000182ba1e7bfb3788000000003972edc426e7300800000000044b0c50e5c8e7d <|
  consChunk 288 0x80000000000000052ea8b9f9800000000006d81d7159c8be800000000118122480da7a13 <|
  0x80000000000c73f9274118a480000000000c7cddb3ecaf25800000000000000010f15c4e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3451` pass. -/
theorem node3451_first : firstCheck 3451 node3451 = true := by
  cega

/-- The fields `13` to `24` of the node `3451` pass. -/
theorem node3451_second : fieldsCheck 13 12 3451 node3451 = true := by
  cega

/-- The stored value of the node `3452`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3452 : ℕ :=
  consChunk 288 0x80000000000008bff5a95c108000000000000d1267717c4a7ffffffffffff24849a1fbef <|
  consChunk 288 0x80000000000003e015df56257ffffffffffffc5bea84bf4d7ffffffffffffb46847b2f02 <|
  consChunk 288 0x7ffffffffffffe2008b663bb800000000000011248ab719c7ffffffffffffcf61bcd1801 <|
  consChunk 288 0x80000000000000b73512910d7ffffffffffffea482a5c5aa800000000000014d348f6ecc <|
  consChunk 288 0x7fffffffffffff4e7bbe1cab7fffffffffffff5b2b21d707800000000000012da319d73a <|
  consChunk 288 0x7fffffffffffffe94b98c908800000000000009efb5f8cc7800000000000001ce81a784d <|
  consChunk 288 0x800000000000000047dc6eb6800000000000008a65460ae57fffffffffffff72868b0e1e <|
  consChunk 288 0x7fffffffffffffaf2cc8b2ad800000000000000edaaad47f7fffffffffffff65e84bf055 <|
  consChunk 288 0x80000004badcf45f764d8f2880000005631848250804ea478000000000000015337f7128 <|
  consChunk 288 0x8000000098359aff6f8abdac8000000115b901ef7df54514800000029d749304ce86cb27 <|
  consChunk 288 0x8000000007f9c172d5bb0a77800000004da19f345ee5973f800000007854dfa3a3ed28bd <|
  consChunk 288 0x800000000e1b30b1cd6072ae80000000161abf07ccc43669800000002b4cf8e12b3c243f <|
  consChunk 288 0x80000000050b7651df5628878000000009b5b0cf1abd30ac80000000046185df6a7b6bb5 <|
  consChunk 288 0x8000000003b0fcd8b0c02ceb8000000000141b52bd63d451800000000661b6ad6d7e9503 <|
  consChunk 288 0x80000000025cd69ac0d16d6480000000024f1a83f9a5a4108000000000be9689eb3ef224 <|
  consChunk 288 0x800000000018d6509fd92dd380000000039e15a0f39d2baf8000000000451b1b3902ffd7 <|
  consChunk 288 0x8000000000000005162e42818000000000067baa4572d02f80000000011dbb37d1589ac3 <|
  0x80000000000c76cb4533415c80000000000c7f992ebf3b2b800000000000000010c45907

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3452` pass. -/
theorem node3452_first : firstCheck 3452 node3452 = true := by
  cega

/-- The fields `13` to `24` of the node `3452` pass. -/
theorem node3452_second : fieldsCheck 13 12 3452 node3452 = true := by
  cega

/-- The stored value of the node `3453`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3453 : ℕ :=
  consChunk 288 0x80000000000008bfc88bf1898000000000000d07c3f547947ffffffffffff25327b7633c <|
  consChunk 288 0x80000000000003dcc2a2d14f7ffffffffffffc5bf3fd4ec07ffffffffffffb423a7a40ea <|
  consChunk 288 0x7ffffffffffffe1d0f19238480000000000001126f2f506c7ffffffffffffcf5a7952957 <|
  consChunk 288 0x80000000000000b678a3ea297ffffffffffffea6fcba7cde800000000000014cbc2282a6 <|
  consChunk 288 0x7fffffffffffff4c2f062ac77fffffffffffff5b20a00284800000000000012e16a82350 <|
  consChunk 288 0x7fffffffffffffe988b78d5b800000000000009f019aa256800000000000001be768c4fa <|
  consChunk 288 0x7fffffffffffffff1ef5960880000000000000884b07998c7fffffffffffff7289bdf7a5 <|
  consChunk 288 0x7fffffffffffffadf12a8f43800000000000000fa5ff05087fffffffffffff658e19864d <|
  consChunk 288 0x80000004bfb2f4244e4138d38000000567644462ee6d00f28000000000000013b1d9bbf3 <|
  consChunk 288 0x80000000991a9dc04c79ef158000000117c657351246298980000002a1af95f9a6be863e <|
  consChunk 288 0x80000000080985e6dac3ba69800000004e1c5fb2c5a568288000000078ccf7be68ac9ec5 <|
  consChunk 288 0x800000000e1fd1c68d0910da80000000163b1ebf0a4ac358800000002bad6ea1a8f4447d <|
  consChunk 288 0x800000000512d7a2250e9fac8000000009c715e0cc82cf338000000004651990c609e0c1 <|
  consChunk 288 0x8000000003b84d1c2aaeedfe8000000000142f9bc477a903800000000674c5dba7edd8fd <|
  consChunk 288 0x8000000002594c742aa038158000000002501f392459f6ce8000000000bfffbd3047f73a <|
  consChunk 288 0x800000000019842db102f9d88000000003a4b33e2fc35caa8000000000458a7e3784412d <|
  consChunk 288 0x8000000000000004fe2ac3a4800000000006238bf2d3bf378000000001238768a9a65d86 <|
  0x80000000000c79939af0c9c580000000000c824b1525304580000000000000001097b7c9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3453` pass. -/
theorem node3453_first : firstCheck 3453 node3453 = true := by
  cega

/-- The fields `13` to `24` of the node `3453` pass. -/
theorem node3453_second : fieldsCheck 13 12 3453 node3453 = true := by
  cega

/-- The stored value of the node `3454`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3454 : ℕ :=
  consChunk 288 0x80000000000008bf8290cb118000000000000cfd24f9e3987ffffffffffff25e0b71ed42 <|
  consChunk 288 0x80000000000003d96fb245f37ffffffffffffc5bf9ff60707ffffffffffffb3e06363ac2 <|
  consChunk 288 0x7ffffffffffffe1a1f45b81f80000000000001128f534fbb7ffffffffffffcf54a03706f <|
  consChunk 288 0x80000000000000b5b3a6f3267ffffffffffffea9740bbc2c800000000000014c53c64217 <|
  consChunk 288 0x7fffffffffffff49ea721d777fffffffffffff5b1650a66f800000000000012e73ca2e8a <|
  consChunk 288 0x7fffffffffffffe9b258579f800000000000009f126dd037800000000000001ae4e6a4ae <|
  consChunk 288 0x7ffffffffffffffdeeeeee678000000000000086355dbc387fffffffffffff7290f39d60 <|
  consChunk 288 0x7fffffffffffffacb575757680000000000000105f07a6507fffffffffffff6547e89c6b <|
  consChunk 288 0x80000004c484d0f92852bb01800000056ba96f6f08d7bba680000000000000122f8b5ae7 <|
  consChunk 288 0x800000009a005e92763cc1538000000119d56cc72c37a95280000002a5ea77c76cd4755a <|
  consChunk 288 0x800000000819450a786528da800000004e96711e5c6f1f798000000079446c4467470e01 <|
  consChunk 288 0x800000000e2457c2bc33edba80000000165bf73326a94e81800000002c0e6c1b67931f98 <|
  consChunk 288 0x80000000051a3cd9fa0aba2e8000000009d823547936ab5d80000000046885f2cec39a12 <|
  consChunk 288 0x8000000003bfcb96add464ba80000000001445e6aed2792c800000000687faf3b372e196 <|
  consChunk 288 0x800000000255c349584ab1ed80000000025120942d2d6f498000000000c179ecc7f23190 <|
  consChunk 288 0x80000000001a34b50d3765838000000003ab060437fae2e3800000000045ff2f9cbf8eb8 <|
  consChunk 288 0x8000000000000004e69bd03a800000000005d05cfa519de48000000001297610f276a145 <|
  0x80000000000c7c526216c99d80000000000c84f3a0382d6e8000000000000000106b77ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3454` pass. -/
theorem node3454_first : firstCheck 3454 node3454 = true := by
  cega

/-- The fields `13` to `24` of the node `3454` pass. -/
theorem node3454_second : fieldsCheck 13 12 3454 node3454 = true := by
  cega

/-- The stored value of the node `3455`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3455 : ℕ :=
  consChunk 288 0x80000000000008bf242b349c8000000000000cf28a6fe50b7ffffffffffff268f4a0fe8b <|
  consChunk 288 0x80000000000003d61d8567917ffffffffffffc5bfc76177d7ffffffffffffb39e75a4d2c <|
  consChunk 288 0x7ffffffffffffe173958403d8000000000000112a936a1537ffffffffffffcf5027ec6da <|
  consChunk 288 0x80000000000000b4e6a87bb87ffffffffffffeabe7ec4540800000000000014bfb6994bb <|
  consChunk 288 0x7fffffffffffff47ae7ac9217fffffffffffff5b0c31d610800000000000012ebaf2f6f9 <|
  consChunk 288 0x7fffffffffffffe9c8a44a09800000000000009f2d8605ba8000000000000019e0e8e675 <|
  consChunk 288 0x7ffffffffffffffcb874d53e80000000000000842542956b7fffffffffffff729c233efa <|
  consChunk 288 0x7fffffffffffffab7a81cd0b800000000000001105bdbdf87fffffffffffff65154ffde7 <|
  consChunk 288 0x80000004c9529a237c24777d800000056fe7e264cb1cc0478000000000000010ad633886 <|
  consChunk 288 0x800000009ae6e77d8ecdd014800000011be64b6142bd09dd80000002aa25407f117bf4a5 <|
  consChunk 288 0x800000000828fecd50b0c24a800000004f0fd47c8c7f521e8000000079bb47797e039739 <|
  consChunk 288 0x800000000e28c7b8623c2a6980000000167d4c36bc13d89a800000002c6ff31579d037f7 <|
  consChunk 288 0x800000000521a610c173d9c18000000009e8d78fff3cabef80000000046bcc22f8c27315 <|
  consChunk 288 0x8000000003c778b4182761b58000000000145e733ca1528180000000069b54d5ec2bcdb8 <|
  consChunk 288 0x8000000002523e6b098e3b038000000002521e8a6981afcc8000000000c305102b5b2ab4 <|
  consChunk 288 0x80000000001ae761fdfae2608000000003b10c729a048b50800000000046796f31e231e5 <|
  consChunk 288 0x8000000000000004cf7f096580000000000582b12c3200f480000000012f866c8ef13c42 <|
  0x80000000000c7f07cddb818980000000000c879302ac42de8000000000000000103f98d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3455` pass. -/
theorem node3455_first : firstCheck 3455 node3455 = true := by
  cega

/-- The fields `13` to `24` of the node `3455` pass. -/
theorem node3455_second : fieldsCheck 13 12 3455 node3455 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

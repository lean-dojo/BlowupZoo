/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0866
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7024` to `7031` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7024` to `7031`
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

* `node7024` to `node7031`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7024_first`, `_second` to `node7031_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7024`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7024 : ℕ :=
  consChunk 288 0x8000000000006179134bc9fa80000000000096c6f0675cc37fffffffffffbc03d7ca3e5d <|
  consChunk 288 0x8000000000002f4b8560dfb77fffffffffffca9cdd2fb52b7fffffffffffc127ca6bbb00 <|
  consChunk 288 0x7fffffffffffdd9a96e084978000000000000e81e4720dea7fffffffffffe74c5c824d07 <|
  consChunk 288 0x80000000000005e1fe5326017fffffffffffe578a13936ec80000000000009efa2c5acf5 <|
  consChunk 288 0x7fffffffffffebca080ac8667ffffffffffff914cd1f1baa800000000000010e2207d8a6 <|
  consChunk 288 0x80000000000004bd417d6d078000000000000690df610a88800000000000000adb0a8d7b <|
  consChunk 288 0x7ffffffffffffd0d84aaf7a48000000000000d963e6fcf947ffffffffffffd16f4e49589 <|
  consChunk 288 0x7ffffffffffff9362b092b257ffffffffffffc04fd8470a67ffffffffffffd17bcce2fd1 <|
  consChunk 288 0x80000001a276eb613c48d03d80000000c4e36289115874117ffffffffffffb548e6613fa <|
  consChunk 288 0x8000000043072757819bed51800000003b3bae8820aff43780000000ac6ee192998bc4a1 <|
  consChunk 288 0x8000000001ec8db8fe7c9b0a8000000017cd46c82afb62658000000018dec484e094fccf <|
  consChunk 288 0x80000000051dd2e5b66e57ba8000000007eca403ec892e6b800000000acc7a1e08930dab <|
  consChunk 288 0x8000000000d829dcb8fd5ef78000000003649dd42720a6d080000000002920f7698cabfa <|
  consChunk 288 0x800000000126582d39604d75800000000050632468f31238800000000228ce3952fdd240 <|
  consChunk 288 0x80000000010b8b95c35380778000000000583bf8dc48cb6780000000006a254d38ba13d1 <|
  consChunk 288 0x80000000001553924c36549280000000008a2e3432e0882b800000000069310729d8c162 <|
  consChunk 288 0x8000000000001052b6a8d204800000000012930deac9a00a80000000007cf159816db614 <|
  0x800000000009c509acc44c1a80000000000a9d8182eec13c800000000000000343f40825

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7024` pass. -/
theorem node7024_first : firstCheck 7024 node7024 = true := by
  cega

/-- The fields `13` to `24` of the node `7024` pass. -/
theorem node7024_second : fieldsCheck 13 12 7024 node7024 = true := by
  cega

/-- The stored value of the node `7025`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7025 : ℕ :=
  consChunk 288 0x80000000000061d153df4992800000000000977917bd59ce7fffffffffffbebe295f4b8f <|
  consChunk 288 0x8000000000003046ef15b15d7fffffffffffcafa2070ce7e7fffffffffffc033c6c11e60 <|
  consChunk 288 0x7fffffffffffdcf1253c2ded8000000000000f10d873e5ff7fffffffffffe7e680d7230a <|
  consChunk 288 0x800000000000069d8768c9c37fffffffffffe52acdafe2c88000000000000991b209f371 <|
  consChunk 288 0x7fffffffffffeb6d87719f517ffffffffffff8e91216b9648000000000000067627c70b5 <|
  consChunk 288 0x8000000000000531d9bbcffb80000000000006b624dd4bc07fffffffffffff955686871a <|
  consChunk 288 0x7ffffffffffffd6bf6dac6db8000000000000db92a6630187ffffffffffffd023f35c386 <|
  consChunk 288 0x7ffffffffffff9417e51e1aa7ffffffffffffb83eb4a59387ffffffffffffd051ca31088 <|
  consChunk 288 0x80000001c5b4553bc789472980000000d8e605875ac49a8c7ffffffffffffae661606888 <|
  consChunk 288 0x8000000048d5dc32274c99b3800000003fe087952c766b8780000000bab3452aee24cf54 <|
  consChunk 288 0x800000000214d9da1567e1b68000000019dac077687c274b800000001ac9b7b5b8d65fac <|
  consChunk 288 0x800000000580e460d10a075680000000089a315fc65566c1800000000ba325dc60d2d7d9 <|
  consChunk 288 0x8000000000ea8419e52162ae8000000003ab5db1d127e9c280000000002bacbbeac4f6ab <|
  consChunk 288 0x80000000013e598de449ee16800000000055f352912e4be3800000000253d5d86132235b <|
  consChunk 288 0x800000000120e54fe536248680000000005fd4c43d759b8b8000000000714e5901798abb <|
  consChunk 288 0x80000000001635dcca72872a80000000009481776f2ace7480000000006f9fc5af42076b <|
  consChunk 288 0x8000000000001103edc7c92a80000000001383545cb40d84800000000087fcfbcd9019bc <|
  0x80000000000a3b672973474f80000000000b16afa93edf6180000000000000035a546e63

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7025` pass. -/
theorem node7025_first : firstCheck 7025 node7025 = true := by
  cega

/-- The fields `13` to `24` of the node `7025` pass. -/
theorem node7025_second : fieldsCheck 13 12 7025 node7025 = true := by
  cega

/-- The stored value of the node `7026`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7026 : ℕ :=
  consChunk 288 0x80000000000061a18f91d842800000000000973d4e8566237fffffffffffc24eea40ce02 <|
  consChunk 288 0x8000000000003116bcc3ea337fffffffffffcbb7a42045e07fffffffffffbf8a8a32b669 <|
  consChunk 288 0x7fffffffffffdc663100fae38000000000000f97e51f00417fffffffffffe8bd395c1038 <|
  consChunk 288 0x8000000000000763a7bd9ea87fffffffffffe4f7f3beab068000000000000913a3ccb40a <|
  consChunk 288 0x7fffffffffffeb217d56e9587ffffffffffff8c407ba0abd7fffffffffffffa7094b4618 <|
  consChunk 288 0x80000000000005afa264791180000000000006d39f46a7017fffffffffffff1249fe540b <|
  consChunk 288 0x7ffffffffffffdd8e8ca72e58000000000000dcdf8358db67ffffffffffffcf0ec7837c2 <|
  consChunk 288 0x7ffffffffffff95794008f4e7ffffffffffffaf971654cfd7ffffffffffffcf6bf6b4d36 <|
  consChunk 288 0x80000001ee16edb920f9e6ab80000000efeafb911eb57dc67ffffffffffffa70ea1db2d7 <|
  consChunk 288 0x800000004f73d6278f633dc780000000452eb2764029e46e80000000caeb5b975afd4252 <|
  consChunk 288 0x8000000002433c19fd3e00ad800000001c302a500efa4504800000001cfa0daf51c40415 <|
  consChunk 288 0x8000000005f1c8e82957cb5280000000095f78909b28f4a2800000000c9814f10bb1ba12 <|
  consChunk 288 0x8000000000ff89975b2741568000000003fb29e35362a3b680000000002eb84f6571c003 <|
  consChunk 288 0x800000000159ca891d8540c180000000005c21963f85be70800000000284eb23b2543e6b <|
  consChunk 288 0x800000000139382eac8b98668000000000688f904909a60d80000000007932b4a6dbf0ec <|
  consChunk 288 0x80000000001728527f9fdf898000000000a04844e91646d3800000000076cbcdf88b2a2b <|
  consChunk 288 0x80000000000011bbd4701df08000000000148c3a95fd77d08000000000949ebf3a3c83ac <|
  0x80000000000ab96f32fc999880000000000b97293e601e028000000000000003715bf514

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7026` pass. -/
theorem node7026_first : firstCheck 7026 node7026 = true := by
  cega

/-- The fields `13` to `24` of the node `7026` pass. -/
theorem node7026_second : fieldsCheck 13 12 7026 node7026 = true := by
  cega

/-- The stored value of the node `7027`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7027 : ℕ :=
  consChunk 288 0x80000000000060d6b9906c3680000000000095f0dd9511287fffffffffffc6cfadc8e7e9 <|
  consChunk 288 0x80000000000031b33a8e8ede7fffffffffffcce20612316d7fffffffffffbf38301f2997 <|
  consChunk 288 0x7fffffffffffdbff009486438000000000001014ee3bea757fffffffffffe9d7e072cdb7 <|
  consChunk 288 0x80000000000008346c6b971c7fffffffffffe4e4276fe465800000000000087190b81226 <|
  consChunk 288 0x7fffffffffffeae8a753c8497ffffffffffff8a6f162b3797ffffffffffffeca9d494296 <|
  consChunk 288 0x800000000000063724e9db6380000000000006e7e05d0e137ffffffffffffe80b878740a <|
  consChunk 288 0x7ffffffffffffe559080cf4d8000000000000dd2a327c0cd7ffffffffffffce3a66256a7 <|
  consChunk 288 0x7ffffffffffff979b35faa4d7ffffffffffffa653a0d7cb57ffffffffffffced7d5601e6 <|
  consChunk 288 0x800000021c89357d6dfc716e800000010a70cf668fe9a59d7ffffffffffff9f3e8558eaf <|
  consChunk 288 0x800000005702c808db167d40800000004b44ebddb3ef621980000000dd694355ff05d917 <|
  consChunk 288 0x800000000278f12353a34c5f800000001ed8c9a38e30788e800000001f7c9bc900df6817 <|
  consChunk 288 0x80000000067303b9a0f82753800000000a40336471d2408b800000000db0da185cc6ac42 <|
  consChunk 288 0x800000000117b4914c4e88f28000000004554acb68f5eda480000000003263a845c3b55d <|
  consChunk 288 0x800000000179469c949553e7800000000062fdc2a7bee1978000000002bd30061d6cb166 <|
  consChunk 288 0x8000000001550b78d15a8eeb8000000000729fb10ff6e7e3800000000081e667cc538dbd <|
  consChunk 288 0x8000000000182ade8330ac678000000000adc3de33e31a9780000000007ecd1bde9e98d5 <|
  consChunk 288 0x800000000000127a746a1ecc800000000015af5ad966c7b78000000000a319d65634da43 <|
  0x80000000000b3f784f0da31080000000000c1f3769f956f68000000000000003890c9bfa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7027` pass. -/
theorem node7027_first : firstCheck 7027 node7027 = true := by
  cega

/-- The fields `13` to `24` of the node `7027` pass. -/
theorem node7027_second : fieldsCheck 13 12 7027 node7027 = true := by
  cega

/-- The stored value of the node `7028`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7028 : ℕ :=
  consChunk 288 0x8000000000005f5c89151688800000000000936eb4fc4d7b7fffffffffffcc5b7ddaebce <|
  consChunk 288 0x80000000000032142274a3ec7fffffffffffce86ac6d5dcb7fffffffffffbf49b10b23b4 <|
  consChunk 288 0x7fffffffffffdbc13dcce3ac8000000000001085aa9bc3797fffffffffffeb3e3e494b54 <|
  consChunk 288 0x800000000000090fd3d43b657fffffffffffe4f3c485c32080000000000007a7580fab4e <|
  consChunk 288 0x7fffffffffffeac5f4bf84f37ffffffffffff8932b4f32727ffffffffffffdcf88f8784a <|
  consChunk 288 0x80000000000006c8eade93c580000000000006f15d08f1ed7ffffffffffffddf9f1d1e62 <|
  consChunk 288 0x7ffffffffffffee32d413d248000000000000dc5064e7de17ffffffffffffcdb23e76ea5 <|
  consChunk 288 0x7ffffffffffff9a933a9180a7ffffffffffff9c6f72abbf57ffffffffffffcea41a61140 <|
  consChunk 288 0x80000002521b08ce629c3abb8000000129079184a72f8e597ffffffffffff96f214b6ecc <|
  consChunk 288 0x800000005fa939ecf661c11b8000000052470f8fa325d79480000000f28b41febcf13f48 <|
  consChunk 288 0x8000000002b7726f6426ff428000000021e16ceddb303af88000000022606a894badd216 <|
  consChunk 288 0x8000000007077f22c9f41e77800000000b409feaac76e8f2800000000ef3f9331770c960 <|
  consChunk 288 0x80000000013393bec6ecfa078000000004bb2fc787babb37800000000036d7e20dbe544f <|
  consChunk 288 0x80000000019d83301a34832680000000006a9823ddd7a30d8000000002fdf6520c0ca20e <|
  consChunk 288 0x800000000174fac8096ea63180000000007e40fc70deb9ef80000000008b7f04abde9b60 <|
  consChunk 288 0x8000000000193d42b4c1a9498000000000bd4093c690247f800000000087bd5b34a91e2f <|
  consChunk 288 0x800000000000133fd02f4e35800000000016ee38322bba648000000000b3ba8a29f42182 <|
  0x80000000000bcdd1660a8a6680000000000caf1af6382e0c8000000000000003a16806d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7028` pass. -/
theorem node7028_first : firstCheck 7028 node7028 = true := by
  cega

/-- The fields `13` to `24` of the node `7028` pass. -/
theorem node7028_second : fieldsCheck 13 12 7028 node7028 = true := by
  cega

/-- The stored value of the node `7029`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7029 : ℕ :=
  consChunk 288 0x8000000000005d1d8d21209d8000000000008f8f8f28c2977fffffffffffd30ebb84119e <|
  consChunk 288 0x8000000000003230a34b33a57fffffffffffd0b3b824668b7fffffffffffbfccd7136b07 <|
  consChunk 288 0x7fffffffffffdbb2f17149ff80000000000010e7a6341c2e7fffffffffffecf880a4c3b1 <|
  consChunk 288 0x80000000000009f5cd1a414a7fffffffffffe52b6b15d8f780000000000006b0a473931f <|
  consChunk 288 0x7fffffffffffeabc8464a3767ffffffffffff88a296741867ffffffffffffcb31df40d56 <|
  consChunk 288 0x80000000000007657cb8b00c80000000000006ee6e7efc057ffffffffffffd2df6d48aa9 <|
  consChunk 288 0x7fffffffffffff830581445d8000000000000da2de9c545a7ffffffffffffcd82877ffc8 <|
  consChunk 288 0x7ffffffffffff9e77a0544837ffffffffffff91e63c1b8d57ffffffffffffcee0a54ed17 <|
  consChunk 288 0x800000029005469f0d20e006800000014c520eab21fa45767ffffffffffff8e2610793bc <|
  consChunk 288 0x800000006992f08d55aa241d800000005a5ea7a81329c9fd800000010abcdfd5f5ee7e4f <|
  consChunk 288 0x8000000003007e7a7005e675800000002558897e53e8c2528000000025b6f681481eac6c <|
  consChunk 288 0x8000000007b2965c01c3f8c9800000000c658b654155f99c800000001069022b1dbd71ac <|
  consChunk 288 0x800000000153ccaad052e44c80000000052e7158fa4ac9d380000000003c4964f79b0a0b <|
  consChunk 288 0x8000000001c752a650ec7187800000000073013b17de7490800000000348c47d28a9ba7c <|
  consChunk 288 0x800000000199b795f87d7d0f80000000008bb8c82681313c80000000009613ac92ff4ec4 <|
  consChunk 288 0x80000000001a5f26b18b24a38000000000cf172e1044282f800000000091b7ab9fb710ac <|
  consChunk 288 0x800000000000140be25c90e58000000000184a34f2a283c38000000000c6d6c072637634 <|
  0x80000000000c64bf96c4a17780000000000d470a330e2b848000000000000003ba6f53c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7029` pass. -/
theorem node7029_first : firstCheck 7029 node7029 = true := by
  cega

/-- The fields `13` to `24` of the node `7029` pass. -/
theorem node7029_second : fieldsCheck 13 12 7029 node7029 = true := by
  cega

/-- The stored value of the node `7030`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7030 : ℕ :=
  consChunk 288 0x8000000000005a03468682998000000000008a2a20a6b08b7fffffffffffdb06f7780548 <|
  consChunk 288 0x80000000000031ff6a95dfb57fffffffffffd377f368e2fa7fffffffffffc0d02dd713d5 <|
  consChunk 288 0x7fffffffffffdbda7ce719f28000000000001138451be04e7fffffffffffef0f306a414a <|
  consChunk 288 0x8000000000000ae637d9c3a87fffffffffffe58ffae97b298000000000000588f1e585fa <|
  consChunk 288 0x7fffffffffffeacfa154381e7ffffffffffff88d7577a0d57ffffffffffffb7299094583 <|
  consChunk 288 0x800000000000080d6083155a80000000000006dd53e6c0c77ffffffffffffc6ab61ff699 <|
  consChunk 288 0x8000000000000036648b15f18000000000000d69cda2b7957ffffffffffffcdb82f03e68 <|
  consChunk 288 0x7ffffffffffffa35f714a29d7ffffffffffff86b4557fd177ffffffffffffcf9e76e6d26 <|
  consChunk 288 0x80000002d7ad2f04be93e206800000017506c74a7e8dcc9f7ffffffffffff84d7b98a3dd <|
  consChunk 288 0x8000000074f148d63b7215ea8000000063bb76549ee355a3800000012677eb8da2a43a6b <|
  consChunk 288 0x8000000003562115ad0568df80000000294e54dbbbc6de3a8000000029946fb14bbf4417 <|
  consChunk 288 0x8000000008781e9c757b9ffe800000000db45c17524ddb94800000001218ab051d1fd6c5 <|
  consChunk 288 0x8000000001791dfe9a9bc1a58000000005b0d2c785611671800000000042fa5b07cc1b35 <|
  consChunk 288 0x8000000001f7a7685a666ab080000000007c496b1d50b07380000000039f5a037121507e <|
  consChunk 288 0x8000000001c40a879d33829080000000009b56e4486e63d18000000000a1bd0f0265f497 <|
  consChunk 288 0x80000000001b902e55ca1b288000000000e3ae5d8c86d2c080000000009cd84bb85534f5 <|
  consChunk 288 0x80000000000014de9d38ee2f800000000019c488c7ccdb238000000000dcce5ad8939e11 <|
  0x80000000000d047ba96eece680000000000de72e7cd6f5298000000000000003d42334c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7030` pass. -/
theorem node7030_first : firstCheck 7030 node7030 = true := by
  cega

/-- The fields `13` to `24` of the node `7030` pass. -/
theorem node7030_second : fieldsCheck 13 12 7030 node7030 = true := by
  cega

/-- The stored value of the node `7031`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7031 : ℕ :=
  consChunk 288 0x80000000000055f6482551178000000000008313546f1d047fffffffffffe462c2bef1c5 <|
  consChunk 288 0x8000000000003176b14e00ae7fffffffffffd6e2bc2a84047fffffffffffc262edc91a53 <|
  consChunk 288 0x7fffffffffffdc3e91ff64648000000000001174c76cc1877ffffffffffff18b24eab599 <|
  consChunk 288 0x8000000000000be0e429fad17fffffffffffe6268d9bbe50800000000000042b9510e571 <|
  consChunk 288 0x7fffffffffffeb02becf888d7ffffffffffff89eace74ddb7ffffffffffffa0b26fad371 <|
  consChunk 288 0x80000000000008c1187e101080000000000006bc3485ecaa7ffffffffffffb94d324c374 <|
  consChunk 288 0x80000000000000fe97d55bcd8000000000000d175cf9512a7ffffffffffffce60c3698c6 <|
  consChunk 288 0x7ffffffffffffa962406cf597ffffffffffff7ad6d4b683c7ffffffffffffd0efa23de4e <|
  consChunk 288 0x800000032aa743083f07006780000001a3f08d5e1445355b7ffffffffffff7b04e559343 <|
  consChunk 288 0x8000000081fb80c0a0342fd3800000006e93f2cafeb19b66800000014645558728ed5c26 <|
  consChunk 288 0x8000000003babb876fe6762d800000002dd4d79d06c696b1800000002e0ff46b13bf4f85 <|
  consChunk 288 0x80000000095c6eceead43979800000000f33192b6ac29ce580000000140ce7cb51a2dc0a <|
  consChunk 288 0x8000000001a461a23d3692c180000000064442ff61ec273980000000004b3d6db1f5278b <|
  consChunk 288 0x80000000022f96ca4ebdc1498000000000868095f0678d07800000000403b3296e179e71 <|
  consChunk 288 0x8000000001f4d456921ba4d58000000000ad7687b9a4db298000000000ae955f416cc330 <|
  consChunk 288 0x80000000001cd018383c81178000000000fb7c2465cfe3838000000000a93c2a5c1547fc <|
  consChunk 288 0x80000000000015b7ea56cfc580000000001b5e370e64bb438000000000f60b60fc1f0b77 <|
  0x80000000000dad2f900735af80000000000e8fa1d94a5c588000000000000003ee83c6cd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7031` pass. -/
theorem node7031_first : firstCheck 7031 node7031 = true := by
  cega

/-- The fields `13` to `24` of the node `7031` pass. -/
theorem node7031_second : fieldsCheck 13 12 7031 node7031 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

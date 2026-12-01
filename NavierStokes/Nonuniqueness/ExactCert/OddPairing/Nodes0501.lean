/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0489
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4008` to `4015` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4008` to `4015`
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

* `node4008` to `node4015`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4008_first`, `_second` to `node4015_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4008`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4008 : ℕ :=
  consChunk 288 0x7ffffffffffffff9f59d0eb47ffffffffffffff984c5b1d88000000000000006483c3e62 <|
  consChunk 288 0x7ffffffffffffffc2f4625f280000000000000045afef1fc80000000000000050dd1071b <|
  consChunk 288 0x8000000000000002b049952d7ffffffffffffffeee0c7e6880000000000000031e578d5a <|
  consChunk 288 0x7fffffffffffffff0485982c8000000000000001a5ab0a9a7ffffffffffffffdcfd376fd <|
  consChunk 288 0x800000000000000122537c36800000000000000053e02b367ffffffffffffffeb26c269e <|
  consChunk 288 0x8000000000000000990cdab67fffffffffffffff2752e08580000000000000002883c141 <|
  consChunk 288 0x7ffffffffffffffff5040a1a7fffffffffffffff48abd4ff80000000000000006b3c1c21 <|
  consChunk 288 0x8000000000000000788508297ffffffffffffffff01439978000000000000000a38a40ef <|
  consChunk 288 0x80000000075f33cf36f5271a8000000006ecd50a633192918000000000000000089167d6 <|
  consChunk 288 0x800000000353a13f614894d480000000047ac0c9eeed6acc800000000665e223005669c0 <|
  consChunk 288 0x8000000000336c19d4aeaafd8000000001b495ec169ee90280000000028d7b7d47f4ae70 <|
  consChunk 288 0x800000000079cba745454ad28000000000d6f5c8551a90b780000000014481e8ff46cc03 <|
  consChunk 288 0x800000000004d2133af41de680000000004c3a4313f28be780000000002b5354bdf39dad <|
  consChunk 288 0x80000000002029828024c9c6800000000001204e0c2b4ee4800000000039bdb15747bd5d <|
  consChunk 288 0x8000000000170681f56846ed800000000007e0701b61f2b48000000000100c6512681793 <|
  consChunk 288 0x8000000000002ce2064e3dd8800000000012523e70114822800000000000158ee785a89f <|
  consChunk 288 0x80000000000000000016d1d08000000000000d34a2d70c2b800000000009f31c8cab6f4d <|
  0x800000000000d3d00577d80a8000000000005794bb82514780000000000000000037eaf5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4008` pass. -/
theorem node4008_first : firstCheck 4008 node4008 = true := by
  cega

/-- The fields `13` to `24` of the node `4008` pass. -/
theorem node4008_second : fieldsCheck 13 12 4008 node4008 = true := by
  cega

/-- The stored value of the node `4009`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4009 : ℕ :=
  consChunk 288 0x7ffffffffffffffb5ed6c4b97ffffffffffffffb0868ea9a8000000000000004d07c702a <|
  consChunk 288 0x7ffffffffffffffd1348d58a800000000000000356a4ed9a8000000000000003dfa545ee <|
  consChunk 288 0x80000000000000020fb5382a7fffffffffffffff2df9a5f580000000000000026406b26c <|
  consChunk 288 0x7fffffffffffffff3f2394068000000000000001435acc247ffffffffffffffe5278abbe <|
  consChunk 288 0x8000000000000000dea85d068000000000000000403b23297fffffffffffffff002aaf4e <|
  consChunk 288 0x80000000000000007570c96f7fffffffffffffff59e0e62380000000000000001f294ffb <|
  consChunk 288 0x7ffffffffffffffff77c52d17fffffffffffffff736306f28000000000000000522283a5 <|
  consChunk 288 0x80000000000000005c5d66fa7ffffffffffffffff3b5ef0480000000000000007d5f3552 <|
  consChunk 288 0x8000000005a6e512e8f3c91280000000054f27914c63d89f800000000000000006a0fe18 <|
  consChunk 288 0x80000000028d253bd39f531d80000000036f5f5f5cfa9e4e8000000004e7d9721ff638f3 <|
  consChunk 288 0x80000000002773f03b7825f980000000014ef02d658858008000000001f54083674143e1 <|
  consChunk 288 0x80000000005d7e22028f31668000000000a4fa78a64597cc8000000000f900bb53f7972e <|
  consChunk 288 0x800000000003b0b47b415ad480000000003a870c7d7ea5a7800000000021434faf7e1d19 <|
  consChunk 288 0x800000000018ad7f2a050822800000000000de955221117880000000002c54ed319cd92b <|
  consChunk 288 0x800000000011ae789f8ff9f0800000000006083590f567e180000000000c5596ff5cbc46 <|
  consChunk 288 0x80000000000022d8e88c773f80000000000e0e1e4a2ae78c80000000000010db8107e9d6 <|
  consChunk 288 0x800000000000000000117b278000000000000a447cf7dd1e800000000007a0de3217e436 <|
  0x800000000000c63becbebda28000000000004cb643f528a680000000000000000037dd39

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4009` pass. -/
theorem node4009_first : firstCheck 4009 node4009 = true := by
  cega

/-- The fields `13` to `24` of the node `4009` pass. -/
theorem node4009_second : fieldsCheck 13 12 4009 node4009 = true := by
  cega

/-- The stored value of the node `4010`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4010 : ℕ :=
  consChunk 288 0x7ffffffffffffffc9882a44f7ffffffffffffffc58fd3eb680000000000000038a3dd940 <|
  consChunk 288 0x7ffffffffffffffdd95a3cb080000000000000027483a1cc8000000000000002d939dc6e <|
  consChunk 288 0x8000000000000001842a9c967fffffffffffffff658511be8000000000000001c226a3ed <|
  consChunk 288 0x7fffffffffffffff721a9f848000000000000000ede3b2037ffffffffffffffec405fb78 <|
  consChunk 288 0x8000000000000000a3d2357f80000000000000002f334e227fffffffffffffff43c43f11 <|
  consChunk 288 0x8000000000000000567212ac7fffffffffffffff85cebfdf800000000000000016fb6ddf <|
  consChunk 288 0x7ffffffffffffffff9ae40df7fffffffffffffff9888f6c680000000000000003c5dab3e <|
  consChunk 288 0x800000000000000043ead37f7ffffffffffffffff6e907fe80000000000000005c360f52 <|
  consChunk 288 0x8000000004283fcfb62f463e8000000003e7adda56feccf3800000000000000004e9650e <|
  consChunk 288 0x8000000001e08ba0edaf2c1d800000000286eb6dde78217c80000000039bcacd56855afe <|
  consChunk 288 0x80000000001d095bb93cf5ec8000000000f67e13e8995564800000000170d622b9828cb3 <|
  consChunk 288 0x800000000044d67bb642e378800000000079743c1e5756de8000000000b74795fdeedfc6 <|
  consChunk 288 0x800000000002b601af00505880000000002b1a07567479cc8000000000187e953ab1ab9c <|
  consChunk 288 0x80000000001229dad211169f800000000000a4a9d46418a7800000000020a571f5602aa7 <|
  consChunk 288 0x80000000000d05d04116969e8000000000046ec22144c7bf8000000000091744476375ab <|
  consChunk 288 0x80000000000019e5af72e97980000000000a57dcfdd4169a8000000000000c9a1fcdc932 <|
  consChunk 288 0x8000000000000000000cd97980000000000007a3d8b8e3f08000000000059c63f1c6677f <|
  0x800000000000b78b679cb75a80000000000041c3a25523d080000000000000000037dbaf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4010` pass. -/
theorem node4010_first : firstCheck 4010 node4010 = true := by
  cega

/-- The fields `13` to `24` of the node `4010` pass. -/
theorem node4010_second : fieldsCheck 13 12 4010 node4010 = true := by
  cega

/-- The stored value of the node `4011`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4011 : ℕ :=
  consChunk 288 0x7ffffffffffffffda25c3e197ffffffffffffffd763c4bf6800000000000000275c35041 <|
  consChunk 288 0x7ffffffffffffffe8146c7508000000000000001b4d257678000000000000001facb3dfa <|
  consChunk 288 0x80000000000000010dd3aaa77fffffffffffffff949ed2b3800000000000000138e487db <|
  consChunk 288 0x7fffffffffffffff9d58449b8000000000000000a5630c927fffffffffffffff2456b104 <|
  consChunk 288 0x800000000000000071e68449800000000000000020c8fa2a7fffffffffffffff7d1fdcbe <|
  consChunk 288 0x80000000000000003c1fea707fffffffffffffffab0f93ad8000000000000000100283a5 <|
  consChunk 288 0x7ffffffffffffffffb936bf47fffffffffffffffb80f1e43800000000000000029ef26ac <|
  consChunk 288 0x80000000000000002f32a0667ffffffffffffffff9a75d5d800000000000000040180713 <|
  consChunk 288 0x8000000002e3c764bc8af5ba8000000002b6dff1019812388000000000000000036f057f <|
  consChunk 288 0x80000000014e1d31bcabf36e8000000001c1bfaf1b58c1208000000002822ee08001fc7a <|
  consChunk 288 0x80000000001431bcbb694e1d8000000000ab6bb05e47bea180000000010078dd1f791dbb <|
  consChunk 288 0x80000000002fe48fdaf83b7b8000000000547d1b29a9686a80000000007f7a605ac34550 <|
  consChunk 288 0x800000000001e1f1116f7bc680000000001dfe10ee1ab9158000000000110b2a1d85a2f1 <|
  consChunk 288 0x80000000000ca20db4157eeb8000000000007316f6f620f3800000000016b75eb032eb00 <|
  consChunk 288 0x80000000000910110ff91baa800000000003142fc147d9f680000000000654a2396754e9 <|
  consChunk 288 0x800000000000123ae5b746cb8000000000073158c703f6d480000000000008f3e46e5e56 <|
  consChunk 288 0x80000000000000000008ed4d8000000000000569ec179643800000000003e66fd15a603f <|
  0x800000000000a7e18bdefc148000000000003704cdd7128680000000000000000037a481

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4011` pass. -/
theorem node4011_first : firstCheck 4011 node4011 = true := by
  cega

/-- The fields `13` to `24` of the node `4011` pass. -/
theorem node4011_second : fieldsCheck 13 12 4011 node4011 = true := by
  cega

/-- The stored value of the node `4012`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4012 : ℕ :=
  consChunk 288 0x7ffffffffffffffe7c2a4e7b7ffffffffffffffe5feb2d9380000000000000019344c02b <|
  consChunk 288 0x7fffffffffffffff0ae34c20800000000000000117bf51688000000000000001448c002d <|
  consChunk 288 0x8000000000000000acd3713f7fffffffffffffffbb3992b58000000000000000c86624a7 <|
  consChunk 288 0x7fffffffffffffffc0cd1a88800000000000000069f15dfa7fffffffffffffff734c1a08 <|
  consChunk 288 0x800000000000000048f73d2f800000000000000014fc92617fffffffffffffffac28aa9d <|
  consChunk 288 0x80000000000000002686eb4e7fffffffffffffffc99895cb80000000000000000a458033 <|
  consChunk 288 0x7ffffffffffffffffd269e317fffffffffffffffd1e9695a80000000000000001ad85e95 <|
  consChunk 288 0x80000000000000001e3933477ffffffffffffffffbebf1088000000000000000290ccb46 <|
  consChunk 288 0x8000000001d9e96083b4a41a8000000001bd21ee850b00e5800000000000000002356712 <|
  consChunk 288 0x8000000000d6169223534b9280000000012027c43c5708e880000000019b6a48de79702b <|
  consChunk 288 0x80000000000cf18e191f3c3580000000006dddb6e512325a8000000000a45b1d4dc2f253 <|
  consChunk 288 0x80000000001eb5906a3ab5308000000000362ac06bcffd60800000000051b6ffe2bf662a <|
  consChunk 288 0x800000000001347f3b76977a8000000000133c327ee0c2c680000000000aee0e32877754 <|
  consChunk 288 0x80000000000818ffffd68e8a8000000000004a4ee0057cea80000000000e91749c9bc967 <|
  consChunk 288 0x800000000005d028a0e5caf7800000000001f897900894948000000000041056e1714fed <|
  consChunk 288 0x8000000000000c021875573d8000000000049c1f5f0b7c49800000000000060a8178a52c <|
  consChunk 288 0x80000000000000000005b71780000000000003aa00415deb8000000000027fa1e0a335af <|
  0x80000000000097955c861bc48000000000002cdafe78920a800000000000000000369a43

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4012` pass. -/
theorem node4012_first : firstCheck 4012 node4012 = true := by
  cega

/-- The fields `13` to `24` of the node `4012` pass. -/
theorem node4012_second : fieldsCheck 13 12 4012 node4012 = true := by
  cega

/-- The stored value of the node `4013`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4013 : ℕ :=
  consChunk 288 0x7fffffffffffffff25befda37fffffffffffffff15dabacd8000000000000000e2eeedd7 <|
  consChunk 288 0x7fffffffffffffff760d44d680000000000000009d6f937a8000000000000000b6a49f52 <|
  consChunk 288 0x80000000000000006145f4f07fffffffffffffffd94aa73f800000000000000070c9ae32 <|
  consChunk 288 0x7fffffffffffffffdc6cdaba80000000000000003ba236db7fffffffffffffffb0cdb28d <|
  consChunk 288 0x80000000000000002912b04b80000000000000000bce96c37fffffffffffffffd0ce0480 <|
  consChunk 288 0x800000000000000015b1086b7fffffffffffffffe1611916800000000000000005c9d0e7 <|
  consChunk 288 0x7ffffffffffffffffe63d7a17fffffffffffffffe60e43a080000000000000000f1a8eab <|
  consChunk 288 0x8000000000000000110206be7ffffffffffffffffdb2f10e8000000000000000171a7b9d <|
  consChunk 288 0x80000000010af407811f9ce08000000000fabb4823721ef58000000000000000013f2ff3 <|
  consChunk 288 0x800000000078a3299600dd138000000000a259c8c462557a8000000000e7c4f3f0611411 <|
  consChunk 288 0x8000000000074c04885c927180000000003dee6b4333312180000000005ca0fb49d854b4 <|
  consChunk 288 0x80000000001152e294dcc92d80000000001e8ca15e4d042880000000002e12d3d0fe32a9 <|
  consChunk 288 0x800000000000ada87c326db680000000000adad41903f8738000000000062acda2e07f0d <|
  consChunk 288 0x80000000000490c710129ca58000000000002a97ef870241800000000008387d4fdae518 <|
  consChunk 288 0x8000000000034821838eb1d68000000000011c09a84c92ae8000000000024c3456e77c40 <|
  consChunk 288 0x800000000000074d86ddc37680000000000299483305988380000000000003eae9a3af5b <|
  consChunk 288 0x8000000000000000000337348000000000000269e80cb3d0800000000001686688b02a0c <|
  0x80000000000085236b8760c2800000000000229a9409c2b3800000000000000000351610

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4013` pass. -/
theorem node4013_first : firstCheck 4013 node4013 = true := by
  cega

/-- The fields `13` to `24` of the node `4013` pass. -/
theorem node4013_second : fieldsCheck 13 12 4013 node4013 = true := by
  cega

/-- The stored value of the node `4014`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4014 : ℕ :=
  consChunk 288 0x7fffffffffffffff9ef7bb8c7fffffffffffffff97e760b0800000000000000064e39d8b <|
  consChunk 288 0x7fffffffffffffffc2aab5fe800000000000000045fefcec800000000000000051339cf4 <|
  consChunk 288 0x80000000000000002b4043567fffffffffffffffeeca0aa180000000000000003225dabe <|
  consChunk 288 0x7ffffffffffffffff02e553580000000000000001a8444c27fffffffffffffffdcc9134b <|
  consChunk 288 0x8000000000000000124396a98000000000000000053f8ca97fffffffffffffffeb037249 <|
  consChunk 288 0x800000000000000009a59f2e7ffffffffffffffff2628cf4800000000000000002936e66 <|
  consChunk 288 0x7fffffffffffffffff483db37ffffffffffffffff4768a58800000000000000006b6bf3a <|
  consChunk 288 0x8000000000000000078fb44a7ffffffffffffffffef9a6cf80000000000000000a45b16a <|
  consChunk 288 0x800000000077138afa93e8d280000000006fd44213b6a85f8000000000000000008e3567 <|
  consChunk 288 0x800000000035dba63f3db8ad8000000000487472326457b980000000006767982f2c500d <|
  consChunk 288 0x80000000000342f29213a87780000000001bacbd4b260f258000000000295f020dff33c8 <|
  consChunk 288 0x800000000007c1cb0e00120080000000000dab76f2fd2a9780000000001499fb66bc9c21 <|
  consChunk 288 0x8000000000004d65055107d1800000000004dd81c163afe2800000000002c361bbcc307a <|
  consChunk 288 0x8000000000020a90b63f866a800000000000140755d69e02800000000003af1ea4e98142 <|
  consChunk 288 0x800000000001790f1d28827d8000000000007e8948a3fc7280000000000109260a023607 <|
  consChunk 288 0x80000000000004136c66b6bd8000000000012969b0513a398000000000000288e0bd6697 <|
  consChunk 288 0x800000000000000000016df0800000000000019ebb6403fb800000000000a0f1daebfcc4 <|
  0x8000000000006f5d8d0b0a6580000000000018363d987fbe800000000000000000329505

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4014` pass. -/
theorem node4014_first : firstCheck 4014 node4014 = true := by
  cega

/-- The fields `13` to `24` of the node `4014` pass. -/
theorem node4014_second : fieldsCheck 13 12 4014 node4014 = true := by
  cega

/-- The stored value of the node `4015`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4015 : ℕ :=
  consChunk 288 0x7fffffffffffffffe7bcb8ab7fffffffffffffffe5f898998000000000000000193a1696 <|
  consChunk 288 0x7ffffffffffffffff0a9c4f480000000000000001180b8ef8000000000000000144df8d3 <|
  consChunk 288 0x80000000000000000ad0ccc07ffffffffffffffffbb23aee80000000000000000c8a41af <|
  consChunk 288 0x7ffffffffffffffffc0b43e7800000000000000006a193d07ffffffffffffffff731a0db <|
  consChunk 288 0x8000000000000000049144d48000000000000000014fea197ffffffffffffffffac06dd9 <|
  consChunk 288 0x80000000000000000269a7cf7ffffffffffffffffc986801800000000000000000a4fd6d <|
  consChunk 288 0x7fffffffffffffffffd1f8297ffffffffffffffffd1d63e0800000000000000001adba82 <|
  consChunk 288 0x800000000000000001e403f37fffffffffffffffffbe53b2800000000000000002919543 <|
  consChunk 288 0x80000000001e5875020d1ef080000000001c7bd52d2700f0800000000000000000239b8c <|
  consChunk 288 0x80000000000dc97e3ad72cd0800000000012837302fd284f80000000001a61936949fc51 <|
  consChunk 288 0x800000000000d70af156ccbb8000000000071e68a920019c80000000000a9d18560ea2cb <|
  consChunk 288 0x80000000000204387460077a8000000000038a8531dab73c8000000000055113feb86114 <|
  consChunk 288 0x80000000000013a9bc107b07800000000001457a1c218f72800000000000b87f515878ec <|
  consChunk 288 0x80000000000086ce3bc910e4800000000000068e17861a0e800000000000f645b82b9cce <|
  consChunk 288 0x80000000000063410cc4b508800000000000200f90e2477e8000000000004762cf3d3811 <|
  consChunk 288 0x8000000000000237064d06b88000000000004cb36fc4a2f680000000000001c75799bbdd <|
  consChunk 288 0x800000000000000000005b7f8000000000000132955f8c9e800000000000294c64332c72 <|
  0x80000000000053942f5c1eed8000000000000da3445e04538000000000000000002ce6b4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4015` pass. -/
theorem node4015_first : firstCheck 4015 node4015 = true := by
  cega

/-- The fields `13` to `24` of the node `4015` pass. -/
theorem node4015_second : fieldsCheck 13 12 4015 node4015 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0971
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7864` to `7871` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7864` to `7871`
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

* `node7864` to `node7871`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7864_first`, `_second` to `node7871_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7864`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7864 : ℕ :=
  consChunk 288 0x7fffffffffffff6b86db022f7fffffffffffff688f6a8acb800000000000009235536a43 <|
  consChunk 288 0x7fffffffffffffac9940ec8e80000000000000675019ab4e800000000000007c3974b587 <|
  consChunk 288 0x800000000000002be46548f17fffffffffffffec1d9fe627800000000000003bf2663dc2 <|
  consChunk 288 0x7ffffffffffffff6030494c780000000000000148283aa877fffffffffffffe2076a734a <|
  consChunk 288 0x800000000000000dc428edaa800000000000000c2617ed857ffffffffffffff04c7ee8ee <|
  consChunk 288 0x800000000000000660e25e447ffffffffffffff22f5260af8000000000000000276af333 <|
  consChunk 288 0x8000000000000001314877b37ffffffffffffff4252f805180000000000000073683c51b <|
  consChunk 288 0x8000000000000008e014ec437fffffffffffffff408857fa800000000000000bff27a01b <|
  consChunk 288 0x800000014d8e2c60cc318d70800000013783dbc1e01f54498000000000000000158f7319 <|
  consChunk 288 0x800000009bb57e030984713e80000000d1fedfa3e42bea0c8000000128906379689bdfa4 <|
  consChunk 288 0x8000000008ae8294ea108823800000004aca95415d6279718000000074f6d43bd33127c9 <|
  consChunk 288 0x800000000fb1d4d929bf8a4c800000001ef62edfd0d24c428000000033a78ce5e5ba6710 <|
  consChunk 288 0x80000000014886d69e91e493800000000851aa5b9dab8ba480000000050af093361ae5f3 <|
  consChunk 288 0x80000000038b28a8c1014783800000000029c4914b36222c8000000005a0c9d7ef9522b6 <|
  consChunk 288 0x8000000001e61b8e2466693080000000017f33c85a2a354d80000000011280058b6ea561 <|
  consChunk 288 0x80000000002c55fb34ba94f380000000022b8bd906d3171d80000000003829fdb044eba7 <|
  consChunk 288 0x800000000000000016c5e28580000000002751a8b414306e800000000176299cae22a0e1 <|
  0x800000000003e1b9aef9496f800000000003e11afb0573b2800000000000000001b93f2f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7864` pass. -/
theorem node7864_first : firstCheck 7864 node7864 = true := by
  cega

/-- The fields `13` to `24` of the node `7864` pass. -/
theorem node7864_second : fieldsCheck 13 12 7864 node7864 = true := by
  cega

/-- The stored value of the node `7865`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7865 : ℕ :=
  consChunk 288 0x7fffffffffffff6bee32730b7fffffffffffff69113959b98000000000000091a74bbd81 <|
  consChunk 288 0x7fffffffffffffac529d134a80000000000000676302098a800000000000007c10612f7c <|
  consChunk 288 0x800000000000002c4fb1544a7fffffffffffffebf5d41328800000000000003c546bc66f <|
  consChunk 288 0x7ffffffffffffff5e9133a878000000000000014bbb3a1687fffffffffffffe1adbb40f8 <|
  consChunk 288 0x800000000000000dcb5c3f8e800000000000000c3b26c7867ffffffffffffff03172f339 <|
  consChunk 288 0x800000000000000658340af07ffffffffffffff22eaaf7fa8000000000000000242d8125 <|
  consChunk 288 0x80000000000000013261d5987ffffffffffffff42b32cff2800000000000000732dc407b <|
  consChunk 288 0x8000000000000008ec4d64f77fffffffffffffff37af7f2e800000000000000c00461050 <|
  consChunk 288 0x80000001478bb20d6043a2878000000131cf700c145052b1800000000000000025f3f3ea <|
  consChunk 288 0x80000000994b1dd47ed8f3f680000000ce83cbf8ac6406d680000001236519837117bb19 <|
  consChunk 288 0x80000000089448acec470f908000000049d9a868cc7cbb5880000000734d745346691472 <|
  consChunk 288 0x800000000f9841e98548a60e800000001eb4976d49821d1f80000000331c4ad1240fae6c <|
  consChunk 288 0x8000000001429647e347329680000000084857be793b90458000000005047b9ce3b7ec48 <|
  consChunk 288 0x80000000037f183bf412d21880000000002a61f14ba8845c800000000597e3c68391f148 <|
  consChunk 288 0x8000000001e152eaa56278548000000001759b54b8e8e9f8800000000112d977946163dd <|
  consChunk 288 0x80000000002b499898472a61800000000221086d9a17019e800000000036653b55c7f3f1 <|
  consChunk 288 0x8000000000000000169d6acc800000000026b091b196ca2480000000016de09e6f324301 <|
  0x800000000003d72525648f52800000000003d686ac73e9fe800000000000000001b6a5a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7865` pass. -/
theorem node7865_first : firstCheck 7865 node7865 = true := by
  cega

/-- The fields `13` to `24` of the node `7865` pass. -/
theorem node7865_second : fieldsCheck 13 12 7865 node7865 = true := by
  cega

/-- The stored value of the node `7866`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7866 : ℕ :=
  consChunk 288 0x7fffffffffffff6c5fb723957fffffffffffff699cf2713e800000000000009110250379 <|
  consChunk 288 0x7fffffffffffffac13a9a5cc80000000000000676d33d693800000000000007bdddfefdd <|
  consChunk 288 0x800000000000002cb706fbed7fffffffffffffebcff5e6ff800000000000003cb0a954ce <|
  consChunk 288 0x7ffffffffffffff5cf2c2fad8000000000000014f424df977fffffffffffffe1561e657f <|
  consChunk 288 0x800000000000000dd2b0f2ea800000000000000c4f42fb907ffffffffffffff01657845e <|
  consChunk 288 0x80000000000000064fb7a7ee7ffffffffffffff22e7561638000000000000000217724b4 <|
  consChunk 288 0x80000000000000013344e1ea7ffffffffffffff431de5c6980000000000000072e8111d4 <|
  consChunk 288 0x8000000000000008f70f75e17fffffffffffffff2ef49dc5800000000000000bfff9a547 <|
  consChunk 288 0x8000000141958b87765fb08e800000012c278e6ee50f90288000000000000000363e598a <|
  consChunk 288 0x8000000096e2b4654c41b79880000000cb0d6b4c3a739037800000011e42f3a5898f8db8 <|
  consChunk 288 0x800000000879eb590ea5b2e98000000048e7ecde932df2488000000071a44286f0ff645b <|
  consChunk 288 0x800000000f7e2ebeaadf61ae800000001e7202368b8703b980000000328fd592db51a15e <|
  consChunk 288 0x80000000013cba743108304780000000083edd86fc845e258000000004fddf94482b34bc <|
  consChunk 288 0x8000000003732f22766ac5b980000000002b0747dbd66b1780000000058f07bff2b783b9 <|
  consChunk 288 0x8000000001dc9ea48518278480000000016c2beb15f6ba43800000000113398f6341074b <|
  consChunk 288 0x80000000002a381c286c557f800000000216b03417f42aa9800000000034a4096af11b0e <|
  consChunk 288 0x80000000000000001674b96680000000002608d466264dcb800000000165b6e9233a9a08 <|
  0x800000000003cc93b4ed6ff3800000000003cbf57938417f800000000000000001b40aac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7866` pass. -/
theorem node7866_first : firstCheck 7866 node7866 = true := by
  cega

/-- The fields `13` to `24` of the node `7866` pass. -/
theorem node7866_second : fieldsCheck 13 12 7866 node7866 = true := by
  cega

/-- The stored value of the node `7867`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7867 : ℕ :=
  consChunk 288 0x7fffffffffffff6cdadc78b17fffffffffffff6a3200b44e8000000000000090706f6653 <|
  consChunk 288 0x7fffffffffffffabdc1a420780000000000000676f0e961b800000000000007ba2650b4a <|
  consChunk 288 0x800000000000002d1a8e84847fffffffffffffebabf3a942800000000000003d07558597 <|
  consChunk 288 0x7ffffffffffffff5b53f86f080000000000000152bef8a877fffffffffffffe10075ee0a <|
  consChunk 288 0x800000000000000dda43c713800000000000000c62723e487fffffffffffffeffb134e32 <|
  consChunk 288 0x8000000000000006478572447ffffffffffffff22e9868d380000000000000001f4f53b6 <|
  consChunk 288 0x800000000000000133e8d1c07ffffffffffffff4391308e98000000000000007297c667d <|
  consChunk 288 0x800000000000000900688c597fffffffffffffff264e92b9800000000000000bfe5b8511 <|
  consChunk 288 0x800000013bab7b0080e3a9d980000001268bf8d3a892254c800000000000000046734958 <|
  consChunk 288 0x80000000947c2de376bd37c580000000c79ba0a6082be5e7800000011929c29262f88337 <|
  consChunk 288 0x80000000085f68fa545d72558000000047f5567b02045064800000006ffb2f48935d7a53 <|
  consChunk 288 0x800000000f6392f4bdb122de800000001e2e63aa7adb692480000000320220ba7c5536c7 <|
  consChunk 288 0x800000000136f2ce1a06b98080000000083535d80b6922b38000000004f71962cee321d7 <|
  consChunk 288 0x8000000003676b249b97ccc580000000002bb4bd2fc7b6c2800000000586322fb9bad29e <|
  consChunk 288 0x8000000001d7fe6e8d1045ab800000000162e50c0fa903c2800000000113a0e7364a2049 <|
  consChunk 288 0x800000000029227bb71ae01d80000000020c820ba24039be800000000032e7b4f8cfdfd3 <|
  consChunk 288 0x8000000000000000164bcf348000000000255ab6c3ebd19580000000015dac6f381ff534 <|
  0x800000000003c2058ccd6e45800000000003c167908df135800000000000000001b16e52

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7867` pass. -/
theorem node7867_first : firstCheck 7867 node7867 = true := by
  cega

/-- The fields `13` to `24` of the node `7867` pass. -/
theorem node7867_second : fieldsCheck 13 12 7867 node7867 = true := by
  cega

/-- The stored value of the node `7868`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7868 : ℕ :=
  consChunk 288 0x7fffffffffffff6d5f2a3ffb7fffffffffffff6acfe464c2800000000000008fc8a69470 <|
  consChunk 288 0x7fffffffffffffababb0d3bb800000000000006768e21ce2800000000000007b5e52fe3b <|
  consChunk 288 0x800000000000002d7a64c45a7fffffffffffffeb89bff57b800000000000003d589aa0f7 <|
  consChunk 288 0x7ffffffffffffff59b42989e800000000000001563237a927fffffffffffffe0acae0b74 <|
  consChunk 288 0x800000000000000de22b05ef800000000000000c74b9cad07fffffffffffffefdf9453d4 <|
  consChunk 288 0x80000000000000063fb135db7ffffffffffffff22efee78980000000000000001dbb34f1 <|
  consChunk 288 0x8000000000000001344699bf7ffffffffffffff440b5ffdf800000000000000723d7cdd2 <|
  consChunk 288 0x80000000000000090864dad77fffffffffffffff1db5f12a800000000000000bfb825023 <|
  consChunk 288 0x8000000135cd52b889515af38000000120fc7fdada9fdbcb800000000000000056961ab0 <|
  consChunk 288 0x8000000092177f14aaa71a3b80000000c42e59e95bb060e0800000011419658f81ccd566 <|
  consChunk 288 0x800000000844c0875950aa68800000004701ddfbd760c8a3800000006e523207bdb72a6b <|
  consChunk 288 0x800000000f48675f3558618b800000001de9b29bc8888c83800000003173238dca239beb <|
  consChunk 288 0x8000000001313ed5d9c90d5c80000000082b5b677aca4c898000000004f02655d80a263f <|
  consChunk 288 0x80000000035bca4df1cbfa5080000000002c6a691cfc37d580000000057d5fde01566974 <|
  consChunk 288 0x8000000001d37231040f11dc800000000159c6410640f2d2800000000114101eb91ee5e4 <|
  consChunk 288 0x80000000002809b9236cbb658000000002027d02d36c1d2880000000003131861ab6fcc3 <|
  consChunk 288 0x80000000000000001622ad1f800000000024a68ef8926417800000000155c12ccd97db80 <|
  0x800000000003b77ae8751d70800000000003b6dd2de7754b800000000000000001aed09d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7868` pass. -/
theorem node7868_first : firstCheck 7868 node7868 = true := by
  cega

/-- The fields `13` to `24` of the node `7868` pass. -/
theorem node7868_second : fieldsCheck 13 12 7868 node7868 = true := by
  cega

/-- The stored value of the node `7869`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7869 : ℕ :=
  consChunk 288 0x7fffffffffffff6dec5029657fffffffffffff6b7647a460800000000000008f191df69e <|
  consChunk 288 0x7fffffffffffffab824ac84680000000000000675adfde03800000000000007b11ea0866 <|
  consChunk 288 0x800000000000002dd69140d07fffffffffffffeb69559872800000000000003da48b805e <|
  consChunk 288 0x7ffffffffffffff58133f85a800000000000001599c1c2607fffffffffffffe05ac566a9 <|
  consChunk 288 0x800000000000000dea71cc24800000000000000c861d72e97fffffffffffffefc3d549bc <|
  consChunk 288 0x800000000000000638475cbe7ffffffffffffff22f9b150180000000000000001cbc7133 <|
  consChunk 288 0x80000000000000013459c72a7ffffffffffffff448b4010280000000000000071d9b1902 <|
  consChunk 288 0x80000000000000090f0d737e7fffffffffffffff152602e3800000000000000bf77f7e9c <|
  consChunk 288 0x800000012ffb06f8c4de0a4f800000011b79139ea0f02eac800000000000000066a80447 <|
  consChunk 288 0x800000008fb4ae297fac59ce80000000c0c59b3bf5ba333c800000010f11da4a128721df <|
  consChunk 288 0x800000000829f225725495ca80000000460d85f26bdcb1d0800000006ca9504bc7c5d883 <|
  consChunk 288 0x800000000f2ca7472c31abfd800000001da3eaa46d711d8c8000000030e2dcc2e012cbea <|
  consChunk 288 0x80000000012b9e32cc7745858000000008214a1bcf5c2ea58000000004e9047bd5d33753 <|
  consChunk 288 0x8000000003504b3d29572af080000000002d2840b2c3d0b08000000005748e4abe7e190e <|
  consChunk 288 0x8000000001cefa0c138f569a800000000150cf3badf2eaad80000000011487b8f5a37204 <|
  consChunk 288 0x800000000026eec5d908c68d8000000001f8a0807b6a2bbd80000000002f82a1c11c0e3c <|
  consChunk 288 0x800000000000000015f95414800000000023ecb2c962176880000000014df5462bbbd784 <|
  0x800000000003acf3f866b364800000000003ac5681c8e1bd800000000000000001ac3195

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7869` pass. -/
theorem node7869_first : firstCheck 7869 node7869 = true := by
  cega

/-- The fields `13` to `24` of the node `7869` pass. -/
theorem node7869_second : fieldsCheck 13 12 7869 node7869 = true := by
  cega

/-- The stored value of the node `7870`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7870 : ℕ :=
  consChunk 288 0x7fffffffffffff6e8230325b7fffffffffffff6c25097b30800000000000008e61f60018 <|
  consChunk 288 0x7fffffffffffffab5fe7f08b800000000000006745132eac800000000000007abd3f5796 <|
  consChunk 288 0x800000000000002e2f0123857fffffffffffffeb4ab98d36800000000000003deb1dd423 <|
  consChunk 288 0x7ffffffffffffff5671d6d6c8000000000000015cfb9716c7fffffffffffffe00ad1553f <|
  consChunk 288 0x800000000000000df315ab22800000000000000c969f05a27fffffffffffffefa7e04248 <|
  consChunk 288 0x8000000000000006314b86377ffffffffffffff2306846b980000000000000001c50b7b9 <|
  consChunk 288 0x80000000000000013420cf9a7ffffffffffffff451030ef9800000000000000716cba488 <|
  consChunk 288 0x80000000000000091467337a7fffffffffffffff0c9d31cf800000000000000bf25df0a4 <|
  consChunk 288 0x800000012a34b878fc7adbcf800000011601cd72360a0861800000000000000076a7c66b <|
  consChunk 288 0x800000008d53d7bbfb814fae80000000bd61857dd7687ae7800000010a1345e7b95e1b8a <|
  consChunk 288 0x80000000080eff81ef92ec738000000045185d9a46c5b833800000006b00a1be2e2b6516 <|
  consChunk 288 0x800000000f10512ea299528e800000001d5d0d94a57af95880000000305154b0ac091fd9 <|
  consChunk 288 0x80000000012610c3f396f0cb800000000816ff6e5a6d272b8000000004e1b2dc5b50e766 <|
  consChunk 288 0x800000000344ed5429c92f6780000000002dee0acbdf39a780000000056bbbe3116c82ea <|
  consChunk 288 0x8000000001ca964fdc043b1d800000000147ffeb0dba9d4980000000011508008ee1f1c6 <|
  consChunk 288 0x800000000025d26c2c61b6288000000001eeec57d6fd352080000000002ddbf387ffd1cd <|
  consChunk 288 0x800000000000000015cfc50a8000000000232d68e4d46eab8000000001464918c04770df <|
  0x800000000003a270ed461a65800000000003a1d3bcd7f3a8800000000000000001a99143

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7870` pass. -/
theorem node7870_first : firstCheck 7870 node7870 = true := by
  cega

/-- The fields `13` to `24` of the node `7870` pass. -/
theorem node7870_second : fieldsCheck 13 12 7870 node7870 = true := by
  cega

/-- The stored value of the node `7871`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7871 : ℕ :=
  consChunk 288 0x7fffffffffffff6f20ddcf297fffffffffffff6cdc3d0f1b800000000000008da31cda52 <|
  consChunk 288 0x7fffffffffffffab44a99c73800000000000006727622271800000000000007a603ddf74 <|
  consChunk 288 0x800000000000002e838818da7fffffffffffffeb2dfaae0b800000000000003e2c2aff61 <|
  consChunk 288 0x7ffffffffffffff54d138283800000000000001604e841df7fffffffffffffdfbcfd09ad <|
  consChunk 288 0x800000000000000dfc0724d6800000000000000ca63e2cf97fffffffffffffef8bce15b7 <|
  consChunk 288 0x80000000000000062ab8f0fb7ffffffffffffff2316ac0da80000000000000001c720fca <|
  consChunk 288 0x8000000000000001339cc7927ffffffffffffff459a223ae80000000000000070f6c31b5 <|
  consChunk 288 0x80000000000000091872b89b7fffffffffffffff041cc371800000000000000bec21fddd <|
  consChunk 288 0x80000001247ab4e89e6dfcbf800000011096f07b1182288c80000000000000008691e349 <|
  consChunk 288 0x800000008af52ee0df82019980000000ba025667b878093f80000001051df5574bf29d2f <|
  consChunk 288 0x8000000007f3ebd780b8b8b780000000442280f5ffc5b0fc80000000695850410f37571c <|
  consChunk 288 0x800000000ef366eaa0c474d8800000001d15239884081d32800000002fbe9d76c2085443 <|
  consChunk 288 0x80000000012096a3ec5de80d80000000080c7a79b245cbd98000000004da317d70e5cf4e <|
  consChunk 288 0x800000000339b0bd6be4cf0180000000002ebb5db8f2b69b800000000562e8037f2728b8 <|
  consChunk 288 0x8000000001c6476bcb36f83880000000013f58814ebf660880000000011590f79444a5c8 <|
  consChunk 288 0x800000000024b543d92aee088000000001e560c43ed7c08380000000002c3e246d1af4d9 <|
  consChunk 288 0x800000000000000015a6010080000000002268dfedc4365f80000000013ebd3b47b43dce <|
  0x80000000000397f201d8cf40800000000003975519dbef18800000000000000001a6efae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7871` pass. -/
theorem node7871_first : firstCheck 7871 node7871 = true := by
  cega

/-- The fields `13` to `24` of the node `7871` pass. -/
theorem node7871_second : fieldsCheck 13 12 7871 node7871 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

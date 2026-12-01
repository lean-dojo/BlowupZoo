/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0902
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7312` to `7319` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7312` to `7319`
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

* `node7312` to `node7319`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7312_first`, `_second` to `node7319_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7312`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7312 : ℕ :=
  consChunk 288 0x7fffffffffffe90c8a65a6ee7fffffffffffbdba945f372280000000000041563aa609b0 <|
  consChunk 288 0x7ffffffffffff19b72aa286280000000000012017a4eb5698000000000000b173f6ebb3e <|
  consChunk 288 0x800000000000086ffdc351b97ffffffffffffc5b5ee2008a80000000000003f5727db016 <|
  consChunk 288 0x800000000000005d16d3c4bf80000000000001cb238b6b9b7ffffffffffff85bc1ae0096 <|
  consChunk 288 0x80000000000003d665efe33d80000000000001d5f371d6b07ffffffffffffb6f5e701093 <|
  consChunk 288 0x7ffffffffffffeb75d1776fb7ffffffffffffd440a86ac02800000000000008609498685 <|
  consChunk 288 0x7ffffffffffffe5518d49eeb7ffffffffffffed045ef294a80000000000001f234086d24 <|
  consChunk 288 0x800000000000019bb1ea2d0f8000000000000002da633fd180000000000002415b497f13 <|
  consChunk 288 0x800000052c75a43f857097e48000000374402a0f697b72017ffffffffffffde032590211 <|
  consChunk 288 0x80000000ad19432e27c2e24980000000c663d0b1a4b4ab3b80000001e6fd2f195c797f53 <|
  consChunk 288 0x8000000007b0638cb4a924118000000030111e7747889f418000000063580c607c035abb <|
  consChunk 288 0x80000000097879356675b2568000000015c2568f73275ee2800000002aa6a7e0f0c9ba4d <|
  consChunk 288 0x80000000035f3bbed598dd978000000008dff486e5b1ddf380000000033cebd4e39a8f8f <|
  consChunk 288 0x80000000041bdb5b196bd065800000000037c0285175bd69800000000561677ad3fdf460 <|
  consChunk 288 0x80000000026509adc8cbdc568000000001a2d1555ab8f904800000000090b1b364709047 <|
  consChunk 288 0x8000000000325ff6f780b0a0800000000281b5d8ef7d99f680000000003535f401c890d5 <|
  consChunk 288 0x800000000000008abdadff5b80000000002be05556edc6ca8000000000e05c8c3ebdbe94 <|
  0x8000000000108125cc568a008000000000109ab9487cd2cc80000000000000006ecc7be2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7312` pass. -/
theorem node7312_first : firstCheck 7312 node7312 = true := by
  cega

/-- The fields `13` to `24` of the node `7312` pass. -/
theorem node7312_second : fieldsCheck 13 12 7312 node7312 = true := by
  cega

/-- The stored value of the node `7313`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7313 : ℕ :=
  consChunk 288 0x7fffffffffffe9bb0514af1f7fffffffffffbfb3891b75848000000000003fed2d452152 <|
  consChunk 288 0x7ffffffffffff1f4cb52f4d4800000000000115d81e33b008000000000000aa94ce2e25f <|
  consChunk 288 0x8000000000000816972f141e7ffffffffffffc865b33dd2b80000000000003ceb8f72675 <|
  consChunk 288 0x800000000000006b2a6525c080000000000001bf306917247ffffffffffff88105d71847 <|
  consChunk 288 0x80000000000003c295eee37080000000000001c824ba96767ffffffffffffba5b6f05a72 <|
  consChunk 288 0x7ffffffffffffec28360a0647ffffffffffffd52345f07208000000000000092a35bd4a8 <|
  consChunk 288 0x7ffffffffffffe611259ce847ffffffffffffeefad6c2b2e80000000000001ec29a9cc6b <|
  consChunk 288 0x800000000000019994f9b09b7fffffffffffffee40ea4c58800000000000022fe6ba2513 <|
  consChunk 288 0x8000000523a84a75798b73208000000371677a8e1c85ff2a7ffffffffffffdece796404b <|
  consChunk 288 0x80000000ac24efc487f2af0e80000000c5fb6b6cdc64943880000001e69a06a565d52892 <|
  consChunk 288 0x8000000007a08d7d80aa0064800000002fe8f2792558867a800000006363e5f2fedc9646 <|
  consChunk 288 0x80000000096b4fb6e5654b038000000015d5bfd92ae05886800000002a687883eaf597b1 <|
  consChunk 288 0x80000000035ce5891fb203ff8000000008cf44cdf699ef908000000003359d03eab2b89a <|
  consChunk 288 0x80000000041ade1f4f03b66a800000000036f4111a456975800000000568edfcd59d426b <|
  consChunk 288 0x80000000025c8fddb1670d278000000001a30b236be7a49680000000008ebd75bbd8d59e <|
  consChunk 288 0x8000000000312406e3f36f84800000000284c97ccded13d7800000000033c0c8ce2fdcb4 <|
  consChunk 288 0x80000000000000873adeeebb80000000002b856f14769c158000000000e0802bda042188 <|
  0x8000000000106d157772f3d980000000001086ace71ab0a680000000000000006ce46491

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7313` pass. -/
theorem node7313_first : firstCheck 7313 node7313 = true := by
  cega

/-- The fields `13` to `24` of the node `7313` pass. -/
theorem node7313_second : fieldsCheck 13 12 7313 node7313 = true := by
  cega

/-- The stored value of the node `7314`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7314 : ℕ :=
  consChunk 288 0x7fffffffffffea60da124bf47fffffffffffc1983d05fde58000000000003e911162b234 <|
  consChunk 288 0x7ffffffffffff24a9ec3b9fe80000000000010c0b536c9108000000000000a4163e29666 <|
  consChunk 288 0x80000000000007c0f4a40d5c7ffffffffffffcaf4508e72780000000000003aafb41c433 <|
  consChunk 288 0x8000000000000077d6d6ab6380000000000001b4cdcee6217ffffffffffff8a5564aab69 <|
  consChunk 288 0x80000000000003aede5108af80000000000001bb2393a74a7ffffffffffffbda0d544f0c <|
  consChunk 288 0x7ffffffffffffece4319e9d87ffffffffffffd5f8adbba1b800000000000009e71adcf58 <|
  consChunk 288 0x7ffffffffffffe6d693a84ef7fffffffffffff0d657f174880000000000001e65d1b575d <|
  consChunk 288 0x8000000000000197fe5f4dae7fffffffffffffdacf85cacf800000000000021e75f323e9 <|
  consChunk 288 0x800000051ae03385d951daa5800000036e9b7ea31c598eaf7ffffffffffffdfa28df4dae <|
  consChunk 288 0x80000000ab2f3c806734bdb580000000c590de12004e875280000001e62e41ef254351be <|
  consChunk 288 0x800000000790ce3dd8357149800000002fc114a1f00bb0c380000000636dc937051897cc <|
  consChunk 288 0x80000000095e9acc51a841758000000015e8b695efdf340d800000002a29450abab13f46 <|
  consChunk 288 0x80000000035a8dab601c153b8000000008be1ebaae2690e580000000032e550e564b1a88 <|
  consChunk 288 0x80000000041a0b835e694d2e8000000000362e73a7cbda1080000000057033cf102b4b5c <|
  consChunk 288 0x800000000253fd8aa57061ea8000000001a344ece593286780000000008cd9d99525dbbc <|
  consChunk 288 0x80000000002ff5afc302ea5a800000000287ae1ea6c505aa8000000000324cfc4178c463 <|
  consChunk 288 0x8000000000000083d152e2e380000000002b1aac9ab0c79f8000000000e0ce14ec51a95b <|
  0x80000000001058cb92709ae980000000001072645bcd990d80000000000000006b01f42c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7314` pass. -/
theorem node7314_first : firstCheck 7314 node7314 = true := by
  cega

/-- The fields `13` to `24` of the node `7314` pass. -/
theorem node7314_second : fieldsCheck 13 12 7314 node7314 = true := by
  cega

/-- The stored value of the node `7315`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7315 : ℕ :=
  consChunk 288 0x7fffffffffffeafe545766eb7fffffffffffc3695c767c358000000000003d41726cfbab <|
  consChunk 288 0x7ffffffffffff29d05d6bba6800000000000102ad8dbce9980000000000009df4ddf2b18 <|
  consChunk 288 0x800000000000076efcdbae7a7ffffffffffffcd62d0c5d39800000000000038a187b325a <|
  consChunk 288 0x800000000000008329ecef6380000000000001abe531e4277ffffffffffff8c8b6bcc725 <|
  consChunk 288 0x800000000000039b4366fbab80000000000001aee75d7cd77ffffffffffffc0c67f2c6c8 <|
  consChunk 288 0x7ffffffffffffeda8c99f5927ffffffffffffd6c1b00e0bb80000000000000a9795f4796 <|
  consChunk 288 0x7ffffffffffffe7a0faba9527fffffffffffff2973e2c22480000000000001e0cb936e67 <|
  consChunk 288 0x8000000000000196df01dfce7fffffffffffffc8829ff1f9800000000000020d0df68753 <|
  consChunk 288 0x80000005121e93e70c47790a800000036bdcbeb05cf0ddf17ffffffffffffe07e700aa95 <|
  consChunk 288 0x80000000aa385c60ff9d619080000000c52454d7b74c1c4a80000001e5ba50ee352cdd40 <|
  consChunk 288 0x8000000007812782aa032918800000002f99905cd93ce2a4800000006375c8d583e7e8c8 <|
  consChunk 288 0x8000000009525c4f3d7ebeba8000000015fb3922c51db2e58000000029e920ad0b1f679d <|
  consChunk 288 0x80000000035835141aa685118000000008ac8a476059728680000000032715dd23afd8be <|
  consChunk 288 0x8000000004196335757a34218000000000356f8dc1b9af9980000000057735ac6929fe3b <|
  consChunk 288 0x80000000024b5794ad5be7798000000001a37edc4d4db76480000000008b070641a31ee6 <|
  consChunk 288 0x80000000002ed54bd08874bd80000000028a6107fddeee30800000000030db31727b9f1a <|
  consChunk 288 0x80000000000000808047f7f980000000002aa001e444c8938000000000e145eb98d75acd <|
  0x800000000010444b90958a128000000000105de33499fbd48000000000000000692aa02e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7315` pass. -/
theorem node7315_first : firstCheck 7315 node7315 = true := by
  cega

/-- The fields `13` to `24` of the node `7315` pass. -/
theorem node7315_second : fieldsCheck 13 12 7315 node7315 = true := by
  cega

/-- The stored value of the node `7316`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7316 : ℕ :=
  consChunk 288 0x7fffffffffffeb93be7ba9767fffffffffffc527914305448000000000003bfdde1ad086 <|
  consChunk 288 0x7ffffffffffff2ec19c52b5b8000000000000f9bb1d190628000000000000982d4acdf8c <|
  consChunk 288 0x8000000000000720963607037ffffffffffffcfb23dd51cb800000000000036bf036c563 <|
  consChunk 288 0x800000000000008d3171dd4280000000000001a4608ce5017ffffffffffff8eb2b402b41 <|
  consChunk 288 0x8000000000000387c940644e80000000000001a367a940b57ffffffffffffc3ccde28a9c <|
  consChunk 288 0x7ffffffffffffee750aac2167ffffffffffffd77f15d1fec80000000000000b3bf9f4d91 <|
  consChunk 288 0x7ffffffffffffe86f88d768c7fffffffffffff43df26b14880000000000001db725ab661 <|
  consChunk 288 0x80000000000001962853fb307fffffffffffffb75613afea80000000000001fbb3d14926 <|
  consChunk 288 0x80000005096485fe061b0a4380000003692bafd8243884467ffffffffffffe16131c37d1 <|
  consChunk 288 0x80000000a9407cc7e8e1a67b80000000c4b5f61aa693eff580000001e53e9a1d30f4973e <|
  consChunk 288 0x8000000007719aa912436aad800000002f726ef025cd310380000000637bf447cf025791 <|
  consChunk 288 0x8000000009469574ef78f90f80000000160d44e41450d1e08000000029a81cc4c3de8dbe <|
  consChunk 288 0x800000000355dca82dd5161b80000000089a8ef406bb235680000000031fe121b3719c54 <|
  consChunk 288 0x800000000418e4a8bb3d60f7800000000034b79729c48ce480000000057df0216ed6c98a <|
  consChunk 288 0x800000000242a29ad36104058000000001a3b914ea9586808000000000894524342030ec <|
  consChunk 288 0x80000000002dc31ebf0fc16a80000000028cdf89f0e010d580000000002f6c14876869f8 <|
  consChunk 288 0x800000000000007d47020cb380000000002a15826e4e6a1f8000000000e1e73a43f8a2d9 <|
  0x8000000000102f98c1af1248800000000010492cdb3fe3e28000000000000000678b7661

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7316` pass. -/
theorem node7316_first : firstCheck 7316 node7316 = true := by
  cega

/-- The fields `13` to `24` of the node `7316` pass. -/
theorem node7316_second : fieldsCheck 13 12 7316 node7316 = true := by
  cega

/-- The stored value of the node `7317`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7317 : ℕ :=
  consChunk 288 0x7fffffffffffec21636254847fffffffffffc6d3836409ad8000000000003ac5e3b18625 <|
  consChunk 288 0x7ffffffffffff337f4b726b88000000000000f1304edec47800000000000092bc1deaed9 <|
  consChunk 288 0x80000000000006d5a644bf3b7ffffffffffffd1e3a3ab8ae800000000000035061f52247 <|
  consChunk 288 0x8000000000000095fb6a1802800000000000019e2a0409b27ffffffffffff90cb8b7e221 <|
  consChunk 288 0x80000000000003747365033a80000000000001989c3d37a07ffffffffffffc6b473e2189 <|
  consChunk 288 0x7ffffffffffffef4805803957ffffffffffffd831a3094b880000000000000bd49874fea <|
  consChunk 288 0x7ffffffffffffe941787a8247fffffffffffff5caece8a4b80000000000001d64ece7d7e <|
  consChunk 288 0x8000000000000195cc4c5f307fffffffffffffa74555180b80000000000001ea6c78e653 <|
  consChunk 288 0x8000000500b3077447aeda42800000036688b216b62554797ffffffffffffe249e9b2120 <|
  consChunk 288 0x80000000a847c4f4c5cf874f80000000c445e27378d169d780000001e4bb7a05442f36c6 <|
  consChunk 288 0x80000000076228b327c42b0f800000002f4bb7a147f6c645800000006380577c6525d924 <|
  consChunk 288 0x80000000093b46e06a0cd06480000000161ed61715bc654a80000000296648a8cf35063a <|
  consChunk 288 0x8000000003538541cc4e478480000000088833b546066050800000000318b85ff0ea3060 <|
  consChunk 288 0x8000000004188f11938a09ff80000000003406bfb3ad1d5d8000000005845f80b53a7b36 <|
  consChunk 288 0x800000000239e2fb97518e488000000001a3f3b20e1c6e9680000000008794666f78f427 <|
  consChunk 288 0x80000000002cbf5574cfaaaf80000000028f26fd3cf2566d80000000002e00541a5f1b4f <|
  consChunk 288 0x800000000000007a24ca9d178000000000297b65201fcf0e8000000000e2b17014408944 <|
  0x8000000000101ab6552b5b5b800000000010344498595cba800000000000000065efff09

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7317` pass. -/
theorem node7317_first : firstCheck 7317 node7317 = true := by
  cega

/-- The fields `13` to `24` of the node `7317` pass. -/
theorem node7317_second : fieldsCheck 13 12 7317 node7317 = true := by
  cega

/-- The stored value of the node `7318`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7318 : ℕ :=
  consChunk 288 0x7fffffffffffeca78e8bdbc17fffffffffffc86dd93ebbe7800000000000399913a3fb86 <|
  consChunk 288 0x7ffffffffffff380b20b056d8000000000000e90969373e380000000000008d9de74514e <|
  consChunk 288 0x800000000000068e119287957ffffffffffffd3f8119317280000000000003374cdc7d93 <|
  consChunk 288 0x800000000000009d962f44a480000000000001992bb34ae57ffffffffffff92d65130aff <|
  consChunk 288 0x800000000000036144add2d6800000000000018e7d17a0ba7ffffffffffffc97dd42e5df <|
  consChunk 288 0x7fffffffffffff020cd4e91d7ffffffffffffd8da182834480000000000000c61c052d52 <|
  consChunk 288 0x7ffffffffffffea1611823c47fffffffffffff73eb5c485080000000000001d15e6227c8 <|
  consChunk 288 0x8000000000000195bd6330f57fffffffffffff984b8cb24080000000000001d93cb582ab <|
  consChunk 288 0x80000004f80afb52c5234bf58000000363f412039d9a54227ffffffffffffe337b29597f <|
  consChunk 288 0x80000000a74e56b8044e52fa80000000c3d436159dbe211c80000001e43145262f000582 <|
  consChunk 288 0x800000000752d258a99a23ca800000002f257042e4677f10800000006382fb52c98a32ac <|
  consChunk 288 0x80000000093070d0f656687180000000162fe7e97edc4723800000002923b1f71fa6c01c <|
  consChunk 288 0x8000000003512fb0d0512f3f8000000008757f04ecd8c45a8000000003119d00292d5bbf <|
  consChunk 288 0x800000000418616bfe3befd58000000000335d2cb324eed480000000058a7feb27428da2 <|
  consChunk 288 0x8000000002311cde8ee7396c8000000001a42ec7dab0ae36800000000085f5135e2fd405 <|
  consChunk 288 0x80000000002bca04a6c039c080000000029134c82d41ea1880000000002c989c0a4c4f41 <|
  consChunk 288 0x800000000000007718f09d9a800000000028d20615cf206b8000000000e3a3e1b060391c <|
  0x80000000001005a75d536d358000000000101f2d96993e8f800000000000000064584edb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7318` pass. -/
theorem node7318_first : firstCheck 7318 node7318 = true := by
  cega

/-- The fields `13` to `24` of the node `7318` pass. -/
theorem node7318_second : fieldsCheck 13 12 7318 node7318 = true := by
  cega

/-- The stored value of the node `7319`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7319 : ℕ :=
  consChunk 288 0x7fffffffffffed268bf802437fffffffffffc9f737816fd68000000000003876ff9e9f88 <|
  consChunk 288 0x7ffffffffffff3c66e4417378000000000000e142ac49f89800000000000088cf2ec870a <|
  consChunk 288 0x8000000000000649bbb402bc7ffffffffffffd5f099d5eab80000000000003208fbf7705 <|
  consChunk 288 0x80000000000000a41069277680000000000001954fb116707ffffffffffff94d37470ca9 <|
  consChunk 288 0x800000000000034e3f44ddfe8000000000000185026fe1c37ffffffffffffcc29a434cac <|
  consChunk 288 0x7fffffffffffff0fe77e83a37ffffffffffffd979322078a80000000000000ce3bd7555b <|
  consChunk 288 0x7ffffffffffffeaeca917a2a7fffffffffffff899e408ca280000000000001cc9e9f8253 <|
  consChunk 288 0x8000000000000195ee956f467fffffffffffff8a63a2d7c880000000000001c8291b025a <|
  consChunk 288 0x80000004ef6d3063c15812a480000003616e0dd91e3f22927ffffffffffffe429abcd0e8 <|
  consChunk 288 0x80000000a6545031e7a0fa4480000000c3610b269fe7632180000001e3a04bc5a6bd5bb9 <|
  consChunk 288 0x80000000074398278d431c7e800000002eff9e0cf5999da4800000006383e6d1bc7cf70c <|
  consChunk 288 0x8000000009261362cda7b59880000000164074d2f681b5708000000028e0653b7541c386 <|
  consChunk 288 0x80000000034edcbc4ee4974b800000000862770eda57b34d80000000030a906462610c13 <|
  consChunk 288 0x8000000004185a8ab6b64900800000000032baf67e6016b98000000005904d6b321f318f <|
  consChunk 288 0x800000000228544420ff60fc8000000001a46a65639f45b1800000000084678b1a02d9fc <|
  consChunk 288 0x80000000002ae326f00fab008000000002930669c686975e80000000002b3592aae9a43b <|
  consChunk 288 0x800000000000007422c856ac80000000002819e5c4c62bcf8000000000e4bdcc1717ae10 <|
  0x80000000000ff06ed223149480000000001009eae5a7c3f2800000000000000062c47928

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7319` pass. -/
theorem node7319_first : firstCheck 7319 node7319 = true := by
  cega

/-- The fields `13` to `24` of the node `7319` pass. -/
theorem node7319_second : fieldsCheck 13 12 7319 node7319 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

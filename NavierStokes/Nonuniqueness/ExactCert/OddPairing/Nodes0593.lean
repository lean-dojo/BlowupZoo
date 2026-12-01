/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0581
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4744` to `4751` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4744` to `4751`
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

* `node4744` to `node4751`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4744_first`, `_second` to `node4751_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4744`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4744 : ℕ :=
  consChunk 288 0x7ffffffffffff0174a639a7e7fffffffffffbccead980217800000000000381765df3619 <|
  consChunk 288 0x7ffffffffffff5386d1cb71f80000000000011302557ce6080000000000006e016e4ba3c <|
  consChunk 288 0x800000000000085aa06bad827ffffffffffffc4d27bef50780000000000001d5dd8cd686 <|
  consChunk 288 0x8000000000000025db85345280000000000000c099ab32317ffffffffffffa981fca09b5 <|
  consChunk 288 0x80000000000002a9925d63648000000000000149fc2e3d6e7ffffffffffffb1b4677ac04 <|
  consChunk 288 0x7ffffffffffffe7a0f8cab067ffffffffffffdec41e62da37fffffffffffffcf79264280 <|
  consChunk 288 0x7ffffffffffffe4339e98c897ffffffffffffe3182349fcd800000000000012586258f3a <|
  consChunk 288 0x8000000000000131c0621ee080000000000000f038d437c580000000000001b396e2c87d <|
  consChunk 288 0x80000005e6eeb18969c30fa9800000038aab3884ad3e23c27ffffffffffffe14abeb731b <|
  consChunk 288 0x80000000dc3e57d7480f51cf800000013a440162b115a19280000003246b81785fab6c22 <|
  consChunk 288 0x8000000008404c0a970badff800000004e20cd01149df04b80000000a29a90cc6ad5cc51 <|
  consChunk 288 0x800000000e4d5330555e23518000000025867f7e89757a1f800000003622fe631fdc7a20 <|
  consChunk 288 0x80000000059c2009e45895f6800000000ae13fe2ac799f1180000000048eecc08dae295b <|
  consChunk 288 0x8000000005d26e20a78dc898800000000008748e895bf3458000000008bed334c5646f38 <|
  consChunk 288 0x8000000002c04020c35bb25c80000000037696a19d58a1f48000000000dd51f267235678 <|
  consChunk 288 0x80000000000ba62317815832800000000346a92129bbb83380000000003856a1e847b0c8 <|
  consChunk 288 0x80000000000000aac458134d800000000036e27550e2ce368000000001950e1b9fdf576c <|
  0x8000000000134de234219c3780000000001366ead458dd0480000000000000007eedf1c9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4744` pass. -/
theorem node4744_first : firstCheck 4744 node4744 = true := by
  cega

/-- The fields `13` to `24` of the node `4744` pass. -/
theorem node4744_second : fieldsCheck 13 12 4744 node4744 = true := by
  cega

/-- The stored value of the node `4745`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4745 : ℕ :=
  consChunk 288 0x7fffffffffffef388e9867587fffffffffffba947659e0ec8000000000003980a65d4820 <|
  consChunk 288 0x7ffffffffffff4d1b4788d0380000000000011efdd7289e7800000000000077367f4d7c6 <|
  consChunk 288 0x80000000000008c0f8ab6f757ffffffffffffc199cbb158680000000000002151e905a3a <|
  consChunk 288 0x800000000000000b8142f6b480000000000000dc334f5ecb7ffffffffffffa72597fe8bd <|
  consChunk 288 0x80000000000002b9ba22ff23800000000000015d5f2ec0957ffffffffffffae2a0d916a0 <|
  consChunk 288 0x7ffffffffffffe7ba657b7127ffffffffffffdd87baa93737fffffffffffffbf5e2bb840 <|
  consChunk 288 0x7ffffffffffffe40c41da6767ffffffffffffe0cb7c5ad1a800000000000012ddafbd71f <|
  consChunk 288 0x800000000000013bb9f962c4800000000000010738ad815f80000000000001c03f22b5b4 <|
  consChunk 288 0x80000005f5be4d7109533cc68000000390b104155c97ae7c7ffffffffffffe11f84c1f0f <|
  consChunk 288 0x80000000dddfd8e2b9d8dc54800000013b0ee48b224376f78000000326d7346226a173c3 <|
  consChunk 288 0x800000000855fdfc5cd22a2d800000004e42493bcb74244280000000a32cf5cf8ad538ba <|
  consChunk 288 0x800000000e50378a13374d6180000000259c8d620867938c800000003695287f0d90b500 <|
  consChunk 288 0x8000000005a102d6c779798d800000000b048a6aa72730a88000000004932587fc9da507 <|
  consChunk 288 0x8000000005d58f10a11bb895800000000008bd0929b137af8000000008c14347ebff4393 <|
  consChunk 288 0x8000000002cba130a96b43c580000000037a03fabe5018968000000000dc03dc289ed201 <|
  consChunk 288 0x80000000000d41099ecd386e8000000003470a5fd30ef0b18000000000376e1742fe6848 <|
  consChunk 288 0x80000000000000af50973abe800000000036c1f542dff4ad800000000195f54ede0841c9 <|
  0x80000000001367c490e107e980000000001380ac95012fa180000000000000008145e275

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4745` pass. -/
theorem node4745_first : firstCheck 4745 node4745 = true := by
  cega

/-- The fields `13` to `24` of the node `4745` pass. -/
theorem node4745_second : fieldsCheck 13 12 4745 node4745 = true := by
  cega

/-- The stored value of the node `4746`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4746 : ℕ :=
  consChunk 288 0x7fffffffffffee4e190a7abb7fffffffffffb84378677a508000000000003af88d31712a <|
  consChunk 288 0x7ffffffffffff4663a589f3c80000000000012b7ef3929c8800000000000080eb3c374eb <|
  consChunk 288 0x800000000000092b7ccbffd57ffffffffffffbe3d3900ff280000000000002589b027fe1 <|
  consChunk 288 0x7fffffffffffffef75147e6e80000000000000fa24a2aa6d7ffffffffffffa4b01d51da5 <|
  consChunk 288 0x80000000000002ca3fb38ca78000000000000171da780f9b7ffffffffffffaa82603471a <|
  consChunk 288 0x7ffffffffffffe7e58a0e9767ffffffffffffdc368d4938e7fffffffffffffaea832a3ae <|
  consChunk 288 0x7ffffffffffffe3f08d667b07ffffffffffffde68d2d36f28000000000000136afedfcfe <|
  consChunk 288 0x8000000000000146badc6f4c800000000000011ee7adb5ac80000000000001cd08a030e1 <|
  consChunk 288 0x8000000604e7f5a0189ce8ad8000000396dda4e037ab70147ffffffffffffe100cc64e9e <|
  consChunk 288 0x80000000df8bb3d6c42e855f800000013be185e59f8bc95080000003294fbfee7b144d5c <|
  consChunk 288 0x80000000086ca7c46a71f182800000004e65b1227d1c142880000000a3c153e69e985943 <|
  consChunk 288 0x800000000e53b8e82e06305d8000000025b2666301dc8713800000003709f38402766737 <|
  consChunk 288 0x8000000005a60a46ef93c1d7800000000b28792fe8ddb041800000000497b67eb0e6c012 <|
  consChunk 288 0x8000000005d8f3ad3c95070180000000000918e1ccefec298000000008c3609303ce6aef <|
  consChunk 288 0x8000000002d76a114605d27380000000037d7343e2125f968000000000dab884676eae80 <|
  consChunk 288 0x80000000000f0334e7104b9a8000000003473b6ca3b2335e80000000003676b458f4dc18 <|
  consChunk 288 0x80000000000000b3ff09d6fc80000000003680211df9429c8000000001970dc4d15d9e72 <|
  0x80000000001381ef9b66cdda8000000000139ab32e1d5fa8800000000000000083a52607

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4746` pass. -/
theorem node4746_first : firstCheck 4746 node4746 = true := by
  cega

/-- The fields `13` to `24` of the node `4746` pass. -/
theorem node4746_second : fieldsCheck 13 12 4746 node4746 = true := by
  cega

/-- The stored value of the node `4747`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4747 : ℕ :=
  consChunk 288 0x7fffffffffffed5785d4e5107fffffffffffb5dafc7cc5648000000000003c7fa0b35b59 <|
  consChunk 288 0x7ffffffffffff3f5d97aa2c680000000000013889d441adf80000000000008b23e70fa0d <|
  consChunk 288 0x800000000000099a48985a207ffffffffffffbabbc8b1f2280000000000002a07c447f4f <|
  consChunk 288 0x7fffffffffffffd1a9cb656c800000000000011a884165e27ffffffffffffa220bf3bfba <|
  consChunk 288 0x80000000000002db2633778e8000000000000187785003217ffffffffffffa6bd14d4ff5 <|
  consChunk 288 0x7ffffffffffffe8235d2f02e7ffffffffffffdacf920ec427fffffffffffff9d564961c3 <|
  consChunk 288 0x7ffffffffffffe3e143a24277ffffffffffffdbf0292d82a80000000000001400a70cecd <|
  consChunk 288 0x8000000000000152d179f0478000000000000137417fa01d80000000000001d9f5b1fc5d <|
  consChunk 288 0x80000006146e442cbf6934da800000039d324637e7a2e2f27ffffffffffffe0ef34eb712 <|
  consChunk 288 0x80000000e142414af330b522800000013cbc48f5d201cd4e800000032bd5e05c704fddb8 <|
  consChunk 288 0x800000000884511b4d6503dc800000004e8b24b43cfba93880000000a457c6f9495e7861 <|
  consChunk 288 0x800000000e57e2541cdbeb708000000025c80fe71a16a1cf8000000037816e23d799b956 <|
  consChunk 288 0x8000000005ab381f222deac7800000000b4d08b70374077980000000049ca405cc1d793b <|
  consChunk 288 0x8000000005dca0b985edbeef80000000000988873a514c268000000008c52cd670a5cef5 <|
  consChunk 288 0x8000000002e398e52a977a96800000000380e4af9991abb28000000000d97168c7dc4959 <|
  consChunk 288 0x800000000010ec8a9de3d2e88000000003473db847046233800000000035706bb5ce643e <|
  consChunk 288 0x80000000000000b8d0baff948000000000361d4ef2ed5bd48000000001985a542b336e7c <|
  0x8000000000139c6537748d82800000000013b5005e9f930c8000000000000000860bd0c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4747` pass. -/
theorem node4747_first : firstCheck 4747 node4747 = true := by
  cega

/-- The fields `13` to `24` of the node `4747` pass. -/
theorem node4747_second : fieldsCheck 13 12 4747 node4747 = true := by
  cega

/-- The stored value of the node `4748`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4748 : ℕ :=
  consChunk 288 0x7fffffffffffec5471f0ada37fffffffffffb35a4b090ad48000000000003e1667e7fd27 <|
  consChunk 288 0x7ffffffffffff3806de4da7080000000000014622940d014800000000000095e4b2f6dfc <|
  consChunk 288 0x8000000000000a0d768c91a87ffffffffffffb71486e7f0880000000000002eceb215b86 <|
  consChunk 288 0x7fffffffffffffb212d3ca0c800000000000013d787fc7ab7ffffffffffff9f76bf1d80d <|
  consChunk 288 0x80000000000002ec70627cc7800000000000019e4328ff547ffffffffffffa2d9f5570f4 <|
  consChunk 288 0x7ffffffffffffe874d184ab77ffffffffffffd951c37f3217fffffffffffff8b6776de94 <|
  consChunk 288 0x7ffffffffffffe3df2ecfbb07ffffffffffffd96195314328000000000000149f01d89d6 <|
  consChunk 288 0x80000000000001600c3eace98000000000000150415a4ad680000000000001e708eb651d <|
  consChunk 288 0x800000062453c8d3fbbe12b980000003a3b00eccbcad4e277ffffffffffffe0eb57ce337 <|
  consChunk 288 0x80000000e303d6b3207bbe0e800000013d9f8eb96c603ee5800000032e6a4d4c2005661c <|
  consChunk 288 0x80000000089d017622950241800000004eb2c3a1ec47a20f80000000a4f0685f9151e88a <|
  consChunk 288 0x800000000e5cbf0422d4fb628000000025dd8e9cf02e89888000000037fba551a33a34d2 <|
  consChunk 288 0x8000000005b08e26eb484860800000000b7234a746c419048000000004a1f26e16019040 <|
  consChunk 288 0x8000000005e09b0219e879cf80000000000a0c5c53014e3b8000000008c6a9bff4a5ea66 <|
  consChunk 288 0x8000000002f02b3e192187e5800000000384586b5ea29b118000000000d830415877c2a3 <|
  consChunk 288 0x800000000012fcb67c5b262580000000034712cf9bcedaf08000000000345b50241e377e <|
  consChunk 288 0x80000000000000bdc6bd57808000000000359a188a67323d800000000199ddde55a17b10 <|
  0x800000000013b7274d927007800000000013cf95e9362db080000000000000008879aec3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4748` pass. -/
theorem node4748_first : firstCheck 4748 node4748 = true := by
  cega

/-- The fields `13` to `24` of the node `4748` pass. -/
theorem node4748_second : fieldsCheck 13 12 4748 node4748 = true := by
  cega

/-- The stored value of the node `4749`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4749 : ℕ :=
  consChunk 288 0x7fffffffffffeb447a755d017fffffffffffb0c0ab881eec8000000000003fbd6b435e54 <|
  consChunk 288 0x7ffffffffffff305d4452cd88000000000001544d4961d748000000000000a131cf48374 <|
  consChunk 288 0x8000000000000a852058d0e57ffffffffffffb346840713d800000000000033e1060f668 <|
  consChunk 288 0x7fffffffffffff90a3f9af2080000000000001630fcbb9fd7ffffffffffff9cb1652038e <|
  consChunk 288 0x80000000000002fe20ebf7b580000000000001b6459c5c167ffffffffffff9ed8db19a5d <|
  consChunk 288 0x7ffffffffffffe8dad8ca6867ffffffffffffd7bc186c11a7fffffffffffff78dae2734b <|
  consChunk 288 0x7ffffffffffffe3eb1ec2f047ffffffffffffd6bd3d4f19a800000000000015466af460a <|
  consChunk 288 0x800000000000016e7998c2358000000000000169e1db961c80000000000001f44540e148 <|
  consChunk 288 0x80000006349b0ba55f46c0a180000003aa5823f13052eef17ffffffffffffe0f5c973337 <|
  consChunk 288 0x80000000e4d0c6b618e9b3c5800000013e8bb543bcc98a5e80000003310db93072e54366 <|
  consChunk 288 0x8000000008b6c00b9b73e59d800000004edcad180f4bf07080000000a58b4f10f0b4e22e <|
  consChunk 288 0x800000000e625a4e1fd6cc638000000025f2e69b2ffe6774800000003878a45fe53b741d <|
  consChunk 288 0x8000000005b60e27f90e1ad0800000000b97f7df632315868000000004a7a5e7b592185b <|
  consChunk 288 0x8000000005e4e76188bb46fd80000000000aa4b77ab47b318000000008c7d8f334bd2cff <|
  consChunk 288 0x8000000002fd1e1abfcb1a8f800000000387ce9f997fd9ac8000000000d6f6f63c360704 <|
  consChunk 288 0x8000000000153326222aa59e800000000346bc5d2babce01800000000033379d42c5eafc <|
  consChunk 288 0x80000000000000c2e22b3185800000000034f75705a514cc80000000019b9b4f6dda45dd <|
  0x800000000013d237ca1d8b14800000000013ea759354af3a80000000000000008aeea37b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4749` pass. -/
theorem node4749_first : firstCheck 4749 node4749 = true := by
  cega

/-- The fields `13` to `24` of the node `4749` pass. -/
theorem node4749_second : fieldsCheck 13 12 4749 node4749 = true := by
  cega

/-- The stored value of the node `4750`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4750 : ℕ :=
  consChunk 288 0x7fffffffffffea273b8ea0907fffffffffffae0d6391c461800000000000417535b24312 <|
  consChunk 288 0x7ffffffffffff285e9144b798000000000001630e14775208000000000000ad0f76f7ded <|
  consChunk 288 0x8000000000000b015f9654247ffffffffffffaf50d08392a800000000000039415905f0a <|
  consChunk 288 0x7fffffffffffff6d5118340e800000000000018b693214bd7ffffffffffff99cff57c9e4 <|
  consChunk 288 0x80000000000003103ad1b62d80000000000001cf8a63702e7ffffffffffff9ab9a8171a1 <|
  consChunk 288 0x7ffffffffffffe95668140447ffffffffffffd60d80a65ab7fffffffffffff65b007ee8b <|
  consChunk 288 0x7ffffffffffffe405e5e16b77ffffffffffffd40354d7110800000000000015f73ff898d <|
  consChunk 288 0x800000000000017e27feccae80000000000001841cd8ad328000000000000201ae36c7b2 <|
  consChunk 288 0x800000064546925294e8888980000003b12baea05fa1568c7ffffffffffffe10f1a72e58 <|
  consChunk 288 0x80000000e6a96252a1cf80f0800000013f81185e668407418000000333c0d28b735ae396 <|
  consChunk 288 0x8000000008d193e53bc6b621800000004f08ffdfe0ae069580000000a628906346775ae8 <|
  consChunk 288 0x800000000e68bfafc74134558000000026081ba90fbf1aef8000000038f8756cd01f012c <|
  consChunk 288 0x8000000005bbb9eeaddb68e8800000000bbe4ca0246cdcb68000000004adc27bf45e723c <|
  consChunk 288 0x8000000005e98aca6424df2d80000000000b51e06a251c638000000008c8bc1dddac4959 <|
  consChunk 288 0x80000000030a6ded134f2f6780000000038b47712f0ef0d28000000000d5c7976bbf8766 <|
  consChunk 288 0x8000000000178f03ca9eec3b8000000003463c2e40c75ccd80000000003205bf8e77058b <|
  consChunk 288 0x80000000000000c82426b3ed800000000034361dd8f5103380000000019d959f7ea1f909 <|
  0x800000000013ed989c8dc9e880000000001405a124740fd480000000000000008d6aa948

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4750` pass. -/
theorem node4750_first : firstCheck 4750 node4750 = true := by
  cega

/-- The fields `13` to `24` of the node `4750` pass. -/
theorem node4750_second : fieldsCheck 13 12 4750 node4750 = true := by
  cega

/-- The stored value of the node `4751`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4751 : ℕ :=
  consChunk 288 0x7fffffffffffe8fc4f68e4467fffffffffffab3fb5e0d6b1800000000000433e55ab2ae3 <|
  consChunk 288 0x7ffffffffffff20087b04bd6800000000000172692e07d988000000000000b98200892ff <|
  consChunk 288 0x8000000000000b824e83c9447ffffffffffffab327897a1480000000000003ef25d1e7af <|
  consChunk 288 0x7fffffffffffff480dc61f3c80000000000001b6a0e941c87ffffffffffff96d1a556a54 <|
  consChunk 288 0x8000000000000322c1db506a80000000000001ea1c4ff5ca7ffffffffffff967c3fbb15b <|
  consChunk 288 0x7ffffffffffffe9e87c39ef17ffffffffffffd444e195e2a7fffffffffffff51e6ed89cf <|
  consChunk 288 0x7ffffffffffffe43055f9faf7ffffffffffffd13417ff697800000000000016b1e028656 <|
  consChunk 288 0x800000000000018f25f6c770800000000000019eeb2d5622800000000000020f4811f040 <|
  consChunk 288 0x800000065658e6a0bd06a01a80000003b82be11ca89733997ffffffffffffe137d8f1173 <|
  consChunk 288 0x80000000e88dfa86d9ddd37c80000001408013015c206d0880000003368446980a35ef81 <|
  consChunk 288 0x8000000008ed83f7a02cf637800000004f37dacf845eb62680000000a6c8412b39ad1465 <|
  consChunk 288 0x800000000e6ffaeafd88840180000000261d319fd3af0a7380000000397b2200f9c848f6 <|
  consChunk 288 0x8000000005c1934b941dfc5b800000000be52cc310538f538000000004b44c11acf27bc6 <|
  consChunk 288 0x8000000005ee8a54e05f9ab780000000000c140ca93492da8000000008c95512b82bb0e6 <|
  consChunk 288 0x80000000031816a74fce52f680000000038ec3043a393cd18000000000d4a458d2bbc756 <|
  consChunk 288 0x80000000001a0f30b5ef9cad800000000345943a2df4b13e800000000030c65a63efa09f <|
  consChunk 288 0x80000000000000cd8dd9fb7180000000003357b642037c5980000000019fcfd46c6bbd6b <|
  0x800000000014094bb7012284800000000014211a6598630080000000000000008fed8f53

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4751` pass. -/
theorem node4751_first : firstCheck 4751 node4751 = true := by
  cega

/-- The fields `13` to `24` of the node `4751` pass. -/
theorem node4751_second : fieldsCheck 13 12 4751 node4751 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

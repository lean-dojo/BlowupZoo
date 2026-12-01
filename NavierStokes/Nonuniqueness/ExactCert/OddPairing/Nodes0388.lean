/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0376
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3104` to `3111` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3104` to `3111`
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

* `node3104` to `node3111`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3104_first`, `_second` to `node3111_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3104`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3104 : ℕ :=
  consChunk 288 0x8000000000029ef6c68b2e558000000000097097385033097ffffffffff567c1494ca5ea <|
  consChunk 288 0x800000000000d8cc294bd5857ffffffffffd27d98b5b16fc7ffffffffffdf8fa825d4817 <|
  consChunk 288 0x7fffffffffff44ab3644e43580000000000022dcb928d6877ffffffffffe2763d871d583 <|
  consChunk 288 0x7fffffffffff81d04857c07f7fffffffffff0f3de2b94b4a800000000000ceafad8672db <|
  consChunk 288 0x7fffffffffff53627431e4627fffffffffffdecedb753bbb8000000000008a606fa56f42 <|
  consChunk 288 0x7ffffffffffff6f1bad1b4ec800000000000275ac4d71fdd8000000000005b2656384771 <|
  consChunk 288 0x7fffffffffffa9ad76e853628000000000008591a90667407ffffffffffffa0c6460b8d4 <|
  consChunk 288 0x7fffffffffffcb3cdabb78b88000000000001492c5d38b867fffffffffffe350f546bd1e <|
  consChunk 288 0x800000f4162646a6d26e9ec080000064566971e74c65ed10800000000000097ddee1b5b2 <|
  consChunk 288 0x80000021dac0156c831547588000002478e04a0424a641508000005b20391982ff6f5d50 <|
  consChunk 288 0x80000001c81a0e7639a049ff8000000aa3f0d483cb17192a8000001073a00df804c43ea0 <|
  consChunk 288 0x8000000298c13ed7064db1fb80000003b8e3434e907dbe6580000006f30f5e6a9e49182e <|
  consChunk 288 0x80000000a1c37711759451348000000129722cc1b4db8452800000008893364b455f870a <|
  consChunk 288 0x80000000e285d1eb9fb0c986800000000509d170e809229b8000000112a1a11a340a5b7b <|
  consChunk 288 0x800000005f60cbfb847dace680000000489074c15c6e26cb8000000016f892d35853c506 <|
  consChunk 288 0x8000000002eed5375ba8a0d0800000006f8d0bbd93fd33f6800000000757f3bd88eae39a <|
  consChunk 288 0x80000000000053f4f1517479800000000092f08078095fde800000002dff8f43a87226dc <|
  0x800000000095711d48f289cc800000000098220667fcb5488000000000000008c691e2e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3104` pass. -/
theorem node3104_first : firstCheck 3104 node3104 = true := by
  cega

/-- The fields `13` to `24` of the node `3104` pass. -/
theorem node3104_second : fieldsCheck 13 12 3104 node3104 = true := by
  cega

/-- The stored value of the node `3105`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3105 : ℕ :=
  consChunk 288 0x800000000003e2b8d1f325e180000000000b842fa99da2247ffffffffff41cd1a9d03a30 <|
  consChunk 288 0x8000000000016378bd3e67f97ffffffffffc62c6d885093a7ffffffffffd2ae4d25835ee <|
  consChunk 288 0x7ffffffffffeea08386477bc800000000000523131cce6717ffffffffffdba52a1ed0d2c <|
  consChunk 288 0x7fffffffffff9b60fd6d475c7ffffffffffed79ba5f9b5ad8000000000010ece3ac74e40 <|
  consChunk 288 0x7fffffffffff2fae2f3da7d57fffffffffffc37bd39bf863800000000000ac9d56a61110 <|
  consChunk 288 0x7fffffffffffee1bfb2dbd478000000000004861e45dbf1e8000000000005cc79c3746d2 <|
  consChunk 288 0x7fffffffffffa6815ce9392d800000000000992c3734e5647fffffffffffe8189968e508 <|
  consChunk 288 0x7fffffffffffbebcff755e5a8000000000000f991f69a2577fffffffffffcb48dfed1e76 <|
  consChunk 288 0x800000f308faa234214ec58080000064142aa7906cdd90b08000000000000a37e3870d44 <|
  consChunk 288 0x80000021bb14da371ac5f1588000002451a43f33a59c76f88000005ad51d2635413d6410 <|
  consChunk 288 0x80000001c5869fe21dcdd3298000000a991910af2120169c8000001064756c496c9f6788 <|
  consChunk 288 0x8000000296e3070fab392ea580000003b475170c8509822980000006ed98f740f4033223 <|
  consChunk 288 0x80000000a127a713ccef1be3800000012835dcb26b17b21880000000881131919e1c17f4 <|
  consChunk 288 0x80000000e1b7349fdbebca148000000004fbf8a85de82be3800000011194bcbcfd83f9c3 <|
  consChunk 288 0x800000005ee168f3b988af20800000004852bbb231f53c658000000016f63f68f878471d <|
  consChunk 288 0x8000000002ddd7f06840a6c4800000006f300d6ad8f5dee1800000000749dd29ece7dbfd <|
  consChunk 288 0x800000000000528be81c240880000000009517b5d2fad275800000002dc8e1e21dee9f32 <|
  0x8000000000964849934fea63800000000098f8f3a3ccc2ab8000000000000008b313f77a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3105` pass. -/
theorem node3105_first : firstCheck 3105 node3105 = true := by
  cega

/-- The fields `13` to `24` of the node `3105` pass. -/
theorem node3105_second : fieldsCheck 13 12 3105 node3105 = true := by
  cega

/-- The stored value of the node `3106`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3106 : ℕ :=
  consChunk 288 0x8000000000051e700f56fe5980000000000d879e6a6caece7ffffffffff2deba02448fa9 <|
  consChunk 288 0x800000000001eaf3cd32ea6d7ffffffffffba35ffacad6527ffffffffffc6215ff1aff2c <|
  consChunk 288 0x7ffffffffffe9193d3ba454a800000000000809871c4fa657ffffffffffd50a292256ce9 <|
  consChunk 288 0x7fffffffffffb4e5d8e94ad97ffffffffffea1b0287fc2fb8000000000014d1f582e4276 <|
  consChunk 288 0x7fffffffffff0d2f12b9a0297fffffffffffa8be4eec92ab800000000000cdcfea9f4260 <|
  consChunk 288 0x7fffffffffffe56a8942af1580000000000068bed16bed148000000000005e1711f37ac3 <|
  consChunk 288 0x7fffffffffffa3a579abf38f800000000000abf10aeeb8447fffffffffffd67c548d0abf <|
  consChunk 288 0x7fffffffffffb2a98ff9d6f78000000000000ab4f5bea6307fffffffffffb3b68214e816 <|
  consChunk 288 0x800000f200f16839d3fa7c4080000063d748053a0aaa8d408000000000000af800f033b0 <|
  consChunk 288 0x800000219b9099ddd417b850800000242a1e9d382b532d088000005a88819965e0d29820 <|
  consChunk 288 0x80000001c2efc60fde67c8028000000a8e4759841446affa8000001054fe1874179ff8f4 <|
  consChunk 288 0x8000000295126e875468219480000003affae95867d69a9c80000006e8151bb7ce1957ba <|
  consChunk 288 0x80000000a0882d913cca9a8a8000000126f43306226c9d3c80000000877e5be329e2629b <|
  consChunk 288 0x80000000e0e642fb304f8baa8000000004ece8df1425ba1d80000001108d3e33e0d4fbd2 <|
  consChunk 288 0x800000005e61f9b81e0b13e5800000004811872b243e72178000000016f2a04280478c0f <|
  consChunk 288 0x8000000002cd2acc5ac16626800000006ed3c74137fd365380000000073b1869be119eac <|
  consChunk 288 0x8000000000005119eb3ac84b80000000009747562348f933800000002d9057f7a4f544fb <|
  0x800000000096ff799640d4cb800000000099af273b576c3a80000000000000089f079fc5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3106` pass. -/
theorem node3106_first : firstCheck 3106 node3106 = true := by
  cega

/-- The fields `13` to `24` of the node `3106` pass. -/
theorem node3106_second : fieldsCheck 13 12 3106 node3106 = true := by
  cega

/-- The stored value of the node `3107`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3107 : ℕ :=
  consChunk 288 0x800000000006513de54a85ea80000000000f7988c27a8d777ffffffffff1ae39a9385a61 <|
  consChunk 288 0x8000000000026edb13a877d37ffffffffffaea26a518c4037ffffffffffb9f1c5b08218c <|
  consChunk 288 0x7ffffffffffe3b8d44e32a1b800000000000adee479715427ffffffffffcea994b350bd5 <|
  consChunk 288 0x7fffffffffffce46ce8bb6f67ffffffffffe6d9f41b8da3d800000000001897884515a06 <|
  consChunk 288 0x7ffffffffffeebfbd172d43c7fffffffffff8eaa5e7e3d76800000000000ede3945d0586 <|
  consChunk 288 0x7fffffffffffdce2e2f1d0038000000000008858dfe6c90c8000000000005f17629ea842 <|
  consChunk 288 0x7fffffffffffa1182d87c340800000000000bdd5ee3799867fffffffffffc5453508f772 <|
  consChunk 288 0x7fffffffffffa708caba617680000000000005ebaac482627fffffffffff9cacb7a883d3 <|
  consChunk 288 0x800000f0ff7f0769c29c5800800000639fb4486c528664408000000000000bbdc0e4d990 <|
  consChunk 288 0x800000217c683931577a8bd08000002402a17f97cf7292108000005a3b23c2c0948f51c0 <|
  consChunk 288 0x80000001c05c89c8c47147878000000a83889683c22e8eca8000001045640996b3b77aa8 <|
  consChunk 288 0x800000029351de56251356b580000003ab7bb7b7ae0b183080000006e29394a2b95facde <|
  consChunk 288 0x800000009fe6ea575a511ca38000000125aed5bbb574fb7f8000000086de407c2cb91383 <|
  consChunk 288 0x80000000e015e828efd88c178000000004dc9a254c9a8124800000010f8ba33b63540a51 <|
  consChunk 288 0x800000005de240d6292c7f778000000047cdc14f28d758988000000016edf2557f4fc122 <|
  consChunk 288 0x8000000002bcea38c22913df800000006e79c9c42e200c7080000000072b99653a2a797b <|
  consChunk 288 0x8000000000004fa008a351b88000000000997dea5281b47b800000002d5623a236e1f8b2 <|
  0x80000000009796db4a13ee7980000000009a44d509bfd4fa80000000000000088a742723

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3107` pass. -/
theorem node3107_first : firstCheck 3107 node3107 = true := by
  cega

/-- The fields `13` to `24` of the node `3107` pass. -/
theorem node3107_second : fieldsCheck 13 12 3107 node3107 = true := by
  cega

/-- The stored value of the node `3108`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3108 : ℕ :=
  consChunk 288 0x8000000000077a55f080cadf80000000001158b4fe83682f7ffffffffff08bf8fd7e773e <|
  consChunk 288 0x800000000002eed3efc383c77ffffffffffa3790b97200b87ffffffffffae27a558defa4 <|
  consChunk 288 0x7ffffffffffde82ebb0ad930800000000000da11024b6b4a7ffffffffffc8875abc7991d <|
  consChunk 288 0x7fffffffffffe76cc6d389fc7ffffffffffe3b8956e1239b800000000001c3b310a81e64 <|
  consChunk 288 0x7ffffffffffecc28bbffe03f7fffffffffff755299e094c88000000000010cc5c5725b30 <|
  consChunk 288 0x7fffffffffffd48a369f490b800000000000a71919b8eb468000000000005fcb81e0238d <|
  consChunk 288 0x7fffffffffff9ed78f225c8f800000000000ced228586d2f7fffffffffffb47fe9c9ad65 <|
  consChunk 288 0x7fffffffffff9be0247df0ed80000000000001423661ef737fffffffffff863d2417b037 <|
  consChunk 288 0x800000f00598896693fab900800000636d2d55bb2dcf9a008000000000000c888f121d94 <|
  consChunk 288 0x800000215dc0357d2de30f0080000023db6d69c5693d91f080000059ed97e76a63e30e30 <|
  consChunk 288 0x80000001bdd2f7d4fc5c8c0c8000000a78e4b3f416c4d7fe8000001035c99822336fd20c <|
  consChunk 288 0x8000000291a2677cd7eb7b2480000003a6fcd1d7edd61f2880000006dd20d786c5464388 <|
  consChunk 288 0x800000009f4570445b3281a3800000012466ff3f839f4f1c8000000086343cf74e10547e <|
  consChunk 288 0x80000000df489b8b698e042c8000000004cb08d89b8af916800000010e8fd7893e83b4c6 <|
  consChunk 288 0x800000005d61ddbf52d58d2a80000000478835000652855f8000000016e86ed0947c5262 <|
  consChunk 288 0x8000000002ad2d6f700becf3800000006e2361f82ea4cce680000000071b56dfe45e76b9 <|
  consChunk 288 0x8000000000004e1f4ad5746f80000000009bba06a4524f1c800000002d1a6ceba26e1de7 <|
  0x8000000000980eafee20824f80000000009aba443d01b5f180000000000000087560c9fe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3108` pass. -/
theorem node3108_first : firstCheck 3108 node3108 = true := by
  cega

/-- The fields `13` to `24` of the node `3108` pass. -/
theorem node3108_second : fieldsCheck 13 12 3108 node3108 = true := by
  cega

/-- The stored value of the node `3109`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3109 : ℕ :=
  consChunk 288 0x80000000000898fe62cad6bf800000000013240ac311e0577fffffffffef788976276d0c <|
  consChunk 288 0x8000000000036a8b954582917ffffffffff98c0820cb844c7ffffffffffa2ca641629142 <|
  consChunk 288 0x7ffffffffffd97ad3ae105c080000000000104e18a0d06e87ffffffffffc2a6fbf14436c <|
  consChunk 288 0x8000000000000041b92ea5007ffffffffffe0b8b52498efd800000000001fbac307dd2e2 <|
  consChunk 288 0x7ffffffffffeadc7bd3866837fffffffffff5cc8143cd5a88000000000012a65fbff72de <|
  consChunk 288 0x7fffffffffffcc655f6a5ad9800000000000c4ea4e7238428000000000006036a1fc84af <|
  consChunk 288 0x7fffffffffff9ce17410e589800000000000dede794128657fffffffffffa438293cefe1 <|
  consChunk 288 0x7fffffffffff91344b2c44347ffffffffffffcbd230e24d17fffffffffff7078247a331c <|
  consChunk 288 0x800000ef13b8d5bfd8e61f00800000633f4011d5905593208000000000000d57bbb25b53 <|
  consChunk 288 0x800000213fad35d68156a94880000023b4b1a7155875e70080000059a049f2df6e9e7930 <|
  consChunk 288 0x80000001bb581a09375eb1d48000000a6e5ee16cc58e2aba8000001026498d3b106da47c <|
  consChunk 288 0x800000029003d391fb0df1f380000003a281e7b97bc86d5c80000006d7c611ff72b93014 <|
  consChunk 288 0x800000009ea504e99946403c80000001231d8396b509581880000000858378a58c1d58cf <|
  consChunk 288 0x80000000de805eb8d8c9405e8000000004b83595858e526b800000010d993ed8800219f3 <|
  consChunk 288 0x800000005ce051e82e175dd08000000047418d6a0a1d4c8c8000000016e24ab6e88eb996 <|
  consChunk 288 0x80000000029e0692741afb94800000006dd197c3a96da24880000000070a4a7d22beb1d9 <|
  consChunk 288 0x8000000000004c98b7bd186d80000000009dfa413e26c73b800000002cdd52d0f199e4ef <|
  0x8000000000986749a74c305c80000000009b0fcce3fb215a80000000000000085fd4b0f3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3109` pass. -/
theorem node3109_first : firstCheck 3109 node3109 = true := by
  cega

/-- The fields `13` to `24` of the node `3109` pass. -/
theorem node3109_second : fieldsCheck 13 12 3109 node3109 = true := by
  cega

/-- The stored value of the node `3110`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3110 : ℕ :=
  consChunk 288 0x800000000009ac903dc42276800000000014da932094d0ac7fffffffffee7465d8757bf7 <|
  consChunk 288 0x800000000003e1b72c845c6d7ffffffffff8e7eab96fbbfd7ffffffffff97e0a33119bdc <|
  consChunk 288 0x7ffffffffffd4a388b9c270a8000000000012e4372bbd0ca7ffffffffffbd0b8b9999ee6 <|
  consChunk 288 0x80000000000018b0c2d9cb727ffffffffffdddbea09eea998000000000023144ffee4757 <|
  consChunk 288 0x7ffffffffffe90e85af6194d7fffffffffff451a54aef4c080000000000146b5c280932f <|
  consChunk 288 0x7fffffffffffc478e2130a82800000000000e1b91f2943cd800000000000605c2a19ffae <|
  consChunk 288 0x7fffffffffff9b33796380ed800000000000edf5125802ca7fffffffffff9478ab48adb2 <|
  consChunk 288 0x7fffffffffff87092a09be3b7ffffffffffff8608b916a997fffffffffff5b6cc45b489d <|
  consChunk 288 0x800000ee29e7438aae21d80080000063154ccfcf2deffd008000000000000e2a7e7846de <|
  consChunk 288 0x800000212234d351fb3068d8800000238e8ce045cca1ee2080000059537ec090c8d3a470 <|
  consChunk 288 0x80000001b8eff52d7c3666f38000000a63f5de3f8a1fe9a48000001016f74dab4a1091a4 <|
  consChunk 288 0x800000028e74ba5b18a1190f800000039e0d1ca3a3d78b3880000006d28942141977a732 <|
  consChunk 288 0x800000009e06a146bbb01e1a8000000121d2d667a01c721a8000000084cedd4ee2d0af55 <|
  consChunk 288 0x80000000ddbebd81c0b8e7728000000004a4250c01c0675b800000010ca6c0bb7d5289d6 <|
  consChunk 288 0x800000005c5d05f875aaec658000000046fa55fdbdc046bb8000000016dbb68ebf7fe605 <|
  consChunk 288 0x80000000028f82da21a07377800000006d852d9e2e7bddf18000000006f870afe018c5a2 <|
  consChunk 288 0x8000000000004b0d4faaebb38000000000a03d2a577782a2800000002c9eec3577369dc8 <|
  0x800000000098a108ac60bf7d80000000009b45d51be56cfe800000000000000849ddabdb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3110` pass. -/
theorem node3110_first : firstCheck 3110 node3110 = true := by
  cega

/-- The fields `13` to `24` of the node `3110` pass. -/
theorem node3110_second : fieldsCheck 13 12 3110 node3110 = true := by
  cega

/-- The stored value of the node `3111`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3111 : ℕ :=
  consChunk 288 0x80000000000ab4776a2981998000000000167b786bdb3a977fffffffffed7ff291cd6911 <|
  consChunk 288 0x8000000000045413e2a217787ffffffffff84b8a5b4be4a17ffffffffff8d703f7239973 <|
  consChunk 288 0x7ffffffffffcfffb2dfdacc6800000000001561d086bfab37ffffffffffb7b7b024e137a <|
  consChunk 288 0x80000000000030a63a4bf8e27ffffffffffdb2393432b684800000000002646283017927 <|
  consChunk 288 0x7ffffffffffe7597bb1c1bb57fffffffffff2e5751af681680000000000161a8ababdad1 <|
  consChunk 288 0x7fffffffffffbcc8eaa90635800000000000fd74069df36f800000000000603facce7bf4 <|
  consChunk 288 0x7fffffffffff99cb0bf2018d800000000000fc118cc5cc377fffffffffff854b254cfa85 <|
  consChunk 288 0x7fffffffffff7d61ef432ef47ffffffffffff43019ca511a7fffffffffff4728b5381400 <|
  consChunk 288 0x800000ed47bf445bdb50004080000062ee8c3e6b61d018708000000000000efff9bee903 <|
  consChunk 288 0x80000021054e916b4cd3e62880000023690ddf87c3c4b208800000590755f1058f2abfc0 <|
  consChunk 288 0x80000001b69d8bb0ba9c8d568000000a59a45107d6dd2a7e8000001007df1de16d1ff088 <|
  consChunk 288 0x800000028cf29b9d228263f880000003999f1e08a566412480000006cd6d5a5cc376441b <|
  consChunk 288 0x800000009d6af38c072d390980000001208711a97815650680000000841911707e0c0cf8 <|
  consChunk 288 0x80000000dd04cfee4e8aa27780000000048edfbb3b6617d5800000010bb6d5cba969499e <|
  consChunk 288 0x800000005bd74ee5c1fe3f458000000046b2face2af3f9c68000000016d4de2512628565 <|
  consChunk 288 0x800000000281aad05f71ad0c800000006d3ea1845fb0fb918000000006e5c89967fb4b18 <|
  consChunk 288 0x800000000000497e0c6396ac8000000000a281473a10fd6c800000002c5f48bbcec658d5 <|
  0x800000000098bc5d73c42a0380000000009b5cd3304202cb8000000000000008339233ba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3111` pass. -/
theorem node3111_first : firstCheck 3111 node3111 = true := by
  cega

/-- The fields `13` to `24` of the node `3111` pass. -/
theorem node3111_second : fieldsCheck 13 12 3111 node3111 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

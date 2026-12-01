/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0944
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7648` to `7655` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7648` to `7655`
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

* `node7648` to `node7655`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7648_first`, `_second` to `node7655_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7648`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7648 : ℕ :=
  consChunk 288 0x80000000000000de6844baf98000000000000110159882767ffffffffffffed604c3cf3b <|
  consChunk 288 0x800000000000006911a6cac57fffffffffffff8251bbaafc7fffffffffffff5fbe9bbec1 <|
  consChunk 288 0x7fffffffffffffc0dea979c9800000000000001b5ad058097fffffffffffffaf61ddcb64 <|
  consChunk 288 0x800000000000000ffe1e1b677fffffffffffffe035e9f144800000000000002c04a62409 <|
  consChunk 288 0x7fffffffffffffe664ff27c87fffffffffffffeb4aca7446800000000000001af5527361 <|
  consChunk 288 0x7ffffffffffffff47de94f0d80000000000000169857b5417fffffffffffffff1d66c4b7 <|
  consChunk 288 0x7ffffffffffffffbf56919d5800000000000000ed7c9d1b47ffffffffffffff5e6504348 <|
  consChunk 288 0x7ffffffffffffff66c8535eb7ffffffffffffffbc52405427ffffffffffffff3635e9e95 <|
  consChunk 288 0x800000060285fa2902ff3b59800000064913203e748d5e918000000000000003dcde5668 <|
  consChunk 288 0x8000000160633357247e78e88000000270d2f950753cac6c800000046f55b192f706f710 <|
  consChunk 288 0x800000000cabdc13c5fc8862800000007299db2d4fb3e66780000000d02e0b2bd3680e91 <|
  consChunk 288 0x800000001bdf3eae6b316d02800000003276865fcf571405800000004f11186f68fddc03 <|
  consChunk 288 0x8000000008770f7723cff46d800000000edc46c97ae7776080000000087c0a6574b9edec <|
  consChunk 288 0x800000000a81c3f6ca536e058000000000dd39546b2b125d800000000c3d47a07745b89a <|
  consChunk 288 0x8000000003c9dfa2f89ec5298000000003eaa5c3d4636bb88000000001467e8f44f390e1 <|
  consChunk 288 0x800000000014f0825e061a1e8000000003f24c6e1a375fc88000000000196b2dca55ca18 <|
  consChunk 288 0x80000000000000003b4a35e680000000000b2cabeca5fc448000000002b493188a32aa83 <|
  0x80000000000a4082ccb742eb80000000000a4001f38ab736800000000000000003397486

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7648` pass. -/
theorem node7648_first : firstCheck 7648 node7648 = true := by
  cega

/-- The fields `13` to `24` of the node `7648` pass. -/
theorem node7648_second : fieldsCheck 13 12 7648 node7648 = true := by
  cega

/-- The stored value of the node `7649`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7649 : ℕ :=
  consChunk 288 0x80000000000000e10473039a800000000000011235f2e89e7ffffffffffffed4d740a574 <|
  consChunk 288 0x800000000000006a555463837fffffffffffff8065e9d2807fffffffffffff5d416d3aef <|
  consChunk 288 0x7fffffffffffffc01bd9f1d7800000000000001ba89400477fffffffffffffae91da1829 <|
  consChunk 288 0x8000000000000010462880df7fffffffffffffdfa3bb75cb800000000000002cc70b76b7 <|
  consChunk 288 0x7fffffffffffffe63153b0837fffffffffffffeafaa62f69800000000000001b432d888a <|
  consChunk 288 0x7ffffffffffffff4706dce718000000000000016d948b4b67fffffffffffffff477a11d5 <|
  consChunk 288 0x7ffffffffffffffc10821841800000000000000f155780f67ffffffffffffff5b9023ecd <|
  consChunk 288 0x7ffffffffffffff64603ff417ffffffffffffffbe1d0e7f07ffffffffffffff325a1a0c3 <|
  consChunk 288 0x8000000601bc73a2bf26b0db8000000647012548339ef0f78000000000000003db0ff7c9 <|
  consChunk 288 0x80000001618408e5b87acee5800000027215cb227ecc90048000000470040590dbd1e370 <|
  consChunk 288 0x800000000cb083b3b404b2d18000000072d4769aab038f9380000000d0dc9c9ce3ac72c2 <|
  consChunk 288 0x800000001beb40af7f5e4904800000003275c2b77060d411800000004f14194d522c6d4a <|
  consChunk 288 0x80000000087512485a2d129a800000000eed1b2562201d608000000008839f98fe5aebd4 <|
  consChunk 288 0x800000000a8d64527d4666138000000000dd7591f10f08ca800000000c49890bec7500ed <|
  consChunk 288 0x8000000003c936980ffc2fca8000000003f3a9b59ff58a8d800000000145dff31bc1788f <|
  consChunk 288 0x800000000014f842899070178000000003f02e42342d17068000000000195c3342f5dcf9 <|
  consChunk 288 0x80000000000000003a9b846880000000000b342fdc6afb4d8000000002b2df5be2df2e94 <|
  0x80000000000a3ef13ccda89480000000000a3e71235b3e5980000000000000000339244e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7649` pass. -/
theorem node7649_first : firstCheck 7649 node7649 = true := by
  cega

/-- The fields `13` to `24` of the node `7649` pass. -/
theorem node7649_second : fieldsCheck 13 12 7649 node7649 = true := by
  cega

/-- The stored value of the node `7650`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7650 : ℕ :=
  consChunk 288 0x80000000000000e3837703618000000000000114369443397ffffffffffffed3c65ed006 <|
  consChunk 288 0x800000000000006b900f7e007fffffffffffff7e87a400077fffffffffffff5ad95732e6 <|
  consChunk 288 0x7fffffffffffffbf617eb241800000000000001bf366e6e17fffffffffffffadc961188d <|
  consChunk 288 0x80000000000000108cd169e47fffffffffffffdf1580c0eb800000000000002d824af844 <|
  consChunk 288 0x7fffffffffffffe5ff029a0f7fffffffffffffeaad209d61800000000000001b8fda6092 <|
  consChunk 288 0x7ffffffffffffff464dcbac2800000000000001717eb85117fffffffffffffff70ba9f67 <|
  consChunk 288 0x7ffffffffffffffc2aa8c53c800000000000000f4fa172f97ffffffffffffff58c958eb0 <|
  consChunk 288 0x7ffffffffffffff6203c6c6e7ffffffffffffffbff00b8827ffffffffffffff2ea1eca78 <|
  consChunk 288 0x8000000600e3b30d65c535778000000644e0c2f72f0dbe0e8000000000000003d74e7ff4 <|
  consChunk 288 0x8000000162a260ce87c40a808000000273527a5e3c9acdff8000000470a6993a88f375fa <|
  consChunk 288 0x800000000cb52f072d823e9e80000000730f2be3cfa3f42880000000d18ab00626709bc7 <|
  consChunk 288 0x800000001bf6a1271e15335e8000000032745243fa54828b800000004f16f3a30d5dafa7 <|
  consChunk 288 0x800000000872f0b526330c4c800000000efdcb18c796379180000000088b05fe03e0fc87 <|
  consChunk 288 0x800000000a990c169adb7ea48000000000dda0e06d1ca589800000000c55d543715d9d4c <|
  consChunk 288 0x8000000003c8ac174453c5ff8000000003fcbd5157fc8c648000000001454dd3ee0aebad <|
  consChunk 288 0x800000000014f9265801565d8000000003ee15a5b6f92e91800000000019533dd9f0b94b <|
  consChunk 288 0x800000000000000039f0ece280000000000b42be09219bc38000000002b104b8b16d0536 <|
  0x80000000000a3d4a9c4f491c80000000000a3ccb3c6f496780000000000000000338c742

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7650` pass. -/
theorem node7650_first : firstCheck 7650 node7650 = true := by
  cega

/-- The fields `13` to `24` of the node `7650` pass. -/
theorem node7650_second : fieldsCheck 13 12 7650 node7650 = true := by
  cega

/-- The stored value of the node `7651`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7651 : ℕ :=
  consChunk 288 0x80000000000000e5e57f4861800000000000011617c42fcf7ffffffffffffed2d1d2ff90 <|
  consChunk 288 0x800000000000006cc1dd2a697fffffffffffff7cb6eda8937fffffffffffff58864d19e4 <|
  consChunk 288 0x7fffffffffffffbeaf7df8cc800000000000001c3b52a4287fffffffffffffad085c3b43 <|
  consChunk 288 0x8000000000000010d20e2d657fffffffffffffde8b47077c800000000000002e3668bfb3 <|
  consChunk 288 0x7fffffffffffffe5ce010ed27fffffffffffffea623865ad800000000000001bdb5068b9 <|
  consChunk 288 0x7ffffffffffffff45b1cb9108000000000000017544d2c637fffffffffffffff991d4bfb <|
  consChunk 288 0x7ffffffffffffffc43d71307800000000000000f86b3a1317ffffffffffffff5610c6927 <|
  consChunk 288 0x7ffffffffffffff5fb3ffa687ffffffffffffffc1c9ad9197ffffffffffffff2b0e03c0a <|
  consChunk 288 0x80000005fffb88220de68ccd8000000642b1d5dc66bd43938000000000000003d1ae42f7 <|
  consChunk 288 0x8000000163be1c59d575f75f800000027488dd6f088f17a280000004713d3879b89dfcbd <|
  consChunk 288 0x800000000cb9dd1f6ed7f67b800000007349f16ab889ec3c80000000d23831d0926cc361 <|
  consChunk 288 0x800000001c015d2505ede9f380000000327234576ecc044f800000004f19a3e253d0c357 <|
  consChunk 288 0x800000000870aad71d8f2458800000000f0e5277d3ce2e158000000008923bb1cd6c761f <|
  consChunk 288 0x800000000aa4b9af6399ec0c8000000000ddbb92ed937e39800000000c6229bae46420e0 <|
  consChunk 288 0x8000000003c8400bf82f2eb7800000000405dff5bc67239c800000000144c75ab5ad8632 <|
  consChunk 288 0x800000000014f32f7a6ddf2e8000000003ec0499ebd29ec980000000001950ca9d8da7da <|
  consChunk 288 0x8000000000000000394a5a5180000000000b579b28b396a78000000002af0366bb7e0bb6 <|
  0x80000000000a3b8ef5c4e5b780000000000a3b104967c886800000000000000003385d84

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7651` pass. -/
theorem node7651_first : firstCheck 7651 node7651 = true := by
  cega

/-- The fields `13` to `24` of the node `7651` pass. -/
theorem node7651_second : fieldsCheck 13 12 7651 node7651 = true := by
  cega

/-- The stored value of the node `7652`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7652 : ℕ :=
  consChunk 288 0x80000000000000e82a7ff3cf8000000000000117d98c206c7ffffffffffffed1f98da7dd <|
  consChunk 288 0x800000000000006dea9a692f7fffffffffffff7af3f657ba7fffffffffffff564874273f <|
  consChunk 288 0x7fffffffffffffbe05db85cb800000000000001c80551e9b7fffffffffffffac4ed6b561 <|
  consChunk 288 0x800000000000001115c850177fffffffffffffde052e8267800000000000002ee350a10a <|
  consChunk 288 0x7fffffffffffffe59e534c247fffffffffffffea19ef0563800000000000001c25765e55 <|
  consChunk 288 0x7ffffffffffffff4531d35ee80000000000000178e7066e97fffffffffffffffc09ade37 <|
  consChunk 288 0x7ffffffffffffffc5c0587a6800000000000000fba9133007ffffffffffffff5366c9aae <|
  consChunk 288 0x7ffffffffffffff5d725ec207ffffffffffffffc3a8475177ffffffffffffff279f703f7 <|
  consChunk 288 0x80000005ff03a4b2722720188000000640741f2b26ce9f6a8000000000000003ca4680f4 <|
  consChunk 288 0x8000000164d711806daefbf98000000275b8b8f8003df92c8000000471c7946f68e3adcb <|
  consChunk 288 0x800000000cbe8c8ad87e39b5800000007384b968818a73b780000000d2e5075d9ed465de <|
  consChunk 288 0x800000001c0b700a5cf4ae7b80000000326f656c9f8f309d800000004f1c22e681504a7c <|
  consChunk 288 0x80000000086e40addd847299800000000f1eac1df89893ae8000000008993e4740ba0b7e <|
  consChunk 288 0x800000000ab06b304aabf5008000000000ddc6109664aa57800000000c6e8357480510b6 <|
  consChunk 288 0x8000000003c7f21743a7a61580000000040f10e23a4a2ee08000000001444bb6129f25b6 <|
  consChunk 288 0x800000000014e6690408b7f88000000003e9fcd8c69862f0800000000019554fd93b4f44 <|
  consChunk 288 0x800000000000000038a7b80780000000000b720c9e8612bb8000000002acdb93fcddd337 <|
  0x80000000000a39be5983fd1e80000000000a39405ab2297580000000000000000337e735

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7652` pass. -/
theorem node7652_first : firstCheck 7652 node7652 = true := by
  cega

/-- The fields `13` to `24` of the node `7652` pass. -/
theorem node7652_second : fieldsCheck 13 12 7652 node7652 = true := by
  cega

/-- The stored value of the node `7653`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7653 : ℕ :=
  consChunk 288 0x80000000000000ea5243b36080000000000001197bc98a367ffffffffffffed13da97852 <|
  consChunk 288 0x800000000000006f0a0702887fffffffffffff793f0d5bc87fffffffffffff5420151264 <|
  consChunk 288 0x7fffffffffffffbd64b0e8ab800000000000001cc26399837fffffffffffffab9cf49f43 <|
  consChunk 288 0x800000000000001157e06bac7fffffffffffffdd83659285800000000000002f88dc8412 <|
  consChunk 288 0x7fffffffffffffe570091ff87fffffffffffffe9d4479127800000000000001c6e2646aa <|
  consChunk 288 0x7ffffffffffffff44cd492d48000000000000017c65069b67fffffffffffffffe72f9b79 <|
  consChunk 288 0x7ffffffffffffffc732b5958800000000000000feb36e5377ffffffffffffff50cbe1b0c <|
  consChunk 288 0x7ffffffffffffff5b4095fe57ffffffffffffffc58a0daa27ffffffffffffff24578ca5d <|
  consChunk 288 0x80000005fdfbabec8c4e6f5a800000063e27529e4e079a2a8000000000000003c1311285 <|
  consChunk 288 0x8000000165ed1113133aac568000000276e1c8f338f9270480000004724550f07fa32b97 <|
  consChunk 288 0x800000000cc33ba60b92f82a8000000073bf749e5d31a13380000000d3911343914861cc <|
  consChunk 288 0x800000001c14d4653a714a0e80000000326be0a68ab0fb80800000004f1e68104834bbc9 <|
  consChunk 288 0x80000000086bb227ec0ad927800000000f2ed268fd2bdbf58000000008a00b0f9bb556a7 <|
  consChunk 288 0x800000000abc1e8c36bf546d8000000000ddc0c9f299c72d800000000c7adec7c8dd6597 <|
  consChunk 288 0x8000000003c7c1bb03d851da8000000004184f3faaa15c52800000000143da2cad2c941c <|
  consChunk 288 0x800000000014d2e7645bbc8e8000000003e7fff516a0a993800000000019613c190018fb <|
  consChunk 288 0x80000000000000003808f1a980000000000b9158862b7dfa8000000002aa8d75c769ac12 <|
  0x80000000000a37d8dade4c3080000000000a375b83b7d8e7800000000000000003376473

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7653` pass. -/
theorem node7653_first : firstCheck 7653 node7653 = true := by
  cega

/-- The fields `13` to `24` of the node `7653` pass. -/
theorem node7653_second : fieldsCheck 13 12 7653 node7653 = true := by
  cega

/-- The stored value of the node `7654`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7654 : ℕ :=
  consChunk 288 0x80000000000000ec5c860f72800000000000011afe49e2437ffffffffffffed09e5078b8 <|
  consChunk 288 0x80000000000000701fd6d4487fffffffffffff77988e4eb07fffffffffffff520d85c5b0 <|
  consChunk 288 0x7fffffffffffffbccc20dfb6800000000000001d016facec7fffffffffffffaaf2e496be <|
  consChunk 288 0x8000000000000011983317f07fffffffffffffdd06209de2800000000000003026dee9fd <|
  consChunk 288 0x7fffffffffffffe5433804107fffffffffffffe99145179c800000000000001cb5342275 <|
  consChunk 288 0x7ffffffffffffff4483ccaa28000000000000017fbe5410f80000000000000000cda3024 <|
  consChunk 288 0x7ffffffffffffffc893f0e3d8000000000000010189f18127ffffffffffffff4e4092ef1 <|
  consChunk 288 0x7ffffffffffffff5920689137ffffffffffffffc76d268de7ffffffffffffff2137c3ed5 <|
  consChunk 288 0x80000005fce344f26aa9586e800000063bcb276b69f139088000000000000003b6899ac5 <|
  consChunk 288 0x8000000166ffee0bd8498c4b800000027803cbc7b1f5e98d8000000472b615072082eccc <|
  consChunk 288 0x800000000cc7e8f7a1a7f40c8000000073fa1557b6f3048a80000000d43c3a28ae12faa4 <|
  consChunk 288 0x800000001c1d85029c75833a800000003267a19e73337f48800000004f206bb0ce34ffb2 <|
  consChunk 288 0x800000000868ff2fde20a8fd800000000f3ebfd0675a75188000000008a69f743ab43e73 <|
  consChunk 288 0x800000000ac7d1d3e8950c1a8000000000ddac2d6b9228c4800000000c8738e8e9ba981d <|
  consChunk 288 0x8000000003c7ae85969c55f58000000004219a2d20a2dc17800000000143722af9640970 <|
  consChunk 288 0x800000000014b8c96c117f098000000003e60f81980413df80000000001974f5c8aa7421 <|
  consChunk 288 0x8000000000000000376df32f80000000000bb4c5d43d0f738000000002a8195fcc3adbe9 <|
  0x80000000000a35de8e373feb80000000000a3561d8f3b56c80000000000000000336d560

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7654` pass. -/
theorem node7654_first : firstCheck 7654 node7654 = true := by
  cega

/-- The fields `13` to `24` of the node `7654` pass. -/
theorem node7654_second : fieldsCheck 13 12 7654 node7654 = true := by
  cega

/-- The stored value of the node `7655`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7655 : ℕ :=
  consChunk 288 0x80000000000000ee491149e1800000000000011c60ea467c7ffffffffffffed01b9dae45 <|
  consChunk 288 0x80000000000000712bc5cae17fffffffffffff7600cabff37fffffffffffff50110febbe <|
  consChunk 288 0x7fffffffffffffbc3c489190800000000000001d3d6d0fc07fffffffffffffaa50cf0df6 <|
  consChunk 288 0x8000000000000011d69ec2c77fffffffffffffdc8d906eb18000000000000030bd2f521c <|
  consChunk 288 0x7fffffffffffffe517f421de7fffffffffffffe950e8fea8800000000000001cfa75e5fd <|
  consChunk 288 0x7ffffffffffffff4454f4d1380000000000000182f28d4058000000000000000319a27ed <|
  consChunk 288 0x7ffffffffffffffc9e377b18800000000000001042c69d007ffffffffffffff4bc547e29 <|
  consChunk 288 0x7ffffffffffffff57137a5c87ffffffffffffffc94fbe07f7ffffffffffffff1e415105c <|
  consChunk 288 0x80000005fbba2cbab24feef880000006395f689352fea8fc8000000000000003aa6c68c3 <|
  consChunk 288 0x80000001680f8473507e8cd080000002791e8cedc1e6bd698000000473199ae1b905d171 <|
  consChunk 288 0x800000000ccc93826f06897180000000743492156644a35980000000d4e6672f93c8589c <|
  consChunk 288 0x800000001c257dfb4534f026800000003262a61b067379f8800000004f22293c0d99c5a2 <|
  consChunk 288 0x80000000086627baec1b7962800000000f4e6f793e3d47ba8000000008acf94e2736067d <|
  consChunk 288 0x800000000ad3836d10bc83818000000000dd889d7d4bf0d1800000000c938f1cc94705f6 <|
  consChunk 288 0x8000000003c7b8349bba3dd780000000042af0ce068445a580000000014313498c0e1cd0 <|
  consChunk 288 0x800000000014983a00948c6f8000000003e42d35b9b92b0a80000000001990db5901459a <|
  consChunk 288 0x800000000000000036d6a8e480000000000bdb9cd19e245c8000000002a57fdbfad0fadb <|
  0x80000000000a33cf8bc2afc580000000000a335372b0ca58800000000000000003363a1c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7655` pass. -/
theorem node7655_first : firstCheck 7655 node7655 = true := by
  cega

/-- The fields `13` to `24` of the node `7655` pass. -/
theorem node7655_second : fieldsCheck 13 12 7655 node7655 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

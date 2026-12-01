/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0566
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4624` to `4631` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4624` to `4631`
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

* `node4624` to `node4631`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4624_first`, `_second` to `node4631_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4624`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4624 : ℕ :=
  consChunk 288 0x7ffffffffffff958c15191a67ffffffffffff42a1cfc504f8000000000000d072afa6e9b <|
  consChunk 288 0x7ffffffffffffcbe3cd41b52800000000000028dda0da98380000000000002c4bdb654a0 <|
  consChunk 288 0x80000000000000fc5d6093167fffffffffffff68ea8fe1ff8000000000000225ca7bcdc2 <|
  consChunk 288 0x7fffffffffffff814a4a93a58000000000000145a26622797ffffffffffffed9b21317a7 <|
  consChunk 288 0x800000000000003499f67c2b800000000000009405df6ca57fffffffffffff5a50d47591 <|
  consChunk 288 0x8000000000000049faaf263b7fffffffffffff8a80bd7ef7800000000000001397de0c23 <|
  consChunk 288 0x800000000000001594e293707fffffffffffff63c9ec838b800000000000009a69f371da <|
  consChunk 288 0x80000000000000108dc11cbc8000000000000002a7b82dd48000000000000025e000c722 <|
  consChunk 288 0x80000002fc35bdd66ffe28fb80000002b28d716a3cb9b32f7ffffffffffffffc803843d4 <|
  consChunk 288 0x8000000084c6009654b9b21780000001059cfca9e06f6971800000023757be4929f95d5c <|
  consChunk 288 0x80000000066ab024307d7285800000004304dad1ae649e098000000065d9b252c9e85845 <|
  consChunk 288 0x800000000ca6f709546f2f7e80000000145b06563021d72680000000236fb6ffb93abb98 <|
  consChunk 288 0x8000000004041b4df60a0fc6800000000739a682735f5fca80000000049198e69eacf019 <|
  consChunk 288 0x8000000003a0cb946537e26f800000000030a1148b0c33f28000000004ef43ee2bcb43e8 <|
  consChunk 288 0x8000000002853c21272cf4b8800000000215f1e34cbeac3b8000000000cf37dacdae26a1 <|
  consChunk 288 0x800000000020a21c5f54e69b8000000002650969d777a98080000000002824973ab0eeac <|
  consChunk 288 0x800000000000000bb7d379da80000000000608e11217f5ca8000000000d4c1e831361c98 <|
  0x80000000000a986dd540bf4380000000000aa2c9c1f3461280000000000000001b0db3db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4624` pass. -/
theorem node4624_first : firstCheck 4624 node4624 = true := by
  cega

/-- The fields `13` to `24` of the node `4624` pass. -/
theorem node4624_second : fieldsCheck 13 12 4624 node4624 = true := by
  cega

/-- The stored value of the node `4625`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4625 : ℕ :=
  consChunk 288 0x7ffffffffffff954f5c717aa7ffffffffffff40dc5b5aec48000000000000d2f445d3bf6 <|
  consChunk 288 0x7ffffffffffffcb8450fc87b8000000000000291d760d5ec80000000000002c22f0f0f90 <|
  consChunk 288 0x80000000000000fb7434c2887fffffffffffff696c2b0ac180000000000002250ecc3627 <|
  consChunk 288 0x7fffffffffffff827c19c3898000000000000147e14a92637ffffffffffffed5db9e5bd7 <|
  consChunk 288 0x80000000000000340d5582d38000000000000094972a11657fffffffffffff5becd3b601 <|
  consChunk 288 0x800000000000004bd5976c9d7fffffffffffff883639b3908000000000000014e1143d34 <|
  consChunk 288 0x800000000000001608ecbd217fffffffffffff63d48f05c6800000000000009badc6bd58 <|
  consChunk 288 0x800000000000001264d2a8478000000000000002b225232e80000000000000234e090be3 <|
  consChunk 288 0x80000002fe433171eea0894280000002b170abb9fa4ba2667ffffffffffffffd02d8d034 <|
  consChunk 288 0x8000000085139eb2a4c1472e800000010606de00fedae5cc80000002391bf7bbb8844683 <|
  consChunk 288 0x80000000066bb67843950d5780000000432b95b5fe0f6b1f8000000066465e8776ea99d2 <|
  consChunk 288 0x800000000cb6d5781fd306c880000000147440357fb994f98000000023737f33237b5baa <|
  consChunk 288 0x8000000004077446b98fc34a8000000007371e9a58763d278000000004948a67cf644a7a <|
  consChunk 288 0x8000000003a5592d50eccd1f800000000030329af5e7a0548000000004eee3165135b0a5 <|
  consChunk 288 0x800000000287cd46a6eaa62f800000000217addf3002df6b8000000000d2a2c1f8553e2d <|
  consChunk 288 0x800000000020e7887794a9e78000000002631d469d75196f800000000028a2d265f70e44 <|
  consChunk 288 0x800000000000000bf2c7f8f9800000000005ccbec0f13d288000000000d4d94d6d637644 <|
  0x80000000000aa7c1913eaec780000000000ab23b0b9b0e0a80000000000000001b52e272

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4625` pass. -/
theorem node4625_first : firstCheck 4625 node4625 = true := by
  cega

/-- The fields `13` to `24` of the node `4625` pass. -/
theorem node4625_second : fieldsCheck 13 12 4625 node4625 = true := by
  cega

/-- The stored value of the node `4626`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4626 : ℕ :=
  consChunk 288 0x7ffffffffffff9518e8d2da37ffffffffffff3f1872ac3828000000000000d57657bcd4f <|
  consChunk 288 0x7ffffffffffffcb26b48e0dd8000000000000295ba948dc580000000000002bf5966bb91 <|
  consChunk 288 0x80000000000000fa7c87399d7fffffffffffff69fa789ffc8000000000000224240e1d18 <|
  consChunk 288 0x7fffffffffffff83c51d1428800000000000014a0903c3ce7ffffffffffffed2038fb9ba <|
  consChunk 288 0x800000000000003388819e1780000000000000951f85a4307fffffffffffff5d98e4134c <|
  consChunk 288 0x800000000000004dac9c7b057fffffffffffff85e6982aee800000000000001636e3a891 <|
  consChunk 288 0x80000000000000167d4c1b3a7fffffffffffff63fc259018800000000000009cecf63740 <|
  consChunk 288 0x80000000000000145112c1ab8000000000000002afedbf5f8000000000000020b5da1d24 <|
  consChunk 288 0x80000003006082b37706f5f580000002b061bf44a545cff47ffffffffffffffd8bb36cfc <|
  consChunk 288 0x80000000856304083acc1f738000000106719fd323ed1cd3800000023ae4909f941caa7f <|
  consChunk 288 0x80000000066cbdbff74e65bb8000000043524b2c84c31d0d8000000066b45a1179af7921 <|
  consChunk 288 0x800000000cc6a474e592e98c80000000148e234e29d57eef800000002377a4a836a599c5 <|
  consChunk 288 0x80000000040ad52e54fe7b9a8000000007349136515678078000000004975e30d64f7db1 <|
  consChunk 288 0x8000000003aa11994212f9cf80000000002fc02d19e6d2b18000000004eea726963f8172 <|
  consChunk 288 0x80000000028a2ce88afaea9680000000021971c35bb32f308000000000d61f8a98949a69 <|
  consChunk 288 0x80000000002124e8471d602e8000000002613628b0ee66df8000000000292c0f344cfef1 <|
  consChunk 288 0x800000000000000c2efc191d80000000000593c2eacdcdce8000000000d508c6833df89d <|
  0x80000000000ab71ef2d756e480000000000ac1b6496e549180000000000000001b989ce9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4626` pass. -/
theorem node4626_first : firstCheck 4626 node4626 = true := by
  cega

/-- The fields `13` to `24` of the node `4626` pass. -/
theorem node4626_second : fieldsCheck 13 12 4626 node4626 = true := by
  cega

/-- The stored value of the node `4627`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4627 : ℕ :=
  consChunk 288 0x7ffffffffffff94e8c599ae27ffffffffffff3d560a6e4ab8000000000000d7f8e848d18 <|
  consChunk 288 0x7ffffffffffffcacafb4e1ad800000000000029983c9dd5380000000000002bc3c6ed512 <|
  consChunk 288 0x80000000000000f976ac226a7fffffffffffff6a956d94b0800000000000022309ed7ff9 <|
  consChunk 288 0x7fffffffffffff852587ce56800000000000014c19149df97ffffffffffffece29ec96e5 <|
  consChunk 288 0x80000000000000330bf5313980000000000000959ed03ccc7fffffffffffff5f549dcb29 <|
  consChunk 288 0x800000000000004f7f18b1097fffffffffffff839209d3968000000000000017995a0168 <|
  consChunk 288 0x8000000000000016f19519e77fffffffffffff644107cf62800000000000009e276beeef <|
  consChunk 288 0x80000000000000165273ef7f8000000000000002a09a7ea8800000000000001e183587b2 <|
  consChunk 288 0x80000003028d97c3567ee67480000002af608ef860bb496f7ffffffffffffffe1a653928 <|
  consChunk 288 0x8000000085b42ea7613e0bac8000000106dd3aecc57a074a800000023cb16a9d76c07567 <|
  consChunk 288 0x80000000066dc5da09e95549800000004378f72d35a1f8f38000000067239d12ea7c556a <|
  consChunk 288 0x800000000cd6609773c134b88000000014a8aeb9df20592880000000237c2856e2a5a0b5 <|
  consChunk 288 0x80000000040e3db5c82b68c9800000000731ff2c891d428080000000049a141ba0cb7927 <|
  consChunk 288 0x8000000003aef48f6b72976880000000002f4a1383254f538000000004ee913d0adee413 <|
  consChunk 288 0x80000000028c5a5bd4100b6c80000000021b3d9bc40036a08000000000d9accab19b4570 <|
  consChunk 288 0x80000000002159b835219cf380000000025f54dfcb44f9ac800000000029c03ad5a8a09c <|
  consChunk 288 0x800000000000000c6c776b1e8000000000055e5c9d8282168000000000d551749e8c6c5e <|
  0x80000000000ac685fa6bd75a80000000000ad13b7c1debc180000000000000001be32d28

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4627` pass. -/
theorem node4627_first : firstCheck 4627 node4627 = true := by
  cega

/-- The fields `13` to `24` of the node `4627` pass. -/
theorem node4627_second : fieldsCheck 13 12 4627 node4627 = true := by
  cega

/-- The stored value of the node `4628`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4628 : ℕ :=
  consChunk 288 0x7ffffffffffff94bf029d9a47ffffffffffff3b951adcf228000000000000da7bf62c445 <|
  consChunk 288 0x7ffffffffffffca712c73c7d800000000000029d32e3750280000000000002b8d79705bf <|
  consChunk 288 0x80000000000000f862c2661d7fffffffffffff6b3d129ccc8000000000000221bfdd0d6f <|
  consChunk 288 0x7fffffffffffff869da661f7800000000000014e10d69e497ffffffffffffeca4eec68a8 <|
  consChunk 288 0x8000000000000032980c3a9f800000000000009614ebee847fffffffffffff611fb81bf7 <|
  consChunk 288 0x80000000000000514c4b60de7fffffffffffff8138d13e04800000000000001908724e71 <|
  consChunk 288 0x80000000000000176566ea147fffffffffffff64a39beaf8800000000000009f5d15712f <|
  consChunk 288 0x800000000000001868de698f800000000000000283c52a35800000000000001b75d6204a <|
  consChunk 288 0x8000000304ca41cd67dd65e980000002ae6ce9c9a015ff1c7ffffffffffffffeae79b02e <|
  consChunk 288 0x8000000086071771d2c21487800000010749a0b776159b29800000023e8258d0f45267c3 <|
  consChunk 288 0x80000000066ece5e433981bb80000000439f92d5779444058000000067941aec3f4c5d2d <|
  consChunk 288 0x800000000ce60599212396068000000014c3e02d874dca8680000000238109a25c5f194b <|
  consChunk 288 0x800000000411ad826f6780c480000000072f68e3efe50b3a80000000049cabc4b15e21f9 <|
  consChunk 288 0x8000000003b4018248d2995680000000002ed09c105769fa8000000004eea23e096df887 <|
  consChunk 288 0x80000000028e54e6ff0146e980000000021d116a2f6fd51a8000000000dd48e714efdd8f <|
  consChunk 288 0x8000000000218583431639e380000000025d7a1a564c9dc380000000002a5f3a22b423ab <|
  consChunk 288 0x800000000000000cab41b34a8000000000052cf764376fd28000000000d5b46886e85efd <|
  0x80000000000ad5f6a7db84cf80000000000ae0caa3d3b52980000000000000001c33569f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4628` pass. -/
theorem node4628_first : firstCheck 4628 node4628 = true := by
  cega

/-- The fields `13` to `24` of the node `4628` pass. -/
theorem node4628_second : fieldsCheck 13 12 4628 node4628 = true := by
  cega

/-- The stored value of the node `4629`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4629 : ℕ :=
  consChunk 288 0x7ffffffffffff949bb39cb5e7ffffffffffff39d59f2ae3d8000000000000dcff7c8194b <|
  consChunk 288 0x7ffffffffffffca19529aadf80000000000002a0c78db2f280000000000002b52a1561c2 <|
  consChunk 288 0x80000000000000f740ba4ea27fffffffffffff6bf18181048000000000000220451d03bb <|
  consChunk 288 0x7fffffffffffff882ddb16c5800000000000014fef7e76c87ffffffffffffec672f2a36e <|
  consChunk 288 0x80000000000000322d07b7ee800000000000009681be76697fffffffffffff62fa050391 <|
  consChunk 288 0x8000000000000053135bb4547fffffffffffff7edb40d92d800000000000001a8416cc8e <|
  consChunk 288 0x8000000000000017d869d8bf7fffffffffffff652453ff3b80000000000000a08de36c66 <|
  consChunk 288 0x800000000000001a9430877f8000000000000002591763bd8000000000000018cf70d9e8 <|
  consChunk 288 0x80000003071644854a39593580000002ad8693d579bae3017fffffffffffffff476bf91b <|
  consChunk 288 0x80000000865bb3367f94ba1d8000000107b6bc644d8e617a8000000240572323c175f029 <|
  consChunk 288 0x80000000066fd6aeb8ab64448000000043c6152dd488f0a4800000006805c394cba6bcbf <|
  consChunk 288 0x800000000cf58ea307ac28608000000014dfb44888c2a15a80000000238646ab1210c323 <|
  consChunk 288 0x800000000415242dd025f30a80000000072cce7a59806bc580000000049f249dd821108d <|
  consChunk 288 0x8000000003b937a9f53b4ac880000000002e541af34736088000000004eedadaf0812e31 <|
  consChunk 288 0x8000000002901bd50c2b2c2580000000021eed25a7839a6a8000000000e0f21a6a0b94fb <|
  consChunk 288 0x800000000021a7e50d4f5f5480000000025ba6686d4304a980000000002b08ea2e4b3a23 <|
  consChunk 288 0x800000000000000ceb62eae6800000000004fff9108cd4928000000000d632a13c4f65e8 <|
  0x80000000000ae570f9ff4d4980000000000af063bfadc28180000000000000001c8434c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4629` pass. -/
theorem node4629_first : firstCheck 4629 node4629 = true := by
  cega

/-- The fields `13` to `24` of the node `4629` pass. -/
theorem node4629_second : fieldsCheck 13 12 4629 node4629 = true := by
  cega

/-- The stored value of the node `4630`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4630 : ℕ :=
  consChunk 288 0x7ffffffffffff947eee9c8497ffffffffffff381793ee5758000000000000df837460c87 <|
  consChunk 288 0x7ffffffffffffc9c37a6cdf780000000000002a44155093c80000000000002b132fd94a4 <|
  consChunk 288 0x80000000000000f61067fbca7fffffffffffff6cb2dded81800000000000021e98ce5fdb <|
  consChunk 288 0x7fffffffffffff89d69547e78000000000000151b4294d2b7ffffffffffffec2967e32a5 <|
  consChunk 288 0x8000000000000031cb174ac58000000000000096e5303c477fffffffffffff64e365a37d <|
  consChunk 288 0x8000000000000054d36087047fffffffffffff7c79b5ef57800000000000001c0c261623 <|
  consChunk 288 0x80000000000000184a4ab50d7fffffffffffff65c3a75cfb80000000000000a1b9c8ada6 <|
  consChunk 288 0x800000000000001cd43fedf7800000000000000220464de1800000000000001625b7b638 <|
  consChunk 288 0x80000003097160637533e12c80000002acad5190459e060d7fffffffffffffffe4aa8c68 <|
  consChunk 288 0x8000000086b1f4a5c6fdb71e80000001082475637e9af3c980000002422f8bf4e6ce33af <|
  consChunk 288 0x800000000670de142383799d8000000043ec745e44ee9dea80000000687885a422a80650 <|
  consChunk 288 0x800000000d04f6bc1c564b558000000014fc27194f85e13680000000238bdce36f12bbd1 <|
  consChunk 288 0x800000000418a147ebde442c80000000072a2ff82ca27e538000000004a17e0b66dfba82 <|
  consChunk 288 0x8000000003be961777fe9c5e80000000002dd4eaf2ef5da28000000004ef3ba418a0ccfa <|
  consChunk 288 0x800000000291ae8f1eb61b97800000000220d0bc17e4057e8000000000e4a682208cebed <|
  consChunk 288 0x800000000021c08a7b16b385800000000259da42fd29896f80000000002bbd2052d964f2 <|
  consChunk 288 0x800000000000000d2ce341bc800000000004d7bf73504fd78000000000d6cd0d21df4095 <|
  0x80000000000af4f4ee7313a080000000000b0006cd876b2380000000000000001cd5c7da

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4630` pass. -/
theorem node4630_first : firstCheck 4630 node4630 = true := by
  cega

/-- The fields `13` to `24` of the node `4630` pass. -/
theorem node4630_second : fieldsCheck 13 12 4630 node4630 = true := by
  cega

/-- The stored value of the node `4631`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4631 : ℕ :=
  consChunk 288 0x7ffffffffffff9468c993a797ffffffffffff365af4d8a298000000000000e207d7254e4 <|
  consChunk 288 0x7ffffffffffffc96fb0b707a80000000000002a79fc63e6080000000000002acf1625370 <|
  consChunk 288 0x80000000000000f4d19dea817fffffffffffff6d814b30c1800000000000021cba0e729a <|
  consChunk 288 0x7fffffffffffff8b9844f6f080000000000001535defe2c97ffffffffffffebeba11dcf2 <|
  consChunk 288 0x8000000000000031726720cb80000000000000973f2ae06c7fffffffffffff66dbb9ab44 <|
  consChunk 288 0x80000000000000568b6b99847fffffffffffff7a149166cd800000000000001da07a797f <|
  consChunk 288 0x8000000000000018bab43dd07fffffffffffff668208ea5180000000000000a2e0b8b031 <|
  consChunk 288 0x800000000000001f28db3e318000000000000001d90c42e88000000000000013795e327c <|
  consChunk 288 0x800000030bdb5d62e6c73aac80000002abe0f2926c52033d8000000000000000859c6f5c <|
  consChunk 288 0x800000008709ceb14e39602d800000010892b29f586c721980000002440b56d168d04df4 <|
  consChunk 288 0x800000000671e3df1f2bf16a800000004412a70e019afc6f8000000068ec509b21e2aaa9 <|
  consChunk 288 0x800000000d14393f410ffbcb80000000151934ba5d55a3c4800000002391c9c73fd082f8 <|
  consChunk 288 0x80000000041c245b97f49afa8000000007278d8653b2266f8000000004a3b7856c8cc35f <|
  consChunk 288 0x8000000003c41bccceb4256480000000002d536cda3fd5248000000004efc5223cb67120 <|
  consChunk 288 0x8000000002930cb6ea203d0a800000000222bc15c01bf9778000000000e8642ebeb5972f <|
  consChunk 288 0x800000000021cf312d254e7b80000000025816158bc1165c80000000002c7ba9a0613278 <|
  consChunk 288 0x800000000000000d6fcb1fb9800000000004b49e61a7ee4d8000000000d7848d15e41b47 <|
  0x80000000000b048281b9083880000000000b0fb3ca1c5c6c80000000000000001d281019

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4631` pass. -/
theorem node4631_first : firstCheck 4631 node4631 = true := by
  cega

/-- The fields `13` to `24` of the node `4631` pass. -/
theorem node4631_second : fieldsCheck 13 12 4631 node4631 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

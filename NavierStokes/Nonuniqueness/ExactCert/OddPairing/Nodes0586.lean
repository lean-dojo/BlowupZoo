/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0574
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4688` to `4695` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4688` to `4695`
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

* `node4688` to `node4695`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4688_first`, `_second` to `node4695_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4688`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4688 : ℕ :=
  consChunk 288 0x7ffffffffffffb635852c6427fffffffffffec0d1630cfb280000000000017fd8b140355 <|
  consChunk 288 0x7ffffffffffffc166ae590c5800000000000033e6127a1cc800000000000001b3860edf8 <|
  consChunk 288 0x80000000000000bc649629d37fffffffffffffc35bc6be1d80000000000000683a8559bc <|
  consChunk 288 0x8000000000000092025b36db80000000000000ced3f1b7617ffffffffffffdd6520b0db8 <|
  consChunk 288 0x80000000000000918f2e2eaa800000000000006b422678747fffffffffffffc8fee635a4 <|
  consChunk 288 0x800000000000001e86fab3ee7ffffffffffffeff2710b8b680000000000000acb24f2134 <|
  consChunk 288 0x7fffffffffffffd735f82d438000000000000039b3587d7c80000000000000be9de941ee <|
  consChunk 288 0x80000000000000e26e5a74447fffffffffffff8f3246f4ba7fffffffffffffdceded56bd <|
  consChunk 288 0x80000003f28926348df0f9cc80000002cbfbdbe73bfa23be7fffffffffffffd4e6191ea0 <|
  consChunk 288 0x80000000a4429667f861e7a28000000120ffb227d2423be980000002b6b82aa57e13d104 <|
  consChunk 288 0x8000000006a93d093b22107e800000004a88e8ebea923e5880000000862f2b29a9653698 <|
  consChunk 288 0x800000000ec827acb620dba0800000001e32ea08712d6e538000000027c43a2b699f9828 <|
  consChunk 288 0x8000000004e43dc9b6d192718000000007071e4867087fa98000000004910de2df9aae9d <|
  consChunk 288 0x800000000555d025a909794280000000001e3c1b8a00adb080000000067d612ab2414c42 <|
  consChunk 288 0x80000000022d6b08c0519fb58000000002bb0bcb3d5f129380000000013df5de83277b51 <|
  consChunk 288 0x80000000000e6b1bf606d9a68000000002696d5d1656a74680000000005214f12af5b1a6 <|
  consChunk 288 0x800000000000002c0939dd3b80000000000861c78faa15458000000001929653c23c51f9 <|
  0x80000000000ebc99ae50c68580000000000ed097d0ce1f0380000000000000003951a118

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4688` pass. -/
theorem node4688_first : firstCheck 4688 node4688 = true := by
  cega

/-- The fields `13` to `24` of the node `4688` pass. -/
theorem node4688_second : fieldsCheck 13 12 4688 node4688 = true := by
  cega

/-- The stored value of the node `4689`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4689 : ℕ :=
  consChunk 288 0x7ffffffffffffb718f720b987fffffffffffebd51e3bc5c7800000000000183608523ce8 <|
  consChunk 288 0x7ffffffffffffc143e04ce8d80000000000003464b7b5243800000000000000cecbfa275 <|
  consChunk 288 0x80000000000000bf93d1763b7fffffffffffffc3a16ff95e800000000000005c2055fb91 <|
  consChunk 288 0x8000000000000098b4b6b35c80000000000000c827aeba337ffffffffffffdd137300ea1 <|
  consChunk 288 0x8000000000000096428e00028000000000000069c0276adc7fffffffffffffc72464ad6a <|
  consChunk 288 0x80000000000000190227e0217ffffffffffffefdcb9e4ad480000000000000af09cf3939 <|
  consChunk 288 0x7fffffffffffffd2cabb1615800000000000003e37abb74880000000000000be8058bcc2 <|
  consChunk 288 0x80000000000000e4f2e57f537fffffffffffff8c903b27f17fffffffffffffdfd4215223 <|
  consChunk 288 0x80000003f842a7b82624a06680000002cdc931a5e1cdd9c57fffffffffffffd063428b45 <|
  consChunk 288 0x80000000a4f062150316de8a8000000121627958568f3bf180000002b8b004ca4f9fe028 <|
  consChunk 288 0x8000000006aaa30c4b9335a4800000004a9ac8898ddcd2238000000086b401d260352ce0 <|
  consChunk 288 0x800000000ec784dd2c273477800000001e5f04d01ef929de8000000027e7b8fc0eb38a36 <|
  consChunk 288 0x8000000004e753e0c268bed680000000070b843b13c662e280000000048f95e47f46f6e4 <|
  consChunk 288 0x80000000055ade55f39d8e1080000000001e20b70940768f80000000068aa4358d3dc731 <|
  consChunk 288 0x80000000022b8a3b5b4d3eb38000000002be4493d54564d180000000013c1469b47dcdf5 <|
  consChunk 288 0x80000000000e8774a429277580000000026d0523ca7b0383800000000051ab30d10e846a <|
  consChunk 288 0x800000000000002d07709918800000000008411468d351f58000000001952672cafa5900 <|
  0x80000000000ecea460b4615c80000000000ee2ced4b4ab42800000000000000039ee774d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4689` pass. -/
theorem node4689_first : firstCheck 4689 node4689 = true := by
  cega

/-- The fields `13` to `24` of the node `4689` pass. -/
theorem node4689_second : fieldsCheck 13 12 4689 node4689 = true := by
  cega

/-- The stored value of the node `4690`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4690 : ℕ :=
  consChunk 288 0x7ffffffffffffb7f667cf70e7fffffffffffeb9b24a14cc2800000000000186f8bee822a <|
  consChunk 288 0x7ffffffffffffc11d46e112f800000000000034ed3c296ae7ffffffffffffffee927c0b1 <|
  consChunk 288 0x80000000000000c32af9c6537fffffffffffffc3b92053d9800000000000005005657f5b <|
  consChunk 288 0x800000000000009f657e1e4080000000000000c15ec9edd47ffffffffffffdcc0107f9f9 <|
  consChunk 288 0x800000000000009b1a5465bd80000000000000684249262a7fffffffffffffc4f96f791a <|
  consChunk 288 0x800000000000001348d8dea47ffffffffffffefc779650a180000000000000b14e8026f7 <|
  consChunk 288 0x7fffffffffffffce336d415c80000000000000429b061cdc80000000000000be60f2d535 <|
  consChunk 288 0x80000000000000e759fb70587fffffffffffff8a020003f07fffffffffffffe2eec9eba0 <|
  consChunk 288 0x80000003fe0da4b15177209b80000002cfa159f1fd7d463a7fffffffffffffcba9d496d4 <|
  consChunk 288 0x80000000a59fd1708375c4a68000000121c4bf7fb108579880000002baa64f53c2ccea88 <|
  consChunk 288 0x8000000006ac168a40e79312800000004aac4af57010fea78000000087388818e7bb0c0d <|
  consChunk 288 0x800000000ec6ab1ffd85b982800000001e8ae6ceffa07c9c80000000280bf2f55d8ac104 <|
  consChunk 288 0x8000000004ea656cff7f5dab80000000071038039f81fd7080000000048e1f02d01ad407 <|
  consChunk 288 0x80000000055fc3922d3414f380000000001e01be7507c0bb80000000069802560261ca4e <|
  consChunk 288 0x800000000229ba586ea4979c8000000002c17fee5e035fed80000000013a23842ddb832c <|
  consChunk 288 0x80000000000ea4f34e687324800000000270bebf30019d2880000000005139a5fceeac28 <|
  consChunk 288 0x800000000000002e0c1bf0c580000000000825d39fe73f308000000001978fa5288ae77d <|
  0x80000000000ee0be5f7f701180000000000ef51511a3389a80000000000000003a8c14aa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4690` pass. -/
theorem node4690_first : firstCheck 4690 node4690 = true := by
  cega

/-- The fields `13` to `24` of the node `4690` pass. -/
theorem node4690_second : fieldsCheck 13 12 4690 node4690 = true := by
  cega

/-- The stored value of the node `4691`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4691 : ℕ :=
  consChunk 288 0x7ffffffffffffb8ccd9f50097fffffffffffeb5f0b2f17df80000000000018aa26b560b1 <|
  consChunk 288 0x7ffffffffffffc0f26b6d582800000000000035805ec77207ffffffffffffff138c6023d <|
  consChunk 288 0x80000000000000c73131dd787fffffffffffffc39f31e3db8000000000000043ef370fc5 <|
  consChunk 288 0x80000000000000a61207c49480000000000000ba7bcb56667ffffffffffffdc6acc3a768 <|
  consChunk 288 0x80000000000000a017a442578000000000000066c9b0d61b7fffffffffffffc279723c6d <|
  consChunk 288 0x800000000000000d5b64cf0e7ffffffffffffefb2a2452de80000000000000b37f37cb43 <|
  consChunk 288 0x7fffffffffffffc96f4520828000000000000046d96f446180000000000000be4022d6c0 <|
  consChunk 288 0x80000000000000e9a2c6568c7fffffffffffff8789c149887fffffffffffffe63ed614c8 <|
  consChunk 288 0x8000000403ea8f83fe7781c980000002d18483506403cdb97fffffffffffffc6b9448232 <|
  consChunk 288 0x80000000a650f3eb0d62900080000001222692d861e2da2a80000002bc9b1b49668aac1a <|
  consChunk 288 0x8000000006ad98e66026fb70800000004abd7570039d173d8000000087bcc30e9a9bf96f <|
  consChunk 288 0x800000000ec59d4666594339800000001eb68e5bc66b09b9800000002830ed8afb51c2ba <|
  consChunk 288 0x8000000004ed72a4770ea0c18000000007153c81b6cde38a80000000048ca9e1f8a08d1a <|
  consChunk 288 0x8000000005647ff5de18464a80000000001ddeef393b8b0a8000000006a5793dccfe948a <|
  consChunk 288 0x800000000227fc08ffbce6548000000002c4bdcfccb12b3680000000013824ec7dd8bd30 <|
  consChunk 288 0x80000000000ec2c936960e2180000000027499aa3b768259800000000050c104be926f87 <|
  consChunk 288 0x800000000000002f176b33dd8000000000081110688d2b3e800000000199d17cb251e8e8 <|
  0x80000000000ef2e800fb714880000000000f076ad8516b8980000000000000003b2a7291

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4691` pass. -/
theorem node4691_first : firstCheck 4691 node4691 = true := by
  cega

/-- The fields `13` to `24` of the node `4691` pass. -/
theorem node4691_second : fieldsCheck 13 12 4691 node4691 = true := by
  cega

/-- The stored value of the node `4692`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4692 : ℕ :=
  consChunk 288 0x7ffffffffffffb99b4ec0b477fffffffffffeb20b307edf580000000000018e5e99aa48d <|
  consChunk 288 0x7ffffffffffffc0c2da9e6a78000000000000361eddd83437fffffffffffffe3e6b27ff8 <|
  consChunk 288 0x80000000000000cbad721db77fffffffffffffc35004694c8000000000000037e31c358d <|
  consChunk 288 0x80000000000000acb7bdac0180000000000000b3811312547ffffffffffffdc137dd4b2f <|
  consChunk 288 0x80000000000000a53b68c41180000000000000655797464f7fffffffffffffbf9ffa9a3b <|
  consChunk 288 0x80000000000000073a0b54ae7ffffffffffffef9e281ad0480000000000000b59aa46225 <|
  consChunk 288 0x7fffffffffffffc47d9c34d0800000000000004aeef236e680000000000000be1e5d47cf <|
  consChunk 288 0x80000000000000ebcc7402197fffffffffffff8529db36037fffffffffffffe9c516b84e <|
  consChunk 288 0x8000000409d9d5cc2af38d3480000002d372d29fb07fed367fffffffffffffc1910796ca <|
  consChunk 288 0x80000000a703d895d9a427148000000122880264f4d692ae80000002be8e7972869e5979 <|
  consChunk 288 0x8000000006af2b95929ce579800000004ace4d4f0d6d30c2800000008840b6d467790115 <|
  consChunk 288 0x800000000ec45e02b21ff93d800000001ee1f9654c070b45800000002856ae3fa2b8a449 <|
  consChunk 288 0x8000000004f07bbf688bfd9680000000071a94a285e2714980000000048b373b19dd71aa <|
  consChunk 288 0x800000000569139d8341e48a80000000001db7fe7910a9cd8000000006b3068333d1fd27 <|
  consChunk 288 0x8000000002265005944e05158000000002c7fe2d16ee19e78000000001361a59a4ab7b42 <|
  consChunk 288 0x80000000000ee01fa8e672ef800000000278954b24daf68f800000000050420265ac166e <|
  consChunk 288 0x8000000000000030298f30bf80000000000803d821dedc7580000000019beba814f85ba2 <|
  0x80000000000f0521a058446d80000000000f19d07e2206ba80000000000000003bc98a0b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4692` pass. -/
theorem node4692_first : firstCheck 4692 node4692 = true := by
  cega

/-- The fields `13` to `24` of the node `4692` pass. -/
theorem node4692_second : fieldsCheck 13 12 4692 node4692 = true := by
  cega

/-- The stored value of the node `4693`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4693 : ℕ :=
  consChunk 288 0x7ffffffffffffba60ca23a1d7fffffffffffeadffce270368000000000001922e578531c <|
  consChunk 288 0x7ffffffffffffc08e280bb0d800000000000036c9734b8037fffffffffffffd6fdb1fc88 <|
  consChunk 288 0x80000000000000d0a6581b4a7fffffffffffffc2c80f4226800000000000002be60258dd <|
  consChunk 288 0x80000000000000b354332dc680000000000000ac70b6e6847ffffffffffffdbba043db8d <|
  consChunk 288 0x80000000000000aa863af2868000000000000063ed4b1b197fffffffffffffbc68d61987 <|
  consChunk 288 0x8000000000000000e4e1f09e7ffffffffffffef8a002fa8580000000000000b79f3fb337 <|
  consChunk 288 0x7fffffffffffffbf5dfb3e4d800000000000004ed7ae90c680000000000000bdfc218320 <|
  consChunk 288 0x80000000000000edd6335e3c7fffffffffffff82e4e5dbda7fffffffffffffed82341fbe <|
  consChunk 288 0x800000040fdbdb8db0093b6980000002d56c5fdd77dfa5147fffffffffffffbc308bda61 <|
  consChunk 288 0x80000000a7b88c973fbdf3e88000000122e91baf20261be880000002c08076588f3db13f <|
  consChunk 288 0x8000000006b0d00a9ffbc187800000004aded746bec741c48000000088c46562ccd78591 <|
  consChunk 288 0x800000000ec2efbd7fe5058f800000001f0d250d9f39e3e980000000287d3a1b5c9b4efc <|
  consChunk 288 0x8000000004f380f45064a8d08000000007204341be6b08f7800000000489c7cdca81c012 <|
  consChunk 288 0x80000000056d7e980f50553480000000001d8c999b00134f8000000006c0a781ecf52100 <|
  consChunk 288 0x800000000224b71151ccce698000000002cb40f73cea545e8000000001340574b011d975 <|
  consChunk 288 0x80000000000efc18f6de8e3d80000000027cb0e8d0ce419d80000000004fbd553b175091 <|
  consChunk 288 0x800000000000003142ba4160800000000007ff3892585e4180000000019dddee630a1aaa <|
  0x80000000000f176b9d357cad80000000000f2c465caa58e380000000000000003c6953c1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4693` pass. -/
theorem node4693_first : firstCheck 4693 node4693 = true := by
  cega

/-- The fields `13` to `24` of the node `4693` pass. -/
theorem node4693_second : fieldsCheck 13 12 4693 node4693 = true := by
  cega

/-- The stored value of the node `4694`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4694 : ℕ :=
  consChunk 288 0x7ffffffffffffbb1c53d909f7fffffffffffea9cc913c85e80000000000019612b014b9b <|
  consChunk 288 0x7ffffffffffffc053ef3c06e80000000000003780d3bf2017fffffffffffffca8825af92 <|
  consChunk 288 0x80000000000000d62218636e7fffffffffffffc203e62cd9800000000000001ffc64b194 <|
  consChunk 288 0x80000000000000b9e52ae4ea80000000000000a54c7807287ffffffffffffdb5e4682f66 <|
  consChunk 288 0x80000000000000aff858e3e480000000000000628c32547b7fffffffffffffb8d01b3be2 <|
  consChunk 288 0x7ffffffffffffffa5bcee75d7ffffffffffffef7621bafa880000000000000b98b4a98e8 <|
  consChunk 288 0x7fffffffffffffba101f30c780000000000000528fdd876a80000000000000bdd9fabab6 <|
  consChunk 288 0x80000000000000efbf351e407fffffffffffff80bdb927a57ffffffffffffff176a9d14a <|
  consChunk 288 0x8000000415f0f98ebed95e9780000002d7713634e0767cdb7fffffffffffffb69736a882 <|
  consChunk 288 0x80000000a86f1a28c199e596800000012349e8f5fc6a2a4e80000002c271177380bacda9 <|
  consChunk 288 0x8000000006b287a631b6344d800000004aef16db5dd756ba800000008947cdd8b0d7a55e <|
  consChunk 288 0x800000000ec1547c5faa106d800000001f380d76d278060c8000000028a49541566c4be3 <|
  consChunk 288 0x8000000004f682750e6b11d28000000007264b0fee7cdb728000000004885c4f88339053 <|
  consChunk 288 0x800000000571c0e038c590d080000000001d5c6990e1c6f88000000006ce594512c5f696 <|
  consChunk 288 0x80000000022331f4538746908000000002ce86184aeb3076800000000131e7d4e91835ff <|
  consChunk 288 0x80000000000f15d2eb5466a9800000000280eba131f1477f80000000004f33b4c3a536a5 <|
  consChunk 288 0x800000000000003263205888800000000008043dca809c9280000000019fa82d1c926a43 <|
  0x80000000000f29c65b1a2f5480000000000f3eccd12818d680000000000000003d09c7f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4694` pass. -/
theorem node4694_first : firstCheck 4694 node4694 = true := by
  cega

/-- The fields `13` to `24` of the node `4694` pass. -/
theorem node4694_second : fieldsCheck 13 12 4694 node4694 = true := by
  cega

/-- The stored value of the node `4695`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4695 : ℕ :=
  consChunk 288 0x7ffffffffffffbbccf4b20277fffffffffffea56f75ee17280000000000019a0caeea251 <|
  consChunk 288 0x7ffffffffffffc013d1bccc980000000000003845b0a1c827fffffffffffffbe9030141c <|
  consChunk 288 0x80000000000000dc26975ec47fffffffffffffc1002f080780000000000000142a67cb0f <|
  consChunk 288 0x80000000000000c0688ac939800000000000009e15d4b0507ffffffffffffdb00327a1a4 <|
  consChunk 288 0x80000000000000b591b128fa800000000000006135caf05a7fffffffffffffb4d21adc0e <|
  consChunk 288 0x7ffffffffffffff39e93a0447ffffffffffffef6285673da80000000000000bb5cd213ca <|
  consChunk 288 0x7fffffffffffffb493f5dbdd800000000000005613c922f380000000000000bdb8803f49 <|
  consChunk 288 0x80000000000000f186b01e067fffffffffffff7eb7687f1b7ffffffffffffff5a2c9e69b <|
  consChunk 288 0x800000041c197f3c3ffb583880000002d981574beccedd647fffffffffffffb0c46a1385 <|
  consChunk 288 0x80000000a9278856cfda28358000000123aa702e92a95f5480000002c4605a183dc736eb <|
  consChunk 288 0x8000000006b453ae3994da0f800000004aff0e18842473218000000089caec758bdf58c5 <|
  consChunk 288 0x800000000ebf8dde2a26a5dc800000001f62adcc6c55fba18000000028ccc2bcbfb80d12 <|
  consChunk 288 0x8000000004f9806dcaa89cbf80000000072cae83d1a8e14b800000000486f55c82ae97a6 <|
  consChunk 288 0x800000000575da5ee410dafe80000000001d27183bd406928000000006dc187f6fa1333a <|
  consChunk 288 0x800000000221c17698bc47368000000002d1cd71fa35d64980000000012fc2feaf3a662c <|
  consChunk 288 0x80000000000f2c6a9ea6f03d8000000002854462c866daac80000000004ea5da5c6951a1 <|
  consChunk 288 0x80000000000000338af70f7b80000000000813ef9924d2d68000000001a14a590fe8c013 <|
  0x80000000000f3c324101058780000000000f51643c0b77ae80000000000000003daade97

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4695` pass. -/
theorem node4695_first : firstCheck 4695 node4695 = true := by
  cega

/-- The fields `13` to `24` of the node `4695` pass. -/
theorem node4695_second : fieldsCheck 13 12 4695 node4695 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

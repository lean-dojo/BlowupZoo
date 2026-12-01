/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `72` to `79` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `72` to `79`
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

* `node0072` to `node0079`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0072_first`, `_second` to `node0079_first`, `_second`: the two tests of a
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

/-- The stored value of the node `72`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0072 : ℕ :=
  consChunk 288 0x8000000000000010daa10e918000000000000011ee2dc4dc7fffffffffffffef5628b809 <|
  consChunk 288 0x800000000000000c26f2181d7ffffffffffffff2a08689827ffffffffffffff1188cfcca <|
  consChunk 288 0x7ffffffffffffff6c29e2d5480000000000000035d2ec2797ffffffffffffff5890f7cc7 <|
  consChunk 288 0x8000000000000004544502947ffffffffffffffa7a1b34668000000000000007c7a57d49 <|
  consChunk 288 0x7ffffffffffffffd59bda4aa8000000000000007a00ed1358000000000000003d0ceae5f <|
  consChunk 288 0x7ffffffffffffffc3d6da79a7ffffffffffffffe4df3055a7ffffffffffffffc05c271f0 <|
  consChunk 288 0x800000000000000311cbfa2780000000000000006780a609800000000000000258f4b3d8 <|
  consChunk 288 0x80000000000000014ae569dc800000000000000130f8dbc580000000000000015f6106ce <|
  consChunk 288 0x8000000000ca535abd4051488000000000aef2782593a4e77fffffffffffffffa6c62872 <|
  consChunk 288 0x800000000072a1335a885d6980000000008e259402bb6e598000000000b68bc36049564b <|
  consChunk 288 0x80000000000750fafe2e283b800000000046b7b7c6393a9380000000005eeaaaf180ffe9 <|
  consChunk 288 0x800000000015c748de3b8afd80000000002894aa216d3559800000000037de6feb8fc0a1 <|
  consChunk 288 0x800000000026a7912c97166880000000000cd326530c116e80000000000d009a32fe7405 <|
  consChunk 288 0x800000000005cc2fc6536e9380000000000a8643f4b2a08e800000000008bea45ad20550 <|
  consChunk 288 0x800000000007454abc47e959800000000003dae8a8e841d880000000000c21a4e1ea90c4 <|
  consChunk 288 0x80000000000375e1c0b3541f800000000007c52cdadd65bf800000000006ebbe73bb2b02 <|
  consChunk 288 0x8000000000000000063eb652800000000002c7c017eb2a35800000000006dfd26b0bdae3 <|
  0x8000000000001e8c8dd78e158000000000001ef000e8012d800000000000000000aa2280

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `72` pass. -/
theorem node0072_first : firstCheck 72 node0072 = true := by
  cega

/-- The fields `13` to `24` of the node `72` pass. -/
theorem node0072_second : fieldsCheck 13 12 72 node0072 = true := by
  cega

/-- The stored value of the node `73`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0073 : ℕ :=
  consChunk 288 0x80000000000000113a0cfd8180000000000000125949d7827fffffffffffffeef010577e <|
  consChunk 288 0x800000000000000c57cc98057ffffffffffffff2619b09607ffffffffffffff0ca6ab5fb <|
  consChunk 288 0x7ffffffffffffff6b0a3ff86800000000000000365cb27497ffffffffffffff567ec0856 <|
  consChunk 288 0x80000000000000044edd5d2f7ffffffffffffffa83378be98000000000000007cb640998 <|
  consChunk 288 0x7ffffffffffffffd75a0280a8000000000000007b862fafc8000000000000003b94f4623 <|
  consChunk 288 0x7ffffffffffffffc5c1595097ffffffffffffffe3319395a7ffffffffffffffc13aece81 <|
  consChunk 288 0x8000000000000002f4b92c7080000000000000003b618a1280000000000000025137fb6c <|
  consChunk 288 0x800000000000000162fd923480000000000000010508093e80000000000000017e339b10 <|
  consChunk 288 0x8000000000ceeaaa42f0ed938000000000b3218594e8f64d7fffffffffffffffd34eba89 <|
  consChunk 288 0x80000000007418dea1b2d7a98000000000908e9e27b6479a8000000000ba3e95c1921e32 <|
  consChunk 288 0x8000000000074c08206f615f800000000046d171cc28fad680000000005fa43e783ae41e <|
  consChunk 288 0x8000000000153bf0f7a452cb800000000027f2c9afb8aa7b8000000000377d0fcc943a1d <|
  consChunk 288 0x800000000026c273c84f600c80000000000c6820c0cbf89580000000000cac3b23da9b50 <|
  consChunk 288 0x80000000000637cf4f2d8f5780000000000a0805355e9a568000000000088cfb9545556d <|
  consChunk 288 0x8000000000078f80d6121344800000000003b280574b619380000000000b8575897e6983 <|
  consChunk 288 0x8000000000034c74ef8b36fc8000000000083f490ae3f8208000000000066136f64768c2 <|
  consChunk 288 0x80000000000000000665f600800000000002cf04c20b08b6800000000007366b3845537f <|
  0x8000000000001ee7b7554c1e8000000000001f4c6aa9a275800000000000000000ac7569

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `73` pass. -/
theorem node0073_first : firstCheck 73 node0073 = true := by
  cega

/-- The fields `13` to `24` of the node `73` pass. -/
theorem node0073_second : fieldsCheck 13 12 73 node0073 = true := by
  cega

/-- The stored value of the node `74`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0074 : ℕ :=
  consChunk 288 0x800000000000001199bf0be58000000000000012c50541d27fffffffffffffee893bf117 <|
  consChunk 288 0x800000000000000c87bc08c37ffffffffffffff223337de87ffffffffffffff07c67cdc6 <|
  consChunk 288 0x7ffffffffffffff6a04ebf6e80000000000000036de637aa7ffffffffffffff5480820c6 <|
  consChunk 288 0x80000000000000044825cf327ffffffffffffffa8e272c238000000000000007cd3fe622 <|
  consChunk 288 0x7ffffffffffffffd932e2a748000000000000007cfe0258f80000000000000039fe85342 <|
  consChunk 288 0x7ffffffffffffffc7c9cab587ffffffffffffffe17be34e97ffffffffffffffc2319c633 <|
  consChunk 288 0x8000000000000002d62103d680000000000000000de61a1c8000000000000002488dda4f <|
  consChunk 288 0x80000000000000017afb0cc38000000000000000d7b545cf80000000000000019d52415c <|
  consChunk 288 0x8000000000d3894ff86ec3958000000000b75a4184de1f92800000000000000000db642d <|
  consChunk 288 0x80000000007585c94e34b60d800000000092f164fb9a95768000000000bdf18ecd1daf48 <|
  consChunk 288 0x800000000007458f83d41f95800000000046ddb92ffc640a8000000000605011214d70de <|
  consChunk 288 0x800000000014ae7519c4385180000000002748a00a07eeda8000000000370f714ba4cef4 <|
  consChunk 288 0x800000000026d722e6ad690780000000000c01105c84f3a480000000000c5623159d4e87 <|
  consChunk 288 0x800000000006a76efb847e16800000000009895fe958d832800000000008618d7863a8f7 <|
  consChunk 288 0x800000000007e4bf6aa5938480000000000389cb2c59ec5380000000000aef246552f10d <|
  consChunk 288 0x8000000000032d6e3058444b800000000008bc17de2a6663800000000005dbd9a15297b2 <|
  consChunk 288 0x8000000000000000068d8258800000000002df94d5ef76a88000000000078cb1cd4f73c5 <|
  0x8000000000001f43ab68db318000000000001fa99d9ff1d0800000000000000000aec803

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `74` pass. -/
theorem node0074_first : firstCheck 74 node0074 = true := by
  cega

/-- The fields `13` to `24` of the node `74` pass. -/
theorem node0074_second : fieldsCheck 13 12 74 node0074 = true := by
  cega

/-- The stored value of the node `75`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0075 : ℕ :=
  consChunk 288 0x8000000000000011f9de5fb18000000000000013318af3177fffffffffffffee2180e947 <|
  consChunk 288 0x800000000000000cb6d636f47ffffffffffffff1e535f4aa7ffffffffffffff02e64d911 <|
  consChunk 288 0x7ffffffffffffff6918f09cf80000000000000037586083f7ffffffffffffff529527324 <|
  consChunk 288 0x80000000000000044026df847ffffffffffffffa9add0a618000000000000007cd4712f2 <|
  consChunk 288 0x7ffffffffffffffdb256132f8000000000000007e67f888c800000000000000384a90b6c <|
  consChunk 288 0x7ffffffffffffffc9ef175a87ffffffffffffffdfbf254447ffffffffffffffc33fe4179 <|
  consChunk 288 0x8000000000000002b61209a57fffffffffffffffdf286b9f80000000000000023ef354ce <|
  consChunk 288 0x800000000000000192c609488000000000000000a917bb038000000000000001bca49d80 <|
  consChunk 288 0x8000000000d830f173703e9a8000000000bb9e41b803fee880000000000000002f51ed99 <|
  consChunk 288 0x800000000076e84a177b4c928000000000954e9c8abd33cf8000000000c1a5f12039f39f <|
  consChunk 288 0x8000000000073d8cd72cc1a4800000000046dc8738223ad7800000000060ee3b36383741 <|
  consChunk 288 0x8000000000141ecc4e74762c800000000026962476607b6d8000000000369581b93ffc4f <|
  consChunk 288 0x800000000026e5b82c73abe380000000000b9ddc3206689380000000000bfe635130ddd1 <|
  consChunk 288 0x8000000000071a7f641665748000000000090ab48da87cf18000000000083c169336defe <|
  consChunk 288 0x800000000008444cdbf25b3580000000000360f197ab7bf780000000000a5ee720d3cc40 <|
  consChunk 288 0x80000000000318af1c2486058000000000093acb3098e02a8000000000055bfff156baab <|
  consChunk 288 0x800000000000000006b559a4800000000002f90f3f3e28e0800000000007e209ea9205a9 <|
  0x8000000000001fa25218f30d800000000000200981cd5d48800000000000000000b11a4d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `75` pass. -/
theorem node0075_first : firstCheck 75 node0075 = true := by
  cega

/-- The fields `13` to `24` of the node `75` pass. -/
theorem node0075_second : fieldsCheck 13 12 75 node0075 = true := by
  cega

/-- The stored value of the node `76`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0076 : ℕ :=
  consChunk 288 0x80000000000000125a864df680000000000000139ef9af877fffffffffffffedb8c04322 <|
  consChunk 288 0x800000000000000ce52846c87ffffffffffffff1a791e4697fffffffffffffefe04ccca0 <|
  consChunk 288 0x7ffffffffffffff6845c299380000000000000037cae13d27ffffffffffffff50bc11911 <|
  consChunk 288 0x800000000000000436e67f477ffffffffffffffaa95063a88000000000000007cb81f1c5 <|
  consChunk 288 0x7ffffffffffffffdd3090aba8000000000000007fc3ab9ae8000000000000003679d42c2 <|
  consChunk 288 0x7ffffffffffffffcc3040e9e7ffffffffffffffddfc43cf57ffffffffffffffc4657f235 <|
  consChunk 288 0x8000000000000002949a73757fffffffffffffffaf41154480000000000000023465ee62 <|
  consChunk 288 0x8000000000000001aa474e0b80000000000000007946487e8000000000000001dc1354af <|
  consChunk 288 0x8000000000dce22dcaf6f93c8000000000bfee32af524f7480000000000000005e984fb0 <|
  consChunk 288 0x800000000078402959a3f87b800000000097a6427af2894f8000000000c55c0e67ea6a79 <|
  consChunk 288 0x80000000000733f4981fdc99800000000046cd8cc4dbe1ef8000000000617e667d253469 <|
  consChunk 288 0x8000000000138ceb25dd306f800000000025db38f82fb80d8000000000360f00ea6ae7ee <|
  consChunk 288 0x800000000026ee4f44e0f10680000000000b3e744bc4e7ba80000000000ba50a638b09cf <|
  consChunk 288 0x800000000007907fd2ab0b1e8000000000088c5fd83d76de8000000000081c5f4ab687cf <|
  consChunk 288 0x800000000008ad79653e2a98800000000003381c1209aa74800000000009d4f25a781bf1 <|
  consChunk 288 0x8000000000030e1102e8996c800000000009ba9ee5815fbd800000000004e1fb9dcdee60 <|
  consChunk 288 0x800000000000000006dd7a2f8000000000031b0b502761f180000000000835dd9afaea56 <|
  0x8000000000002004c8de5c4e800000000000206d34a636a9800000000000000000b36c45

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `76` pass. -/
theorem node0076_first : firstCheck 76 node0076 = true := by
  cega

/-- The fields `13` to `24` of the node `76` pass. -/
theorem node0076_second : fieldsCheck 13 12 76 node0076 = true := by
  cega

/-- The stored value of the node `77`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0077 : ℕ :=
  consChunk 288 0x8000000000000012bbbe1f4580000000000000140d5b595f7fffffffffffffed4eef1259 <|
  consChunk 288 0x800000000000000d12b1433e7ffffffffffffff16a4649ff7fffffffffffffef921bf78a <|
  consChunk 288 0x7ffffffffffffff678b8174f8000000000000003835da8fc7ffffffffffffff4ef562147 <|
  consChunk 288 0x80000000000000042c6678d87ffffffffffffffab97f50ba8000000000000007c7efef7b <|
  consChunk 288 0x7ffffffffffffffdf53cdcce8000000000000008110c258c800000000000000348cb4b42 <|
  consChunk 288 0x7ffffffffffffffce8c7407b7ffffffffffffffdc33f7a8f7ffffffffffffffc5a23b715 <|
  consChunk 288 0x800000000000000271c7df537fffffffffffffff7e45d7b8800000000000000228e43894 <|
  consChunk 288 0x8000000000000001c1691bc68000000000000000485727e98000000000000001fb8934bc <|
  consChunk 288 0x8000000000e19c88dcc1f0868000000000c449c36a3b817480000000000000008e95053b <|
  consChunk 288 0x8000000000798cb19ac1c167800000000099f7a159eac2c98000000000c9133d2c48bef0 <|
  consChunk 288 0x80000000000728ba4e2d1804800000000046b05886360eaa800000000061ffeca77231ab <|
  consChunk 288 0x800000000012f8f33047cf7c80000000002517e174e643078000000000357bb46da0ae0c <|
  consChunk 288 0x800000000026f1063e18842580000000000ae30275f0d59380000000000b4a3781fe2513 <|
  consChunk 288 0x8000000000080914dd8ff2f38000000000080ec0bfae76088000000000080267add7d752 <|
  consChunk 288 0x8000000000091fc2e71bba9e8000000000030f733d8a71f480000000000951946e1a6b70 <|
  consChunk 288 0x8000000000030d71ef552edd80000000000a3aea972d4b388000000000046e1e62f11495 <|
  consChunk 288 0x80000000000000000705e24180000000000345239c48052c80000000000887a54d7c74d6 <|
  0x800000000000206b4af8076680000000000020d4f164b52c800000000000000000b5bdea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `77` pass. -/
theorem node0077_first : firstCheck 77 node0077 = true := by
  cega

/-- The fields `13` to `24` of the node `77` pass. -/
theorem node0077_second : fieldsCheck 13 12 77 node0077 = true := by
  cega

/-- The stored value of the node `78`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0078 : ℕ :=
  consChunk 288 0x80000000000000131d750dc680000000000000147ca09e7e7fffffffffffffece41ab58c <|
  consChunk 288 0x800000000000000d3f5fb2217ffffffffffffff12d6478b37fffffffffffffef43e3524f <|
  consChunk 288 0x7ffffffffffffff66eb11e638000000000000003898f40557ffffffffffffff4d4218140 <|
  consChunk 288 0x800000000000000420a3db947ffffffffffffffacb6fc2bc8000000000000007c28632ed <|
  consChunk 288 0x7ffffffffffffffe18ecb1d7800000000000000824ef6ad6800000000000000328332aea <|
  consChunk 288 0x7ffffffffffffffd1030dce47ffffffffffffffda66bd90b7ffffffffffffffc6f5f9b4b <|
  consChunk 288 0x80000000000000024da75fa07fffffffffffffff4c4912f480000000000000021c6e3c1a <|
  consChunk 288 0x8000000000000001d817b6078000000000000000165fe68980000000000000021af3cdc2 <|
  consChunk 288 0x8000000000e65e86be7630b78000000000c8afbbfd4f7a878000000000000000bf2f1677 <|
  consChunk 288 0x80000000007accd50ee59d6380000000009c41722b3f3b828000000000ccc9f91adfb5b5 <|
  consChunk 288 0x8000000000071bd6b2b3b1e78000000000468482081675498000000000627202a05a630b <|
  consChunk 288 0x8000000000126357ac1c98e18000000000244c7279f5b112800000000034db97f7f358da <|
  consChunk 288 0x800000000026edfde3a0067380000000000a8c0c7fdfe93980000000000aee29d58e97d4 <|
  consChunk 288 0x8000000000088415822f3268800000000007923d6692036c800000000007ee8493781a9e <|
  consChunk 288 0x8000000000099aea099d5581800000000002e71fee1e469f800000000008d54758f41617 <|
  consChunk 288 0x80000000000316bc37c5287580000000000abb2b656e388c80000000000400bf1e049234 <|
  consChunk 288 0x8000000000000000072e902380000000000376fc10cb8be5800000000008d6ec5fcd4a68 <|
  0x80000000000020d5257c266f8000000000002140051a08b8800000000000000000b80f3c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `78` pass. -/
theorem node0078_first : firstCheck 78 node0078 = true := by
  cega

/-- The fields `13` to `24` of the node `78` pass. -/
theorem node0078_second : fieldsCheck 13 12 78 node0078 = true := by
  cega

/-- The stored value of the node `79`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0079 : ℕ :=
  consChunk 288 0x80000000000000137f8384388000000000000014eca225377fffffffffffffec7867c51a <|
  consChunk 288 0x800000000000000d6b12cf587ffffffffffffff0f10ee2ce7fffffffffffffeef5c747e9 <|
  consChunk 288 0x7ffffffffffffff66660b6fd80000000000000038f38e8497ffffffffffffff4ba3fec4a <|
  consChunk 288 0x800000000000000413978d147ffffffffffffffadf2ea3b38000000000000007bb30ac5d <|
  consChunk 288 0x7ffffffffffffffe3e186e3f800000000000000837e18274800000000000000305cf5f88 <|
  consChunk 288 0x7ffffffffffffffd393934307ffffffffffffffd894da6cf7ffffffffffffffc860a706c <|
  consChunk 288 0x80000000000000022845d4547fffffffffffffff195a2af380000000000000020f05a32a <|
  consChunk 288 0x8000000000000001ee4171957fffffffffffffffe375b54080000000000000023a4359dd <|
  consChunk 288 0x8000000000eb25df59aac0668000000000cd1e299f0e81a88000000000000000f04dde37 <|
  consChunk 288 0x80000000007bff553daa3a9e80000000009e82080c027d778000000000d07e1607f88689 <|
  consChunk 288 0x8000000000070d4b7dc3a06180000000004649c8df603b46800000000062d3ddeb5e64b2 <|
  consChunk 288 0x800000000011ccebb858d67c80000000002379a81608f6ec8000000000342ef9e29c12b2 <|
  consChunk 288 0x800000000026e559f2cd9b9e80000000000a3a7d87272cb380000000000a9146e0eb5d30 <|
  consChunk 288 0x800000000009018af759a397800000000007174569cbe95a800000000007e16552e75027 <|
  consChunk 288 0x80000000000a1ef2eecb39c2800000000002bf4b026fa4b780000000000860b4873d6712 <|
  consChunk 288 0x80000000000329e6acf0ddd780000000000b3b036b2c8a3e8000000000039a3ac34754a3 <|
  consChunk 288 0x80000000000000000757821c800000000003b041e9349033800000000009235123cb2181 <|
  0x8000000000002140e013a49480000000000021acf769da19800000000000000000ba6037

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `79` pass. -/
theorem node0079_first : firstCheck 79 node0079 = true := by
  cega

/-- The fields `13` to `24` of the node `79` pass. -/
theorem node0079_second : fieldsCheck 13 12 79 node0079 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

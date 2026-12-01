/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0713
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5800` to `5807` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5800` to `5807`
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

* `node5800` to `node5807`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5800_first`, `_second` to `node5807_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5800`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5800 : ℕ :=
  consChunk 288 0x80000000000000000068fae68000000000000000013752727ffffffffffffffffbf8f8ee <|
  consChunk 288 0x8000000000000000003e15c87fffffffffffffffff9edcf67fffffffffffffffff95bd35 <|
  consChunk 288 0x7fffffffffffffffffdbc3cf8000000000000000002e69747fffffffffffffffffcb032c <|
  consChunk 288 0x8000000000000000001395337fffffffffffffffffebac9b800000000000000000284d34 <|
  consChunk 288 0x7fffffffffffffffffefca5a7ffffffffffffffffff3a35a80000000000000000014b2b1 <|
  consChunk 288 0x7ffffffffffffffffff971de80000000000000000010efd47ffffffffffffffffffece1b <|
  consChunk 288 0x7ffffffffffffffffffebe5a8000000000000000000b64907ffffffffffffffffff90ce9 <|
  consChunk 288 0x7ffffffffffffffffff92a217fffffffffffffffffffc5ee7ffffffffffffffffff5399c <|
  consChunk 288 0x8000000000003a68df662a3c80000000000ad864c8a58f807ffffffffffffffffffe755f <|
  consChunk 288 0x8000000000000072a37f92d880000000000001147ec8569580000000000003731366ac31 <|
  consChunk 288 0x80000000000000f66751f4eb800000000000000092220b3e800000000000002277f6c6ab <|
  consChunk 288 0x8000000000000004823c3f48800000000000000751d853e480000000000000168cb01107 <|
  consChunk 288 0x800000000000000002684bcd80000000000000009697129180000000000000007f2b7ec0 <|
  consChunk 288 0x8000000000000000269e77c480000000000000002e89289a8000000000000000546e831b <|
  consChunk 288 0x80000000000000000279a4d7800000000000000098530df98000000000000000082a4e33 <|
  consChunk 288 0x80000000000000002a1989978000000000000000123a08d88000000000000000bec4202a <|
  consChunk 288 0x800000000000000000294b8080000000000000001bfbbca1800000000000000032889930 <|
  0x8000000000004617b6f1041280000000000009b3f2f074438000000000000000054b4e8c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5800` pass. -/
theorem node5800_first : firstCheck 5800 node5800 = true := by
  cega

/-- The fields `13` to `24` of the node `5800` pass. -/
theorem node5800_second : fieldsCheck 13 12 5800 node5800 = true := by
  cega

/-- The stored value of the node `5801`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5801 : ℕ :=
  consChunk 288 0x8000000000000000005e777c80000000000000000126f4707ffffffffffffffffc1c4a71 <|
  consChunk 288 0x8000000000000000003656dc7fffffffffffffffffa7e7cd7fffffffffffffffff9f8a2c <|
  consChunk 288 0x7fffffffffffffffffe1cc5d8000000000000000002b3ebd7fffffffffffffffffd1d156 <|
  consChunk 288 0x80000000000000000010cbf17fffffffffffffffffefcfdd80000000000000000022c19d <|
  consChunk 288 0x7ffffffffffffffffff2d9197ffffffffffffffffff3dc55800000000000000000111109 <|
  consChunk 288 0x7ffffffffffffffffffb9a0f8000000000000000000f098180000000000000000000099c <|
  consChunk 288 0x7ffffffffffffffffffdb836800000000000000000094aee7ffffffffffffffffff9250d <|
  consChunk 288 0x7ffffffffffffffffff9d0d27ffffffffffffffffffeb75d7ffffffffffffffffff67d71 <|
  consChunk 288 0x80000000000039d488f8aa1680000000000abd4bcc4e19a37fffffffffffffffffff5f93 <|
  consChunk 288 0x80000000000000719d29198d800000000000011181eac9ff800000000000036ae03a0269 <|
  consChunk 288 0x80000000000000f40f457cd5800000000000000086704078800000000000002204eb2ecf <|
  consChunk 288 0x80000000000000046f7ebd0980000000000000073ffbacda800000000000001640fd7fd7 <|
  consChunk 288 0x80000000000000000265e8508000000000000000937ab7ef80000000000000007d4842d7 <|
  consChunk 288 0x800000000000000025f58c3980000000000000002d5d5a1a800000000000000050d6cff1 <|
  consChunk 288 0x8000000000000000018d4cb3800000000000000096dc93608000000000000000070bbebd <|
  consChunk 288 0x8000000000000000298cee9c800000000000000011f074c98000000000000000bc1833f0 <|
  consChunk 288 0x80000000000000000028295f80000000000000001b988723800000000000000031e0c2bb <|
  0x80000000000045e9bf00bddc80000000000009a6ff94a48c8000000000000000053f9b87

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5801` pass. -/
theorem node5801_first : firstCheck 5801 node5801 = true := by
  cega

/-- The fields `13` to `24` of the node `5801` pass. -/
theorem node5801_second : fieldsCheck 13 12 5801 node5801 = true := by
  cega

/-- The stored value of the node `5802`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5802 : ℕ :=
  consChunk 288 0x80000000000000000054104380000000000000000116d2b87ffffffffffffffffc3eea77 <|
  consChunk 288 0x8000000000000000002eaa747fffffffffffffffffb0da007fffffffffffffffffa93d06 <|
  consChunk 288 0x7fffffffffffffffffe7c777800000000000000000281dd97fffffffffffffffffd88fb6 <|
  consChunk 288 0x8000000000000000000e09a97ffffffffffffffffff3eab08000000000000000001d4284 <|
  consChunk 288 0x7ffffffffffffffffff5e18b7ffffffffffffffffff413678000000000000000000d76be <|
  consChunk 288 0x7ffffffffffffffffffdbe598000000000000000000d28038000000000000000000142be <|
  consChunk 288 0x7ffffffffffffffffffcb3af8000000000000000000735817ffffffffffffffffff93c38 <|
  consChunk 288 0x7ffffffffffffffffffa75dc7ffffffffffffffffffdaa6b7ffffffffffffffffff7be3a <|
  consChunk 288 0x80000000000039417614007280000000000aa253878aef9180000000000000000000484c <|
  consChunk 288 0x8000000000000070b4cce567800000000000010ebc3542578000000000000362dbd17a4f <|
  consChunk 288 0x80000000000000f1ba5c6b71800000000000000090eac8b98000000000000021b28db9ed <|
  consChunk 288 0x8000000000000004662b6efc80000000000000073af2b028800000000000001609fc5485 <|
  consChunk 288 0x8000000000000000027fdf4d8000000000000000966ae87580000000000000007e9e0662 <|
  consChunk 288 0x800000000000000026fd03dc80000000000000002cf9e6fa8000000000000000520012f5 <|
  consChunk 288 0x800000000000000002cff7438000000000000000958d29328000000000000000083ad999 <|
  consChunk 288 0x8000000000000000298ce041800000000000000012950faf8000000000000000ba0d06b7 <|
  consChunk 288 0x800000000000000000270e1080000000000000001b946e9b800000000000000031a2190b <|
  0x80000000000045bba9aaa1a9800000000000099a0e00bf0380000000000000000533f70f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5802` pass. -/
theorem node5802_first : firstCheck 5802 node5802 = true := by
  cega

/-- The fields `13` to `24` of the node `5802` pass. -/
theorem node5802_second : fieldsCheck 13 12 5802 node5802 = true := by
  cega

/-- The stored value of the node `5803`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5803 : ℕ :=
  consChunk 288 0x8000000000000000004b75ca80000000000000000108a5f87ffffffffffffffffc5f3fa3 <|
  consChunk 288 0x8000000000000000002867127fffffffffffffffffb849ef7fffffffffffffffffb14fef <|
  consChunk 288 0x7fffffffffffffffffec97f180000000000000000025722f7fffffffffffffffffde0e7f <|
  consChunk 288 0x8000000000000000000bcda67ffffffffffffffffff7320280000000000000000018cbaa <|
  consChunk 288 0x7ffffffffffffffffff84f787ffffffffffffffffff44f458000000000000000000a91b6 <|
  consChunk 288 0x7fffffffffffffffffff6ea18000000000000000000b9ca580000000000000000002359d <|
  consChunk 288 0x7ffffffffffffffffffbecb18000000000000000000589cd7ffffffffffffffffff957ed <|
  consChunk 288 0x7ffffffffffffffffffafef37ffffffffffffffffffcdb747ffffffffffffffffff8c510 <|
  consChunk 288 0x80000000000038afd3345e8180000000000a877ac319676b80000000000000000000fe1b <|
  consChunk 288 0x800000000000006fd15f59e0800000000000010c1ec80847800000000000035ad1630cf8 <|
  consChunk 288 0x80000000000000ef644e158a8000000000000000a69db16c8000000000000021742b7afc <|
  consChunk 288 0x800000000000000462cd095780000000000000073b0fe2638000000000000015e0839198 <|
  consChunk 288 0x8000000000000000029bf7e980000000000000009c5d46848000000000000000817dc353 <|
  consChunk 288 0x800000000000000028afa06680000000000000002d2f4cba800000000000000055e3b196 <|
  consChunk 288 0x80000000000000000537f0168000000000000000943fa8f380000000000000000ac1b2ef <|
  consChunk 288 0x800000000000000029e0e7608000000000000000138a8a238000000000000000b88e94df <|
  consChunk 288 0x80000000000000000025f97080000000000000001bcaa037800000000000000031847ed3 <|
  0x800000000000458d6567bab9800000000000098d197af653800000000000000005286388

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5803` pass. -/
theorem node5803_first : firstCheck 5803 node5803 = true := by
  cega

/-- The fields `13` to `24` of the node `5803` pass. -/
theorem node5803_second : fieldsCheck 13 12 5803 node5803 = true := by
  cega

/-- The stored value of the node `5804`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5804 : ℕ :=
  consChunk 288 0x80000000000000000045ec6f800000000000000000fdb90b7ffffffffffffffffc7c178f <|
  consChunk 288 0x800000000000000000248da47fffffffffffffffffbd28567fffffffffffffffffb69e4a <|
  consChunk 288 0x7fffffffffffffffffef67fb800000000000000000238c5e7fffffffffffffffffe169c0 <|
  consChunk 288 0x8000000000000000000a77437ffffffffffffffffff90d868000000000000000001619f9 <|
  consChunk 288 0x7ffffffffffffffffff9b3b27ffffffffffffffffff494f880000000000000000008e474 <|
  consChunk 288 0x8000000000000000000056cf8000000000000000000aa45f80000000000000000002af66 <|
  consChunk 288 0x7ffffffffffffffffffb90208000000000000000000494047ffffffffffffffffff97c4b <|
  consChunk 288 0x7ffffffffffffffffffb585a7ffffffffffffffffffc77b17ffffffffffffffffff968c0 <|
  consChunk 288 0x800000000000381fa23f721580000000000a6cc2ab3e44e0800000000000000000015be7 <|
  consChunk 288 0x800000000000006ed00dee798000000000000109886f3af78000000000000352832410b2 <|
  consChunk 288 0x80000000000000ed09177a6b8000000000000000b3d36782800000000000002130c856b2 <|
  consChunk 288 0x80000000000000045ddb92188000000000000007333d0f7e8000000000000015b502d022 <|
  consChunk 288 0x8000000000000000029e22c580000000000000009f943e60800000000000000082c9ba0d <|
  consChunk 288 0x8000000000000000296de73280000000000000002d5e72e7800000000000000058664ba8 <|
  consChunk 288 0x800000000000000006c89716800000000000000092cdaa2480000000000000000c87a19a <|
  consChunk 288 0x80000000000000002a007111800000000000000013eba4b68000000000000000b72df557 <|
  consChunk 288 0x80000000000000000024eb5b80000000000000001be016b98000000000000000312b2418 <|
  0x800000000000455ee9e3c2c680000000000009801fb3fca78000000000000000051ce24f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5804` pass. -/
theorem node5804_first : firstCheck 5804 node5804 = true := by
  cega

/-- The fields `13` to `24` of the node `5804` pass. -/
theorem node5804_second : fieldsCheck 13 12 5804 node5804 = true := by
  cega

/-- The stored value of the node `5805`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5805 : ℕ :=
  consChunk 288 0x80000000000000000044092b800000000000000000f6a4417ffffffffffffffffc94e6e0 <|
  consChunk 288 0x80000000000000000023944c7fffffffffffffffffbef8847fffffffffffffffffb8a15c <|
  consChunk 288 0x7fffffffffffffffffefd56580000000000000000022918b7fffffffffffffffffe2389b <|
  consChunk 288 0x8000000000000000000a32277ffffffffffffffffff9373f800000000000000000158460 <|
  consChunk 288 0x7ffffffffffffffffff9db1a7ffffffffffffffffff4e6db80000000000000000008ab0e <|
  consChunk 288 0x80000000000000000000503e8000000000000000000a5b318000000000000000000298db <|
  consChunk 288 0x7ffffffffffffffffffbb2888000000000000000000477397ffffffffffffffffff9ab38 <|
  consChunk 288 0x7ffffffffffffffffffb78f57ffffffffffffffffffc93e27ffffffffffffffffff99654 <|
  consChunk 288 0x8000000000003790dbc0948e80000000000a522ea0a86d2a8000000000000000000150a3 <|
  consChunk 288 0x800000000000006d9efd41178000000000000106e4801d1b8000000000000349d6abe11c <|
  consChunk 288 0x80000000000000eaa7553fbd8000000000000000ac78ee438000000000000020d8cfbbf4 <|
  consChunk 288 0x80000000000000045229ea4e80000000000000071b69970180000000000000157d0c8441 <|
  consChunk 288 0x8000000000000000027f5c8880000000000000009c4a686a8000000000000000807a83de <|
  consChunk 288 0x80000000000000002850fd7080000000000000002d00d238800000000000000056c72534 <|
  consChunk 288 0x8000000000000000063594a78000000000000000912e93b180000000000000000c09ead9 <|
  consChunk 288 0x8000000000000000297f9bea8000000000000000134659278000000000000000b5859b37 <|
  consChunk 288 0x80000000000000000023e3b080000000000000001b8c815b800000000000000030738dc8 <|
  0x80000000000045303dda301780000000000009732247d06d800000000000000005117253

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5805` pass. -/
theorem node5805_first : firstCheck 5805 node5805 = true := by
  cega

/-- The fields `13` to `24` of the node `5805` pass. -/
theorem node5805_second : fieldsCheck 13 12 5805 node5805 = true := by
  cega

/-- The stored value of the node `5806`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5806 : ℕ :=
  consChunk 288 0x800000000000000000459627800000000000000000f331307ffffffffffffffffca9e379 <|
  consChunk 288 0x8000000000000000002550a37fffffffffffffffffbde74f7fffffffffffffffffb7891d <|
  consChunk 288 0x7fffffffffffffffffee03ae8000000000000000002274817fffffffffffffffffe0a08f <|
  consChunk 288 0x8000000000000000000aee477ffffffffffffffffff7c85880000000000000000016ebd3 <|
  consChunk 288 0x7ffffffffffffffffff8d8077ffffffffffffffffff5442680000000000000000009d01f <|
  consChunk 288 0x7fffffffffffffffffff68d18000000000000000000ab70380000000000000000001fa99 <|
  consChunk 288 0x7ffffffffffffffffffc4c608000000000000000000526eb7ffffffffffffffffff9e405 <|
  consChunk 288 0x7ffffffffffffffffffb63fa7ffffffffffffffffffd28817ffffffffffffffffff95491 <|
  consChunk 288 0x8000000000003703819f279480000000000a37c37ffd004c80000000000000000000e26a <|
  consChunk 288 0x800000000000006c4bff6f8280000000000001043c3beb158000000000000340eaecbe81 <|
  consChunk 288 0x80000000000000e84178515f8000000000000000961540ec800000000000002072fdf412 <|
  consChunk 288 0x8000000000000004412bc8e38000000000000006f72dd19f80000000000000153bf73a7c <|
  consChunk 288 0x8000000000000000025354eb800000000000000093ce430e80000000000000007b4ac73f <|
  consChunk 288 0x800000000000000025e922df80000000000000002c183a14800000000000000051e62dc7 <|
  consChunk 288 0x800000000000000003f5073d80000000000000008f7ea9878000000000000000099abe7a <|
  consChunk 288 0x8000000000000000286794ea800000000000000011f9b21d8000000000000000b38f01ad <|
  consChunk 288 0x80000000000000000022e24c80000000000000001ad591f680000000000000002f92cd41 <|
  0x800000000000450199c873ee80000000000009662f41a941800000000000000005060c17

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5806` pass. -/
theorem node5806_first : firstCheck 5806 node5806 = true := by
  cega

/-- The fields `13` to `24` of the node `5806` pass. -/
theorem node5806_second : fieldsCheck 13 12 5806 node5806 = true := by
  cega

/-- The stored value of the node `5807`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5807 : ℕ :=
  consChunk 288 0x80000000000000000049a3f6800000000000000000f26c007ffffffffffffffffcbbf41c <|
  consChunk 288 0x8000000000000000002905537fffffffffffffffffbabcbd7fffffffffffffffffb42cd5 <|
  consChunk 288 0x7fffffffffffffffffea909d80000000000000000022f9f17fffffffffffffffffdd4970 <|
  consChunk 288 0x8000000000000000000c64fe7ffffffffffffffffff5311380000000000000000019c549 <|
  consChunk 288 0x7ffffffffffffffffff6fc607ffffffffffffffffff5a93a8000000000000000000bf3ae <|
  consChunk 288 0x7ffffffffffffffffffdde7b8000000000000000000b8ad880000000000000000000fa52 <|
  consChunk 288 0x7ffffffffffffffffffd3c6c800000000000000000066b107ffffffffffffffffffa23ad <|
  consChunk 288 0x7ffffffffffffffffffb27e97ffffffffffffffffffe14257ffffffffffffffffff8c1ca <|
  consChunk 288 0x80000000000036779101f03f80000000000a1d867c0d8558800000000000000000002c8a <|
  consChunk 288 0x800000000000006afb1ee4128000000000000101ac4f0f0780000000000003380591f8c0 <|
  consChunk 288 0x80000000000000e5dcd1668a8000000000000000831a5eb9800000000000002015d84c4f <|
  consChunk 288 0x8000000000000004318d398d8000000000000006d3299c9a8000000000000014ff759955 <|
  consChunk 288 0x800000000000000002383bb480000000000000008b7d9b1580000000000000007628abdd <|
  consChunk 288 0x800000000000000023caa18380000000000000002b29c1ff80000000000000004d802c94 <|
  consChunk 288 0x800000000000000001de610980000000000000008de84aef8000000000000000071f3170 <|
  consChunk 288 0x80000000000000002731ad19800000000000000010e8f83f8000000000000000b1a2a01a <|
  consChunk 288 0x80000000000000000021e70e80000000000000001a0bcc8b80000000000000002ee8ac5d <|
  0x80000000000044d37f1471dd800000000000095969af9819800000000000000004fa9cd0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5807` pass. -/
theorem node5807_first : firstCheck 5807 node5807 = true := by
  cega

/-- The fields `13` to `24` of the node `5807` pass. -/
theorem node5807_second : fieldsCheck 13 12 5807 node5807 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

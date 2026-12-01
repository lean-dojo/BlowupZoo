/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0053
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `520` to `527` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `520` to `527`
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

* `node0520` to `node0527`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0520_first`, `_second` to `node0527_first`, `_second`: the two tests of a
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

/-- The stored value of the node `520`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0520 : ℕ :=
  consChunk 288 0x80000000000000a27e0912517ffffffffffffff7800d87558000000000000104d1fc0dd9 <|
  consChunk 288 0x7fffffffffffffd3eb76113f8000000000000058095985d97fffffffffffffe1f4f5aee1 <|
  consChunk 288 0x7fffffffffffffcf65204802800000000000001be6febb8c7fffffffffffffc33bc84555 <|
  consChunk 288 0x7ffffffffffffff97e5742e6800000000000003167e8265c7fffffffffffffdd65cf0fc8 <|
  consChunk 288 0x7fffffffffffffcfca062ebb8000000000000009bbad4e75800000000000000fcadc1713 <|
  consChunk 288 0x8000000000000002289fb63c800000000000000fb2610f3a7ffffffffffffffdab018735 <|
  consChunk 288 0x7ffffffffffffff426babbc67fffffffffffffd7a63100e4800000000000000abe34b62c <|
  consChunk 288 0x7fffffffffffffdf82680bf57fffffffffffffff000ea51a8000000000000008d0c5b092 <|
  consChunk 288 0x80000000001163912732612c8000000004474452c7049bb77fffffffffffffef7a1626c8 <|
  consChunk 288 0x800000000081a4fc6b2aea8980000000000d1fa3149a94bd80000000016c83287dc5aa5a <|
  consChunk 288 0x80000000000b75c507d816738000000000368cac933f2aa1800000000023cd480dc77b0b <|
  consChunk 288 0x800000000026c5f7b16184858000000000184b4ca3fddb3480000000002268ac4ace767f <|
  consChunk 288 0x800000000008145df7332d09800000000005428d787cbbdc800000000003e93c3ccee24a <|
  consChunk 288 0x80000000000a408d161f31ee8000000000094fb5f126f84c80000000002308bcc806959d <|
  consChunk 288 0x80000000001ca08eb2098e72800000000002a7fc489771c3800000000002a84bebbf42d4 <|
  consChunk 288 0x800000000002989aa38db1f08000000000054513571d07a780000000000a078c3197aeab <|
  consChunk 288 0x8000000000000002416d627d8000000000067ffb6521a63380000000001711c139c1896a <|
  0x80000000000111a8f779d48b8000000000008d48295e26fb800000000000000012d853c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `520` pass. -/
theorem node0520_first : firstCheck 520 node0520 = true := by
  cega

/-- The fields `13` to `24` of the node `520` pass. -/
theorem node0520_second : fieldsCheck 13 12 520 node0520 = true := by
  cega

/-- The stored value of the node `521`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0521 : ℕ :=
  consChunk 288 0x80000000000000a47d4d7fe67ffffffffffffff8777ce37d80000000000001076cab8cbc <|
  consChunk 288 0x7fffffffffffffd4b189d3e5800000000000005975b36ae47fffffffffffffe2d0100c82 <|
  consChunk 288 0x7fffffffffffffcff5cd69a7800000000000001c5014ab327fffffffffffffc19ac84494 <|
  consChunk 288 0x7ffffffffffffffa5bb806568000000000000031667983c27fffffffffffffdbd4e865d7 <|
  consChunk 288 0x7fffffffffffffcf4879a1198000000000000009d4c99cad800000000000001141c5cafd <|
  consChunk 288 0x80000000000000036ee3b205800000000000000ee711c4857ffffffffffffffe11a64e18 <|
  consChunk 288 0x7ffffffffffffff464cd84b87fffffffffffffd6dd01c96a800000000000000ae2c90b29 <|
  consChunk 288 0x7fffffffffffffdeceb1b84a7ffffffffffffffff029e5188000000000000007904b66df <|
  consChunk 288 0x800000000010a9a9e755b4488000000004463b9dbae55d477fffffffffffffef0cbeaf96 <|
  consChunk 288 0x800000000082e7a8a310297c80000000000c55816f9ef91980000000016d2593e30d5047 <|
  consChunk 288 0x80000000000b84b62efb92a68000000000381b2dcaa7e7fc8000000000222eb612ca50e0 <|
  consChunk 288 0x800000000025f0555d58c2b380000000001999977cd395b2800000000020eae6ebea2b8d <|
  consChunk 288 0x800000000008069752f7a471800000000005e4e870231dcc800000000003c6a14f69ecbd <|
  consChunk 288 0x800000000009b2f9fe1a6ff88000000000097252a5b6b747800000000022e176eb3c5d98 <|
  consChunk 288 0x80000000001ceac994c7d7a3800000000002aa43bfa9abe8800000000002ee101c8f0fe7 <|
  consChunk 288 0x800000000002a9691f2258ad800000000004c45f95070a2680000000000a02f29c576f71 <|
  consChunk 288 0x80000000000000024c2841a6800000000006ad1cec99fbd88000000000175c1614eb13c7 <|
  0x80000000000111c5a9cca02d8000000000008d5a8a6ab2e980000000000000001309aa0a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `521` pass. -/
theorem node0521_first : firstCheck 521 node0521 = true := by
  cega

/-- The fields `13` to `24` of the node `521` pass. -/
theorem node0521_second : fieldsCheck 13 12 521 node0521 = true := by
  cega

/-- The stored value of the node `522`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0522 : ℕ :=
  consChunk 288 0x80000000000000a67ea9a2f17ffffffffffffff974ab29cb800000000000010a0b1ee19e <|
  consChunk 288 0x7fffffffffffffd5808a1741800000000000005ae288175a7fffffffffffffe3b230f8a8 <|
  consChunk 288 0x7fffffffffffffd091aff518800000000000001cb79ee9927fffffffffffffbff899ace8 <|
  consChunk 288 0x7ffffffffffffffb413836e5800000000000003159fefbbc7fffffffffffffda42a1c6b5 <|
  consChunk 288 0x7fffffffffffffced21affc88000000000000009ed19f0a18000000000000012bb15f57e <|
  consChunk 288 0x8000000000000004ba7cfd6f800000000000000e13cc99e47ffffffffffffffe7fd0c135 <|
  consChunk 288 0x7ffffffffffffff4abf871e67fffffffffffffd61ff9a2de800000000000000b073ddf18 <|
  consChunk 288 0x7fffffffffffffde264130508000000000000000e328fb308000000000000006447399f2 <|
  consChunk 288 0x80000000000ff4d4ddb1982b80000000044529eaa13fb42e7fffffffffffffeea93d5602 <|
  consChunk 288 0x8000000000841e23bc90757a80000000000b96d95225119180000000016dc32b44131b35 <|
  consChunk 288 0x80000000000b91d6372a2b15800000000039a7612801af3e80000000002096bbfdbcd55e <|
  consChunk 288 0x8000000000250faaf164a0e180000000001ae9ff062e95f780000000001f709e1a91ae7a <|
  consChunk 288 0x800000000007f85c2c5f937f8000000000069043675e748a800000000003aa5996dea03a <|
  consChunk 288 0x8000000000092b95945f985c80000000000996ac64b6187c800000000022aa2a363c07aa <|
  consChunk 288 0x80000000001d226760caca51800000000002ad0ebbdc68d48000000000033ed9e0b91b87 <|
  consChunk 288 0x800000000002c06de19dae6c800000000004520bf8af3d48800000000009fcef04958578 <|
  consChunk 288 0x800000000000000257166885800000000006d577b0011ee2800000000017977fe681bffe <|
  0x80000000000111e1ab5621df8000000000008d6c1e37e3098000000000000000133b81cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `522` pass. -/
theorem node0522_first : firstCheck 522 node0522 = true := by
  cega

/-- The fields `13` to `24` of the node `522` pass. -/
theorem node0522_second : fieldsCheck 13 12 522 node0522 = true := by
  cega

/-- The stored value of the node `523`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0523 : ℕ :=
  consChunk 288 0x80000000000000a8816791287ffffffffffffffa76f5f919800000000000010cae0613ba <|
  consChunk 288 0x7fffffffffffffd6580d66b3800000000000005c5044cc847fffffffffffffe49c012044 <|
  consChunk 288 0x7fffffffffffffd1394c0f97800000000000001d1d600e057fffffffffffffbe55dbc39b <|
  consChunk 288 0x7ffffffffffffffc2ea373bb8000000000000031428717457fffffffffffffd8aef31c41 <|
  consChunk 288 0x7fffffffffffffce6779098c800000000000000a04943dc78000000000000014362b0221 <|
  consChunk 288 0x80000000000000060b1f73c5800000000000000d3891ce627ffffffffffffffef5a2a75c <|
  consChunk 288 0x7ffffffffffffff4fc35c0547fffffffffffffd56f8adef0800000000000000b2b983532 <|
  consChunk 288 0x7fffffffffffffdd89bfd96c8000000000000001d874aae68000000000000004edaa6243 <|
  consChunk 288 0x80000000000f45582651026b8000000004441178cc5e2bea7fffffffffffffee500e140b <|
  consChunk 288 0x80000000008548d695f5429d80000000000ae38406d8624a80000000016e5a9dcbd48839 <|
  consChunk 288 0x80000000000b9d125d8c206780000000003b30662bd4b28a80000000001f061e97099e0b <|
  consChunk 288 0x80000000002424d49e5e208c80000000001c3bcb3294c26a80000000001dfa44476297aa <|
  consChunk 288 0x800000000007e9ab90697bce80000000000743d550b978e280000000000394ad8a8f772b <|
  consChunk 288 0x800000000008aab4a44626f9800000000009bcee7111a7e180000000002262e48748e056 <|
  consChunk 288 0x80000000001d47143d0df304800000000002b05ad879849e8000000000039a46f73e7ecc <|
  consChunk 288 0x800000000002dd67013c680e800000000003eeaf2b22e6ce800000000009f5cafff5ffaf <|
  consChunk 288 0x80000000000000026238ce9a800000000006f8d9551759a4800000000017c37a26daa7c1 <|
  0x80000000000111fd23ebc3398000000000008d7d0f21e9438000000000000000136dd6f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `523` pass. -/
theorem node0523_first : firstCheck 523 node0523 = true := by
  cega

/-- The fields `13` to `24` of the node `523` pass. -/
theorem node0523_second : fieldsCheck 13 12 523 node0523 = true := by
  cega

/-- The stored value of the node `524`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0524 : ℕ :=
  consChunk 288 0x80000000000000aa850d95c87ffffffffffffffb7dfb61a8800000000000010f55d5bf57 <|
  consChunk 288 0x7fffffffffffffd737d40005800000000000005dbf27fe3e7fffffffffffffe58df49639 <|
  consChunk 288 0x7fffffffffffffd1ed046067800000000000001d8126ef307fffffffffffffbcb30ae13b <|
  consChunk 288 0x7ffffffffffffffd23d01ff78000000000000031200cc9687fffffffffffffd719f19201 <|
  consChunk 288 0x7fffffffffffffce0910b67d800000000000000a1b2c1e2c8000000000000015b272b378 <|
  consChunk 288 0x800000000000000760705f83800000000000000c556f73c07fffffffffffffff7336ecbc <|
  consChunk 288 0x7ffffffffffffff5557e52c97fffffffffffffd4cc301938800000000000000b4fda3e45 <|
  consChunk 288 0x7fffffffffffffdcf9ce40cb8000000000000002cf755cbd80000000000000038c5b2e10 <|
  consChunk 288 0x80000000000e9b87f23765bb800000000442f5add3223c3c7fffffffffffffee01a53bd3 <|
  consChunk 288 0x800000000086688dfe14af2280000000000a3b510407716c80000000016ee9de9b3f6718 <|
  consChunk 288 0x80000000000ba64feaf9079c80000000003cb528660b9cb780000000001d7dc1ce241173 <|
  consChunk 288 0x80000000002330cd08eb579b80000000001d8e627774f65380000000001c882e21f625f5 <|
  consChunk 288 0x800000000007da84e17376c1800000000007fec03683c87d80000000000385e1dfc5cc90 <|
  consChunk 288 0x80000000000830a22f271173800000000009e541a9dd8c578000000000220bb5985c01f3 <|
  consChunk 288 0x80000000001d58a1a5f87e8a800000000002b4256a8a84be800000000003ffeb8901d5b4 <|
  consChunk 288 0x8000000000030005536c50cc8000000000039ac74ad409b8800000000009edd44bf618e5 <|
  consChunk 288 0x80000000000000026d90708f800000000007171a897061da800000000017df98986c9a8e <|
  0x800000000001121859e44b418000000000008d8da840f349800000000000000013a15404

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `524` pass. -/
theorem node0524_first : firstCheck 524 node0524 = true := by
  cega

/-- The fields `13` to `24` of the node `524` pass. -/
theorem node0524_second : fieldsCheck 13 12 524 node0524 = true := by
  cega

/-- The stored value of the node `525`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0525 : ℕ :=
  consChunk 288 0x80000000000000ac897776bf7ffffffffffffffc89b3c749800000000000011202ae3fb3 <|
  consChunk 288 0x7fffffffffffffd81fdae13b800000000000005f2f2ce6cd7fffffffffffffe688347a92 <|
  consChunk 288 0x7fffffffffffffd2ad0aa4a4800000000000001de2d487687fffffffffffffbb106fc9fd <|
  consChunk 288 0x7ffffffffffffffe20a61c2d8000000000000030f26cde047fffffffffffffd583dd0738 <|
  consChunk 288 0x7fffffffffffffcdb7454720800000000000000a30d2ab4b80000000000000172f735aaf <|
  consChunk 288 0x8000000000000008ba00ec8d800000000000000b6a8607d67ffffffffffffffff89e5fec <|
  consChunk 288 0x7ffffffffffffff5b7cc4dd67fffffffffffffd4367145c5800000000000000b74030782 <|
  consChunk 288 0x7fffffffffffffdc7701d2f88000000000000003c7961fc6800000000000000220ed8222 <|
  consChunk 288 0x80000000000df7b2595955c9800000000441da56905603bd7fffffffffffffedbe6cd9ce <|
  consChunk 288 0x8000000000877e41b32dc3d18000000000099e169578b58b80000000016f6e9906864dfc <|
  consChunk 288 0x80000000000bad71511f2a3580000000003e347ccab59fa780000000001bfe8affbee27c <|
  consChunk 288 0x800000000022349ab439977780000000001ee13bb72aa36880000000001b1aaaf7bb1543 <|
  consChunk 288 0x800000000007cae806fc6be6800000000008c015f6945d068000000000037e348eb9b655 <|
  consChunk 288 0x800000000007bda1e3eae1b480000000000a0fcd3c927ab2800000000021a4ba3e2d77f0 <|
  consChunk 288 0x80000000001d5700113f3a13800000000002b86b8e5db62c8000000000046f525f0aac06 <|
  consChunk 288 0x80000000000327ed19d6d01080000000000356b7db5ec609800000000009e55a64815ed9 <|
  consChunk 288 0x8000000000000002791e50588000000000073020b82636bf800000000017eb8990df7ad2 <|
  0x800000000001123397b816518000000000008d9e3938c2d7800000000000000013d8489e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `525` pass. -/
theorem node0525_first : firstCheck 525 node0525 = true := by
  cega

/-- The fields `13` to `24` of the node `525` pass. -/
theorem node0525_second : fieldsCheck 13 12 525 node0525 = true := by
  cega

/-- The stored value of the node `526`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0526 : ℕ :=
  consChunk 288 0x80000000000000ae8edd508a7ffffffffffffffd9a785f5e8000000000000114b454fb43 <|
  consChunk 288 0x7fffffffffffffd91061ab5d8000000000000060a00575cd7fffffffffffffe78a98bbf7 <|
  consChunk 288 0x7fffffffffffffd3795a7720800000000000001e425deb797fffffffffffffb96e1a4c22 <|
  consChunk 288 0x7fffffffffffffff252140fc8000000000000030b96248a37fffffffffffffd3ed24b606 <|
  consChunk 288 0x7fffffffffffffcd725d58f1800000000000000a4576e3388000000000000018accf3da1 <|
  consChunk 288 0x800000000000000a174bfb86800000000000000a7809d3d2800000000000000085de1036 <|
  consChunk 288 0x7ffffffffffffff6231c6a5a7fffffffffffffd3aee541b7800000000000000b980ed9cf <|
  consChunk 288 0x7fffffffffffffdc01e42fa48000000000000004c04643b48000000000000000abc41fc7 <|
  consChunk 288 0x80000000000d5a0d685c1004800000000440c2d21dfef24b7fffffffffffffed86c341f8 <|
  consChunk 288 0x8000000000888ad1e4c7b0938000000000090bbeada3047580000000016fe6b3deac015c <|
  consChunk 288 0x80000000000bb25c11c8b19a80000000003fad4517552fec80000000001a8943eafa73ec <|
  consChunk 288 0x800000000021313cab2c836f80000000002033cb59fcfce8800000000019b21c69a3ce19 <|
  consChunk 288 0x800000000007bad58d71cd1780000000000986dfe2413a728000000000037dda97f30242 <|
  consChunk 288 0x80000000000751f220d47a3d80000000000a3cb76422f0718000000000212e28412a4877 <|
  consChunk 288 0x80000000001d4237a4620a5e800000000002bd2a3c9a0439800000000004e7fb7a99e5ee <|
  consChunk 288 0x80000000000354b760e7b00480000000000322c895284188800000000009dcabfa9c0fb5 <|
  consChunk 288 0x800000000000000284e3755280000000000743dff3d71389800000000017e718276ebfc8 <|
  0x800000000001124f11da1f6a8000000000008daefa34c65e8000000000000000140fada5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `526` pass. -/
theorem node0526_first : firstCheck 526 node0526 = true := by
  cega

/-- The fields `13` to `24` of the node `526` pass. -/
theorem node0526_second : fieldsCheck 13 12 526 node0526 = true := by
  cega

/-- The stored value of the node `527`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0527 : ℕ :=
  consChunk 288 0x80000000000000b095c67de67ffffffffffffffeb0f4d44a80000000000001176a4151fc <|
  consChunk 288 0x7fffffffffffffda09e204dd80000000000000621123f8847fffffffffffffe894b35c26 <|
  consChunk 288 0x7fffffffffffffd451bf7851800000000000001e9fc9e2ae7fffffffffffffb7cbe85b7a <|
  consChunk 288 0x8000000000000000314f09878000000000000030748a2e2d7fffffffffffffd25661ff59 <|
  consChunk 288 0x7fffffffffffffcd3a85a096800000000000000a5906839b800000000000001a2a416a99 <|
  consChunk 288 0x800000000000000b77b7dab480000000000000097e40c28f80000000000000011aefa8a7 <|
  consChunk 288 0x7ffffffffffffff6976dab9e7fffffffffffffd3362f78a4800000000000000bbbf8332e <|
  consChunk 288 0x7fffffffffffffdb9af428828000000000000005b8f93bfc7fffffffffffffff2d3ebdbe <|
  consChunk 288 0x80000000000cc2ab99edaefd80000000043fb15605e7dc207fffffffffffffed5afb08a5 <|
  consChunk 288 0x8000000000898eca2e589a1f800000000008844d3f81561580000000017050c6fd8c2ebc <|
  consChunk 288 0x80000000000bb4fe220292bd8000000000411e9183be18de8000000000191e84e99cfddf <|
  consChunk 288 0x800000000020279ab5bf98c8800000000021857017e3262a8000000000184f082f551dc8 <|
  consChunk 288 0x800000000007aa4eaee2f5da80000000000a5227b5f3b2f080000000000384ff046b9414 <|
  consChunk 288 0x800000000006edcd0066454e80000000000a6c25f67d91ea800000000020a858085466b1 <|
  consChunk 288 0x80000000001d1a61c913fc04800000000002c25e6235916f800000000005695992344f2a <|
  consChunk 288 0x80000000000385f3ee5da56d800000000002ff25359c9f2f800000000009d414bdad8c83 <|
  consChunk 288 0x800000000000000290e0ec62800000000007525c9fcb16ac800000000017d22de86933bb <|
  0x800000000001126ae8b29fc48000000000008dc00dfba20b800000000000000014477ed5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `527` pass. -/
theorem node0527_first : firstCheck 527 node0527 = true := by
  cega

/-- The fields `13` to `24` of the node `527` pass. -/
theorem node0527_second : fieldsCheck 13 12 527 node0527 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0002
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `112` to `119` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `112` to `119`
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

* `node0112` to `node0119`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0112_first`, `_second` to `node0119_first`, `_second`: the two tests of a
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

/-- The stored value of the node `112`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0112 : ℕ :=
  consChunk 288 0x800000000000001f719d6cf4800000000000002398605c077fffffffffffffddea631751 <|
  consChunk 288 0x800000000000000fb15fbca97fffffffffffffebae297efa7fffffffffffffe6842101ae <|
  consChunk 288 0x7ffffffffffffff9b47eaa5b8000000000000002d378f3797ffffffffffffff53eee092c <|
  consChunk 288 0x7fffffffffffffffef097f928000000000000001115f9462800000000000000268ea890e <|
  consChunk 288 0x8000000000000004ed2e20768000000000000008816611cf7ffffffffffffffb9ddbe259 <|
  consChunk 288 0x8000000000000004211c23857ffffffffffffffa3fdc4a278000000000000001b26bc1ec <|
  consChunk 288 0x7ffffffffffffffc92a43d427ffffffffffffff8f3e4b8137ffffffffffffffea5a737b3 <|
  consChunk 288 0x8000000000000001f7ce12b47ffffffffffffff9efa1c88580000000000000041e975ba5 <|
  consChunk 288 0x80000000018789f8e422c401800000000167dd1092479afb8000000000000005a5b4c775 <|
  consChunk 288 0x800000000081aa351d50f04f8000000000cb2aa71a55f8b18000000001379f113808ce0b <|
  consChunk 288 0x8000000000036e2632e17fa6800000000028b74d132f07b480000000004f43c7d712a7a9 <|
  consChunk 288 0x80000000000d652b115da2c780000000000e281ca958a7db8000000000155c98bad7aa9d <|
  consChunk 288 0x80000000001e6ae5aec35a64800000000016433961b12231800000000004cbf72c5470a1 <|
  consChunk 288 0x8000000000180a053ab8fb6a8000000000019815968e20b080000000001760b06b9e4385 <|
  consChunk 288 0x80000000001ded1e63114999800000000001c8bbc40f6f0380000000000bb22d6f2f7be4 <|
  consChunk 288 0x80000000000d968ef6c913da80000000000fb6396de219b6800000000004385ca050912a <|
  consChunk 288 0x80000000000000000d08d11680000000000b4ebacb09293180000000000824ea47078576 <|
  0x8000000000002d42c4e1b5678000000000002dd35192024d80000000000000000105dd0a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `112` pass. -/
theorem node0112_first : firstCheck 112 node0112 = true := by
  cega

/-- The fields `13` to `24` of the node `112` pass. -/
theorem node0112_second : fieldsCheck 13 12 112 node0112 = true := by
  cega

/-- The stored value of the node `113`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0113 : ℕ :=
  consChunk 288 0x800000000000001fc3114dd3800000000000002406bfe1797fffffffffffffdd78a4a6ef <|
  consChunk 288 0x800000000000000fa4a23d347fffffffffffffeb9e3f100c7fffffffffffffe65505bc69 <|
  consChunk 288 0x7ffffffffffffff9ef3c8ce48000000000000002c2052b5e7ffffffffffffff563216381 <|
  consChunk 288 0x7fffffffffffffffc2572df7800000000000000155f671d48000000000000002224e95b4 <|
  consChunk 288 0x800000000000000520d6835880000000000000087383aba47ffffffffffffffb59f6a921 <|
  consChunk 288 0x800000000000000450e960cc7ffffffffffffffa3407882d8000000000000001e2416b6d <|
  consChunk 288 0x7ffffffffffffffc71e897947ffffffffffffff8dc038ae77ffffffffffffffe8278ad39 <|
  consChunk 288 0x8000000000000001d9705f167ffffffffffffff9da39b1d680000000000000040f98cf8c <|
  consChunk 288 0x80000000018c0789de90b8d780000000016cabb95c5358d38000000000000005ab2ee7d1 <|
  consChunk 288 0x800000000080d69101ad2fb68000000000cb7db38bcbeb69800000000139f17004fca82e <|
  consChunk 288 0x80000000000353c7eafe2b388000000000278bfaa45067e180000000004dedda56762cc6 <|
  consChunk 288 0x80000000000df32b096cebe780000000000e2c11e61ba9b9800000000014b3912de57e16 <|
  consChunk 288 0x80000000001e18c67231d41c80000000001739e8ae71398b800000000004e99fb0c7c626 <|
  consChunk 288 0x8000000000182fc22f4d2609800000000001c7ca9c9e8c4180000000001810018aed1aab <|
  consChunk 288 0x80000000001df2e70d0b0973800000000001ee8d6582805f80000000000c068718c2d0be <|
  consChunk 288 0x80000000000da19763e65e4b80000000000f572e78265168800000000004683395476d5c <|
  consChunk 288 0x80000000000000000d36ebe780000000000b2298296fceec800000000007eeb53abebc46 <|
  0x8000000000002d928494735a8000000000002e240b60a9f7800000000000000001081d0f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `113` pass. -/
theorem node0113_first : firstCheck 113 node0113 = true := by
  cega

/-- The fields `13` to `24` of the node `113` pass. -/
theorem node0113_second : fieldsCheck 13 12 113 node0113 = true := by
  cega

/-- The stored value of the node `114`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0114 : ℕ :=
  consChunk 288 0x800000000000002013befdbe800000000000002474d4a3857fffffffffffffdd06e807e6 <|
  consChunk 288 0x800000000000000f961dce877fffffffffffffeb8fdf58cf7fffffffffffffe6271cddca <|
  consChunk 288 0x7ffffffffffffffa2b8f94f88000000000000002aff523b67ffffffffffffff589140417 <|
  consChunk 288 0x7fffffffffffffff9579af6180000000000000019b05653b8000000000000001da90a4c1 <|
  consChunk 288 0x80000000000000055372ed77800000000000000864cced177ffffffffffffffb166e86c2 <|
  consChunk 288 0x80000000000000047f3a6ce87ffffffffffffffa2998eaf0800000000000000211d986eb <|
  consChunk 288 0x7ffffffffffffffc52b773e37ffffffffffffff8c6a3ae337ffffffffffffffe5f1abf61 <|
  consChunk 288 0x8000000000000001b92719a57ffffffffffffff9c73b6f9e8000000000000003fe5a9fd6 <|
  consChunk 288 0x8000000001908360647b4db58000000001717ea7d6472fff8000000000000005ae19fc95 <|
  consChunk 288 0x80000000007ff7a74137eb0d8000000000cbc339088d7ee180000000013c3922124e71fc <|
  consChunk 288 0x8000000000033a70d90584b080000000002663acaafc46ca80000000004c92e033703a32 <|
  consChunk 288 0x80000000000e8abf0bd357a580000000000e3df6959619d880000000001415b9591a6bd5 <|
  consChunk 288 0x80000000001dc7ef5565102b8000000000183318dbe5fb0e8000000000050b18678701f7 <|
  consChunk 288 0x8000000000184d3b9c218b13800000000001fb0a571ded70800000000018ba58306b755f <|
  consChunk 288 0x80000000001de8b0001d88058000000000021710d2dc932a80000000000c56b37dc5a843 <|
  consChunk 288 0x80000000000da3402b770e4480000000000ef37722e6ec3980000000000495c98fd029ba <|
  consChunk 288 0x80000000000000000d65116d80000000000aeeb8155b199c800000000007bc3b0fed58d6 <|
  0x8000000000002de2b423c5e98000000000002e7532e542708000000000000000010a5c5c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `114` pass. -/
theorem node0114_first : firstCheck 114 node0114 = true := by
  cega

/-- The fields `13` to `24` of the node `114` pass. -/
theorem node0114_second : fieldsCheck 13 12 114 node0114 = true := by
  cega

/-- The stored value of the node `115`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0115 : ℕ :=
  consChunk 288 0x800000000000002063e9cd8e8000000000000024e2e606667fffffffffffffdc94e7b05c <|
  consChunk 288 0x800000000000000f8603653a7fffffffffffffeb82d694627fffffffffffffe5fa2cf3f0 <|
  consChunk 288 0x7ffffffffffffffa6949a32480000000000000029d5950697ffffffffffffff5b098e6ce <|
  consChunk 288 0x7fffffffffffffff688d00728000000000000001e062d66e800000000000000191de63fb <|
  consChunk 288 0x800000000000000584dc9e4680000000000000085542378e7ffffffffffffffad36d0eb5 <|
  consChunk 288 0x8000000000000004abeef9127ffffffffffffffa20a6d46f80000000000000024120c729 <|
  consChunk 288 0x7ffffffffffffffc3522c7cb7ffffffffffffff8b3e1c3937ffffffffffffffe3b913986 <|
  consChunk 288 0x800000000000000196f3d4807ffffffffffffff9b6b604aa8000000000000003ead16e50 <|
  consChunk 288 0x8000000001950036cd540dbc800000000176587ea46e54b18000000000000005ae6ef9f8 <|
  consChunk 288 0x80000000007f0e11704ff5dd8000000000cbfc659fb049df80000000013e7837b3e83e8e <|
  consChunk 288 0x8000000000032209cb3df3058000000000253e1af248923f80000000004b32faf3052344 <|
  consChunk 288 0x80000000000f2a51f3cd089f80000000000e5c636ae2fc60800000000013822dd40631b9 <|
  consChunk 288 0x80000000001d788a12a85d488000000000192cd51fcf95508000000000052fbcbc16b198 <|
  consChunk 288 0x80000000001861e17d3a0193800000000002317027a83b4c8000000000195e0c17cd82f8 <|
  consChunk 288 0x80000000001dcdf2c54d56db8000000000024238bfc707ef80000000000ca1b44ce73cbf <|
  consChunk 288 0x80000000000d9b6dfba37a7b80000000000e8ba6b3206ee5800000000004c0c08e71a4e1 <|
  consChunk 288 0x80000000000000000d93402580000000000ab368e8a7fe6a8000000000078e3500ca1e47 <|
  0x8000000000002e348f2d2de08000000000002ec803b8a3d18000000000000000010c9aeb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `115` pass. -/
theorem node0115_first : firstCheck 115 node0115 = true := by
  cega

/-- The fields `13` to `24` of the node `115` pass. -/
theorem node0115_second : fieldsCheck 13 12 115 node0115 = true := by
  cega

/-- The stored value of the node `116`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0116 : ℕ :=
  consChunk 288 0x8000000000000020b3c172af80000000000000255127219c7fffffffffffffdc2271873d <|
  consChunk 288 0x800000000000000f7475cf207fffffffffffffeb77006c137fffffffffffffe5ce0da7b6 <|
  consChunk 288 0x7ffffffffffffffaa847ab0580000000000000028a3de0247ffffffffffffff5d98f2f99 <|
  consChunk 288 0x7fffffffffffffff3ba84eb6800000000000000225ecd2078000000000000001485bed5a <|
  consChunk 288 0x8000000000000005b4f2d4b0800000000000000844e45f7a7ffffffffffffffa911528e3 <|
  consChunk 288 0x8000000000000004d6eb55227ffffffffffffffa1943b6bf800000000000000270062189 <|
  consChunk 288 0x7ffffffffffffffc1939fa637ffffffffffffff8a3d55dae7ffffffffffffffe17e066c7 <|
  consChunk 288 0x800000000000000172db00297ffffffffffffff9a8b54bdb8000000000000003d4f5a120 <|
  consChunk 288 0x8000000001997f54ec2f748780000000017b3a8d0842f9138000000000000005ac29d80e <|
  consChunk 288 0x80000000007e19e700b693df8000000000cc2997b04acd37800000000140af87cea669bf <|
  consChunk 288 0x8000000000030a7e1e5e56878000000000241af0d6574bab800000000049ce0979e9e1cd <|
  consChunk 288 0x80000000000fd08e33d802c280000000000e862b32e6e1e1800000000012f82bad37a12e <|
  consChunk 288 0x80000000001d2abdc7d0866280000000001a2576bf21a53680000000000556ffb731e68d <|
  consChunk 288 0x8000000000186d505e84b2328000000000026a9f0db7c702800000000019f9c05820c3c9 <|
  consChunk 288 0x80000000001da2721d98093b8000000000026ff692b3877380000000000ce6bb51c93cf0 <|
  consChunk 288 0x80000000000d8a27ed22ed7080000000000e206c3e90d185800000000004e8cd62f011dc <|
  consChunk 288 0x80000000000000000dc1768d80000000000a7112f10347dd800000000007655d32623b82 <|
  0x8000000000002e88babf9f948000000000002f1d22e4f9b98000000000000000010ed8ba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `116` pass. -/
theorem node0116_first : firstCheck 116 node0116 = true := by
  cega

/-- The fields `13` to `24` of the node `116` pass. -/
theorem node0116_second : fieldsCheck 13 12 116 node0116 = true := by
  cega

/-- The stored value of the node `117`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0117 : ℕ :=
  consChunk 288 0x8000000000000021035608c08000000000000025bfaa06bb7fffffffffffffdbaf733831 <|
  consChunk 288 0x800000000000000f6181d5f87fffffffffffffeb6c50d3847fffffffffffffe5a2b1e12f <|
  consChunk 288 0x7ffffffffffffffae877736c800000000000000276a878fe7ffffffffffffff603e8b3a1 <|
  consChunk 288 0x7fffffffffffffff0edbba8f80000000000000026b8cbc4f8000000000000000fe1efc6b <|
  consChunk 288 0x8000000000000005e39d82fa800000000000000833b564957ffffffffffffffa4f80058e <|
  consChunk 288 0x8000000000000005001a04127ffffffffffffffa137c104180000000000000029e7b52e0 <|
  consChunk 288 0x7ffffffffffffffbff0994907ffffffffffffff8968f1af17ffffffffffffffdf40deb90 <|
  consChunk 288 0x80000000000000014ce5272a7ffffffffffffff99d418cca8000000000000003bcc50689 <|
  consChunk 288 0x80000000019e00485935174d8000000001802487523ffb788000000000000005a749e85d <|
  consChunk 288 0x80000000007d1ad395fbc1448000000000cc4a56875b448f800000000142de8439a4639b <|
  consChunk 288 0x800000000002f3c57e7b500c800000000022fa09e631172680000000004863d887dd1666 <|
  consChunk 288 0x8000000000107c9857157e0080000000000ebaa5d87381df800000000012775cb1675d3c <|
  consChunk 288 0x80000000001cdeae89e558e980000000001b1bd88a5af40b8000000000058081818aff28 <|
  consChunk 288 0x8000000000186f62d9d24ccd800000000002a646310d643280000000001a8c8a42c15a14 <|
  consChunk 288 0x80000000001d664aa287f9b5800000000002a03a3a9af09f80000000000d253a383b5fe9 <|
  consChunk 288 0x80000000000d6f99eca3f2f980000000000db294fd3e09b08000000000050db993908a4a <|
  consChunk 288 0x80000000000000000defb32580000000000a28382974eeae800000000007426c4403bc23 <|
  0x8000000000002edf4aaaa1f78000000000002f74a434d48e8000000000000000011115c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `117` pass. -/
theorem node0117_first : firstCheck 117 node0117 = true := by
  cega

/-- The fields `13` to `24` of the node `117` pass. -/
theorem node0117_second : fieldsCheck 13 12 117 node0117 = true := by
  cega

/-- The stored value of the node `118`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0118 : ℕ :=
  consChunk 288 0x80000000000000215292e0dc80000000000000262e5a20ef7fffffffffffffdb3bffb540 <|
  consChunk 288 0x800000000000000f4d1b2dd07fffffffffffffeb62d7a0d47fffffffffffffe5782c09ff <|
  consChunk 288 0x7ffffffffffffffb29d9a2938000000000000002629764337ffffffffffffff62fac6a3b <|
  consChunk 288 0x7ffffffffffffffee22fa2d38000000000000002b13887a98000000000000000b32d4e62 <|
  consChunk 288 0x800000000000000610ce3317800000000000000821b8f1617ffffffffffffffa0ebc271a <|
  consChunk 288 0x8000000000000005276c1cd67ffffffffffffffa0f5597168000000000000002cc74d1a9 <|
  consChunk 288 0x7ffffffffffffffbe69b64c27ffffffffffffff88c18016a7ffffffffffffffdd0215824 <|
  consChunk 288 0x8000000000000001251f8f737ffffffffffffff9945f8efe8000000000000003a2439206 <|
  consChunk 288 0x8000000001a280f8e57c05998000000001851494d7212d8c80000000000000059fd1c3cb <|
  consChunk 288 0x80000000007c1043976a23a98000000000cc5d77dfa397d0800000000145035890a0e0f4 <|
  consChunk 288 0x800000000002ddeab53dd889800000000021dba264e910ab800000000046f455f69e2a19 <|
  consChunk 288 0x8000000000112e2bb91c971c80000000000ef9daa7f4cb0e80000000001200091fac6138 <|
  consChunk 288 0x80000000001c947d3e48963780000000001c0f6bde460b94800000000005ac19a21ee8de <|
  consChunk 288 0x800000000018683671658bb2800000000002e42215731c5c80000000001b15fecc1a2766 <|
  consChunk 288 0x80000000001d19f2eb404f47800000000002d2f20a6f0bde80000000000d5ce5124e3ed7 <|
  consChunk 288 0x80000000000d4c11c81648dc80000000000d4308fb8ad83f8000000000052f61e1518728 <|
  consChunk 288 0x80000000000000000e1df469800000000009d970644103e48000000000072615bcfa9893 <|
  0x8000000000002f37b5ec51548000000000002fcdfea127e9800000000000000001135204

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `118` pass. -/
theorem node0118_first : firstCheck 118 node0118 = true := by
  cega

/-- The fields `13` to `24` of the node `118` pass. -/
theorem node0118_second : fieldsCheck 13 12 118 node0118 = true := by
  cega

/-- The stored value of the node `119`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0119 : ℕ :=
  consChunk 288 0x8000000000000021a1415d3d80000000000000269cff05bf7fffffffffffffdac84c9565 <|
  consChunk 288 0x800000000000000f371eedef7fffffffffffffeb5abe02667fffffffffffffe54eab671f <|
  consChunk 288 0x7ffffffffffffffb6c7f95da80000000000000024e025cbf7ffffffffffffff65cf42d47 <|
  consChunk 288 0x7ffffffffffffffeb5a5a65b8000000000000002f6f1226e8000000000000000677e930e <|
  consChunk 288 0x80000000000000063c7ee48f80000000000000080ef484607ffffffffffffff9cecebda9 <|
  consChunk 288 0x80000000000000054cd8602b7ffffffffffffffa0ccfc5f28000000000000002f9e9302b <|
  consChunk 288 0x7ffffffffffffffbcff70e1a7ffffffffffffff8847242977ffffffffffffffdac245214 <|
  consChunk 288 0x8000000000000000fb9c1ab97ffffffffffffff98e1127f28000000000000003857b0629 <|
  consChunk 288 0x8000000001a6fe0cd2356dea80000000018a07a95214724a800000000000000595c6d3fe <|
  consChunk 288 0x80000000007af9975d2608268000000000cc6163883452388000000001471b44deb0c751 <|
  consChunk 288 0x800000000002c90d7356a123800000000020c06c92f8ab848000000000457fb6029815f6 <|
  consChunk 288 0x800000000011e5917b03706a80000000000f447d9edc8d04800000000011931fef121fda <|
  consChunk 288 0x80000000001c4c47bf28a08980000000001d0029b901a55a800000000005d9d32f1b110e <|
  consChunk 288 0x8000000000185822b80bf43380000000000323fa37ced82f80000000001b96234cb9dd23 <|
  consChunk 288 0x80000000001cbe2b8ef50e74800000000003080a9f2cb74b80000000000d8da75419cc2b <|
  consChunk 288 0x80000000000d1ff7ad8ddc0d80000000000cd2c304003cdd8000000000054db1f22b85e5 <|
  consChunk 288 0x80000000000000000e4c38d68000000000098562c458be8b80000000000711040b9a8cc0 <|
  0x8000000000002f90f523b0fc80000000000030282ac3a2fc800000000000000001158d77

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `119` pass. -/
theorem node0119_first : firstCheck 119 node0119 = true := by
  cega

/-- The fields `13` to `24` of the node `119` pass. -/
theorem node0119_second : fieldsCheck 13 12 119 node0119 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0636
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5184` to `5191` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5184` to `5191`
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

* `node5184` to `node5191`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5184_first`, `_second` to `node5191_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5184`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5184 : ℕ :=
  consChunk 288 0x8000000000000045c55254c78000000000000132cddc36017ffffffffffffe4ad92c6ced <|
  consChunk 288 0x800000000000002a44a542e27fffffffffffffb5c42c89727fffffffffffffac53bf485a <|
  consChunk 288 0x7fffffffffffffe86e57b3818000000000000016e12b0a757fffffffffffffd2e4e18b63 <|
  consChunk 288 0x800000000000000ec76b9d5e7ffffffffffffff81ac80acf80000000000000209b73e217 <|
  consChunk 288 0x7ffffffffffffffbfa67cbcc7ffffffffffffff4cede5b7d800000000000001323579b22 <|
  consChunk 288 0x7ffffffffffffff910217ab5800000000000000fff9e7eb07fffffffffffffff405fc637 <|
  consChunk 288 0x800000000000000114ac30fc8000000000000001d2f15c727ffffffffffffff8cacb488b <|
  consChunk 288 0x7ffffffffffffffdfa750c377ffffffffffffffde51387897ffffffffffffff43c691fa8 <|
  consChunk 288 0x80000000001b40854d053e968000000002d92762456f134b8000000000000001c88def0d <|
  consChunk 288 0x800000000000452a575dc77c800000000001775cc9bd787d800000000000affbf5678015 <|
  consChunk 288 0x8000000000003fb06eb47de7800000000000472a3e8811ee8000000000006a6c958441fe <|
  consChunk 288 0x80000000000012d5155c33be80000000000018271c0359f48000000000002c2fef5dd0b3 <|
  consChunk 288 0x800000000000032b56f976e680000000000016fad8d9bd93800000000000031ef5a32fa8 <|
  consChunk 288 0x80000000000009bb8e0118498000000000000052ded934818000000000001304fbc7bc73 <|
  consChunk 288 0x8000000000000dd634a36fea8000000000000312fbe552a4800000000000090320905b83 <|
  consChunk 288 0x800000000000005a62136d478000000000000a773cc5a36e800000000000036120439db4 <|
  consChunk 288 0x800000000000002355c972f18000000000000342e170ee3b8000000000000570603331f0 <|
  0x800000000000e6b7df3a96ad8000000000008460d1652d188000000000000000662322bb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5184` pass. -/
theorem node5184_first : firstCheck 5184 node5184 = true := by
  cega

/-- The fields `13` to `24` of the node `5184` pass. -/
theorem node5184_second : fieldsCheck 13 12 5184 node5184 = true := by
  cega

/-- The stored value of the node `5185`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5185 : ℕ :=
  consChunk 288 0x800000000000004424d042f3800000000000012c85549aaa7ffffffffffffe532645e732 <|
  consChunk 288 0x80000000000000298405d4937fffffffffffffb776ab3fb97fffffffffffffadf0896f13 <|
  consChunk 288 0x7fffffffffffffe8d4c026f880000000000000168d07ca407fffffffffffffd402eaa85d <|
  consChunk 288 0x800000000000000e6df28eea7ffffffffffffff81eec54b3800000000000001fcb915371 <|
  consChunk 288 0x7ffffffffffffffbe80577c27ffffffffffffff50f99a47680000000000000129b2296d7 <|
  consChunk 288 0x7ffffffffffffff94a3927fc800000000000000f94742a787fffffffffffffff49685771 <|
  consChunk 288 0x80000000000000010060e6148000000000000001e7ee46b87ffffffffffffff8f6350996 <|
  consChunk 288 0x7ffffffffffffffdf26d15027ffffffffffffffdf2856b877ffffffffffffff49174226c <|
  consChunk 288 0x80000000001b023207b2f5bf8000000002d44df52ba484898000000000000001b51d6f2b <|
  consChunk 288 0x8000000000004247cb24493a80000000000172d161361369800000000000aa8d1421a8e1 <|
  consChunk 288 0x8000000000003e4e996751ea800000000000443840bf499980000000000068f13a67d899 <|
  consChunk 288 0x800000000000123b50f5b80280000000000016e550d9dca98000000000002ba25092f387 <|
  consChunk 288 0x8000000000000311cd1dbe5f80000000000015bcc7ddf6a780000000000002ea024c11d0 <|
  consChunk 288 0x800000000000093b7484cdcb800000000000004bd4a213ce8000000000001209934cab55 <|
  consChunk 288 0x8000000000000d10c3c2892d80000000000002fc91a327f5800000000000087fabfeb558 <|
  consChunk 288 0x80000000000000553812cd2980000000000009e92f47c9a280000000000003339f05fc41 <|
  consChunk 288 0x800000000000002298a7086380000000000003138c2e884f8000000000000527f3e638b6 <|
  0x800000000000e63517e8fd86800000000000839710ef942a8000000000000000658f9d87

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5185` pass. -/
theorem node5185_first : firstCheck 5185 node5185 = true := by
  cega

/-- The fields `13` to `24` of the node `5185` pass. -/
theorem node5185_second : fieldsCheck 13 12 5185 node5185 = true := by
  cega

/-- The stored value of the node `5186`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5186 : ℕ :=
  consChunk 288 0x80000000000000428ce0d61280000000000001266104bc107ffffffffffffe5b4698b32a <|
  consChunk 288 0x8000000000000028c65059a07fffffffffffffb91ffa7a5f7fffffffffffffaf856af5ae <|
  consChunk 288 0x7fffffffffffffe93a162c2480000000000000163a53a5f97fffffffffffffd51b130a49 <|
  consChunk 288 0x800000000000000e1625ef517ffffffffffffff8240673bb800000000000001effd7b74e <|
  consChunk 288 0x7ffffffffffffffbd6caa2f57ffffffffffffff54ec3c0308000000000000012159e3f9e <|
  consChunk 288 0x7ffffffffffffff983470ee0800000000000000f2b858b967fffffffffffffff5291f38f <|
  consChunk 288 0x8000000000000000ec38a5a48000000000000001fbf918927ffffffffffffff920974403 <|
  consChunk 288 0x7ffffffffffffffdeab8c88e7ffffffffffffffdff80e6807ffffffffffffff4e4ad0271 <|
  consChunk 288 0x80000000001ac4a52e2113468000000002cf7a263b88f5eb8000000000000001a25198ae <|
  consChunk 288 0x8000000000003f8f965036f48000000000016e66e855eb63800000000000a56dfd10837f <|
  consChunk 288 0x8000000000003cf5cd8ff083800000000000416c7d02d1b58000000000006784bc77a8bc <|
  consChunk 288 0x80000000000011a8a66de00380000000000015b642a111188000000000002b1b3a2ea3f4 <|
  consChunk 288 0x80000000000002f907f1d6b2800000000000148e6de8cce080000000000002b94452fbd0 <|
  consChunk 288 0x80000000000008c137646951800000000000004555ee89f080000000000011180d11a5cb <|
  consChunk 288 0x8000000000000c52b8dae7ee80000000000002e6ae5a01718000000000000802b62d32bd <|
  consChunk 288 0x80000000000000503ee0ada880000000000009611de719498000000000000307d6c318cf <|
  consChunk 288 0x8000000000000021dffefbc580000000000002e606b9471880000000000004e2674a6025 <|
  0x800000000000e5b2f2569a8a80000000000082cf494d2ac1800000000000000064fd57a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5186` pass. -/
theorem node5186_first : firstCheck 5186 node5186 = true := by
  cega

/-- The fields `13` to `24` of the node `5186` pass. -/
theorem node5186_second : fieldsCheck 13 12 5186 node5186 = true := by
  cega

/-- The stored value of the node `5187`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5187 : ℕ :=
  consChunk 288 0x8000000000000040fdfba043800000000000012060805a347ffffffffffffe633a867366 <|
  consChunk 288 0x80000000000000280bec069e7fffffffffffffbabfc69e9b7fffffffffffffb11211e0d3 <|
  consChunk 288 0x7fffffffffffffe99df785938000000000000015e92840d77fffffffffffffd62d0853f8 <|
  consChunk 288 0x800000000000000dc0323d167ffffffffffffff829c9c269800000000000001e388f57ce <|
  consChunk 288 0x7ffffffffffffffbc67f151b7ffffffffffffff58c6899d0800000000000001192fde29f <|
  consChunk 288 0x7ffffffffffffff9bb254c9a800000000000000ec4e932f57fffffffffffffff5bbcba06 <|
  consChunk 288 0x8000000000000000d84e672d80000000000000020f37cf387ffffffffffffff949fb212c <|
  consChunk 288 0x7ffffffffffffffde35164257ffffffffffffffe0c1f33b97ffffffffffffff53605869a <|
  consChunk 288 0x80000000001a87c6c0a3e0c98000000002caac500a9c158680000000000000019014fc8f <|
  consChunk 288 0x8000000000003cfd62ddf3968000000000016a18e89e9c7a800000000000a097807bf2c9 <|
  consChunk 288 0x8000000000003ba6891dde9d8000000000003ec3272ce6c980000000000066257b8d514f <|
  consChunk 288 0x800000000000111d4198b40e8000000000001497fd1082718000000000002a99f27a317b <|
  consChunk 288 0x80000000000002e104a706ba800000000000136e80b2707b800000000000028c4fe9aeff <|
  consChunk 288 0x800000000000084c6c34810f800000000000003f54df49428000000000001030b0627fe5 <|
  consChunk 288 0x8000000000000b9c3f50fdf480000000000002d150cc0667800000000000078bc41cd54f <|
  consChunk 288 0x800000000000004b7b2f38a480000000000008deb5e1a69080000000000002ddad6927fc <|
  consChunk 288 0x80000000000000212bb2a97980000000000002ba56884e71800000000000049fb74f568f <|
  0x800000000000e5304f713fb680000000000082091c0539e78000000000000000646c90c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5187` pass. -/
theorem node5187_first : firstCheck 5187 node5187 = true := by
  cega

/-- The fields `13` to `24` of the node `5187` pass. -/
theorem node5187_second : fieldsCheck 13 12 5187 node5187 = true := by
  cega

/-- The stored value of the node `5188`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5188 : ℕ :=
  consChunk 288 0x800000000000003f78cf3fda800000000000011a839dc6957ffffffffffffe6b0237339b <|
  consChunk 288 0x8000000000000027556ba6337fffffffffffffbc558ca2f17fffffffffffffb295f8563a <|
  consChunk 288 0x7fffffffffffffe9ffde89f9800000000000001599adfb387fffffffffffffd73850797d <|
  consChunk 288 0x800000000000000d6c53250c7ffffffffffffff82fd025ba800000000000001d76215ae4 <|
  consChunk 288 0x7ffffffffffffffbb6d7decb7ffffffffffffff5c894c4658000000000000011138b825c <|
  consChunk 288 0x7ffffffffffffff9f1a007a7800000000000000e60c028187fffffffffffffff64c0f1b9 <|
  consChunk 288 0x8000000000000000c4c4446c800000000000000221dd80f77ffffffffffffff9726a7964 <|
  consChunk 288 0x7ffffffffffffffddc2cc1197ffffffffffffffe1880b0037ffffffffffffff585684a9c <|
  consChunk 288 0x80000000001a4b70bab779048000000002c5e502354853db80000000000000017e4be01f <|
  consChunk 288 0x8000000000003a8b4d95a8e480000000000165df4776233b8000000000009bffdc6b491d <|
  consChunk 288 0x8000000000003a61703537008000000000003c373b03dd5480000000000064d01089e810 <|
  consChunk 288 0x8000000000001099072377e88000000000001387fa2198818000000000002a1cd6a53b06 <|
  consChunk 288 0x80000000000002c9c2d7f741800000000000125b673e29858000000000000262a043f871 <|
  consChunk 288 0x80000000000007dc8e6b6f758000000000000039c3127c4e8000000000000f53b2b5a469 <|
  consChunk 288 0x8000000000000aed81f4abe780000000000002bc79c2043b800000000000071a40c64e41 <|
  consChunk 288 0x8000000000000046f5009238800000000000086195b1ceac80000000000002b5025359f6 <|
  consChunk 288 0x80000000000000207ba458998000000000000290861156aa800000000000045fdf0d429d <|
  0x800000000000e4aed38e61c280000000000081454116bf1a800000000000000063dcb1cd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5188` pass. -/
theorem node5188_first : firstCheck 5188 node5188 = true := by
  cega

/-- The fields `13` to `24` of the node `5188` pass. -/
theorem node5188_second : fieldsCheck 13 12 5188 node5188 = true := by
  cega

/-- The stored value of the node `5189`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5189 : ℕ :=
  consChunk 288 0x800000000000003dfe0e7a0f8000000000000114ca4395997ffffffffffffe729dca9cde <|
  consChunk 288 0x8000000000000026a36605c97fffffffffffffbde0c481d07fffffffffffffb4109139fd <|
  consChunk 288 0x7fffffffffffffea5f438ace80000000000000154c0fa8ea7fffffffffffffd83c6d1656 <|
  consChunk 288 0x800000000000000d1ac4c9ef7ffffffffffffff835b2166d800000000000001cb8fad49d <|
  consChunk 288 0x7ffffffffffffffba78898b07ffffffffffffff603549d2580000000000000109793cbc0 <|
  consChunk 288 0x7ffffffffffffffa26828470800000000000000dff2c3daf7fffffffffffffff6d7710e7 <|
  consChunk 288 0x8000000000000000b1bc490e8000000000000002341ee4a27ffffffffffffff999ef1016 <|
  consChunk 288 0x7ffffffffffffffdd53feb767ffffffffffffffe24c5c9ce7ffffffffffffff5d2bf809c <|
  consChunk 288 0x80000000001a0f772c42620e8000000002c124df571cd36f80000000000000016cd9e0e8 <|
  consChunk 288 0x800000000000383304b0f32f80000000000161b006d4e89e800000000000979c833c045a <|
  consChunk 288 0x80000000000039271dbe313080000000000039c36fda9d67800000000000638004ec6313 <|
  consChunk 288 0x800000000000101b8c15229a80000000000012839a97fa5280000000000029a1b11f2ec0 <|
  consChunk 288 0x80000000000002b343a0b3bf80000000000011538122b853800000000000023bac6c28a7 <|
  consChunk 288 0x800000000000077117bb64868000000000000034935ec5648000000000000e811c6e3baa <|
  consChunk 288 0x8000000000000a4696af94f680000000000002a82b68aead80000000000006ad94a9ca7a <|
  consChunk 288 0x8000000000000042b4a44e9e80000000000007e95c646ec7800000000000028db4d0122c <|
  consChunk 288 0x800000000000001fcfb7331c80000000000002689e8001748000000000000422d512803c <|
  0x800000000000e42d4f49cf2f800000000000808279bc27bd8000000000000000634ea813

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5189` pass. -/
theorem node5189_first : firstCheck 5189 node5189 = true := by
  cega

/-- The fields `13` to `24` of the node `5189` pass. -/
theorem node5189_second : fieldsCheck 13 12 5189 node5189 = true := by
  cega

/-- The stored value of the node `5190`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5190 : ℕ :=
  consChunk 288 0x800000000000003c8e3d95ac800000000000010f34351b447ffffffffffffe7a0d888a7b <|
  consChunk 288 0x8000000000000025f64e34ba7fffffffffffffbf610bb54e7fffffffffffffb581756455 <|
  consChunk 288 0x7fffffffffffffeabbbe213f8000000000000015006dee2d7fffffffffffffd938fee6f7 <|
  consChunk 288 0x800000000000000ccbb531b77ffffffffffffff83b1ea6e6800000000000001c016f9a7b <|
  consChunk 288 0x7ffffffffffffffb9854c3747ffffffffffffff63cb36b8280000000000000101f51e764 <|
  consChunk 288 0x7ffffffffffffffa59a42961800000000000000da046762f7fffffffffffffff75bfa144 <|
  consChunk 288 0x80000000000000009f516669800000000000000246269bbe7ffffffffffffff9c091c84b <|
  consChunk 288 0x7ffffffffffffffdce81df467ffffffffffffffe3107fed77ffffffffffffff61dfb9ace <|
  consChunk 288 0x800000000019d3b186ceaaa28000000002bc6c7738162b3c80000000000000015ba7ae1e <|
  consChunk 288 0x80000000000035eef4be243f8000000000015d8170a546e38000000000009363f8938390 <|
  consChunk 288 0x80000000000037f7f91deb1480000000000037633488131d8000000000006230cc157105 <|
  consChunk 288 0x8000000000000fa425d217c78000000000001188a106176080000000000029263666d2d7 <|
  consChunk 288 0x800000000000029d8865532f80000000000010556d9d42408000000000000216fcc8337b <|
  consChunk 288 0x8000000000000709978baa35800000000000002fbb8462488000000000000db8bc7c4521 <|
  consChunk 288 0x80000000000009a7716f22528000000000000294685a9efc80000000000006453db01cc3 <|
  consChunk 288 0x800000000000003ec038b2388000000000000775b7f4a70a8000000000000267aa8221be <|
  consChunk 288 0x800000000000001f27cf3e4b8000000000000242a274c18d80000000000003e889e79d97 <|
  0x800000000000e3ac0a4fddf68000000000007fc146617b92800000000000000062c207b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5190` pass. -/
theorem node5190_first : firstCheck 5190 node5190 = true := by
  cega

/-- The fields `13` to `24` of the node `5190` pass. -/
theorem node5190_second : fieldsCheck 13 12 5190 node5190 = true := by
  cega

/-- The stored value of the node `5191`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5191 : ℕ :=
  consChunk 288 0x800000000000003b298ac98e8000000000000109c0e8b4a57ffffffffffffe815206aa46 <|
  consChunk 288 0x80000000000000254e54177d7fffffffffffffc0d646a4e77fffffffffffffb6e887c13f <|
  consChunk 288 0x7fffffffffffffeb151f426f8000000000000014b6d4f7567fffffffffffffda2de1cb42 <|
  consChunk 288 0x800000000000000c7f38f59f7ffffffffffffff83fee6247800000000000001b4fa319ad <|
  consChunk 288 0x7ffffffffffffffb891d911b7ffffffffffffff674baafb8800000000000000faadf7c43 <|
  consChunk 288 0x7ffffffffffffffa8af2a7dc800000000000000d441787207fffffffffffffff7d895050 <|
  consChunk 288 0x80000000000000008d920e258000000000000002580bc11b7ffffffffffffff9e659fd82 <|
  consChunk 288 0x7ffffffffffffffdc7edd6e77ffffffffffffffe3d54672e7ffffffffffffff667186f81 <|
  consChunk 288 0x80000000001998030c619bda8000000002b7bc2555d3529780000000000000014aa79da2 <|
  consChunk 288 0x80000000000033bb3ede6339800000000001594c2bbbe0aa8000000000008f4f56a375ff <|
  consChunk 288 0x80000000000036d4199975c280000000000035137b60b9fe80000000000060dec27dafc7 <|
  consChunk 288 0x8000000000000f320d260bc4800000000000109593ca3d7880000000000028a889ebeacd <|
  consChunk 288 0x8000000000000288918554808000000000000f6042bf7c2880000000000001f43c7c7755 <|
  consChunk 288 0x80000000000006a5c4650cf7800000000000002b3570f2628000000000000cfa2c63341e <|
  consChunk 288 0x800000000000090fe097082f80000000000002813282fd1a80000000000005e0e21415af <|
  consChunk 288 0x800000000000003b1a2ee9b980000000000007066f8479438000000000000242d4384fb0 <|
  consChunk 288 0x800000000000001e83d15386800000000000021e8adbaa7280000000000003b0e7f7a4dc <|
  0x800000000000e32b8e25a6c38000000000007f01cbd8bd0580000000000000006236aba7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5191` pass. -/
theorem node5191_first : firstCheck 5191 node5191 = true := by
  cega

/-- The fields `13` to `24` of the node `5191` pass. -/
theorem node5191_second : fieldsCheck 13 12 5191 node5191 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

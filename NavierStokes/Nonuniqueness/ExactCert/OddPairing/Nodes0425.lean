/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0413
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3400` to `3407` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3400` to `3407`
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

* `node3400` to `node3407`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3400_first`, `_second` to `node3407_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3400`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3400 : ℕ :=
  consChunk 288 0x8000000000000859502c724a8000000000000fa8e80b8f8e7ffffffffffff0018bc81802 <|
  consChunk 288 0x800000000000048a3bd8bff07ffffffffffffc171636b35e7ffffffffffffc7cefe415b1 <|
  consChunk 288 0x7ffffffffffffeaf7e64479580000000000000f1458494a37ffffffffffffd91eeaade50 <|
  consChunk 288 0x800000000000008ffa0a80b77ffffffffffffe4b8d0f9b3680000000000001d2517eec41 <|
  consChunk 288 0x7fffffffffffff9c0f6cf1c67fffffffffffff61b5f1c14080000000000000a9cfb09194 <|
  consChunk 288 0x7fffffffffffff8493c7445a80000000000000eb008bc703800000000000002390fd75b1 <|
  consChunk 288 0x7ffffffffffffff2f2a5958980000000000000ace46fe3757fffffffffffff87a400171f <|
  consChunk 288 0x7fffffffffffff9bf1c63aac7fffffffffffffbcbff75f4f7fffffffffffffc9f6903b6d <|
  consChunk 288 0x80000003b74807775440cc4f800000046998a1c61dc2a8f78000000000000018b1d3de36 <|
  consChunk 288 0x800000006e2ffdf7013d1d2180000000b6ce67019bad9a2980000001c9a40b5f77eb0e91 <|
  consChunk 288 0x8000000004f69bae933b7e958000000033971db4b230c467800000005cf2760e9de7b834 <|
  consChunk 288 0x800000000bbe266eda05f71480000000118defdc5b4fd6bd800000001b1e59cf9272471d <|
  consChunk 288 0x80000000039952a8c5b5cfdd8000000005aa1bc87a217e7e8000000002fabf38a5baff71 <|
  consChunk 288 0x80000000030b2fba0d3041c480000000001254217bc325a780000000039211000dda688d <|
  consChunk 288 0x800000000230c7053fb78197800000000209fe6f08d5109b8000000000cbf0c631fd89f5 <|
  consChunk 288 0x80000000000eefa21668a1088000000001c1204e8a2b34b280000000003c0dc9cfc36765 <|
  consChunk 288 0x800000000000000db423269280000000000c81d672061b318000000000a5aed458edbfdb <|
  0x80000000000bb7eae533f9c580000000000bc69337c4a53b80000000000000001cd7d736

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3400` pass. -/
theorem node3400_first : firstCheck 3400 node3400 = true := by
  cega

/-- The fields `13` to `24` of the node `3400` pass. -/
theorem node3400_second : fieldsCheck 13 12 3400 node3400 = true := by
  cega

/-- The stored value of the node `3401`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3401 : ℕ :=
  consChunk 288 0x800000000000085d0871952b8000000000000f9883bbe1187ffffffffffff00de5102e4e <|
  consChunk 288 0x80000000000004874d4250727ffffffffffffc1a809a0a637ffffffffffffc75e5fc6024 <|
  consChunk 288 0x7ffffffffffffeae3de0d88980000000000000f21b315d967ffffffffffffd8c65f770f8 <|
  consChunk 288 0x80000000000000928854b8147ffffffffffffe4b5a33712180000000000001cdd2be1d1a <|
  consChunk 288 0x7fffffffffffff9cf1b9ce0b7fffffffffffff61677a2ca780000000000000ad7f76679d <|
  consChunk 288 0x7fffffffffffff86fb71f6ef80000000000000e85137f4538000000000000024a938c833 <|
  consChunk 288 0x7ffffffffffffff49173b59880000000000000af33dbd2437fffffffffffff86dd3a60af <|
  consChunk 288 0x7fffffffffffff9eaa79cfcd7fffffffffffffbd81f21d0c7fffffffffffffc801a1e37e <|
  consChunk 288 0x80000003bc211fa307d017bc800000046ea4566cb9df6d22800000000000001a8f60120b <|
  consChunk 288 0x800000006ee5c8a5349ec4f380000000b85fa8cc9972726c80000001cd666be25ecdf593 <|
  consChunk 288 0x8000000005035fbce418dc9e800000003410a2caf2a7bde7800000005d82b48c14d58817 <|
  consChunk 288 0x800000000bd21313be8e271480000000119d8e862a837c2a800000001b5cc7bc8049f336 <|
  consChunk 288 0x8000000003a0362a9b4c493a8000000005bb57d81d1e0bd480000000030308c1c8291573 <|
  consChunk 288 0x80000000030ba18afe68a9f580000000001225c173e8a7c080000000039ad86cd7e06c31 <|
  consChunk 288 0x80000000023719cb88ead1ca80000000020b959e2145e5b88000000000cb2b73dd6258c5 <|
  consChunk 288 0x80000000000f21dd5efe71698000000001c8b515f80eca6d80000000003c140adad45f78 <|
  consChunk 288 0x800000000000000d6fcb1fb980000000000c8d131093e5678000000000a4ff257b810349 <|
  0x80000000000bbc4f5f1af99280000000000bcad3a8bdf99980000000000000001c7c80f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3401` pass. -/
theorem node3401_first : firstCheck 3401 node3401 = true := by
  cega

/-- The fields `13` to `24` of the node `3401` pass. -/
theorem node3401_second : fieldsCheck 13 12 3401 node3401 = true := by
  cega

/-- The stored value of the node `3402`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3402 : ℕ :=
  consChunk 288 0x8000000000000860b1f080608000000000000f8854b7389d7ffffffffffff01a2b6cfc22 <|
  consChunk 288 0x80000000000004845697f30b7ffffffffffffc1dcdaac77b7ffffffffffffc6ee0d74b7c <|
  consChunk 288 0x7ffffffffffffeace087d54580000000000000f2f2a414267ffffffffffffd86f5eb7101 <|
  consChunk 288 0x8000000000000095042909767ffffffffffffe4b4617ca4780000000000001c961a1f73d <|
  consChunk 288 0x7fffffffffffff9daedef3bd7fffffffffffff611bed788080000000000000b132446c40 <|
  consChunk 288 0x7fffffffffffff8970d0314280000000000000e5a602e2dc8000000000000025b5654eb7 <|
  consChunk 288 0x7ffffffffffffff629b7b44580000000000000b15d10704f7fffffffffffff86198cb9b5 <|
  consChunk 288 0x7fffffffffffffa14ed218157fffffffffffffbe5c80097f7fffffffffffffc5f6f09c28 <|
  consChunk 288 0x80000003c0febea3a8b6be6a8000000473b018f501de3f48800000000000001c5e6ffa8d <|
  consChunk 288 0x800000006f9cbd5cc6c11ca180000000b9f3d4e94a3fdfac80000001d12d77a49c897817 <|
  consChunk 288 0x800000000510411a1db1c51a80000000348ad4571cc35b23800000005e12d6544c7e8a4f <|
  consChunk 288 0x800000000be5b7d2fda5c9ca8000000011ad507e39f08941800000001b9be4a1c0210f3b <|
  consChunk 288 0x8000000003a71cf659ef9af18000000005ccccf9241cb9d180000000030b5b1c189888d2 <|
  consChunk 288 0x80000000030c1c3fce2029e4800000000011fccc48c4ec508000000003a3d11d60713eca <|
  consChunk 288 0x80000000023d4c733259209a80000000020d2a7e7a2d33be8000000000ca579c4d3f0f4e <|
  consChunk 288 0x80000000000f4f29283fc15a8000000001d06c60d35de11180000000003c1997f696c3f8 <|
  consChunk 288 0x800000000000000d2ce341bc80000000000c9b550e758bf58000000000a46a2c3b31ed97 <|
  0x80000000000bc0ae2e56ebf880000000000bcf0ec27fc5d780000000000000001c220ea2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3402` pass. -/
theorem node3402_first : firstCheck 3402 node3402 = true := by
  cega

/-- The fields `13` to `24` of the node `3402` pass. -/
theorem node3402_second : fieldsCheck 13 12 3402 node3402 = true := by
  cega

/-- The stored value of the node `3403`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3403 : ℕ :=
  consChunk 288 0x80000000000008644d5e75c58000000000000f785adda07f7ffffffffffff0265e7010bd <|
  consChunk 288 0x800000000000048158e5dcb47ffffffffffffc20fd3427f97ffffffffffffc67e01b580a <|
  consChunk 288 0x7ffffffffffffeab66ab888280000000000000f3cbc42c8b7ffffffffffffd819e23c66d <|
  consChunk 288 0x80000000000000976d87b66a7ffffffffffffe4b4fc238f780000000000001c4ff5093df <|
  consChunk 288 0x7fffffffffffff9e471522b27fffffffffffff60d33c659480000000000000b4e733f209 <|
  consChunk 288 0x7fffffffffffff8bf24bb30c80000000000000e2fff05a2f8000000000000026b5155ef3 <|
  consChunk 288 0x7ffffffffffffff7bab15b2780000000000000b3600e0aad7fffffffffffff855903ab12 <|
  consChunk 288 0x7fffffffffffffa3ddb6d53d7fffffffffffffbf4ef961e37fffffffffffffc3d7f20d38 <|
  consChunk 288 0x80000003c5e0d11719aee5f08000000478bbddf420462b49800000000000001e1df1a258 <|
  consChunk 288 0x800000007054df91297d8c2480000000bb8aefa1016563c680000001d4f92aa026ccffdc <|
  consChunk 288 0x80000000051d3fe288c49b8d800000003505b1088a1a0c63800000005ea2dd0b28aac261 <|
  consChunk 288 0x800000000bf913d8e35e9fac8000000011bd39ed871a3eb5800000001bdbb2da3fb0e19a <|
  consChunk 288 0x8000000003ae06e593da05b48000000005de7b6a33ea91d5800000000313b557ef99d00f <|
  consChunk 288 0x80000000030ca196dcbf6880800000000011d91e9c3a37018000000003acfb4ee2230dd8 <|
  consChunk 288 0x8000000002435c417cc86f2d80000000020ebd09a941df038000000000c976bf79b235d7 <|
  consChunk 288 0x80000000000f775a4b74473b8000000001d8466b3a07c5bb80000000003c1ec421ae78c3 <|
  consChunk 288 0x800000000000000ceb62eae680000000000cac7f530228ba8000000000a3f0732b2fb2ce <|
  0x80000000000bc5076630a84a80000000000bd34497aa161b80000000000000001bc87ef3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3403` pass. -/
theorem node3403_first : firstCheck 3403 node3403 = true := by
  cega

/-- The fields `13` to `24` of the node `3403` pass. -/
theorem node3403_second : fieldsCheck 13 12 3403 node3403 = true := by
  cega

/-- The stored value of the node `3404`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3404 : ℕ :=
  consChunk 288 0x8000000000000867db527a498000000000000f6895f0931e7ffffffffffff0327dca4763 <|
  consChunk 288 0x800000000000047e551cd2467ffffffffffffc240f1bb74c7ffffffffffffc60e388d57f <|
  consChunk 288 0x7ffffffffffffea9d0b41c4280000000000000f4a672da657ffffffffffffd7c5e4fff83 <|
  consChunk 288 0x8000000000000099c46d8e687ffffffffffffe4b76435f1680000000000001c0acd54489 <|
  consChunk 288 0x7fffffffffffff9ebaaaa0177fffffffffffff608d56139a80000000000000b89d56a7ee <|
  consChunk 288 0x7fffffffffffff8e7e5932aa80000000000000e05ff747348000000000000027a7e88fb3 <|
  consChunk 288 0x7ffffffffffffff943a28f5880000000000000b53ce0c03a7fffffffffffff849baa5223 <|
  consChunk 288 0x7fffffffffffffa656247ea57fffffffffffffc058a5e95d7fffffffffffffc1a620bffa <|
  consChunk 288 0x80000003cac735059cb8ae32800000047dc78aa522c8cd22800000000000001fcce56328 <|
  consChunk 288 0x80000000710e2ffc10e0fb2d80000000bd24f9f2452df38d80000001d8c978cc6abc2adc <|
  consChunk 288 0x80000000052a5bfb2b2834b480000000358135c89502579a800000005f32c78820df8ad7 <|
  consChunk 288 0x800000000c0c25caa67dcd848000000011cd4e2be3b9a37c800000001c1c33cff84e0452 <|
  consChunk 288 0x8000000003b4f3d5e113277d8000000005f06301f385432f80000000031c16577341d34f <|
  consChunk 288 0x80000000030d332c24b11f2c800000000011ba8e76808c1d8000000003b65721a74b319f <|
  consChunk 288 0x80000000024946650c3b48c18000000002104d3b38f45ec48000000000c88a53ad2a89ae <|
  consChunk 288 0x80000000000f9a5879e241768000000001e04359e105ef9780000000003c23e00763af68 <|
  consChunk 288 0x800000000000000cab41b34a80000000000cc06a242b812a8000000000a3926ee1985475 <|
  0x80000000000bc95b0101af8580000000000bd77521ecc7e380000000000000001b6fd0a6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3404` pass. -/
theorem node3404_first : firstCheck 3404 node3404 = true := by
  cega

/-- The fields `13` to `24` of the node `3404` pass. -/
theorem node3404_second : fieldsCheck 13 12 3404 node3404 = true := by
  cega

/-- The stored value of the node `3405`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3405 : ℕ :=
  consChunk 288 0x800000000000086b5c1a81d28000000000000f59056667537ffffffffffff03e89749f32 <|
  consChunk 288 0x800000000000047b4bf205067ffffffffffffc270383e4d17ffffffffffffc59eb2012b1 <|
  consChunk 288 0x7ffffffffffffea81f39240c80000000000000f58280f80e7ffffffffffffd77364ea162 <|
  consChunk 288 0x800000000000009c08c896407ffffffffffffe4bb8c8fef480000000000001bc6b09c90b <|
  consChunk 288 0x7fffffffffffff9f0a0fee1c7fffffffffffff604a28764980000000000000bc53a77ba0 <|
  consChunk 288 0x7fffffffffffff9113823ea580000000000000ddc6f9d09080000000000000288d90cfe6 <|
  consChunk 288 0x7ffffffffffffffac3cb473480000000000000b6f396f7227fffffffffffff83e18af216 <|
  consChunk 288 0x7fffffffffffffa8b72fabce7fffffffffffffc178b91dfd7fffffffffffffbf6300b45a <|
  consChunk 288 0x80000003cfb1b706668688858000000482d2f251e91a35cb80000000000000216a61f561 <|
  consChunk 288 0x8000000071c8abd08c6e411680000000bec1f076e929b58180000001dc9e4c233a8cad60 <|
  consChunk 288 0x80000000053795038c33e62b8000000035fd5d3c52e237e3800000005fc291171f081130 <|
  consChunk 288 0x800000000c1eeb9fb2b81f458000000011dd8f8728ae5ad4800000001c5d67af811018c8 <|
  consChunk 288 0x8000000003bbe3a950e5e7a580000000060283145c214d068000000003247cc1a275d6f1 <|
  consChunk 288 0x80000000030dd2723cb4d641800000000011a0eca60ed6a58000000003bfe48c3da3a41c <|
  consChunk 288 0x80000000024f07ef67758a78800000000211db10aa5674618000000000c793bf5e3a1c7a <|
  consChunk 288 0x80000000000fb81ef646176f8000000001e86333a2ec4df480000000003c293a44bd5682 <|
  consChunk 288 0x800000000000000c6c776b1e80000000000cd6e4270409e38000000000a3507e428b43ce <|
  0x80000000000bcda8dd457c6e80000000000bdba03f18f9d280000000000000001b18026b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3405` pass. -/
theorem node3405_first : firstCheck 3405 node3405 = true := by
  cega

/-- The fields `13` to `24` of the node `3405` pass. -/
theorem node3405_second : fieldsCheck 13 12 3405 node3405 = true := by
  cega

/-- The stored value of the node `3406`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3406 : ℕ :=
  consChunk 288 0x800000000000086ecfa037dd8000000000000f49a84dacf87ffffffffffff04a81c9ff03 <|
  consChunk 288 0x80000000000004783dcb3f157ffffffffffffc29dae196c87ffffffffffffc52f73974c2 <|
  consChunk 288 0x7ffffffffffffea65310fcb680000000000000f65fa8ceb07ffffffffffffd72263e831a <|
  consChunk 288 0x800000000000009e3a7152787ffffffffffffe4c16a8e48d80000000000001b83a88a5d4 <|
  consChunk 288 0x7fffffffffffff9f35df3dc27fffffffffffff6009a0f39180000000000000c00901bb24 <|
  consChunk 288 0x7fffffffffffff93b06b198680000000000000db35c05a86800000000000002965d51560 <|
  consChunk 288 0x7ffffffffffffffc3a67932480000000000000b8843b6ec57fffffffffffff832aafab83 <|
  consChunk 288 0x7fffffffffffffab000771cb7fffffffffffffc2ae508f7c7fffffffffffffbd10220b55 <|
  consChunk 288 0x80000003d4a0133923b83af08000000487ddd7ac1a0d96428000000000000022f596bb89 <|
  consChunk 288 0x8000000072844cb52014083280000000c061cb3a880b24d880000001e07784ca9f668cdc <|
  consChunk 288 0x800000000544ea560a27f53480000000367a1fbef4413f3c800000006052318404d57fb2 <|
  consChunk 288 0x800000000c3162a7b19d6cfa8000000011edff4401c28d47800000001c9f4d617fe3ae4a <|
  consChunk 288 0x8000000003c2d6462e0eb5e3800000000614da6f53c54f2f80000000032ce700a930659b <|
  consChunk 288 0x80000000030e80b34ef1d78f8000000000118c0640d458cd8000000003c9a358e483cc94 <|
  consChunk 288 0x8000000002549dd879ae6c3380000000021366890a1bdf0c8000000000c69458a284c56c <|
  consChunk 288 0x80000000000fd0bc307807128000000001f0a5de1121b69b80000000003c2f1f041fc643 <|
  consChunk 288 0x800000000000000c2efc191d80000000000cefb2fedac5cd8000000000a32aebda6616a1 <|
  0x80000000000bd1f0c1c9414280000000000bdfc5b550e9e180000000000000001ac112ef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3406` pass. -/
theorem node3406_first : firstCheck 3406 node3406 = true := by
  cega

/-- The fields `13` to `24` of the node `3406` pass. -/
theorem node3406_second : fieldsCheck 13 12 3406 node3406 = true := by
  cega

/-- The stored value of the node `3407`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3407 : ℕ :=
  consChunk 288 0x8000000000000872356310b38000000000000f3a7d467e027ffffffffffff056678c841e <|
  consChunk 288 0x80000000000004752abb7b357ffffffffffffc2c96003cba7ffffffffffffc4c088a7577 <|
  consChunk 288 0x7ffffffffffffea46d52ce4b80000000000000f73d8d08657ffffffffffffd6d2e81a25c <|
  consChunk 288 0x80000000000000a0592a0e8f7ffffffffffffe4c8f62777f80000000000001b41bab6c9a <|
  consChunk 288 0x7fffffffffffff9f3edcfca77fffffffffffff5fcbad097c80000000000000c3bc2053c5 <|
  consChunk 288 0x7fffffffffffff9653d37ba980000000000000d8acf87a37800000000000002a3091164b <|
  consChunk 288 0x7ffffffffffffffda6b02d1580000000000000b9eed411787fffffffffffff827723307f <|
  consChunk 288 0x7fffffffffffffad2ff637f97fffffffffffffc3f874d0117fffffffffffffbaaf210c27 <|
  consChunk 288 0x80000003d991f9e8e723249b800000048ce7f1d636c9989480000000000000246dcbe2b8 <|
  consChunk 288 0x8000000073410988b7ba6fae80000000c2047e8fd0a78d9b80000001e454fb6436121ce7 <|
  consChunk 288 0x8000000005525b16f128b8be8000000036f773d8e3746f768000000060e19df0e17fa9ae <|
  consChunk 288 0x800000000c4387bcb542602b8000000011fe9dd85ea790eb800000001ce1e2cccd96a025 <|
  consChunk 288 0x8000000003c9cb962173e7ff800000000627676fd584fa13800000000335534c5f675470 <|
  consChunk 288 0x80000000030f3f19a94d36fe8000000000117ba5fa797d9d8000000003d3932e27a0ec28 <|
  consChunk 288 0x80000000025a050c4051f91c800000000214efa42d12264d8000000000c58d69dd3af9ba <|
  consChunk 288 0x80000000000fe4505fb38e638000000001f90b1d7fd2ccf380000000003c35d6fc6fbd68 <|
  consChunk 288 0x800000000000000bf2c7f8f980000000000d0a93769b46cf8000000000a321f03981eb43 <|
  0x80000000000bd6325f3c5be680000000000be3e534988a7080000000000000001a6b00d6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3407` pass. -/
theorem node3407_first : firstCheck 3407 node3407 = true := by
  cega

/-- The fields `13` to `24` of the node `3407` pass. -/
theorem node3407_second : fieldsCheck 13 12 3407 node3407 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

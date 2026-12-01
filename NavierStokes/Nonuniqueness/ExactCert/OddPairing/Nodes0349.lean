/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0337
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2792` to `2799` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2792` to `2799`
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

* `node2792` to `node2799`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2792_first`, `_second` to `node2799_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2792`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2792 : ℕ :=
  consChunk 288 0x7ffffffffffffef71cf8d4187ffffffffffffdd8e240a04880000000000000a6734774c1 <|
  consChunk 288 0x7fffffffffffff5cea082cc08000000000000097037b2dc380000000000000faca5ba143 <|
  consChunk 288 0x800000000000005fa2d812797fffffffffffffbd0db7791f80000000000000525b51381f <|
  consChunk 288 0x7fffffffffffffe156db38c48000000000000039af7effeb7fffffffffffffc811a36e5f <|
  consChunk 288 0x800000000000002bd956433f800000000000001ae79760437fffffffffffffe7de9abbd9 <|
  consChunk 288 0x8000000000000004139a9bac7fffffffffffffe6713c57e57ffffffffffffffe8d5f721a <|
  consChunk 288 0x8000000000000006f4373dc27fffffffffffffe461e7d3558000000000000011fd9b76d5 <|
  consChunk 288 0x8000000000000012ff1f0659800000000000000395e28d97800000000000000fdc04f9ad <|
  consChunk 288 0x80000000037202d487fe726b80000000029bc282da3e3ae380000000000000021badf78b <|
  consChunk 288 0x8000000000539345f6ef9d168000000000a9210f1a41e6118000000000edf0235a1d5206 <|
  consChunk 288 0x80000000000994232779b06d80000000001c7f8e84052c91800000000044dd8fef7efa0d <|
  consChunk 288 0x800000000008d9e83d1e780d80000000000bae929c779fb6800000000018a711813cefc1 <|
  consChunk 288 0x8000000000021b5d803cb9cd800000000003ca1d8946dd36800000000001f5bb097eeda8 <|
  consChunk 288 0x800000000002515550eb93748000000000001d281a6f1c1080000000000433f1ffa30930 <|
  consChunk 288 0x800000000001868461cf7f6a8000000000011992cfc3f6238000000000007e0ec5881e7c <|
  consChunk 288 0x8000000000000a0990ac90b180000000000133935f760a038000000000001b1c0316a3b6 <|
  consChunk 288 0x800000000000000bbb4b372f8000000000000d1a40937cba800000000000cc8c5b72ef72 <|
  0x800000000000fc66bdab143d800000000000726905bbf12680000000000000004084ba7f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2792` pass. -/
theorem node2792_first : firstCheck 2792 node2792 = true := by
  cega

/-- The fields `13` to `24` of the node `2792` pass. -/
theorem node2792_second : fieldsCheck 13 12 2792 node2792 = true := by
  cega

/-- The stored value of the node `2793`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2793 : ℕ :=
  consChunk 288 0x7ffffffffffffef40cac75837ffffffffffffdd1a4d1eef980000000000000a84ab0cd91 <|
  consChunk 288 0x7fffffffffffff5ac1a0d98b8000000000000098bc3aba7a80000000000000fe17c7e45a <|
  consChunk 288 0x8000000000000060def79b5f7fffffffffffffbc06ed50a9800000000000005338bab898 <|
  consChunk 288 0x7fffffffffffffe0da36aa56800000000000003a6be555e67fffffffffffffc76ecc66db <|
  consChunk 288 0x800000000000002c78184b65800000000000001b409ff4aa7fffffffffffffe7b0ae6717 <|
  consChunk 288 0x80000000000000040ac9e4197fffffffffffffe6247702f67ffffffffffffffe947efe32 <|
  consChunk 288 0x80000000000000070d28a3057fffffffffffffe3f86db61380000000000000123439b0b7 <|
  consChunk 288 0x800000000000001344fb940a8000000000000003a6f29eb480000000000000100356cc9b <|
  consChunk 288 0x80000000037d3cc1487f8bb68000000002a17000d494953c80000000000000022cb292a9 <|
  consChunk 288 0x800000000054a1e5cf1b2a608000000000ab3b832001d9df8000000000f0ec6455e9889b <|
  consChunk 288 0x800000000009b50d67012b3480000000001cdcd5f9750d3c800000000045b7c6e441d54e <|
  consChunk 288 0x800000000008f5bb05d9c6ea80000000000bd4286269da9c800000000018f4b6593f14a3 <|
  consChunk 288 0x8000000000022215953d6d75800000000003d7b31b5b1a13800000000001fcc3d7998dad <|
  consChunk 288 0x80000000000258d03b0e2f6f8000000000001dd8bab65f1e800000000004414a544f594d <|
  consChunk 288 0x8000000000018b868db951a38000000000011d13fffac105800000000000805827d4a07d <|
  consChunk 288 0x8000000000000a479a81589080000000000137b6366632be8000000000001b83c8df0d57 <|
  consChunk 288 0x800000000000000bf3314ed88000000000000d95e86741ff800000000000cf1c083f37d7 <|
  0x800000000000fd54d85010c2800000000000734941ff4fb8800000000000000040a9fa62

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2793` pass. -/
theorem node2793_first : firstCheck 2793 node2793 = true := by
  cega

/-- The fields `13` to `24` of the node `2793` pass. -/
theorem node2793_second : fieldsCheck 13 12 2793 node2793 = true := by
  cega

/-- The stored value of the node `2794`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2794 : ℕ :=
  consChunk 288 0x7ffffffffffffef0f3d831997ffffffffffffdca4ea0b1f480000000000000aa26a79234 <|
  consChunk 288 0x7fffffffffffff5891280167800000000000009a79e0ff6e80000000000001017126f219 <|
  consChunk 288 0x80000000000000621fb7d3337fffffffffffffbafb98ab3a8000000000000054186bde1a <|
  consChunk 288 0x7fffffffffffffe05afeda21800000000000003b2afe0e557fffffffffffffc6c9ca989b <|
  consChunk 288 0x800000000000002d19781079800000000000001b9ac889517fffffffffffffe7829318df <|
  consChunk 288 0x80000000000000040198ac1e7fffffffffffffe5d6ab6d127ffffffffffffffe9c419985 <|
  consChunk 288 0x80000000000000072637a39d7fffffffffffffe38d17671b80000000000000126b6ba2b0 <|
  consChunk 288 0x80000000000000138bec50b28000000000000003b84306cc80000000000000102b007d20 <|
  consChunk 288 0x800000000388a0c4699c9ec88000000002a72df83f92b58a80000000000000023e543d07 <|
  consChunk 288 0x800000000055b538caeb33d38000000000ad5e4ed24497a18000000000f3f4fbf3f4d6a6 <|
  consChunk 288 0x800000000009d680ac7d05bc80000000001d3bee0e64ec168000000000469591e103d578 <|
  consChunk 288 0x80000000000912139588c01d80000000000bfa8351b09e3680000000001943bf2f426578 <|
  consChunk 288 0x80000000000228e31e2dfdf1800000000003e59d5a42307e80000000000203f52e143d72 <|
  consChunk 288 0x800000000002606ee0b1a7af8000000000001e8d568e4f268000000000044ee0ce5b7be4 <|
  consChunk 288 0x80000000000190a0beee4cf980000000000120a08cd11ac180000000000082b42f13cb57 <|
  consChunk 288 0x8000000000000a86fc234d5e8000000000013bee541adac58000000000001bec1ce1bc59 <|
  consChunk 288 0x800000000000000c2c40f6b18000000000000e15d620f5ab800000000000d1b516536dda <|
  0x800000000000fe447dfd742a800000000000742bef6471e9800000000000000040cf5509

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2794` pass. -/
theorem node2794_first : firstCheck 2794 node2794 = true := by
  cega

/-- The fields `13` to `24` of the node `2794` pass. -/
theorem node2794_second : fieldsCheck 13 12 2794 node2794 = true := by
  cega

/-- The stored value of the node `2795`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2795 : ℕ :=
  consChunk 288 0x7ffffffffffffeedd20de0697ffffffffffffdc2df2d118680000000000000ac0799ca88 <|
  consChunk 288 0x7fffffffffffff5658516b0d800000000000009c3cc827018000000000000104d6d8e1cb <|
  consChunk 288 0x8000000000000063655314957fffffffffffffb9eba640498000000000000054fab38d8e <|
  consChunk 288 0x7fffffffffffffdfd90e84a5800000000000003bece6f7937fffffffffffffc6225a253e <|
  consChunk 288 0x800000000000002dbd84da6a800000000000001bf614a20d7fffffffffffffe75416e299 <|
  consChunk 288 0x8000000000000003f82754b97fffffffffffffe587bb921d7ffffffffffffffea4bac50d <|
  consChunk 288 0x80000000000000073f4d402f7fffffffffffffe31fdee9468000000000000012a334c4e7 <|
  consChunk 288 0x8000000000000013d3ec41578000000000000003c9cabdd08000000000000010531b36e1 <|
  consChunk 288 0x8000000003943087c095289b8000000002acfd1875e83932800000000000000250973e5d <|
  consChunk 288 0x800000000056cda02bc757ec8000000000af89fc0fae60eb8000000000f70ab98aa3e061 <|
  consChunk 288 0x800000000009f88256ade96e80000000001d9d051861868380000000004777397afd8321 <|
  consChunk 288 0x8000000000092f002065ce3380000000000c21bb0193876f800000000019944f7f7c7206 <|
  consChunk 288 0x8000000000022fc644f0a86d800000000003f3e52f1717bc8000000000020b53574603c7 <|
  consChunk 288 0x8000000000026834fa2692498000000000001f45b7ebd2ce8000000000045cbaef44fa2e <|
  consChunk 288 0x80000000000195d496fd25e9800000000001243894ca738580000000000085245f03c172 <|
  consChunk 288 0x8000000000000ac7925e1b01800000000001403d7f8062d18000000000001c5499ba0756 <|
  consChunk 288 0x800000000000000c668123038000000000000e99d6f97538800000000000d45794691ba8 <|
  0x800000000000ff35c73226e180000000000075112e2d0655800000000000000040f4bdb4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2795` pass. -/
theorem node2795_first : firstCheck 2795 node2795 = true := by
  cega

/-- The fields `13` to `24` of the node `2795` pass. -/
theorem node2795_second : fieldsCheck 13 12 2795 node2795 = true := by
  cega

/-- The stored value of the node `2796`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2796 : ℕ :=
  consChunk 288 0x7ffffffffffffeeaa7277d6a7ffffffffffffdbb564989ed80000000000000adedb3eb38 <|
  consChunk 288 0x7fffffffffffff54170f4384800000000000009e050e0484800000000000010848f6f3e1 <|
  consChunk 288 0x8000000000000064afd04c9e7fffffffffffffb8d71a17658000000000000055dfaf9780 <|
  consChunk 288 0x7fffffffffffffdf5456b426800000000000003cb1976de37fffffffffffffc578605afb <|
  consChunk 288 0x800000000000002e642f9b22800000000000001c5289560a7fffffffffffffe7252231ec <|
  consChunk 288 0x8000000000000003ee858fbc7fffffffffffffe537954a417ffffffffffffffeadf2818c <|
  consChunk 288 0x8000000000000007585a9d657fffffffffffffe2b0d41c668000000000000012db9a7cc5 <|
  consChunk 288 0x80000000000000141cef65158000000000000003db8b9f5080000000000000107bb9731f <|
  consChunk 288 0x80000000039fecb47a1ad2da8000000002b2dda894648cd7800000000000000263753e11 <|
  consChunk 288 0x800000000057eb3a9a66c43a8000000000b1beaf10d4f6068000000000fa2de5b97d49d1 <|
  consChunk 288 0x80000000000a1b1146fe434580000000001e00285c2381e18000000000485ccd526e059f <|
  consChunk 288 0x8000000000094c82c15bcc4480000000000c49d597b249c5800000000019e66e5cab2606 <|
  consChunk 288 0x80000000000236bf6803e91a800000000004028c9c979d1080000000000212df5613ccd4 <|
  consChunk 288 0x8000000000027023c5127deb800000000000200203969e788000000000046ad80c85c66f <|
  consChunk 288 0x8000000000019b21229ce02380000000000127dc5932812380000000000087a8b9f022eb <|
  consChunk 288 0x8000000000000b096e538c6f80000000000144a4435fce0b8000000000001cbd302ca66f <|
  consChunk 288 0x800000000000000ca1f8f6bf8000000000000f21b0faf11f800000000000d7030515ac73 <|
  0x8000000000010028c8682a4680000000000075f91b89ebfb8000000000000000411a29be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2796` pass. -/
theorem node2796_first : firstCheck 2796 node2796 = true := by
  cega

/-- The fields `13` to `24` of the node `2796` pass. -/
theorem node2796_second : fieldsCheck 13 12 2796 node2796 = true := by
  cega

/-- The stored value of the node `2797`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2797 : ℕ :=
  consChunk 288 0x7ffffffffffffee7734b6b467ffffffffffffdb3b41e6a5380000000000000afd8dcb101 <|
  consChunk 288 0x7fffffffffffff51cd94c195800000000000009fd2904270800000000000010bc7507945 <|
  consChunk 288 0x8000000000000065ff0094747fffffffffffffb7be0fa8d08000000000000056c7492600 <|
  consChunk 288 0x7fffffffffffffdeccdf98d6800000000000003d78deba507fffffffffffffc4cbee7c43 <|
  consChunk 288 0x800000000000002f0d4a48c7800000000000001cb02d71447fffffffffffffe6f5ba4027 <|
  consChunk 288 0x8000000000000003e4b0b0c47fffffffffffffe4e633753b7ffffffffffffffeb7e4b42e <|
  consChunk 288 0x8000000000000007715a01357fffffffffffffe2401ce08c800000000000001314a422e0 <|
  consChunk 288 0x800000000000001466e321b98000000000000003ed9305858000000000000010a4e5d483 <|
  consChunk 288 0x8000000003abd4e5b4300dfc8000000002b8cf81d21385e6800000000000000276dd2c9a <|
  consChunk 288 0x8000000000590de0d925dfe58000000000b3fc215fe2e3a28000000000fd5e3be674a473 <|
  consChunk 288 0x80000000000a3e25b64ae38d80000000001e65426aecb66e800000000049462154eb3822 <|
  consChunk 288 0x8000000000096a90e2cf6e4280000000000c72c6ec38790280000000001a3a050b2b7227 <|
  consChunk 288 0x8000000000023dcf1d548351800000000004118e746f82428000000000021a96c2e06f4f <|
  consChunk 288 0x8000000000027839e35e328180000000000020c2bd6d6aa78000000000047931145a038f <|
  consChunk 288 0x800000000001a082ca0246008000000000012b8c3f29a97b8000000000008a3fb78699bb <|
  consChunk 288 0x8000000000000b4cd8353e858000000000014921e1370d258000000000001d262c2244a1 <|
  consChunk 288 0x800000000000000cdeafc4da8000000000000fad28ad7d64800000000000d9b66037c4b3 <|
  0x800000000001011d8c25d73c80000000000076e3cb7c714c8000000000000000413f93db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2797` pass. -/
theorem node2797_first : firstCheck 2797 node2797 = true := by
  cega

/-- The fields `13` to `24` of the node `2797` pass. -/
theorem node2797_second : fieldsCheck 13 12 2797 node2797 = true := by
  cega

/-- The stored value of the node `2798`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2798 : ℕ :=
  consChunk 288 0x7ffffffffffffee436dfc74b7ffffffffffffdabf91b8c3780000000000000b1c8c0fd66 <|
  consChunk 288 0x7fffffffffffff4f7c4b147f80000000000000a1a4f6ca89800000000000010f517755f1 <|
  consChunk 288 0x800000000000006752882cc97fffffffffffffb6a0b566b38000000000000057b13d08e2 <|
  consChunk 288 0x7fffffffffffffde42c446cc800000000000003e426aa8247fffffffffffffc41d3aa403 <|
  consChunk 288 0x800000000000002fb88d5dfb800000000000001d0f0946eb7fffffffffffffe6c5fcd21e <|
  consChunk 288 0x8000000000000003da9648067fffffffffffffe4939c09157ffffffffffffffec2833dc3 <|
  consChunk 288 0x80000000000000078a4d911b7fffffffffffffe1cdf0f1e180000000000000134e5ab69b <|
  consChunk 288 0x8000000000000014b1afd2d68000000000000003fff7f53d8000000000000010cea40b65 <|
  consChunk 288 0x8000000003b7e7d5b1a2cfc78000000002bed22228ee7bee80000000000000028ab54fbd <|
  consChunk 288 0x80000000005a3531c272deee8000000000b641b3eb3e6ee38000000001009b02b80b0fc9 <|
  consChunk 288 0x80000000000a61b269e4596980000000001ecc21131c689080000000004a32d7e660aca9 <|
  consChunk 288 0x800000000009891561ce730480000000000c9c73ab1a732880000000001a8ee40d2c4311 <|
  consChunk 288 0x80000000000244f629cf4ef780000000000420df9abe6c1180000000000222746624a71a <|
  consChunk 288 0x8000000000028073cd44b8358000000000002188b8198fc980000000000487b9abb51105 <|
  consChunk 288 0x800000000001a5f3cd1c52438000000000012f48c9a406f48000000000008ce68ebb0568 <|
  consChunk 288 0x8000000000000b924609de108000000000014db48c4c30448000000000001d902580d331 <|
  consChunk 288 0x800000000000000d1cad11c0800000000000103c05e65fa3800000000000dc70301eae96 <|
  0x800000000001021414976cf380000000000077d14a1ec40280000000000000004164fb4b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2798` pass. -/
theorem node2798_first : firstCheck 2798 node2798 = true := by
  cega

/-- The fields `13` to `24` of the node `2798` pass. -/
theorem node2798_second : fieldsCheck 13 12 2798 node2798 = true := by
  cega

/-- The stored value of the node `2799`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2799 : ℕ :=
  consChunk 288 0x7ffffffffffffee0f26f78027ffffffffffffda425daf93480000000000000b3bced1ac0 <|
  consChunk 288 0x7fffffffffffff4d23bac10e80000000000000a37bca38618000000000000112e6d9b2fa <|
  consChunk 288 0x8000000000000068a9f11c897fffffffffffffb57f44744d80000000000000589d2e170f <|
  consChunk 288 0x7fffffffffffffddb62a32b5800000000000003f0dd517287fffffffffffffc36c9049eb <|
  consChunk 288 0x800000000000003065a287d1800000000000001d6f263a967fffffffffffffe6961641fb <|
  consChunk 288 0x8000000000000003d01a69f27fffffffffffffe43fdb78ad7ffffffffffffffecdba592f <|
  consChunk 288 0x8000000000000007a33c201b7fffffffffffffe15a923256800000000000001388c847b5 <|
  consChunk 288 0x8000000000000014fd3b3e47800000000000000412d738778000000000000010f8f37eb6 <|
  consChunk 288 0x8000000003c423bcaea3958e8000000002c4e4d3878fb8d480000000000000029edf1974 <|
  consChunk 288 0x80000000005b60ab23cf39c68000000000b88e9494518afd800000000103e33e8f173901 <|
  consChunk 288 0x80000000000a85a70f30e97a80000000001f3481b132116180000000004b2276e9717765 <|
  consChunk 288 0x800000000009a7f5005bd25380000000000cc6b7d16d5aa980000000001ae4cd9ee538de <|
  consChunk 288 0x8000000000024c356f34b0b38000000000043071986c898e8000000000022a7172339b23 <|
  consChunk 288 0x80000000000288ccbf0603368000000000002254f3d8eafd80000000000496626f2be38c <|
  consChunk 288 0x800000000001ab6d34e4c22f80000000000133128d564f118000000000008f99c54b6131 <|
  consChunk 288 0x8000000000000bda489c83b08000000000015259e0f3158e8000000000001dfbe041f04c <|
  consChunk 288 0x800000000000000d5bf894c880000000000010ce17781136800000000000df2ec529c914 <|
  0x800000000001030c61e7360d80000000000078c1a1b9b7d48000000000000000418a6068

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2799` pass. -/
theorem node2799_first : firstCheck 2799 node2799 = true := by
  cega

/-- The fields `13` to `24` of the node `2799` pass. -/
theorem node2799_second : fieldsCheck 13 12 2799 node2799 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0824
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6688` to `6695` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6688` to `6695`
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

* `node6688` to `node6695`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6688_first`, `_second` to `node6695_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6688`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6688 : ℕ :=
  consChunk 288 0x7fffffffffffffc3ab2289b17fffffffffffff8bafb853ac8000000000000018a131be0e <|
  consChunk 288 0x7fffffffffffffde31cc76bd8000000000000022bd28b1cc80000000000000346bbf6b92 <|
  consChunk 288 0x800000000000001434a9e9257ffffffffffffff455615e5c8000000000000014106f23a1 <|
  consChunk 288 0x7ffffffffffffffaa0be942a800000000000000c330aa5de7ffffffffffffff312b1879f <|
  consChunk 288 0x80000000000000087c614de38000000000000005be18cd0e7ffffffffffffff936df1eb0 <|
  consChunk 288 0x8000000000000001f2b231db7ffffffffffffffa2f7ad0ce7fffffffffffffff278ce41e <|
  consChunk 288 0x800000000000000149b360417ffffffffffffffaf00a46c180000000000000041e3b5f0b <|
  consChunk 288 0x8000000000000003aa69159480000000000000009bbd841a800000000000000404dca134 <|
  consChunk 288 0x8000000000cd18307f891d678000000000106615e88f77237ffffffffffffffffe6ee94a <|
  consChunk 288 0x80000000001294b0f0cb32a4800000000026fbbb259e221c8000000000349c7188a80fa2 <|
  consChunk 288 0x800000000001c9c023b5b7e1800000000006728e3a652ef780000000000fc55f56b05b0f <|
  consChunk 288 0x800000000002081b48ce60388000000000029da9e372b17b800000000005b049ade9594e <|
  consChunk 288 0x8000000000007b5f6de79252800000000000cdd998dfe7f580000000000065318dbc3dd9 <|
  consChunk 288 0x8000000000008600b3015d76800000000000039d28991007800000000000efd8021e377b <|
  consChunk 288 0x80000000000053b24eeec9f1800000000000418cf18a1c18800000000000154486f100f4 <|
  consChunk 288 0x8000000000000180f9ea5a64800000000000437231bf34ff800000000000051c96d58199 <|
  consChunk 288 0x800000000000000195054fc980000000000000492e307c238000000000002dd53dd28a89 <|
  0x800000000000b19636ad1938800000000000385603b61e8380000000000000002e31280f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6688` pass. -/
theorem node6688_first : firstCheck 6688 node6688 = true := by
  cega

/-- The fields `13` to `24` of the node `6688` pass. -/
theorem node6688_second : fieldsCheck 13 12 6688 node6688 = true := by
  cega

/-- The stored value of the node `6689`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6689 : ℕ :=
  consChunk 288 0x7fffffffffffffc2e5a511087fffffffffffff8a26419e3d8000000000000018f76f1ad3 <|
  consChunk 288 0x7fffffffffffffddbfc1ddd780000000000000232e63623a80000000000000351c6b6492 <|
  consChunk 288 0x8000000000000014783c6e9b7ffffffffffffff42ba0d9488000000000000014507e366a <|
  consChunk 288 0x7ffffffffffffffa8de01333800000000000000c5bd2923d7ffffffffffffff2e8ebc1b2 <|
  consChunk 288 0x80000000000000089986ce348000000000000005d15fc4b07ffffffffffffff922283e14 <|
  consChunk 288 0x8000000000000001f7e689137ffffffffffffffa1c8420507fffffffffffffff2503e7c1 <|
  consChunk 288 0x80000000000000014e77e31e7ffffffffffffffade603e9280000000000000042bc1cb91 <|
  consChunk 288 0x8000000000000003b70f34aa80000000000000009dfb841580000000000000041199167d <|
  consChunk 288 0x8000000000cfb24dbdfe83bd800000000010a142a533d76f7ffffffffffffffffea81bc5 <|
  consChunk 288 0x800000000012cfe521bc121880000000002779020ed446d280000000003544858989a3d2 <|
  consChunk 288 0x800000000001cfc74116ee8080000000000686e7dc07410480000000000ff7de21d04d37 <|
  consChunk 288 0x8000000000020e89502b1a0c800000000002a5e21fbd4b4b800000000005c258c0647728 <|
  consChunk 288 0x8000000000007cef8832ab0d800000000000d05fb5bcc188800000000000667b5ab1d4b7 <|
  consChunk 288 0x80000000000087a95426869780000000000003ab72347533800000000000f2d7a1608954 <|
  consChunk 288 0x80000000000054c0b927db9880000000000042605904950b80000000000015884c8351da <|
  consChunk 288 0x8000000000000186c2b0465f80000000000044485ec22004800000000000052f514cd5cf <|
  consChunk 288 0x80000000000000019b574c2f800000000000004b5a0dddf48000000000002e69efdfd348 <|
  0x800000000000b22baacdc0f080000000000038b587cc8d5c80000000000000002e410cbb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6689` pass. -/
theorem node6689_first : firstCheck 6689 node6689 = true := by
  cega

/-- The fields `13` to `24` of the node `6689` pass. -/
theorem node6689_second : fieldsCheck 13 12 6689 node6689 = true := by
  cega

/-- The stored value of the node `6690`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6690 : ℕ :=
  consChunk 288 0x7fffffffffffffc21d2437237fffffffffffff88970ede0380000000000000194f59b8ea <|
  consChunk 288 0x7fffffffffffffdd4bc3e46f8000000000000023a17d23788000000000000035cfead3d5 <|
  consChunk 288 0x8000000000000014bd10846c7ffffffffffffff40123295a800000000000001491b76c36 <|
  consChunk 288 0x7ffffffffffffffa7a91b548800000000000000c856759cc7ffffffffffffff2be4dffa5 <|
  consChunk 288 0x8000000000000008b7447cf78000000000000005e4e3e2627ffffffffffffff90cfca434 <|
  consChunk 288 0x8000000000000001fd4b45227ffffffffffffffa0935e3aa7fffffffffffffff228c6cc1 <|
  consChunk 288 0x8000000000000001533978937ffffffffffffffacc543fc2800000000000000439712671 <|
  consChunk 288 0x8000000000000003c3ea68728000000000000000a02d218380000000000000041e8e19bf <|
  consChunk 288 0x8000000000d256adb60400f9800000000010ddcd126547c77ffffffffffffffffef54c30 <|
  consChunk 288 0x8000000000130c521c806672800000000027f898ea434553800000000035efa6bcc7f0e9 <|
  consChunk 288 0x800000000001d5ede6137dcc8000000000069bc06cf9a3ee8000000000102b6a57159377 <|
  consChunk 288 0x8000000000021523238cec54800000000002ae555d1fdc2a800000000005d4d7de827d3d <|
  consChunk 288 0x8000000000007e84227a55fc800000000000d2faba40e25180000000000067cfc4cad0d1 <|
  consChunk 288 0x800000000000895bf11a427b80000000000003b9511b986a800000000000f5ec68d92964 <|
  consChunk 288 0x80000000000055d738d61f808000000000004336154cda0e80000000000015cfa508941e <|
  consChunk 288 0x800000000000018c4016667480000000000045237e40b42d8000000000000541a5580aaa <|
  consChunk 288 0x8000000000000001a1c3f144800000000000004d87a335e58000000000002f0163a0476c <|
  0x800000000000b2c199e533608000000000003915b03b4d3f80000000000000002e510fc7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6690` pass. -/
theorem node6690_first : firstCheck 6690 node6690 = true := by
  cega

/-- The fields `13` to `24` of the node `6690` pass. -/
theorem node6690_second : fieldsCheck 13 12 6690 node6690 = true := by
  cega

/-- The stored value of the node `6691`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6691 : ℕ :=
  consChunk 288 0x7fffffffffffffc1517df3257fffffffffffff8701f2caa28000000000000019a90db449 <|
  consChunk 288 0x7fffffffffffffdcd5b8083a80000000000000241690bbc68000000000000036865def1f <|
  consChunk 288 0x8000000000000015033b10717ffffffffffffff3d5df54eb8000000000000014d4300db6 <|
  consChunk 288 0x7ffffffffffffffa66ca972a800000000000000cafd7be5f7ffffffffffffff292c6e5e2 <|
  consChunk 288 0x8000000000000008d5a532b18000000000000005f8a563617ffffffffffffff8f750ca37 <|
  consChunk 288 0x800000000000000202e784b67ffffffffffffff9f58a4ad57fffffffffffffff202ac401 <|
  consChunk 288 0x800000000000000157f47fe07ffffffffffffffab9def931800000000000000447496dfd <|
  consChunk 288 0x8000000000000003d0fcc51d8000000000000000a24e9f7f80000000000000042bbf8afa <|
  consChunk 288 0x8000000000d505d3595f22f48000000000111bc9ee1ceb817fffffffffffffffff59d6b4 <|
  consChunk 288 0x8000000000134a13dbd858248000000000287aac7459289e8000000000369e0f286c4e70 <|
  consChunk 288 0x800000000001dc3680644efe800000000006b1258f2e1ef7800000000010601c0c4b055d <|
  consChunk 288 0x8000000000021bedbfc72173800000000002b70a9de956b7800000000005e7d2d64dcd44 <|
  consChunk 288 0x800000000000801d38332a66800000000000d5ad5a93914d800000000000693014d52acb <|
  consChunk 288 0x8000000000008b199280caed80000000000003c6a4819d73800000000000f918c307eeb9 <|
  consChunk 288 0x80000000000056f6c1d18b0e800000000000440e22ce7e96800000000000161b1d2509d4 <|
  consChunk 288 0x80000000000001915eced8d8800000000000460411b83fea800000000000055372edff74 <|
  consChunk 288 0x8000000000000001a84bb931800000000000004fb3df1cfe8000000000002f9bcb580c8e <|
  0x800000000000b3580fc2966a80000000000039768431407580000000000000002e612cba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6691` pass. -/
theorem node6691_first : firstCheck 6691 node6691 = true := by
  cega

/-- The fields `13` to `24` of the node `6691` pass. -/
theorem node6691_second : fieldsCheck 13 12 6691 node6691 = true := by
  cega

/-- The stored value of the node `6692`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6692 : ℕ :=
  consChunk 288 0x7fffffffffffffc082b4c4727fffffffffffff8566e5960c800000000000001a04846170 <|
  consChunk 288 0x7fffffffffffffdc5da0eb4280000000000000248d9a54ef80000000000000373fc3c49b <|
  consChunk 288 0x80000000000000154ab8a5d47ffffffffffffff3a9d560a1800000000000001517e39ccb <|
  consChunk 288 0x7ffffffffffffffa528c8fe8800000000000000cdb211cb67ffffffffffffff2665a67ed <|
  consChunk 288 0x8000000000000008f4a71bd680000000000000060ca524437ffffffffffffff8e127eabb <|
  consChunk 288 0x800000000000000208b8dce27ffffffffffffff9e18263f87fffffffffffffff1ddd7d04 <|
  consChunk 288 0x80000000000000015caa71127ffffffffffffffaa701c2598000000000000004554b22eb <|
  consChunk 288 0x8000000000000003de4629428000000000000000a46169848000000000000004392ca439 <|
  consChunk 288 0x8000000000d7bfbfa662415f8000000000115b2cd1c7d3947fffffffffffffffffd4d687 <|
  consChunk 288 0x8000000000138925dca7aa99800000000028ff36fd81c69b8000000000374fb74349755b <|
  consChunk 288 0x800000000001e2a0ae1910a9800000000006c714bf4d12fe80000000001095ef34bda3d9 <|
  consChunk 288 0x80000000000222e820f82139800000000002c0006b7cd7b0800000000005fb475c421e6b <|
  consChunk 288 0x80000000000081baddece639800000000000d877077ed1468000000000006a9bfcb68f69 <|
  consChunk 288 0x8000000000008ce2080919dc80000000000003d3760b83c8800000000000fc5c2b554d20 <|
  consChunk 288 0x800000000000581f1c0502d180000000000044e88ce33412800000000000166a974bc351 <|
  consChunk 288 0x8000000000000196247ec39280000000000046ea03cce1838000000000000564c4b77ba4 <|
  consChunk 288 0x8000000000000001aeef208a8000000000000051dfe579ea80000000000030391eae59b4 <|
  0x800000000000b3ef0c1187f880000000000039d803c51db380000000000000002e7164e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6692` pass. -/
theorem node6692_first : firstCheck 6692 node6692 = true := by
  cega

/-- The fields `13` to `24` of the node `6692` pass. -/
theorem node6692_second : fieldsCheck 13 12 6692 node6692 = true := by
  cega

/-- The stored value of the node `6693`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6693 : ℕ :=
  consChunk 288 0x7fffffffffffffbfb0edf66a7fffffffffffff83c6033d32800000000000001a61961afe <|
  consChunk 288 0x7fffffffffffffdbe39cfe2a80000000000000250678de798000000000000037fbfbbfb2 <|
  consChunk 288 0x8000000000000015936e9bc17ffffffffffffff37d0de71c80000000000000155cb4f62d <|
  consChunk 288 0x7ffffffffffffffa3de3b01f800000000000000d07302b227ffffffffffffff23920d94f <|
  consChunk 288 0x8000000000000009143c4727800000000000000620e4a19c7ffffffffffffff8ca9360c4 <|
  consChunk 288 0x80000000000000020eb3bfb57ffffffffffffff9cd25cdb07fffffffffffffff1b9da471 <|
  consChunk 288 0x80000000000000016161a9a67ffffffffffffffa93c6372f800000000000000463774b2e <|
  consChunk 288 0x8000000000000003ebc461bb8000000000000000a66bdc4f800000000000000446d02c22 <|
  consChunk 288 0x8000000000da83f5b17a5b268000000000119bcb34d12b5e800000000000000000614ff5 <|
  consChunk 288 0x800000000013c96437363eeb80000000002986021d5c02f580000000003804583ab1af6f <|
  consChunk 288 0x800000000001e9295a0179d9800000000006dd7bdb7588c5800000000010ccc49a3a51ec <|
  consChunk 288 0x8000000000022a0b75fc3f42800000000002c92d1f42d06f8000000000060f258646747d <|
  consChunk 288 0x800000000000835d409c2462800000000000db54093ce7248000000000006c11a6e26da4 <|
  consChunk 288 0x8000000000008eb3f2ed940780000000000003dff8635934800000000000ffb348769fb6 <|
  consChunk 288 0x800000000000594eee88489080000000000045c56d688e9580000000000016bd50cc1adb <|
  consChunk 288 0x800000000000019aaecfd93f80000000000047d4ad348a268000000000000575ce5cc6c7 <|
  consChunk 288 0x8000000000000001b5aea664800000000000005410ed18af80000000000030d91d458eaa <|
  0x800000000000b4867ecd2e598000000000003a3a24a3c80080000000000000002e81c1eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6693` pass. -/
theorem node6693_first : firstCheck 6693 node6693 = true := by
  cega

/-- The fields `13` to `24` of the node `6693` pass. -/
theorem node6693_second : fieldsCheck 13 12 6693 node6693 = true := by
  cega

/-- The stored value of the node `6694`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6694 : ℕ :=
  consChunk 288 0x7fffffffffffffbedc683f077fffffffffffff821f81f2f8800000000000001ac0034c2e <|
  consChunk 288 0x7fffffffffffffdb67df0e32800000000000002580f5da078000000000000038bace231d <|
  consChunk 288 0x8000000000000015dd313dd57ffffffffffffff34f97ccbe8000000000000015a274da94 <|
  consChunk 288 0x7ffffffffffffffa28e38281800000000000000d33e55f8c7ffffffffffffff20b4186a6 <|
  consChunk 288 0x8000000000000009344ddd1380000000000000063565d6557ffffffffffffff8b3aeee5e <|
  consChunk 288 0x800000000000000214c5e2f57ffffffffffffff9b880f8b17fffffffffffffff196037cb <|
  consChunk 288 0x8000000000000001662426e97ffffffffffffffa803c0337800000000000000471cf5820 <|
  consChunk 288 0x8000000000000003f973c2638000000000000000a877f9ae800000000000000454a1a23e <|
  consChunk 288 0x8000000000dd519a44330ea6800000000011dd6603e5a03e800000000000000000f73fff <|
  consChunk 288 0x8000000000140a938f75d11280000000002a0eb30869a976800000000038bb7c0987773d <|
  consChunk 288 0x800000000001efcb6ed874f3800000000006f43d0eeb8e838000000000110468c0f83140 <|
  consChunk 288 0x800000000002314c962b9051800000000002d280f1fd981680000000000623533c637071 <|
  consChunk 288 0x80000000000085049f91fb7d800000000000de3e4928a0aa8000000000006d8e1a5e2265 <|
  consChunk 288 0x800000000000908d122f342a80000000000003ec7c7c1af08000000000010318a3f46118 <|
  consChunk 288 0x8000000000005a84093c9a0c80000000000046a4e9272fae80000000000017120a22448c <|
  consChunk 288 0x800000000000019f2cfd509f80000000000048c2f956b0968000000000000586e197e1c8 <|
  consChunk 288 0x8000000000000001bc8acc6480000000000000564f0ccdb0800000000000317b5d890a97 <|
  0x800000000000b51e65b4a6d48000000000003a9ce6af397e80000000000000002e92452b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6694` pass. -/
theorem node6694_first : firstCheck 6694 node6694 = true := by
  cega

/-- The fields `13` to `24` of the node `6694` pass. -/
theorem node6694_second : fieldsCheck 13 12 6694 node6694 = true := by
  cega

/-- The stored value of the node `6695`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6695 : ℕ :=
  consChunk 288 0x7fffffffffffffbe056caba87fffffffffffff8073a2a2aa800000000000001b1f82d644 <|
  consChunk 288 0x7fffffffffffffdaeaa242e88000000000000025fcd1f2fd80000000000000397bf9b557 <|
  consChunk 288 0x800000000000001627cdcd467ffffffffffffff3218489d98000000000000015e8ec83c7 <|
  consChunk 288 0x7ffffffffffffffa13a29fe3800000000000000d611c13147ffffffffffffff1dce9f64b <|
  consChunk 288 0x800000000000000954c1552b80000000000000064a2afe917ffffffffffffff89c9ab0f4 <|
  consChunk 288 0x80000000000000021ada27567ffffffffffffff9a3a2558f7fffffffffffffff17188131 <|
  consChunk 288 0x80000000000000016afd71957ffffffffffffffa6c75512f80000000000000048054f53b <|
  consChunk 288 0x8000000000000004075013ea8000000000000000aa914c3880000000000000046297269d <|
  consChunk 288 0x8000000000e027a885fc452a8000000000121fb7c9f96e118000000000000000018d591c <|
  consChunk 288 0x8000000000144c6e3a6033c380000000002a98defc90edd580000000003974980c4b538a <|
  consChunk 288 0x800000000001f680fc7302838000000000070b35565d596d8000000000113c9f4ca37a73 <|
  consChunk 288 0x800000000002389e6e22ae0a800000000002dbe96751530e80000000000637b1ec56dd01 <|
  consChunk 288 0x80000000000086b142539b58800000000000e12ea23313578000000000006f0ddf700fa9 <|
  consChunk 288 0x800000000000926ac0e8441380000000000003f9601d0b928000000000010685d9f200ee <|
  consChunk 288 0x8000000000005bbbde302944800000000000478729b6af7e80000000000017674b074a1e <|
  consChunk 288 0x80000000000001a3d57d6bf280000000000049b3a308000b80000000000005985c9bb690 <|
  consChunk 288 0x8000000000000001c38416ce8000000000000058a36a6cb9800000000000321f6484ab57 <|
  0x800000000000b5b6c063ff2d8000000000003b0049dc18ee80000000000000002ea2efe0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6695` pass. -/
theorem node6695_first : firstCheck 6695 node6695 = true := by
  cega

/-- The fields `13` to `24` of the node `6695` pass. -/
theorem node6695_second : fieldsCheck 13 12 6695 node6695 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0595
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4856` to `4863` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4856` to `4863`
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

* `node4856` to `node4863`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4856_first`, `_second` to `node4863_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4856`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4856 : ℕ :=
  consChunk 288 0x7ffffffffffe5cff234815787ffffffffffcacb64b2d1f6d8000000000028ba3d208742e <|
  consChunk 288 0x7fffffffffff57f120ef28398000000000012be5b3290abd8000000000011ea3f81e9d2e <|
  consChunk 288 0x80000000000077c75251cb197fffffffffffc7e072bf4f51800000000000b117172984d3 <|
  consChunk 288 0x7fffffffffffe8584866e5ca8000000000005cb180c0a52a7fffffffffffa88725074f68 <|
  consChunk 288 0x80000000000037e58de626018000000000002492e4b143e67fffffffffffd5b38f9a44d0 <|
  consChunk 288 0x8000000000000c78fcb47d127fffffffffffd03c22c9a8b87ffffffffffffd8b437b9eb3 <|
  consChunk 288 0x8000000000000630a178d9277fffffffffffe914ae88b32480000000000017ce4b80ba9b <|
  consChunk 288 0x8000000000000df6cfeb0b7580000000000000b21d68eaf280000000000026c54932e98a <|
  consChunk 288 0x80000010b13624ba8ea46b8880000008308811d1ae00fa9c7ffffffffffff89788dfd4a3 <|
  consChunk 288 0x80000002439745f67e58f91e80000002b715275e7a49e4c7800000069f3e5bbbc754a611 <|
  consChunk 288 0x800000001f43fc74950633ab80000000b5e43b718721300f800000014a9f511352904907 <|
  consChunk 288 0x8000000028c5b0ceb9878b5c8000000046af714eee47f84d8000000083a9366ac2b08f6a <|
  consChunk 288 0x800000000cdb1300151502e48000000018ae89beb694e50d800000000e054d9ae02d0ba7 <|
  consChunk 288 0x80000000111efbb39307e88c80000000001b03891d5acfcf800000000f120c40c61e28e9 <|
  consChunk 288 0x8000000005a03145183d6a798000000006ea6cb652770bfb800000000296d2b03d2daf8c <|
  consChunk 288 0x800000000039bf24d3881976800000000764b51310b28b138000000000486d2d90150b09 <|
  consChunk 288 0x8000000000000caf8ff634e0800000000029a0a4d48fcce780000000052d6252aa750e69 <|
  0x80000000002628f1edd12a65800000000025081b3a8a7f088000000000000002e80bb388

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4856` pass. -/
theorem node4856_first : firstCheck 4856 node4856 = true := by
  cega

/-- The fields `13` to `24` of the node `4856` pass. -/
theorem node4856_second : fieldsCheck 13 12 4856 node4856 = true := by
  cega

/-- The stored value of the node `4857`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4857 : ℕ :=
  consChunk 288 0x7ffffffffffe556aeb09fa7d7ffffffffffca263713a0a8080000000000292a56379f352 <|
  consChunk 288 0x7fffffffffff54bea2d3286f8000000000012ffe4697ea1e80000000000123824f65a76f <|
  consChunk 288 0x80000000000079693bd77de07fffffffffffc74dd56a071c800000000000b3e6d6a35d50 <|
  consChunk 288 0x7fffffffffffe83c77d05bcf8000000000005dad5834873a7fffffffffffa68b44824c5c <|
  consChunk 288 0x80000000000038f98e2743568000000000002522d9844e9f7fffffffffffd4abed92e7b0 <|
  consChunk 288 0x8000000000000c5dbeef75127fffffffffffcfccab4ed31e7ffffffffffffd6e258149ef <|
  consChunk 288 0x8000000000000614bde4b9977fffffffffffe84572d4ecc1800000000000184aaa42d25a <|
  consChunk 288 0x8000000000000e4546a7d3b680000000000001095b68c21a8000000000002721061f34c3 <|
  consChunk 288 0x8000001105e4fe9ba7f30ca080000008431c356779100b5e7ffffffffffff8845358e255 <|
  consChunk 288 0x80000002513cb2c7a765b77980000002ca1e898d0efc71ed80000006d143773f0f176dba <|
  consChunk 288 0x800000002047cff42552c04080000000b9f8b5f290adc7658000000154ab5f34b2d4cc86 <|
  consChunk 288 0x80000000297292540c8612ee8000000048b013590d85d67580000000875784e92367b541 <|
  consChunk 288 0x800000000d3c4d9473d3d987800000001960315c6520aad0800000000e9bf6e524c704c1 <|
  consChunk 288 0x8000000011918d0a94c8a30480000000001ad8b697ea6ef3800000000f669b70c3705eed <|
  consChunk 288 0x8000000005c4afe094bfb63f80000000071ceec2309e3cf18000000002acdf5146ce753d <|
  consChunk 288 0x80000000003ad07402b20c8780000000078b5e5e12960b6e800000000047c76f2bf94810 <|
  consChunk 288 0x8000000000000cff98fc3ac5800000000028f5ebf1660ec3800000000553d559f762894d <|
  0x8000000000262c43bc5c2d6d800000000025021ff3b899f68000000000000002ec73ce71

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4857` pass. -/
theorem node4857_first : firstCheck 4857 node4857 = true := by
  cega

/-- The fields `13` to `24` of the node `4857` pass. -/
theorem node4857_second : fieldsCheck 13 12 4857 node4857 = true := by
  cega

/-- The stored value of the node `4858`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4858 : ℕ :=
  consChunk 288 0x7ffffffffffe4d35302730167ffffffffffc972a674c5cc58000000000029a211f704461 <|
  consChunk 288 0x7fffffffffff514377296cef800000000001346fdc0c0c3180000000000128c4186f89dc <|
  consChunk 288 0x8000000000007b391be7a3907fffffffffffc6a392a6f079800000000000b6e4789e0281 <|
  consChunk 288 0x7fffffffffffe810d13edb978000000000005ebc235b6f357fffffffffffa46f1d481d6c <|
  consChunk 288 0x8000000000003a17b12ce7dc80000000000025c067f15eca7fffffffffffd38c632c60de <|
  consChunk 288 0x8000000000000c4ac0e306d27fffffffffffcf4e1966650a7ffffffffffffd4d77c27145 <|
  consChunk 288 0x80000000000005fcc31b8d297fffffffffffe769fa5168cb80000000000018d026086088 <|
  consChunk 288 0x8000000000000ea08b73405d800000000000016488a16a138000000000002782658fef4e <|
  consChunk 288 0x8000001164b0208a20dcc6408000000858f7ca7639de5df07ffffffffffff8751da715bd <|
  consChunk 288 0x80000002604c3bbed80f79c580000002decae2fefb136923800000070758333dcd5815d5 <|
  consChunk 288 0x80000000216560373f99242680000000be7225e7f233f317800000015f800c16438e951f <|
  consChunk 288 0x800000002a37278a66224e07800000004ad76aacae662188800000008b5c7d8d3b295965 <|
  consChunk 288 0x800000000da5c329ec863db4800000001a1e665d2c9b11da800000000f3de40d96a263f2 <|
  consChunk 288 0x80000000121098f88d40152a80000000001ab39e275f97fd800000000fc2824eac3f9427 <|
  consChunk 288 0x8000000005ebb1957c269d1280000000075311ccc88b2efe8000000002c500a8cbdae9ea <|
  consChunk 288 0x80000000003bfdde436ef8268000000007b6fce28aeb6d7a8000000000475d505bfc59ee <|
  consChunk 288 0x8000000000000d51ea1a9c54800000000028397e42797a1a80000000057c41e8e2f9297b <|
  0x8000000000262c3ae00a1a3d800000000024f89bbdb3c6b08000000000000002f0a1beab

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4858` pass. -/
theorem node4858_first : firstCheck 4858 node4858 = true := by
  cega

/-- The fields `13` to `24` of the node `4858` pass. -/
theorem node4858_second : fieldsCheck 13 12 4858 node4858 = true := by
  cega

/-- The stored value of the node `4859`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4859 : ℕ :=
  consChunk 288 0x7ffffffffffe444f8b9d89a97ffffffffffc8af25568439e800000000002a226d97e67b0 <|
  consChunk 288 0x7fffffffffff4d796dc0dd518000000000013943816640c38000000000012e729eebc695 <|
  consChunk 288 0x8000000000007d3b2d49f3a17fffffffffffc5df489db983800000000000ba14d536d3c1 <|
  consChunk 288 0x7fffffffffffe7d3de46c24d8000000000005fe07b95d4767fffffffffffa230024b3d29 <|
  consChunk 288 0x8000000000003b413fb12239800000000000266cd97572517fffffffffffd253775785f7 <|
  consChunk 288 0x8000000000000c40ccc9f6ff7fffffffffffcebea80ac2617ffffffffffffd2932e85d0e <|
  consChunk 288 0x80000000000005e90b8d30da7fffffffffffe681d028cd18800000000000195f88b8d314 <|
  consChunk 288 0x8000000000000f093c86939980000000000001c37fb4967080000000000027eaa7f7b333 <|
  consChunk 288 0x80000011ce5169dc1174a3dc80000008726daa077a18331a7ffffffffffff869d5461637 <|
  consChunk 288 0x8000000270dd3386c822323180000002f531f72aaffb50048000000741b2305ed5281aba <|
  consChunk 288 0x80000000229e0b3df7a2907680000000c357c026319bbaff800000016b26f3b663697a94 <|
  consChunk 288 0x800000002b15777f09a55b6e800000004d27a2d7ac882fb8800000008fbc82c8f9282d83 <|
  consChunk 288 0x800000000e17df3bc019c3d9800000001ae9a326a446c2d2800000000feb61b94c01b5b0 <|
  consChunk 288 0x80000000129cdbfbcfaade9580000000001a94ab8d788f7280000000102671edd060535d <|
  consChunk 288 0x80000000061556fb3d32ef1180000000078d0054a601982e8000000002df39f586cc2dbc <|
  consChunk 288 0x80000000003d4948ca5d2bb28000000007e80e54d378e5928000000000472f3674600c39 <|
  consChunk 288 0x8000000000000da69dd4d8158000000000276dfb833ce5288000000005a6a6cdd0b70b19 <|
  0x80000000002628b893d367d3800000000024eb702fe1b0ae8000000000000002f583df64

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4859` pass. -/
theorem node4859_first : firstCheck 4859 node4859 = true := by
  cega

/-- The fields `13` to `24` of the node `4859` pass. -/
theorem node4859_second : fieldsCheck 13 12 4859 node4859 = true := by
  cega

/-- The stored value of the node `4860`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4860 : ℕ :=
  consChunk 288 0x7ffffffffffe3aab1be388897ffffffffffc7da165a8971b800000000002aac72f9424c2 <|
  consChunk 288 0x7fffffffffff495a233d5d708000000000013e829df321788000000000013497841e3b04 <|
  consChunk 288 0x8000000000007f73cd90c2ed7fffffffffffc4fe830aa561800000000000bd7cfc216558 <|
  consChunk 288 0x7fffffffffffe78422b43fcc800000000000611d196031ff7fffffffffff9fcb28e28ca8 <|
  consChunk 288 0x8000000000003c779a32758080000000000027298143931c7fffffffffffd0ffa70dd4b0 <|
  consChunk 288 0x8000000000000c40acf65e997fffffffffffce1c83f5b3067ffffffffffffd0152039a83 <|
  consChunk 288 0x80000000000005d9ef1c644d7fffffffffffe58c7906a2fb80000000000019f9a27afeb2 <|
  consChunk 288 0x8000000000000f7ff4a158d180000000000002261aa34370800000000000285b1efaeb68 <|
  consChunk 288 0x8000001243858f2153778194800000088fd369603a4c2a047ffffffffffff86261d2d46f <|
  consChunk 288 0x8000000283071fbf430df325800000030d6b9387bfe591ac800000078086d87fa0f36420 <|
  consChunk 288 0x8000000023f32a4980ed831a80000000c8b0d8bcc28f0a5a8000000177a9998d7b0594bc <|
  consChunk 288 0x800000002c0f91cc4dc70e2a800000004fa2ec722922a15a80000000947beb4b0a15e6a5 <|
  consChunk 288 0x800000000e930c4a26a13ef0800000001bc260b6dbd76c5d8000000010a4b44785f4ae8c <|
  consChunk 288 0x8000000013370fa0d5e077b780000000001a7c5cd07544918000000010932398c9e5041c <|
  consChunk 288 0x800000000641c224542ec7a68000000007cae45709956c598000000002fb8bdafb156268 <|
  consChunk 288 0x80000000003eb488c140cdee80000000081f124d7214f5d68000000000473d4d7ddc6d2a <|
  consChunk 288 0x8000000000000dfdd006d5278000000000269660415154508000000005d302223676d5fb <|
  0x800000000026219e60963b69800000000024da7f1e0835628000000000000003065dd0bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4860` pass. -/
theorem node4860_first : firstCheck 4860 node4860 = true := by
  cega

/-- The fields `13` to `24` of the node `4860` pass. -/
theorem node4860_second : fieldsCheck 13 12 4860 node4860 = true := by
  cega

/-- The stored value of the node `4861`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4861 : ℕ :=
  consChunk 288 0x7ffffffffffe3038919598e67ffffffffffc6f1cd4dfe206800000000002b41380dc4505 <|
  consChunk 288 0x7fffffffffff44df0731558e8000000000014436eafaac7f8000000000013b3cb6d544dc <|
  consChunk 288 0x80000000000081e778c386cf7fffffffffffc3febdcda922800000000000c12230a0934f <|
  consChunk 288 0x7fffffffffffe7201ec7b1948000000000006274d1dfc40c7fffffffffff9d3dab64bb26 <|
  consChunk 288 0x8000000000003dbc37e9faf480000000000027f7bb3873277fffffffffffcf8f66d2b8bd <|
  consChunk 288 0x8000000000000c4b2a7a6b317fffffffffffcd65cd8a82a97ffffffffffffcd5d20bf2f2 <|
  consChunk 288 0x80000000000005cfc3106ca17fffffffffffe4897331841c8000000000001a9f490f36f8 <|
  consChunk 288 0x80000000000010054a7836cb800000000000028c3386f50b80000000000028d52c177580 <|
  consChunk 288 0x80000012c50b5ea4e9cb0d2080000008b1811e21a9f03fd47ffffffffffff85ea52845c7 <|
  consChunk 288 0x8000000296e19f5c8c13ee5380000003278f72d797e2263580000007c40b18afa71df29a <|
  consChunk 288 0x8000000025660fd438133bee80000000ce84dbd798db6af78000000185115bce1194c412 <|
  consChunk 288 0x800000002d278c55c8ef2c0e80000000524b7b043c6358a280000000999efc5d0e54a7fa <|
  consChunk 288 0x800000000f17b33d3bbfd3aa800000001ca9164bc659147080000000116a171d470a472f <|
  consChunk 288 0x8000000013dfe95f9806b83c80000000001a6b4073ca21d58000000011095856ca617569 <|
  consChunk 288 0x80000000067116ae77037db680000000080ce70ccfffbd30800000000319f461780b818a <|
  consChunk 288 0x800000000040415fe2cc335e80000000085c897462d4824a8000000000478791f7b1f727 <|
  consChunk 288 0x8000000000000e579deae26b800000000025b5fad315e6fe800000000601516269b0062a <|
  0x80000000002616cdbb52ffa2800000000024c5aa8460e43980000000000000031766c524

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4861` pass. -/
theorem node4861_first : firstCheck 4861 node4861 = true := by
  cega

/-- The fields `13` to `24` of the node `4861` pass. -/
theorem node4861_second : fieldsCheck 13 12 4861 node4861 = true := by
  cega

/-- The stored value of the node `4862`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4862 : ℕ :=
  consChunk 288 0x7ffffffffffe24e83e8af2cc7ffffffffffc5f490718a333800000000002be1de227e2ca <|
  consChunk 288 0x7fffffffffff4001639fcf558000000000014a6a6a960856800000000001426c696aa56a <|
  consChunk 288 0x800000000000849ac4074e127fffffffffffc2dd67e49edc800000000000c509e43dba7a <|
  consChunk 288 0x7fffffffffffe6a651d71dc080000000000063ea93bfea7a7fffffffffff9a848cac7834 <|
  consChunk 288 0x8000000000003f10a53c43fc80000000000028d8eaacfa5b7fffffffffffce0124bc6505 <|
  consChunk 288 0x8000000000000c610b8f38217fffffffffffcc989b14ab597ffffffffffffca6b1378d62 <|
  consChunk 288 0x80000000000005cada2dc57c7fffffffffffe37836f186338000000000001b5157106e9f <|
  consChunk 288 0x8000000000001099d00fd6d680000000000002f5a562f6bd800000000000295a3f0757a1 <|
  consChunk 288 0x8000001353a2f4ea7871b70c80000008d7d11b476331042c7ffffffffffff85e7b66c655 <|
  consChunk 288 0x80000002ac845009f24f5d618000000343b51f7c2b4e0664800000080c73190b6d4210dc <|
  consChunk 288 0x8000000026f8058c6578964c80000000d4db466303bbcb9080000001936766d0ff327bcb <|
  consChunk 288 0x800000002e5f80fc6738373b80000000552382fff4c86fdc800000009f29e47b8bfb69e8 <|
  consChunk 288 0x800000000fa63abbb78abe73800000001d9e3925ffd89e1480000000123bbc1107cdfc96 <|
  consChunk 288 0x800000001498197c64ba758d80000000001a61f30826fe08800000001189d8648d486aaa <|
  consChunk 288 0x8000000006a379d80b40dab880000000085330a10983b22180000000033a6f05a7f40a7b <|
  consChunk 288 0x800000000041f178da084ef98000000008a0f4a2150a8e818000000000480dd94635b1d8 <|
  consChunk 288 0x8000000000000eb4261e775a800000000024d05f36ec3df1800000000631918635b232b9 <|
  0x80000000002608286d0aa5e5800000000024acd304189d168000000000000003289e14c2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4862` pass. -/
theorem node4862_first : firstCheck 4862 node4862 = true := by
  cega

/-- The fields `13` to `24` of the node `4862` pass. -/
theorem node4862_second : fieldsCheck 13 12 4862 node4862 = true := by
  cega

/-- The stored value of the node `4863`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4863 : ℕ :=
  consChunk 288 0x7ffffffffffe18aa26c296a27ffffffffffc4e099f97ffc6800000000002c8f91074b281 <|
  consChunk 288 0x7fffffffffff3aba657b81cf80000000000151275d3ff6428000000000014a31063e5ddc <|
  consChunk 288 0x800000000000879257a262097fffffffffffc197e6a78542800000000000c939b09bd266 <|
  consChunk 288 0x7fffffffffffe6153d256999800000000000658163a275197fffffffffff979cbc360600 <|
  consChunk 288 0x800000000000407681d4b28c80000000000029ce79254c977fffffffffffcc534acee62c <|
  consChunk 288 0x8000000000000c8311df12767fffffffffffcbb2fb3f5ccb7ffffffffffffc73ee438a50 <|
  consChunk 288 0x80000000000005cb84e0a4b97fffffffffffe2583723e8348000000000001c10ab1a434d <|
  consChunk 288 0x800000000000113e120c18d180000000000003624cf6ad1180000000000029ebd3f11017 <|
  consChunk 288 0x80000013f00ce00fea5f20e880000009031fa6fdf2df3aee7ffffffffffff861baf202c4 <|
  consChunk 288 0x80000002c406b24627938a408000000361f3d44b2dfb94988000000859f1f17b5b89ccbc <|
  consChunk 288 0x8000000028aa4a4be867d6e480000000dbbb9e4ca7007eb280000001a2b4a847bc5fed29 <|
  consChunk 288 0x800000002fb98b4aea40bbb980000000582d37aba57e361c80000000a520b601ad8b248a <|
  consChunk 288 0x80000000103f0675a8041968800000001ea23c559eb0b3cb800000001319caec658056f3 <|
  consChunk 288 0x80000000156049ea9a2cd45680000000001a611c332a9cae800000001215729d6803f67b <|
  consChunk 288 0x8000000006d91295c3d9587d80000000089de7e14aaaa0a980000000035cf4d484f3d10b <|
  consChunk 288 0x800000000043c66468f6d4fb8000000008ecd3f790039349800000000048cfd86ff737f6 <|
  consChunk 288 0x8000000000000f1388a58ed6800000000023e959d5efd9fe800000000663bf179dbec9ec <|
  0x800000000025f5905c60b0778000000000248fda1041eda080000000000000033a99b5eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4863` pass. -/
theorem node4863_first : firstCheck 4863 node4863 = true := by
  cega

/-- The fields `13` to `24` of the node `4863` pass. -/
theorem node4863_second : fieldsCheck 13 12 4863 node4863 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

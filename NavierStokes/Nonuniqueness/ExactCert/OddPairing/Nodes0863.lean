/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0851
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6904` to `6911` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6904` to `6911`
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

* `node6904` to `node6911`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6904_first`, `_second` to `node6911_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6904`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6904 : ℕ :=
  consChunk 288 0x7ffffffffffffd87d64be7057ffffffffffff96471a3c55d80000000000000f03c49e0ab <|
  consChunk 288 0x7ffffffffffffe081380b3b680000000000001611d8aa58a80000000000003129fc7f57c <|
  consChunk 288 0x800000000000010ccf5006877ffffffffffffefba74b755a80000000000000b3ad5c0d39 <|
  consChunk 288 0x7fffffffffffff549539a1e4800000000000007900b734f87fffffffffffff5ea14abc22 <|
  consChunk 288 0x800000000000006f64e0fc0a800000000000005c13538b267fffffffffffffdad1a1700b <|
  consChunk 288 0x7ffffffffffffff60d4bb64c7fffffffffffffa4db388cc480000000000000264ef0c912 <|
  consChunk 288 0x7ffffffffffffff7a789a5a97fffffffffffffbaaa0670da80000000000000398a430092 <|
  consChunk 288 0x800000000000002dd2060b7280000000000000235d1faf408000000000000034342e1025 <|
  consChunk 288 0x800000000cf6497cff9cc0a78000000002191b6a2503d24780000000000000145db71b42 <|
  consChunk 288 0x800000000158d1e59775b8f880000000024f9084bfb31dfd8000000003b4570b65aa5ba1 <|
  consChunk 288 0x80000000001cabb7863f60e880000000007e94be1da96ed28000000000eb26b7a91f1490 <|
  consChunk 288 0x80000000001ca22a172161b18000000000325bf2ce9d12e480000000005491bf5ba5ccd0 <|
  consChunk 288 0x800000000007d914c7caa7e780000000001449780f11e5eb8000000000093dfcafc8cb7f <|
  consChunk 288 0x80000000000a48ae9008b0178000000000019079a2b1156880000000000b23b42ce96b7e <|
  consChunk 288 0x8000000000038e05d4ae2f4d8000000000041ab316f7ba90800000000003718674e967ab <|
  consChunk 288 0x800000000000c4291bb19718800000000005eef014104640800000000000d7913f402b44 <|
  consChunk 288 0x800000000000005704438270800000000000f540a562d67a800000000001fbb4b5bef126 <|
  0x800000000001878c42c5c9868000000000012169e691ef3380000000000000005731114a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6904` pass. -/
theorem node6904_first : firstCheck 6904 node6904 = true := by
  cega

/-- The fields `13` to `24` of the node `6904` pass. -/
theorem node6904_second : fieldsCheck 13 12 6904 node6904 = true := by
  cega

/-- The stored value of the node `6905`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6905 : ℕ :=
  consChunk 288 0x7ffffffffffffd875d3125127ffffffffffff957c533399a80000000000000edad030819 <|
  consChunk 288 0x7ffffffffffffe040183a6cf800000000000016112ca579180000000000003195e3b0e32 <|
  consChunk 288 0x800000000000010e40c8786e7ffffffffffffef8580b320680000000000000b359013298 <|
  consChunk 288 0x7fffffffffffff5148ee7db380000000000000786722dc8e7fffffffffffff5d7efb7bfd <|
  consChunk 288 0x800000000000006f7829f66f800000000000005d14777bb47fffffffffffffdb4223d2ad <|
  consChunk 288 0x7ffffffffffffff59d4f78b77fffffffffffffa3c0f6d8d28000000000000027b25d777e <|
  consChunk 288 0x7ffffffffffffff6a4ee03a17fffffffffffffbac5338457800000000000003a30748e11 <|
  consChunk 288 0x800000000000002dbd089b67800000000000002454eeedf28000000000000034dc1c8b67 <|
  consChunk 288 0x800000000d27cdf253e71739800000000225857f6a101aea8000000000000014ddb448e2 <|
  consChunk 288 0x80000000015f288f5f6959a0800000000257d95bf6eae5278000000003c57905571ff3f9 <|
  consChunk 288 0x80000000001cffdaa21a5914800000000080ff6e36b2b3478000000000ee649843a7d499 <|
  consChunk 288 0x80000000001d0aec2a12fbdc8000000000334ab4cae35efb800000000055c3c854f83631 <|
  consChunk 288 0x800000000007f7b0888e0362800000000014b704ee6c9395800000000009666516a7b764 <|
  consChunk 288 0x80000000000a78280da93d1c8000000000019ca378d1226e80000000000b4121b1a20665 <|
  consChunk 288 0x800000000003957824805fd98000000000042a36497546d380000000000384f904578520 <|
  consChunk 288 0x800000000000cab66a511cd98000000000060bed61669497800000000000dfdc0d04aefc <|
  consChunk 288 0x800000000000005923ff475b800000000000fc8035ffaf468000000000020076a91d3e64 <|
  0x8000000000018985ca19fdf88000000000012482d94afeaf800000000000000058619fd9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6905` pass. -/
theorem node6905_first : firstCheck 6905 node6905 = true := by
  cega

/-- The fields `13` to `24` of the node `6905` pass. -/
theorem node6905_second : fieldsCheck 13 12 6905 node6905 = true := by
  cega

/-- The stored value of the node `6906`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6906 : ℕ :=
  consChunk 288 0x7ffffffffffffd872fe1ae477ffffffffffff94b589be9ae80000000000000ead424b190 <|
  consChunk 288 0x7ffffffffffffdfffcf813428000000000000160da320a6480000000000003200c145f9f <|
  consChunk 288 0x800000000000010fa2c1daf47ffffffffffffef502af8db980000000000000b2eac402a4 <|
  consChunk 288 0x7fffffffffffff4deb7d67798000000000000077b8403adf7fffffffffffff5c62ab3195 <|
  consChunk 288 0x800000000000006f7e7d5e72800000000000005e15a35b3a7fffffffffffffdbbb0d9145 <|
  consChunk 288 0x7ffffffffffffff52b1d863c7fffffffffffffa2a535bd84800000000000002921663e2c <|
  consChunk 288 0x7ffffffffffffff5965cc3aa7fffffffffffffbaeae75e8f800000000000003ad7a91676 <|
  consChunk 288 0x800000000000002da103576c80000000000000255367c0a3800000000000003585d0e4d4 <|
  consChunk 288 0x800000000d5a580a0f8c155c8000000002324b1cdfb76fa380000000000000156151cb44 <|
  consChunk 288 0x800000000165a978653934068000000002604c85107ad59f8000000003d70af2c1578c80 <|
  consChunk 288 0x80000000001d550f768949258000000000837a9dd6bb3dbc8000000000f1b3ae83a683db <|
  consChunk 288 0x80000000001d76a9103593668000000000343f9d25a64ac5800000000056fce6e1e06ceb <|
  consChunk 288 0x80000000000816dc953dbd5b800000000015279366f075a58000000000098f8f23434907 <|
  consChunk 288 0x80000000000aa8b4dfd8f2a3800000000001a92e7c305d0580000000000b5f60836dfb0c <|
  consChunk 288 0x8000000000039d2ed6d14a4e80000000000439ff9573e6ee80000000000398f0db707c01 <|
  consChunk 288 0x800000000000d178e2d8458980000000000629947ad7f35d800000000000e8849f8dbbdb <|
  consChunk 288 0x800000000000005b530ca0cf80000000000103f3cd3429fa800000000002055a5d97a4f8 <|
  0x8000000000018b854d06b93180000000000127a98172a11b800000000000000059979fc7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6906` pass. -/
theorem node6906_first : firstCheck 6906 node6906 = true := by
  cega

/-- The fields `13` to `24` of the node `6906` pass. -/
theorem node6906_second : fieldsCheck 13 12 6906 node6906 = true := by
  cega

/-- The stored value of the node `6907`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6907 : ℕ :=
  consChunk 288 0x7ffffffffffffd8753503df27ffffffffffff93f3252b8b380000000000000e7ad2b5419 <|
  consChunk 288 0x7ffffffffffffdfc07e32ffe800000000000016070a5eb108000000000000326a69b95bd <|
  consChunk 288 0x8000000000000110f3a57fa07ffffffffffffef1a79e1dfe80000000000000b260c5f9cb <|
  consChunk 288 0x7fffffffffffff4a7cc76dfe8000000000000076f2aa64af7fffffffffffff5b4d4bba79 <|
  consChunk 288 0x800000000000006f76e38ec8800000000000005f16acb5fb7fffffffffffffdc3d08d5fa <|
  consChunk 288 0x7ffffffffffffff4b67c705a7fffffffffffffa188374bd7800000000000002a9c4dde59 <|
  consChunk 288 0x7ffffffffffffff47b770ea57fffffffffffffbb1bdc93f2800000000000003b7fd4da17 <|
  consChunk 288 0x800000000000002d7d8bf410800000000000002658d3a2888000000000000036312f3f23 <|
  consChunk 288 0x800000000d8dece4dd04cef980000000023f6e92803b1ac58000000000000015e8953e3a <|
  consChunk 288 0x80000000016c55464f822f5c800000000268ea2a5822c5b88000000003e90f0226f9a66c <|
  consChunk 288 0x80000000001dab4dba3139af80000000008606736765d28b8000000000f513ea527eef29 <|
  consChunk 288 0x80000000001de561acc096b18000000000353aa7946a945b8000000000583d0ca496e8a1 <|
  consChunk 288 0x800000000008369d2a0c3c3c8000000000159b256d432a9c800000000009b974a5ec5e1e <|
  consChunk 288 0x80000000000ada5496a5e2f3800000000001b61ea79cf75e80000000000b7e6d759f667b <|
  consChunk 288 0x800000000003a5296c00f7b88000000000044a110d57b790800000000003ad6cae423b5a <|
  consChunk 288 0x800000000000d872c9cf315880000000000647e5be3a6699800000000000f18fa8698d35 <|
  consChunk 288 0x800000000000005d91ea1d378000000000010b9d1e8b747b8000000000020a60c8b521bf <|
  0x8000000000018d8ad3f9d5758000000000012ade2a37ebb080000000000000005ad3303b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6907` pass. -/
theorem node6907_first : firstCheck 6907 node6907 = true := by
  cega

/-- The fields `13` to `24` of the node `6907` pass. -/
theorem node6907_second : fieldsCheck 13 12 6907 node6907 = true := by
  cega

/-- The stored value of the node `6908`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6908 : ℕ :=
  consChunk 288 0x7ffffffffffffd87cd1349567ffffffffffff9335992070c80000000000000e432fcfa87 <|
  consChunk 288 0x7ffffffffffffdf824b9d52b800000000000015fd28bf89c800000000000032d2a92e2da <|
  consChunk 288 0x8000000000000112318150c47ffffffffffffeee475f95b480000000000000b1b8c850a7 <|
  consChunk 288 0x7fffffffffffff46fcccd5d4800000000000007614b75f3a7fffffffffffff5a4017e222 <|
  consChunk 288 0x800000000000006f60334ad680000000000000601768ed957fffffffffffffdcc8f17363 <|
  consChunk 288 0x7ffffffffffffff43f152bed7fffffffffffffa06a55d7e1800000000000002c23487a1a <|
  consChunk 288 0x7ffffffffffffff353e902e67fffffffffffffbb58efa3be800000000000003c28ede10b <|
  consChunk 288 0x800000000000002d522e55a28000000000000027658dfd018000000000000036de0b7fd1 <|
  consChunk 288 0x800000000dc2908301dca37b80000000024cf1fd0ee0d99080000000000000167376ef30 <|
  consChunk 288 0x8000000001732c4ca55cd953800000000271b1f7ec1485fb8000000003fb86c9c7efc396 <|
  consChunk 288 0x80000000001e02866a7aacea800000000088a2e84e5f338d8000000000f884f5a430baf9 <|
  consChunk 288 0x80000000001e5709cb9847bf8000000000363bb6cfc0a4a180000000005984086ddf2a2e <|
  consChunk 288 0x80000000000856f6f164885680000000001611b2b8ce2c9b800000000009e40a92727046 <|
  consChunk 288 0x80000000000b0d03069dba68800000000001c37868cb262480000000000b9e3f4fadf581 <|
  consChunk 288 0x800000000003ad653515a0ad8000000000045a6cff60d589800000000003c268c33c6ab1 <|
  consChunk 288 0x800000000000dfa6c715782c80000000000666dfa2418412800000000000fb024f16854f <|
  consChunk 288 0x800000000000005fe11aec8b800000000001137e1d58988d8000000000020f8a85dc28d8 <|
  0x8000000000018f96752375ef8000000000012e211dc7646280000000000000005c147132

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6908` pass. -/
theorem node6908_first : firstCheck 6908 node6908 = true := by
  cega

/-- The fields `13` to `24` of the node `6908` pass. -/
theorem node6908_second : fieldsCheck 13 12 6908 node6908 = true := by
  cega

/-- The stored value of the node `6909`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6909 : ℕ :=
  consChunk 288 0x7ffffffffffffd88a32f51c27ffffffffffff927d623619a80000000000000e0601ce2eb <|
  consChunk 288 0x7ffffffffffffdf45634d06f800000000000015efbf9818f80000000000003339468d1c1 <|
  consChunk 288 0x80000000000001135a2c30537ffffffffffffeeae29322dd80000000000000b0f0533632 <|
  consChunk 288 0x7fffffffffffff436b9ccda980000000000000751c91c3997fffffffffffff593c72bafe <|
  consChunk 288 0x800000000000006f39247337800000000000006117ac2d4d7fffffffffffffdd5fbe0cb1 <|
  consChunk 288 0x7ffffffffffffff3c481f8da7fffffffffffff9f4bf9a298800000000000002db6843f29 <|
  consChunk 288 0x7ffffffffffffff21f61e1747fffffffffffffbba31224dd800000000000003cd2eb4a52 <|
  consChunk 288 0x800000000000002d1e6fbb81800000000000002879fc2f7380000000000000378c306a1b <|
  consChunk 288 0x800000000df846944d7dd09380000000025ad782a0be5591800000000000001701e8451a <|
  consChunk 288 0x80000000017a2ec50e84f47b80000000027aa36bef5a82cc80000000040e73b91016740c <|
  consChunk 288 0x80000000001e5aa7bd80c63a80000000008b4fe5d3e6204f8000000000fc06609875c819 <|
  consChunk 288 0x80000000001ecb90d39f84d680000000003742a3e10f77a380000000005ad19c30d7f82e <|
  consChunk 288 0x80000000000877eeda4aee0b8000000000168b2f197423f080000000000a0f43b577a313 <|
  consChunk 288 0x80000000000b40ba88841612800000000001d140654f453e80000000000bbecabe1e2ead <|
  consChunk 288 0x800000000003b5decfe5c5bd8000000000046b15db344a30800000000003d7e068bc3cc9 <|
  consChunk 288 0x800000000000e717ba2b5ca9800000000006867fd9d071f880000000000104e20c0246c2 <|
  consChunk 288 0x8000000000000062412710f48000000000011b98e4218aac80000000000214d8252970b0 <|
  0x80000000000191a854c756908000000000013172babe169980000000000000005d5b8388

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6909` pass. -/
theorem node6909_first : firstCheck 6909 node6909 = true := by
  cega

/-- The fields `13` to `24` of the node `6909` pass. -/
theorem node6909_second : fieldsCheck 13 12 6909 node6909 = true := by
  cega

/-- The stored value of the node `6910`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6910 : ℕ :=
  consChunk 288 0x7ffffffffffffd89dbd458d37ffffffffffff91cb01b653280000000000000dc2eeabab1 <|
  consChunk 288 0x7ffffffffffffdf09f1ac618800000000000015de8ebc2988000000000000339e075f283 <|
  consChunk 288 0x80000000000001146b733db77ffffffffffffee779de050280000000000000b004e62fbf <|
  consChunk 288 0x7fffffffffffff3fc941881a8000000000000074085933667fffffffffffff5843bf81b6 <|
  consChunk 288 0x800000000000006f006799ed80000000000000621747f76d7fffffffffffffde02641672 <|
  consChunk 288 0x7ffffffffffffff34660a52a7fffffffffffff9e2d8bfa40800000000000002f56341c96 <|
  consChunk 288 0x7ffffffffffffff0dd8a79f97fffffffffffffbbfb3ac305800000000000003d7dc41d50 <|
  consChunk 288 0x800000000000002ce1d26aa780000000000000299683a09a80000000000000383b6891fd <|
  consChunk 288 0x800000000e2f136d485fb0b980000000026921958bb521f3800000000000001793dbca5e <|
  consChunk 288 0x8000000001815d1117a723b4800000000283be342c8882b7800000000421d79c4e2b7799 <|
  consChunk 288 0x80000000001eb3a1c21c140480000000008e0d671e7351c18000000000ff97d4ceb454e4 <|
  consChunk 288 0x80000000001f42ebc7eae8348000000000384f502b47147180000000005c2596827f3256 <|
  consChunk 288 0x8000000000089989e6f69ec38000000000170791f19301b380000000000a3b13ecffce88 <|
  consChunk 288 0x80000000000b7576a14ab578800000000001df7b39d7c62280000000000be006dad958ca <|
  consChunk 288 0x800000000003be93daeb8d5c8000000000047c0e12b8ef93800000000003edcfaf295ff6 <|
  consChunk 288 0x800000000000eec8857c03a4800000000006a6c4acc823d88000000000010f347debf7bf <|
  consChunk 288 0x8000000000000064b29b91a980000000000123ef9437a5028000000000021a4a83e98dce <|
  0x80000000000193c085caa63180000000000134d3532ff56c80000000000000005ea888fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6910` pass. -/
theorem node6910_first : firstCheck 6910 node6910 = true := by
  cega

/-- The fields `13` to `24` of the node `6910` pass. -/
theorem node6910_second : fieldsCheck 13 12 6910 node6910 = true := by
  cega

/-- The stored value of the node `6911`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6911 : ℕ :=
  consChunk 288 0x7ffffffffffffd8b7d1d37a87ffffffffffff911ef97495f80000000000000d799df7833 <|
  consChunk 288 0x7ffffffffffffded020b715f800000000000015c957f3c3f80000000000003400b38d4aa <|
  consChunk 288 0x80000000000001156346299f7ffffffffffffee40ddaeac780000000000000aef42718ab <|
  consChunk 288 0x7fffffffffffff3c15ad019d8000000000000072d6428fa17fffffffffffff57573ab729 <|
  consChunk 288 0x800000000000006eb4bd52ae8000000000000063160991687fffffffffffffdeb1bcb84d <|
  consChunk 288 0x7ffffffffffffff2c46446037fffffffffffff9d0f6a99268000000000000031029a3cf1 <|
  consChunk 288 0x7fffffffffffffef8dfbdb9b7fffffffffffffbc62558dba800000000000003e296dd85b <|
  consChunk 288 0x800000000000002c9bd90070800000000000002abb7ff70e8000000000000038eb873c1d <|
  consChunk 288 0x800000000e66fced95d291af800000000277d32f9c43bf388000000000000018294d1aee <|
  consChunk 288 0x800000000188b7f76be1dc1b80000000028d02850ff25369800000000435b5169ba68d80 <|
  consChunk 288 0x80000000001f0d6aaf2ab813800000000090db98fb8296b38000000001033944e3324701 <|
  consChunk 288 0x80000000001fbd1e70d71cd380000000003961b64eb291ae80000000005d7fea280fedca <|
  consChunk 288 0x800000000008bbccfeae240180000000001786dd3931207480000000000a6773324cea47 <|
  consChunk 288 0x80000000000bab36801ff28a800000000001ee2d41e1df2d80000000000c01f15359648e <|
  consChunk 288 0x800000000003c784834ad1d48000000000048d57fd27d7758000000000040435085f483b <|
  consChunk 288 0x800000000000f6bbdbf15f60800000000006c7ae3c3d02d780000000000119ff43427f18 <|
  consChunk 288 0x8000000000000067360ab0168000000000012c843436b9b78000000000021fe31c075729 <|
  0x80000000000195df30412f9d800000000001384350bf5a0880000000000000005ffba435

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6911` pass. -/
theorem node6911_first : firstCheck 6911 node6911 = true := by
  cega

/-- The fields `13` to `24` of the node `6911` pass. -/
theorem node6911_second : fieldsCheck 13 12 6911 node6911 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

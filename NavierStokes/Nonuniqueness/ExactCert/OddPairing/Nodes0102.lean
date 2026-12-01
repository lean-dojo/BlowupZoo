/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0090
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `816` to `823` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `816` to `823`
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

* `node0816` to `node0823`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0816_first`, `_second` to `node0823_first`, `_second`: the two tests of a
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

/-- The stored value of the node `816`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0816 : ℕ :=
  consChunk 288 0x8000000000000d609fefebad8000000000004672aecef0617fffffffffffc684f3f89918 <|
  consChunk 288 0x8000000000000a62b804e5247ffffffffffff0bbcc9f7ae27fffffffffffeee298bd5a57 <|
  consChunk 288 0x7ffffffffffff931751f69778000000000000701106b885a7ffffffffffff999f16d06f4 <|
  consChunk 288 0x80000000000001c7e709b9587ffffffffffffd0615bf6f8d80000000000005296ec10d44 <|
  consChunk 288 0x7ffffffffffffed36689fa2d7ffffffffffffe2b7f1af141800000000000044611cdd4d9 <|
  consChunk 288 0x7fffffffffffffc4220e7716800000000000039114be7245800000000000004edc565368 <|
  consChunk 288 0x7fffffffffffffe6992ed24280000000000001f5785af6d37fffffffffffff8c379c6cfd <|
  consChunk 288 0x7ffffffffffffe877378027c7ffffffffffffe7c635158817ffffffffffffe7471c2f1e5 <|
  consChunk 288 0x8000000002d0107c69c7cd8280000000051c2179db4769ce7fffffffffffff452b2c5fc8 <|
  consChunk 288 0x8000000000f46a9ab43122ee80000000003f82ef8a3a7dbb80000000004eb701843f2a38 <|
  consChunk 288 0x80000000001987c686c781678000000000408a63cdbdd9848000000000d321842560382a <|
  consChunk 288 0x80000000002960909920e74f800000000030e029cecd70cd80000000000a13a1a1348550 <|
  consChunk 288 0x8000000000025bd03dbff7b580000000002d03c5b235bab780000000001c2cab90351dc6 <|
  consChunk 288 0x80000000000d9ddfc7b71001800000000009a1d80dd8aa8f80000000000d923c702664c8 <|
  consChunk 288 0x8000000000191d7cc3d3309980000000000f0cf147477a2d8000000000150531662282e2 <|
  consChunk 288 0x800000000019c86bc6c5dca1800000000000e44e966bd9a3800000000009158b42298824 <|
  consChunk 288 0x800000000000071c0e9e846a8000000000158873307d00df800000000004a98487e2e339 <|
  0x80000000000121a601e5b6368000000000019b424676c1058000000000000002350e41dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `816` pass. -/
theorem node0816_first : firstCheck 816 node0816 = true := by
  cega

/-- The fields `13` to `24` of the node `816` pass. -/
theorem node0816_second : fieldsCheck 13 12 816 node0816 = true := by
  cega

/-- The stored value of the node `817`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0817 : ℕ :=
  consChunk 288 0x8000000000000dd12b6e0a8180000000000047ce0981eaf17fffffffffffc487ec975411 <|
  consChunk 288 0x8000000000000ad380bf24887ffffffffffff08ffd045dbb7fffffffffffee5a1ee6f995 <|
  consChunk 288 0x7ffffffffffff90627ece8ef80000000000007248f127e217ffffffffffff9865e5cdc64 <|
  consChunk 288 0x80000000000001cae163de647ffffffffffffd05028f2cda800000000000055b37a28997 <|
  consChunk 288 0x7ffffffffffffec8bb8c59887ffffffffffffe22c046276f800000000000047086028b0a <|
  consChunk 288 0x7fffffffffffffc6a719831f800000000000039fbbbfc505800000000000005ac1434943 <|
  consChunk 288 0x7fffffffffffffe21907570d800000000000020e1117b0e67fffffffffffff8e90f673c6 <|
  consChunk 288 0x7ffffffffffffe8441b3b60b7ffffffffffffe6b107900857ffffffffffffe6c33e3a813 <|
  consChunk 288 0x8000000002d61ec8e2b146f180000000051fb6f07af8bf877fffffffffffff36acb09239 <|
  consChunk 288 0x8000000000f1bffadc8f38ed80000000003cf04b4a8bec1a800000000051bbc093a178f5 <|
  consChunk 288 0x80000000001a3f98f56ccf7f800000000043e8126ad8e7668000000000d5fdda94286e35 <|
  consChunk 288 0x80000000002a824c8909b36480000000002ec9e05a8b69cc800000000009f25205852d93 <|
  consChunk 288 0x8000000000024ea3f6677b9380000000002ed9bdf602251980000000001aa2b631712665 <|
  consChunk 288 0x80000000000e12df3ccaee6f80000000000a122f562b8b8180000000000d1a1e59b79154 <|
  consChunk 288 0x80000000001a14f23f1ca43f80000000000f0a88d16dd8448000000000138e7368f4fdb9 <|
  consChunk 288 0x8000000000199f4aabcaa5598000000000013f5c0037f6b7800000000008e3fb80ba8aa5 <|
  consChunk 288 0x800000000000074952409d558000000000162393b11f93aa80000000000401b29f56a537 <|
  0x8000000000011ece687657cf8000000000019fe95116a0e080000000000000023c461570

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `817` pass. -/
theorem node0817_first : firstCheck 817 node0817 = true := by
  cega

/-- The fields `13` to `24` of the node `817` pass. -/
theorem node0817_second : fieldsCheck 13 12 817 node0817 = true := by
  cega

/-- The stored value of the node `818`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0818 : ℕ :=
  consChunk 288 0x8000000000000e45e52f57f6800000000000492e34fae0e97fffffffffffc27cde2ed4dd <|
  consChunk 288 0x8000000000000b482d42a9a47ffffffffffff0638f5f32877fffffffffffedcf99f13a3b <|
  consChunk 288 0x7ffffffffffff8d7f67ea21e800000000000074834af986e7ffffffffffff97454fdbfa3 <|
  consChunk 288 0x80000000000001cef76e2e747ffffffffffffd04ad8491ab800000000000058d178145d3 <|
  consChunk 288 0x7ffffffffffffebf309592c67ffffffffffffe19aecfbadb800000000000049d0c26250e <|
  consChunk 288 0x7fffffffffffffc7f57b526780000000000003ae4bd3a29a8000000000000067affbdcfd <|
  consChunk 288 0x7fffffffffffffdc876ec47e8000000000000227ca3322817fffffffffffff90c0907f8a <|
  consChunk 288 0x7ffffffffffffe7fcf805bb07ffffffffffffe5993091ecb7ffffffffffffe6518d77b4c <|
  consChunk 288 0x8000000002dc1603782dd89a80000000052325df0a5534587fffffffffffff27026ad67e <|
  consChunk 288 0x8000000000eef278db299e6880000000003a6b8d773e822a800000000054cf0aeeb30f28 <|
  consChunk 288 0x80000000001af80d568b45fa80000000004758551ff0248e8000000000d8b61b31aae584 <|
  consChunk 288 0x80000000002b8ce4494c7a8580000000002caae746275189800000000009fc62c2eb6e1b <|
  consChunk 288 0x80000000000240e6d182d386800000000030a6590d1d60178000000000191b082d210ce6 <|
  consChunk 288 0x80000000000e81a8b618289880000000000a844c732a7ba780000000000cb4e14b91bda3 <|
  consChunk 288 0x80000000001af58776564a5680000000000f07022f01a4b78000000000121a2e24f4554c <|
  consChunk 288 0x80000000001960d5a81154a5800000000001b1daea3ad416800000000008b914ac62c689 <|
  consChunk 288 0x800000000000077790ab80a6800000000016c11bb4f68ebc8000000000036c7e2a64ce53 <|
  0x8000000000011c098329badb800000000001a486542f5b82800000000000000243904a65

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `818` pass. -/
theorem node0818_first : firstCheck 818 node0818 = true := by
  cega

/-- The fields `13` to `24` of the node `818` pass. -/
theorem node0818_second : fieldsCheck 13 12 818 node0818 = true := by
  cega

/-- The stored value of the node `819`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0819 : ℕ :=
  consChunk 288 0x8000000000000ebee7756a318000000000004a934281c0027fffffffffffc0637a01995a <|
  consChunk 288 0x8000000000000bc0c54a388a7ffffffffffff03676263c127fffffffffffed4315c1d008 <|
  consChunk 288 0x7ffffffffffff8a6bfafc86c800000000000076bfe7a9f407ffffffffffff963ea5a8779 <|
  consChunk 288 0x80000000000001d4431d9f637ffffffffffffd050bfd0cac80000000000005beeabb5cb7 <|
  consChunk 288 0x7ffffffffffffeb6e4f0db377ffffffffffffe104389924180000000000004cb9fd96787 <|
  consChunk 288 0x7fffffffffffffc7ea68637980000000000003bcd2bdce118000000000000075aa712382 <|
  consChunk 288 0x7fffffffffffffd5cf3f9b4880000000000002428b79cae97fffffffffffff92bfee45f0 <|
  consChunk 288 0x7ffffffffffffe7a04404c6b7ffffffffffffe4804d4bc267ffffffffffffe5f275e6600 <|
  consChunk 288 0x8000000002e1f39564fb0dcc8000000005266d1b6c87a7e37fffffffffffff162bc8e633 <|
  consChunk 288 0x8000000000ec0240c7e9fc3e800000000037f59f9dad9db7800000000057f0a8a06e7529 <|
  consChunk 288 0x80000000001bb0e4ac1475e280000000004ad90b62eacc528000000000db48cd9e648d2e <|
  consChunk 288 0x80000000002c7e8df8a79a0880000000002a8608d53b6b8780000000000a32c901b7cd3d <|
  consChunk 288 0x80000000000232a5c65f340780000000003266aba96abf9d8000000000179751ce39df94 <|
  consChunk 288 0x80000000000ee98b4049d4b080000000000af73de7ab9d8980000000000c64379ff55281 <|
  consChunk 288 0x80000000001bbcd347d342bf80000000000f025b1b6b3a28800000000010ab5f36e068dd <|
  consChunk 288 0x8000000000190d0ca10b6b638000000000023a5d9cf06373800000000008959ab1306bf3 <|
  consChunk 288 0x80000000000007a6d0003a838000000000175fc135e6e188800000000002eb84d61893f9 <|
  0x80000000000119573b611050800000000001a917fe80fb9b80000000000000024acd3ad4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `819` pass. -/
theorem node0819_first : firstCheck 819 node0819 = true := by
  cega

/-- The fields `13` to `24` of the node `819` pass. -/
theorem node0819_second : fieldsCheck 13 12 819 node0819 = true := by
  cega

/-- The stored value of the node `820`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0820 : ℕ :=
  consChunk 288 0x8000000000000f3c50977e988000000000004bfd49a22f9c7fffffffffffbe3b6b0d603f <|
  consChunk 288 0x8000000000000c3d521198817ffffffffffff0089f4fb1ec7fffffffffffecb49bcce8e6 <|
  consChunk 288 0x7ffffffffffff8725fce308b800000000000078feaf801927ffffffffffff95530910f72 <|
  consChunk 288 0x80000000000001dae02b03c07ffffffffffffd060fb2aa2f80000000000005f08df5b2ee <|
  consChunk 288 0x7ffffffffffffeaff6b2887f7ffffffffffffe0676e9885480000000000004fc3b933ce2 <|
  consChunk 288 0x7fffffffffffffc661beca4780000000000003cb607ec1138000000000000084b0afc7db <|
  consChunk 288 0x7fffffffffffffcddc28e2fe800000000000025e3a413fba7fffffffffffff94884b8d84 <|
  consChunk 288 0x7ffffffffffffe72c849aca07ffffffffffffe368236684e7ffffffffffffe5a635d2527 <|
  consChunk 288 0x8000000002e7b56f2732802f8000000005298ab288a361bb7fffffffffffff042a5501ea <|
  consChunk 288 0x8000000000e8efd888dff1598000000000358f48631333cc80000000005b202d3793ba78 <|
  consChunk 288 0x80000000001c69e6fcdf15e480000000004e681035ecd2a38000000000ddb445b038aec0 <|
  consChunk 288 0x80000000002d55b261c9beee8000000000285e0ef4e5c4ec80000000000a9653c0de57a3 <|
  consChunk 288 0x80000000000223ee9640901780000000003417bffa8538198000000000161947229710f1 <|
  consChunk 288 0x80000000000f49ee54191f7180000000000b6a0c1740f78180000000000c29a7b8c396e7 <|
  consChunk 288 0x80000000001c68a62e90b10580000000000efc91e28824c980000000000f450847b67511 <|
  consChunk 288 0x800000000018a42a07363051800000000002d73d9e0d7f888000000000087a3baee5f32b <|
  consChunk 288 0x80000000000007d716c41ce6800000000017fe1a11a76829800000000002802b3afa5b6f <|
  0x80000000000116b77cd80ade800000000001ad9cf3f15f95800000000000000251fb7072

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `820` pass. -/
theorem node0820_first : firstCheck 820 node0820 = true := by
  cega

/-- The fields `13` to `24` of the node `820` pass. -/
theorem node0820_second : fieldsCheck 13 12 820 node0820 = true := by
  cega

/-- The stored value of the node `821`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0821 : ℕ :=
  consChunk 288 0x8000000000000fbe447dce878000000000004d6c69ffffab7fffffffffffbc045467cf32 <|
  consChunk 288 0x8000000000000cbddf6a285b7fffffffffffefd9f2fc82be7fffffffffffec2431b589cb <|
  consChunk 288 0x7ffffffffffff83aafbc186080000000000007b3fa58bfca7ffffffffffff94835a46437 <|
  consChunk 288 0x80000000000001e2ec71e7f57ffffffffffffd07a5f850e88000000000000621df04faa5 <|
  consChunk 288 0x7ffffffffffffeaa8207997d7ffffffffffffdfc410d1796800000000000052ed911c5b9 <|
  consChunk 288 0x7fffffffffffffc335d7042b80000000000003da079bb7418000000000000094c08beea6 <|
  consChunk 288 0x7fffffffffffffc49b0d4c71800000000000027ab9b7f5e97fffffffffffff96129d7602 <|
  consChunk 288 0x7ffffffffffffe6a050b22dd7ffffffffffffe252a30fc3f7ffffffffffffe56cd7fd354 <|
  consChunk 288 0x8000000002ed5a115154165380000000052c7bd0d8d9db957ffffffffffffef101b54305 <|
  consChunk 288 0x8000000000e5bc2546b138a2800000000033392d5613110f80000000005e5cece359a901 <|
  consChunk 288 0x80000000001d22e4e88cc73c800000000052033ff05ce1ca8000000000dff69e8e7cfb45 <|
  consChunk 288 0x80000000002e10f2c1ad301580000000002635c12dc80d4080000000000b27a5037064fe <|
  consChunk 288 0x80000000000214cfc3f420c7800000000035b699be2ae62b800000000014a29c58ed5ce1 <|
  consChunk 288 0x80000000000fa253fa088c1780000000000bdbbb707a8aea80000000000c0688d077f91e <|
  consChunk 288 0x80000000001cf710f6c594f380000000000ef5a540b8879080000000000dea26b4ffab38 <|
  consChunk 288 0x80000000001826a3a8d630af80000000000386a1664040e6800000000008678d8badcef5 <|
  consChunk 288 0x80000000000008086be900948000000000189a9ff44a7cf18000000000022b97a0c58867 <|
  0x800000000001142a30a46c89800000000001b213d73004fb800000000000000259196de9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `821` pass. -/
theorem node0821_first : firstCheck 821 node0821 = true := by
  cega

/-- The fields `13` to `24` of the node `821` pass. -/
theorem node0821_second : fieldsCheck 13 12 821 node0821 = true := by
  cega

/-- The stored value of the node `822`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0822 : ℕ :=
  consChunk 288 0x8000000000001044ed19e7aa8000000000004ee0cc6634567fffffffffffb9bdd0a8b1d9 <|
  consChunk 288 0x8000000000000d427c164d987fffffffffffefaa52eeecf27fffffffffffeb91d8afdf2b <|
  consChunk 288 0x7ffffffffffff7ff84b20a4080000000000007d82e93c4777ffffffffffff93d02eab54d <|
  consChunk 288 0x80000000000001ec8800a86d7ffffffffffffd09b76701828000000000000652bd56957e <|
  consChunk 288 0x7ffffffffffffea6a0d1a0807ffffffffffffdf199bb848f8000000000000563717403c9 <|
  consChunk 288 0x7fffffffffffffbe3f94e02680000000000003e8dd34ff2f80000000000000a5d576712e <|
  consChunk 288 0x7fffffffffffffb9fa4323c58000000000000297eb06b9107fffffffffffff975791696a <|
  consChunk 288 0x7ffffffffffffe5fa53e41bb7ffffffffffffe141e6759ff7ffffffffffffe5462febd24 <|
  consChunk 288 0x8000000002f2e072d1dcfbd380000000052f3cd9ed2ff18c7ffffffffffffedcb7bb5190 <|
  consChunk 288 0x8000000000e2685ffe3975a0800000000030f3db86ba1975800000000061a5fd1cb9f7cc <|
  consChunk 288 0x80000000001ddbb74fce040e800000000055a877b49bcb8d8000000000e20dc57b180ca5 <|
  consChunk 288 0x80000000002eaf2a055e970b8000000000240fe6f2e36c9380000000000be72b8a0953b9 <|
  consChunk 288 0x800000000002055890fe581d800000000037403dbf268ba58000000000133500f9b77bd2 <|
  consChunk 288 0x80000000000ff259f2ec702880000000000c4b4e6092578580000000000bfc00a10f4116 <|
  consChunk 288 0x80000000001d666c99bf88bd80000000000eed944803abe080000000000c9da9dc2bd53d <|
  consChunk 288 0x800000000017952a3953b7f880000000000446828381778c8000000000085e0bd87a56ab <|
  consChunk 288 0x800000000000083ad6d5e9ab80000000001933b535e6f1ec800000000001eead7d18a19b <|
  0x80000000000111af337534ae800000000001b67b5ba24f1d80000000000000026025aee7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `822` pass. -/
theorem node0822_first : firstCheck 822 node0822 = true := by
  cega

/-- The fields `13` to `24` of the node `822` pass. -/
theorem node0822_second : fieldsCheck 13 12 822 node0822 = true := by
  cega

/-- The stored value of the node `823`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0823 : ℕ :=
  consChunk 288 0x80000000000010d079c05cb4800000000000505aa2ef053b7fffffffffffb767727b8d27 <|
  consChunk 288 0x8000000000000dcb395526117fffffffffffef799ae5926a7fffffffffffeafd8dc17292 <|
  consChunk 288 0x7ffffffffffff7c0b0b3b9f780000000000007fc8b347dd37ffffffffffff9339d2dd940 <|
  consChunk 288 0x80000000000001f7d4d1823b7ffffffffffffd0c280a128f800000000000068309c7a403 <|
  consChunk 288 0x7ffffffffffffea46a9a1a057ffffffffffffde678662bc48000000000000599fcf0ca47 <|
  consChunk 288 0x7fffffffffffffb756bf505f80000000000003f7f8e593a180000000000000b7e88084a0 <|
  consChunk 288 0x7fffffffffffffade9aff43b80000000000002b5ad3c89b57fffffffffffff984f89f4e3 <|
  consChunk 288 0x7ffffffffffffe539529603e7ffffffffffffe0382e816287ffffffffffffe531d8920b9 <|
  consChunk 288 0x8000000002f847ca6358623f800000000531c9a9cc47774f7ffffffffffffec75488a3e2 <|
  consChunk 288 0x8000000000def5fc08755e9c80000000002ebfd4547a9a76800000000064fa4114b1ad17 <|
  consChunk 288 0x80000000001e943d252d093f800000000059558e8e04e2628000000000e3f79260d8ae55 <|
  consChunk 288 0x80000000002f2f69d69b7bfd800000000021ef4c9c8209ea80000000000cd51e86e6ee47 <|
  consChunk 288 0x800000000001f598fc98812e800000000038b1bc7f3fb229800000000011d21a8e8cde0f <|
  consChunk 288 0x80000000001039b9dbf0626280000000000cb7c70da1f2a080000000000c0b0144caaa1d <|
  consChunk 288 0x80000000001db562e3cb196980000000000ee45e50e89bd980000000000b6268bd1977a6 <|
  consChunk 288 0x800000000016f0a7abd13fff80000000000514b3e356b7e58000000000085e15efdde421 <|
  consChunk 288 0x800000000000086e5f700dd9800000000019c7aa8d0cce73800000000001ca09ed2da81c <|
  0x8000000000010f4653e6768a800000000001bad24b4eb4938000000000000002671ea748

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `823` pass. -/
theorem node0823_first : firstCheck 823 node0823 = true := by
  cega

/-- The fields `13` to `24` of the node `823` pass. -/
theorem node0823_second : fieldsCheck 13 12 823 node0823 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

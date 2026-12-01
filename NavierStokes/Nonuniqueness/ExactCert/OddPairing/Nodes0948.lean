/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0936
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7584` to `7591` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7584` to `7591`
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

* `node7584` to `node7591`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7584_first`, `_second` to `node7591_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7584`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7584 : ℕ :=
  consChunk 288 0x7fffffffffffff1d0cb1a79e7fffffffffffff4139220bd38000000000000054d1dbf08f <|
  consChunk 288 0x7fffffffffffffbcdd7285bb800000000000007474d27e3380000000000000bc69a5e691 <|
  consChunk 288 0x8000000000000049d363f47a7fffffffffffffe65f97befc800000000000003bce51bd9e <|
  consChunk 288 0x7ffffffffffffff4e6173cdf800000000000001e4942f6087fffffffffffffc1bcf339bf <|
  consChunk 288 0x8000000000000011395a99ed8000000000000016105bf1b47ffffffffffffff704c6a8a5 <|
  consChunk 288 0x8000000000000013826f46cb7fffffffffffffe89c54ca717ffffffffffffff7caf8fa8f <|
  consChunk 288 0x7ffffffffffffffb1cecdcd17fffffffffffffe9a007d2cb800000000000000ae3cd2b8a <|
  consChunk 288 0x8000000000000005a9d470a6800000000000000868a11ba2800000000000000bb447bc65 <|
  consChunk 288 0x80000005bdc5948f6abbedd280000006569271395c19c4677ffffffffffffff4af2fa2ca <|
  consChunk 288 0x800000010aa7df8bd3288f9980000001f7cf4dde21cdeee980000003ee11a9c7061f1d48 <|
  consChunk 288 0x800000000b72af765a465f3880000000646174d0f806951280000000a32cc3c491d0829a <|
  consChunk 288 0x8000000014fc805c09fedc23800000002b876c8f841c9b90800000004a56bc839a8c7a52 <|
  consChunk 288 0x8000000007cff3c0ee09bdee800000000ad1fe30e4ae70888000000005e1aa5728561227 <|
  consChunk 288 0x80000000080c180add4b1a9080000000006de14ee02cc7ed800000000a1108b0a0c9fbf0 <|
  consChunk 288 0x8000000003b570f5e09ff3f7800000000258ebf2e269f2138000000001e10c7ed6f183fd <|
  consChunk 288 0x8000000000371b45d35ca3158000000003abe6946813c670800000000023b91bb5680f62 <|
  consChunk 288 0x80000000000000009c1c18b180000000003d26a47404658f80000000027627c4c2953494 <|
  0x800000000009ee1070c23000800000000009ed194dabd439800000000000000004e3abcb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7584` pass. -/
theorem node7584_first : firstCheck 7584 node7584 = true := by
  cega

/-- The fields `13` to `24` of the node `7584` pass. -/
theorem node7584_second : fieldsCheck 13 12 7584 node7584 = true := by
  cega

/-- The stored value of the node `7585`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7585 : ℕ :=
  consChunk 288 0x7fffffffffffff28b3d8b8ea7fffffffffffff4e28c74316800000000000004944406ada <|
  consChunk 288 0x7fffffffffffffc1239b1fcc800000000000006ee421f4bb80000000000000b418a4ae29 <|
  consChunk 288 0x800000000000004644e8452a7fffffffffffffe7cd550f818000000000000037f9321513 <|
  consChunk 288 0x7ffffffffffffff5785db6cb800000000000001d0b3d31367fffffffffffffc415c799e9 <|
  consChunk 288 0x800000000000000fd13b168980000000000000150d65d0fd7ffffffffffffff809bd80bc <|
  consChunk 288 0x8000000000000012a1e562887fffffffffffffe9d45c2fd17ffffffffffffff7bc3f8f99 <|
  consChunk 288 0x7ffffffffffffffaca6829f07fffffffffffffea4001cdb8800000000000000a5e7771b3 <|
  consChunk 288 0x80000000000000052b2427138000000000000007d80907ba800000000000000b4b3d1ea0 <|
  consChunk 288 0x80000005c07487e6f78cdec38000000658145bf2010b8ad67ffffffffffffff4e8a3652c <|
  consChunk 288 0x800000010c154ecb4744dc2380000001fa1f3a65d328b52280000003f124fd0d420b1e55 <|
  consChunk 288 0x800000000b78604adca5e1b18000000064992a0f560a342f80000000a3da47dd811abe9d <|
  consChunk 288 0x80000000151f30046f2952d2800000002bbdd3e3683b59e2800000004a8114abb53e5924 <|
  consChunk 288 0x8000000007d68a8a27e53211800000000addafebf71a4ad08000000005ebd513d90b5b12 <|
  consChunk 288 0x800000000814c151f5e6f63880000000006fdf2cba2ccf0f800000000a14dd757438c49b <|
  consChunk 288 0x8000000003bb27076d5766ee80000000025c5eecea73318d8000000001def5e39eb6e32f <|
  consChunk 288 0x80000000003560661968c6928000000003afd03861f03216800000000023020435a3783b <|
  consChunk 288 0x800000000000000099687cdc80000000003d6161687f3157800000000277401f2cef3b51 <|
  0x800000000009f241ab53d4ac800000000009f14dcd8138c0800000000000000004d5608c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7585` pass. -/
theorem node7585_first : firstCheck 7585 node7585 = true := by
  cega

/-- The fields `13` to `24` of the node `7585` pass. -/
theorem node7585_second : fieldsCheck 13 12 7585 node7585 = true := by
  cega

/-- The stored value of the node `7586`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7586 : ℕ :=
  consChunk 288 0x7fffffffffffff3434cb30da7fffffffffffff5ae600e716800000000000003de9e9a3f6 <|
  consChunk 288 0x7fffffffffffffc55bb2a47c800000000000006960d9809380000000000000abdd2f7d2a <|
  consChunk 288 0x8000000000000042c0f642f57fffffffffffffe935dfb291800000000000003432e797ac <|
  consChunk 288 0x7ffffffffffffff608c88bf2800000000000001bceef672b7fffffffffffffc66b78abdf <|
  consChunk 288 0x800000000000000e70bfc16280000000000000140d12336a7ffffffffffffff908969b9c <|
  consChunk 288 0x8000000000000011c27f1a6f7fffffffffffffeb092519ea7ffffffffffffff7af547d37 <|
  consChunk 288 0x7ffffffffffffffa7c170eae7fffffffffffffeae2c968b48000000000000009db268c5e <|
  consChunk 288 0x8000000000000004b1154a50800000000000000748f3b760800000000000000ae2e23fbe <|
  consChunk 288 0x80000005c318617db7bcbd8d80000006598959436d59de607ffffffffffffff5259dd663 <|
  consChunk 288 0x800000010d82de7933b6b70680000001fc6d40711098367280000003f431e66228828d6f <|
  consChunk 288 0x800000000b7e0543b522310c8000000064d0da5cc186b4cf80000000a4884c0b0c3f3772 <|
  consChunk 288 0x800000001541e77a2852daa2800000002bf395b82c11e4ac800000004aaa7e10566c15e4 <|
  consChunk 288 0x8000000007dd07f9d246c0d7800000000ae999bfcea4e54b8000000005f613f491b81255 <|
  consChunk 288 0x80000000081d63e3a84ca3e6800000000071e47735ea36ca800000000a18d8dc9f2844de <|
  consChunk 288 0x8000000003c0a86b25c4c7a980000000025fe6ebaa9ba4dd8000000001dcbd8f0d376083 <|
  consChunk 288 0x800000000033a2f50dacca1e8000000003b3bc7da7734a518000000000225773ebfaa482 <|
  consChunk 288 0x800000000000000096c2720280000000003d87795cddadde80000000027860e26b4ee73a <|
  0x800000000009f65a5830e2d9800000000009f569b0bf405d800000000000000004c72fa2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7586` pass. -/
theorem node7586_first : firstCheck 7586 node7586 = true := by
  cega

/-- The fields `13` to `24` of the node `7586` pass. -/
theorem node7586_second : fieldsCheck 13 12 7586 node7586 = true := by
  cega

/-- The stored value of the node `7587`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7587 : ℕ :=
  consChunk 288 0x7fffffffffffff3f8f175f137fffffffffffff6770849d4e8000000000000032c2fd4866 <|
  consChunk 288 0x7fffffffffffffc98589bf608000000000000063eb51874680000000000000a3b7bddf28 <|
  consChunk 288 0x800000000000003f47d57c0b7fffffffffffffea9925a3f880000000000000307b9a98c0 <|
  consChunk 288 0x7ffffffffffffff697599ae1800000000000001a946e63027fffffffffffffc8bdc15c73 <|
  consChunk 288 0x800000000000000d17f5ff2f80000000000000130f6c09287ffffffffffffffa0160bf3d <|
  consChunk 288 0x8000000000000010e473b3817fffffffffffffec3a8563dc7ffffffffffffff7a43e8cb1 <|
  consChunk 288 0x7ffffffffffffffa31f7af847fffffffffffffeb882e14fd800000000000000959dcc86d <|
  consChunk 288 0x80000000000000043b8ef85a8000000000000006bb8e6f21800000000000000a7b2619e5 <|
  consChunk 288 0x80000005c5b0b97a073c3365800000065af113f838e394057ffffffffffffff565f09392 <|
  consChunk 288 0x800000010ef06baea204da4880000001feb92489dfa11c1b80000003f738083cfa738d74 <|
  consChunk 288 0x800000000b839d209cf1e66f8000000065087a49e725c46d80000000a536bb9d2e32bfa0 <|
  consChunk 288 0x800000001564a09a2a13459c800000002c28a6fedee0d7c7800000004ad2ef61bb787396 <|
  consChunk 288 0x8000000007e36b697ff0b2bb800000000af5b93c542363aa800000000600656539a0e3bd <|
  consChunk 288 0x800000000825ffe403cabc8c800000000073f0ff0352308c800000000a1cfa3e3abe1b13 <|
  consChunk 288 0x8000000003c5f2b5c6ecbe9f80000000026383fd8ba40d4d8000000001da64733554d33e <|
  consChunk 288 0x800000000031e48488bbff108000000003b7a944500ac8ca800000000021b9586e07394f <|
  consChunk 288 0x80000000000000009429baa780000000003d98ac62c46cb680000000027989d712ed4fd2 <|
  0x800000000009fa5a7dc51a88800000000009f96cfe0216d2800000000000000004b918e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7587` pass. -/
theorem node7587_first : firstCheck 7587 node7587 = true := by
  cega

/-- The fields `13` to `24` of the node `7587` pass. -/
theorem node7587_second : fieldsCheck 13 12 7587 node7587 = true := by
  cega

/-- The stored value of the node `7588`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7588 : ℕ :=
  consChunk 288 0x7fffffffffffff4ac2479a067fffffffffffff73c80478278000000000000027cfa48e2f <|
  consChunk 288 0x7fffffffffffffcda0eb1e7d800000000000005e83e80e7d800000000000009ba8cc0221 <|
  consChunk 288 0x800000000000003bd9d26f9f7fffffffffffffebf7131be8800000000000002cd3788632 <|
  consChunk 288 0x7ffffffffffffff7240f205480000000000000195bd4a7077fffffffffffffcb0c56eed1 <|
  consChunk 288 0x800000000000000bc6ed20698000000000000012147d22417ffffffffffffffaf426959f <|
  consChunk 288 0x800000000000001007fca1c17fffffffffffffed6852a0df7ffffffffffffff79b060bee <|
  consChunk 288 0x7ffffffffffffff9ec0448317fffffffffffffec2ffb9b5b8000000000000008da9b4f4a <|
  consChunk 288 0x8000000000000003ca773fc880000000000000063002b30c800000000000000a13fa2e20 <|
  consChunk 288 0x80000005c83d3677f8c8d070800000065c4b43b380ea18e97ffffffffffffff5a96e0d62 <|
  consChunk 288 0x80000001105dd956c75343c6800000020102b37815d3f88f80000003fa3711477efe493f <|
  consChunk 288 0x800000000b8926f1ede81b58800000006540012b0333acf580000000a5e5863838ff38e0 <|
  consChunk 288 0x80000000158755f712f04ed5800000002c5cfdfc6e7b8c72800000004afa6159be1d2216 <|
  consChunk 288 0x8000000007e9b4382fc2509d800000000b020c7b0c1e011880000000060ac815c1f7868a <|
  consChunk 288 0x80000000082e95b2645a350b8000000000760487f9f39701800000000a21415346f116db <|
  consChunk 288 0x8000000003cb03bbd6f21fad80000000026736330f1297158000000001d7ebaac8a31051 <|
  consChunk 288 0x80000000003026a33fdc9abb8000000003bb947828be500d800000000021278ee84f0818 <|
  consChunk 288 0x8000000000000000919e1a5d80000000003d94d433afd40480000000027abace053202ac <|
  0x800000000009fe422e6f397b800000000009fd57c7d85a70800000000000000004ab1c29

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7588` pass. -/
theorem node7588_first : firstCheck 7588 node7588 = true := by
  cega

/-- The fields `13` to `24` of the node `7588` pass. -/
theorem node7588_second : fieldsCheck 13 12 7588 node7588 = true := by
  cega

/-- The stored value of the node `7589`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7589 : ℕ :=
  consChunk 288 0x7fffffffffffff55cdfa3d677fffffffffffff7fec488c43800000000000001d0ff3da39 <|
  consChunk 288 0x7fffffffffffffd1adab373b80000000000000592aeef95d8000000000000093b0c65908 <|
  consChunk 288 0x8000000000000038773303097fffffffffffffed4f9717c580000000000000293aa6cfe3 <|
  consChunk 288 0x7ffffffffffffff7aee825188000000000000018253b00e27fffffffffffffcd56f29c6a <|
  consChunk 288 0x800000000000000a7db10ba680000000000000111c4cbcae7ffffffffffffffbe0f4b223 <|
  consChunk 288 0x800000000000000f2d525fd57fffffffffffffee926621047ffffffffffffff793b3d040 <|
  consChunk 288 0x7ffffffffffffff9aa33c6397fffffffffffffecd9fdf2ff80000000000000085d60742f <|
  consChunk 288 0x80000000000000035db0c5ef8000000000000005a677039c8000000000000009ad4f45c5 <|
  consChunk 288 0x80000005cabd9b56cbe2ba3e800000065d97b9b4ab7c79ab7ffffffffffffff5efe8fcda <|
  consChunk 288 0x8000000111cb1499232fea36800000020349c99a35eadc9980000003fd2ec84b7e761472 <|
  consChunk 288 0x800000000b8ea25f13986d8e8000000065776b4fe213311780000000a694a2d40e0d1fcf <|
  consChunk 288 0x8000000015aa0369f67e53cc800000002c90938e818a2ca5800000004b20d0b084e00d94 <|
  consChunk 288 0x8000000007efe1d39384b7da800000000b0e9262b87b1c0b8000000006153b2109ea8608 <|
  consChunk 288 0x8000000008372616fc7de4478000000000781ec89d859220800000000a25ae776e2e1960 <|
  consChunk 288 0x8000000003cfd9c0b043b6f480000000026afda6e7ee9bb88000000001d55497fce0be25 <|
  consChunk 288 0x80000000002e6ad189f7bada8000000003bf7c2f284784e9800000000020a1e0561d8346 <|
  consChunk 288 0x80000000000000008f1f55bf80000000003d7bde50d1603680000000027bf3ac7deef92e <|
  0x80000000000a02117c6d926480000000000a012a20afb4ca8000000000000000049d3945

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7589` pass. -/
theorem node7589_first : firstCheck 7589 node7589 = true := by
  cega

/-- The fields `13` to `24` of the node `7589` pass. -/
theorem node7589_second : fieldsCheck 13 12 7589 node7589 = true := by
  cega

/-- The stored value of the node `7590`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7590 : ℕ :=
  consChunk 288 0x7fffffffffffff60b1f5dddd7fffffffffffff8bdd444438800000000000001283d6872f <|
  consChunk 288 0x7fffffffffffffd5abb619978000000000000053e09cafa4800000000000008bcff841d5 <|
  consChunk 288 0x8000000000000035202c0b9b7fffffffffffffeea2a768f58000000000000025b1373e87 <|
  consChunk 288 0x7ffffffffffffff837e8acd58000000000000016f0b19de07fffffffffffffcf9d5a6fca <|
  consChunk 288 0x80000000000000093c4543a5800000000000001026de9e307ffffffffffffffcc7df3e2b <|
  consChunk 288 0x800000000000000e54a939727fffffffffffffefb8a06a117ffffffffffffff78e4fe578 <|
  consChunk 288 0x7ffffffffffffff96c7ac8af7fffffffffffffed8604d4808000000000000007e226a071 <|
  consChunk 288 0x8000000000000002f518fe0780000000000000051f0fee0680000000000000094712beb2 <|
  consChunk 288 0x80000005cd31ceefd9c70216800000065ed66813af5a48f07ffffffffffffff639339653 <|
  consChunk 288 0x800000011338170aaac8d21f80000002058e56df81ee8aa480000004001f12eb4c5b5e00 <|
  consChunk 288 0x800000000b940fcbf53f31e58000000065aebb224262dbf480000000a744112129edb80e <|
  consChunk 288 0x8000000015cca65c07489c82800000002cc363e742e1f61c800000004b463f37ff05777a <|
  consChunk 288 0x8000000007f5f3bea6b22d76800000000b1b4abd6bae466080000000061fbe1c32ace100 <|
  consChunk 288 0x80000000083fb2590aa4ca7b80000000007a3f6acfaebb35800000000a2a42c18139ece0 <|
  consChunk 288 0x8000000003d47394cb64edf780000000026eda83b2fc30b18000000001d2a0f60acd88de <|
  consChunk 288 0x80000000002cb278ae7392178000000003c35ebd81aa66be800000000020280001ca4759 <|
  consChunk 288 0x80000000000000008cad327280000000003d4dc6e1a76b7c80000000027d34730236a93a <|
  0x80000000000a05c86bee364980000000000a04e40ce505728000000000000000048f7010

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7590` pass. -/
theorem node7590_first : firstCheck 7590 node7590 = true := by
  cega

/-- The fields `13` to `24` of the node `7590` pass. -/
theorem node7590_second : fieldsCheck 13 12 7590 node7590 = true := by
  cega

/-- The stored value of the node `7591`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7591 : ℕ :=
  consChunk 288 0x7fffffffffffff6b6e35280a7fffffffffffff979b22a8fe80000000000000082b03587f <|
  consChunk 288 0x7fffffffffffffd99b183390800000000000004ea502a286800000000000008406819574 <|
  consChunk 288 0x8000000000000031d4da49c67fffffffffffffeff0435f0d800000000000002237205c43 <|
  consChunk 288 0x7ffffffffffffff8bf1cb2358000000000000015be3b2fdd7fffffffffffffd1df675b57 <|
  consChunk 288 0x800000000000000802a16bfc800000000000000f3432ebbf7ffffffffffffffda90600f9 <|
  consChunk 288 0x800000000000000d7e2ec0c17ffffffffffffff0daeb5d6e7ffffffffffffff78ae037d1 <|
  consChunk 288 0x7ffffffffffffff932cccb557fffffffffffffee33e63f37800000000000000768e41b26 <|
  consChunk 288 0x800000000000000290875e11800000000000000499f12d2a8000000000000008e12cfe08 <|
  consChunk 288 0x80000005cf99dc023394abb080000006600761dc6f54de457ffffffffffffff6851eb178 <|
  consChunk 288 0x8000000114a4e627185812bc8000000207d05e7f078c5905800000040307f5a719b8f283 <|
  consChunk 288 0x800000000b9970550a6eca718000000065e5f8eb2fb65e0f80000000a7f3d90351f642e4 <|
  consChunk 288 0x8000000015ef3db840beee97800000002cf56e95cf6fc228800000004b6ab3def467505f <|
  consChunk 288 0x8000000007fbe99421df1edb800000000b28361c4696739180000000062a510ad137cf78 <|
  consChunk 288 0x8000000008483c389c43209c80000000007c660da7540ba6800000000a2effed8e451fa8 <|
  consChunk 288 0x8000000003d8d09c987cc8e6800000000272cd06019e7f3b8000000001cfd2d918c131b2 <|
  consChunk 288 0x80000000002afee6415ff8488000000003c73abaf349113580000000001fb98ca20cf94f <|
  consChunk 288 0x80000000000000008a47771b80000000003d0a95987b1b5180000000027e7d3d8f43a33c <|
  0x80000000000a09670c37d5d980000000000a08859bed453080000000000000000481c061

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7591` pass. -/
theorem node7591_first : firstCheck 7591 node7591 = true := by
  cega

/-- The fields `13` to `24` of the node `7591` pass. -/
theorem node7591_second : fieldsCheck 13 12 7591 node7591 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0446
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3664` to `3671` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3664` to `3671`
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

* `node3664` to `node3671`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3664_first`, `_second` to `node3671_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3664`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3664 : ℕ :=
  consChunk 288 0x800000000000022a5bb7865980000000000002422da2415a7ffffffffffffddde59e00a5 <|
  consChunk 288 0x800000000000011c6550aaba7ffffffffffffe92b0cc2e947ffffffffffffe37d3adc513 <|
  consChunk 288 0x7fffffffffffff60e49265d78000000000000042714359517fffffffffffff33308eef84 <|
  consChunk 288 0x800000000000003781a1a27d7fffffffffffffa3d41bf2b3800000000000007bafaf824a <|
  consChunk 288 0x7fffffffffffffba30d3bc997fffffffffffffd1252b0f828000000000000047fbd2c4fe <|
  consChunk 288 0x7fffffffffffffec1b9c367380000000000000444e9414448000000000000013ac4ee676 <|
  consChunk 288 0x7ffffffffffffffa83c7a0e280000000000000247add2f8b7fffffffffffffd3bf69f181 <|
  consChunk 288 0x7fffffffffffffe889aaa47280000000000000005f942c337fffffffffffffdf3c78edc6 <|
  consChunk 288 0x80000006228b57aaa9d3f51c8000000621ecb624efac1c457fffffffffffffff4337be0a <|
  consChunk 288 0x8000000186ccaeb354a7e14480000002a72c1fa9f3a81a9c80000004a839c40a7d72e796 <|
  consChunk 288 0x800000000cb7c15a5f64ef5b800000007679c94ca932b81a80000000e3a1c93ffabd4c3c <|
  consChunk 288 0x800000001d769d106c76405e8000000031047b54be9b59ba800000004c44b3816fc3e2c1 <|
  consChunk 288 0x8000000008fffe30cd437b8e8000000012424a499d7f2c928000000009ab0db2c9908f2a <|
  consChunk 288 0x800000000b75962bdf80bdd08000000000b8b976eca6f08e800000000efc150296c7986c <|
  consChunk 288 0x80000000034a1b96f7b7b2bf80000000047e87bb02e6e545800000000159f9e1cfa532fa <|
  consChunk 288 0x8000000000255d9503bdb12a80000000038cc46b163c711e80000000003d6730052e877e <|
  consChunk 288 0x80000000000000002bfbc767800000000016181cb7ee9ab4800000000288fb4f63955120 <|
  0x80000000000b88ff4e0415cf80000000000b893f404e879880000000000000000318f787

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3664` pass. -/
theorem node3664_first : firstCheck 3664 node3664 = true := by
  cega

/-- The fields `13` to `24` of the node `3664` pass. -/
theorem node3664_second : fieldsCheck 13 12 3664 node3664 = true := by
  cega

/-- The stored value of the node `3665`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3665 : ℕ :=
  consChunk 288 0x800000000000021e98cd49b780000000000002341892c0d57ffffffffffffdec4648d5c9 <|
  consChunk 288 0x8000000000000117f2edf8b37ffffffffffffe98b8df49947ffffffffffffe403c250d58 <|
  consChunk 288 0x7fffffffffffff63a812023980000000000000415a7e15e27fffffffffffff36698bb874 <|
  consChunk 288 0x80000000000000367f7bd9567fffffffffffffa5b160bc24800000000000007957a48b4d <|
  consChunk 288 0x7fffffffffffffbb5ffa9d847fffffffffffffd2449994698000000000000046918c7fd3 <|
  consChunk 288 0x7fffffffffffffec7578afd6800000000000004367cd4ef880000000000000137bd40f03 <|
  consChunk 288 0x7ffffffffffffffa8d297ca48000000000000024013e67c37fffffffffffffd426441600 <|
  consChunk 288 0x7fffffffffffffe928ed1d8680000000000000006bcec07c7fffffffffffffdfc73a08d0 <|
  consChunk 288 0x8000000620e64677d57e20d2800000061fcace9c5a7d0bc87fffffffffffffff2ee8b8fc <|
  consChunk 288 0x8000000187c478270d66633f80000002a7e4f831fe14267180000004a7edaa6bd0a684d3 <|
  consChunk 288 0x800000000cbdb3feaafca2918000000076c322f694097c2b80000000e45d9bc5a26fc022 <|
  consChunk 288 0x800000001d651c7a64954bdd8000000030e4595794dcb0c0800000004c3ed4691e62612f <|
  consChunk 288 0x8000000008fcb902d7b50ed4800000001249ee7e6709894b8000000009a902af9fb2c6f8 <|
  consChunk 288 0x800000000b87a8c31dc375418000000000b705cf4fe15281800000000f0fd306b96f0ea3 <|
  consChunk 288 0x80000000034f544ac6674eec800000000486a3a323fb599480000000015e9133fb537c59 <|
  consChunk 288 0x800000000025a5543a69269c800000000389d20471e8cfff80000000003dd642a3f0eb34 <|
  consChunk 288 0x80000000000000002bad9e1180000000001684a4d4946058800000000281c36e23f6e001 <|
  0x80000000000b846ecacdc1ad80000000000b84ab3b2c3702800000000000000003174925

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3665` pass. -/
theorem node3665_first : firstCheck 3665 node3665 = true := by
  cega

/-- The fields `13` to `24` of the node `3665` pass. -/
theorem node3665_second : fieldsCheck 13 12 3665 node3665 = true := by
  cega

/-- The stored value of the node `3666`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3666 : ℕ :=
  consChunk 288 0x8000000000000212d6aa138a800000000000022608edb7d17ffffffffffffdfa9f54a840 <|
  consChunk 288 0x80000000000001137c66f8b67ffffffffffffe9ec5c1d7d67ffffffffffffe48a7bc4922 <|
  consChunk 288 0x7fffffffffffff666aa1880480000000000000404384acf67fffffffffffff39a4449da3 <|
  consChunk 288 0x80000000000000357d1c096e7fffffffffffffa78dbda69180000000000000770167e3e0 <|
  consChunk 288 0x7fffffffffffffbc91a80b3d7fffffffffffffd3642f536780000000000000452621c541 <|
  consChunk 288 0x7fffffffffffffecd0bedea680000000000000427e840e8880000000000000134b7bef0e <|
  consChunk 288 0x7ffffffffffffffa96575967800000000000002386fd7be47fffffffffffffd48dd310cf <|
  consChunk 288 0x7fffffffffffffe9c5b912ea8000000000000000782504d37fffffffffffffe0501aa1b5 <|
  consChunk 288 0x800000061f3ad7c455e68dfd800000061da3ebf14fde652c7fffffffffffffff1a659a4f <|
  consChunk 288 0x8000000188b9ff5e4c3b81c880000002a898e20a97c0647980000004a79a883669e28aea <|
  consChunk 288 0x800000000cc3c9585f7d7b8a80000000770d72af1a5b281c80000000e519708d4a280518 <|
  consChunk 288 0x800000001d52fcc1ae9e18b68000000030c441c66f5419e1800000004c39d312e44d15d2 <|
  consChunk 288 0x8000000008f96d3c5a5e1c5b800000001250cf22824e53c08000000009a69df16eab240b <|
  consChunk 288 0x800000000b99b8d2c5f3b4408000000000b55177e4617156800000000f23292e61ab0421 <|
  consChunk 288 0x800000000354e45c6a79bc7f80000000048ec45555d1206580000000016346e3d7ef7260 <|
  consChunk 288 0x800000000025ec0a18528b5880000000038735349e4e11ac80000000003e427fdccff199 <|
  consChunk 288 0x80000000000000002b618166800000000016f1184f12559980000000027a998c416af922 <|
  0x80000000000b7fd71c6dec5e80000000000b801013d000938000000000000000031591b4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3666` pass. -/
theorem node3666_first : firstCheck 3666 node3666 = true := by
  cega

/-- The fields `13` to `24` of the node `3666` pass. -/
theorem node3666_second : fieldsCheck 13 12 3666 node3666 = true := by
  cega

/-- The stored value of the node `3667`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3667 : ℕ :=
  consChunk 288 0x80000000000002071547f8de8000000000000217fea97c997ffffffffffffe08f0cafb38 <|
  consChunk 288 0x800000000000010f01a837487ffffffffffffea4d77bb0b67ffffffffffffe5116771008 <|
  consChunk 288 0x7fffffffffffff692c6056d0800000000000003f2c4b3ea37fffffffffffff3ce0d7554b <|
  consChunk 288 0x80000000000000347a8924b37fffffffffffffa96930716b8000000000000074ace90754 <|
  consChunk 288 0x7fffffffffffffbdc5d414d37fffffffffffffd483ea9b0f8000000000000043b9a03154 <|
  consChunk 288 0x7fffffffffffffed2d7c11b3800000000000004192b1c86f80000000000000131b46ab44 <|
  consChunk 288 0x7ffffffffffffffa9f457d6880000000000000230bf909ff7fffffffffffffd4f61ef835 <|
  consChunk 288 0x7fffffffffffffea600e32928000000000000000848aab017fffffffffffffe0d737e7df <|
  consChunk 288 0x800000061d898c9c00ad21e9800000061b788ac10bd745427fffffffffffffff05b0fefd <|
  consChunk 288 0x8000000189ad6603a9ff858680000002a94818e475c4b9b780000004a740c585bafd326a <|
  consChunk 288 0x800000000cca0395345d0c56800000007758c97c2686056380000000e5d55de7cd1ef2f9 <|
  consChunk 288 0x800000001d4049afd67e584e8000000030a44622e7ae37c7800000004c35c16c91e6b2af <|
  consChunk 288 0x8000000008f61b30369483ec800000001256ef33fe7d81c38000000009a3e2f217c33dad <|
  consChunk 288 0x800000000babc4329217b8958000000000b39cc0e494fe5b800000000f361578ee3fd816 <|
  consChunk 288 0x80000000035acc5ee707103b800000000496e91029ff45fb8000000001681abebdcd28d5 <|
  consChunk 288 0x8000000000263139722ddef1800000000384f0168851ce9f80000000003eab7867f7635c <|
  consChunk 288 0x80000000000000002b1765128000000000175d5f86a9651680000000027381248b3295db <|
  0x80000000000b7b38ae43ea7e80000000000b7b6e358a61e280000000000000000313d150

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3667` pass. -/
theorem node3667_first : firstCheck 3667 node3667 = true := by
  cega

/-- The fields `13` to `24` of the node `3667` pass. -/
theorem node3667_second : fieldsCheck 13 12 3667 node3667 = true := by
  cega

/-- The stored value of the node `3668`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3668 : ℕ :=
  consChunk 288 0x80000000000001fb54e569ff8000000000000209fa049c3f7ffffffffffffe173a701ad8 <|
  consChunk 288 0x800000000000010a82ccce9d7ffffffffffffeaaede10d037ffffffffffffe59881e86bc <|
  consChunk 288 0x7fffffffffffff6bed4b4aaf800000000000003e14d37bca7fffffffffffff401f3a6fd1 <|
  consChunk 288 0x800000000000003377d794d07fffffffffffffab43a0dd5880000000000000725a34022d <|
  consChunk 288 0x7fffffffffffffbefc65bd277fffffffffffffd5a3c65bcd80000000000000424c280b6e <|
  consChunk 288 0x7fffffffffffffed8bb26bd68000000000000040a45c51298000000000000012eb300147 <|
  consChunk 288 0x7ffffffffffffffaa7eb0a658000000000000022901bea577fffffffffffffd55f2bc674 <|
  consChunk 288 0x7fffffffffffffeaf7e71352800000000000000090f623997fffffffffffffe15ca67619 <|
  consChunk 288 0x800000061bd2c9780911d0d48000000619490b671f4d81187ffffffffffffffef0cbbe0b <|
  consChunk 288 0x800000018a9ec524aff40d1a80000002a9f2cacbc472b16980000004a6e0b3ac9d857f49 <|
  consChunk 288 0x800000000cd064776657597f8000000077a534af5f3aea0580000000e69174554c4c8010 <|
  consChunk 288 0x800000001d2d0db404afa01180000000308475a98aec6cc8800000004c32ae6141dd4611 <|
  consChunk 288 0x8000000008f2c3357c5cd8e180000000125c50f123eafc2e8000000009a0d4bc42e836b4 <|
  consChunk 288 0x800000000bbdc86a0cab61508000000000b1e8006b9c4e22800000000f489547578ee199 <|
  consChunk 288 0x8000000003610ca9ba08aa6d80000000049f111241b7bd5480000000016d0c5624ec14fd <|
  consChunk 288 0x8000000000267466888c74f88000000003830490efe2223880000000003f10c73c7ae565 <|
  consChunk 288 0x80000000000000002acf3cfe800000000017c9611de8f3fe80000000026c7d8bdb7ffe50 <|
  0x80000000000b7693d4e7973680000000000b76c5f4e47396800000000000000003120814

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3668` pass. -/
theorem node3668_first : firstCheck 3668 node3668 = true := by
  cega

/-- The fields `13` to `24` of the node `3668` pass. -/
theorem node3668_second : fieldsCheck 13 12 3668 node3668 = true := by
  cega

/-- The stored value of the node `3669`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3669 : ℕ :=
  consChunk 288 0x80000000000001ef960044f280000000000001fbfb80a40c7ffffffffffffe257bc81f57 <|
  consChunk 288 0x8000000000000106001b18937ffffffffffffeb1089636fc7ffffffffffffe61fc4591bc <|
  consChunk 288 0x7fffffffffffff6ead3f2dfa800000000000003cfd2bb2d27fffffffffffff435f401b14 <|
  consChunk 288 0x800000000000003275283da77fffffffffffffad1ce246e18000000000000070096f64fd <|
  consChunk 288 0x7fffffffffffffc035342e027fffffffffffffd6c3ba66988000000000000040ddeaeb14 <|
  consChunk 288 0x7fffffffffffffedeb599ac6800000000000003fb39505d08000000000000012bb2f921c <|
  consChunk 288 0x7ffffffffffffffab041d6878000000000000022135c6c1d7fffffffffffffd5c8f9a5c9 <|
  consChunk 288 0x7fffffffffffffeb8d39aa7580000000000000009d606f5b7fffffffffffffe1e072e9bd <|
  consChunk 288 0x800000061a16c265cf8b9aae8000000617159ef5ef0de0db7ffffffffffffffedbb5151d <|
  consChunk 288 0x800000018b8e25b55e65d8ca80000002aa990d301e71f95480000004a67a7c83309c4dc3 <|
  consChunk 288 0x800000000cd6ecf3e04dc1a48000000077f2ba9a25f997e680000000e74db941414289b7 <|
  consChunk 288 0x800000001d1950bcdeb938f6800000003064db88a9577d3e800000004c30a35fe13dd053 <|
  consChunk 288 0x8000000008ef65acdb230053800000001260f50abd67b32680000000099d75800fd7bdf6 <|
  consChunk 288 0x800000000bcfc269c664cb398000000000b0339d7cada79c800000000f5aa4beaa27c1fa <|
  consChunk 288 0x800000000367a52ab654ac2a8000000004a73b9cee74482b8000000001721ad97953720f <|
  consChunk 288 0x800000000026b51e0699a912800000000381743ed329c12680000000003f72194b371fd6 <|
  consChunk 288 0x80000000000000002a88fd4e8000000000183504903ca9c280000000026591e555a32c40 <|
  0x80000000000b71e8bbfebfd180000000000b72177d7550ee80000000000000000310361a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3669` pass. -/
theorem node3669_first : firstCheck 3669 node3669 = true := by
  cega

/-- The fields `13` to `24` of the node `3669` pass. -/
theorem node3669_second : fieldsCheck 13 12 3669 node3669 = true := by
  cega

/-- The stored value of the node `3670`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3670 : ℕ :=
  consChunk 288 0x80000000000001e3d9433a2180000000000001ee03ce78777ffffffffffffe33b429ca82 <|
  consChunk 288 0x800000000000010179f81f317ffffffffffffeb7271d889e7ffffffffffffe6a7258ba30 <|
  consChunk 288 0x7fffffffffffff716c021601800000000000003be56b29457fffffffffffff46a0a0ac18 <|
  consChunk 288 0x800000000000003172a4be977fffffffffffffaef4b9c652800000000000006dbad46511 <|
  consChunk 288 0x7fffffffffffffc1700b34877fffffffffffffd7e3bc5a30800000000000003f6f269de2 <|
  consChunk 288 0x7fffffffffffffee4c61930b800000000000003ec075a2c980000000000000128b39f73b <|
  consChunk 288 0x7ffffffffffffffab845b9a5800000000000002195b9487f7fffffffffffffd633860dd3 <|
  consChunk 288 0x7fffffffffffffec1ff917718000000000000000a9c4478a7fffffffffffffe262a45129 <|
  consChunk 288 0x80000006185571c835a145568000000614de3e89741d9bbd7ffffffffffffffec66b5ef2 <|
  consChunk 288 0x800000018c7b7c9433c6afd180000002ab3ad750066cfd9680000004a60e1a5b1460a91a <|
  consChunk 288 0x800000000cdd9cfc24480d9880000000784158bfb435295880000000e80a241fdf91b784 <|
  consChunk 288 0x800000001d0517a4c0165f358000000030457df75aafbd6d800000004c2fa30d7ead0133 <|
  consChunk 288 0x8000000008ec030373983f6e800000001264da3948348aa2800000000999c65c7794b3d6 <|
  consChunk 288 0x800000000be1ae61deb22b208000000000ae80168fe5efe8800000000f6c3e736e7b88b2 <|
  consChunk 288 0x80000000036e9549ddb212298000000004af67f5b68f3bb78000000001774500c4207b71 <|
  consChunk 288 0x800000000026f2f9625486ba8000000003804063679f097b80000000003fcf3273248898 <|
  consChunk 288 0x80000000000000002a449a5d800000000018a0339ee059bc80000000025ec11cb7cb4f23 <|
  0x80000000000b6d375c770c6d80000000000b6d62c81bff848000000000000000030e5b7f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3670` pass. -/
theorem node3670_first : firstCheck 3670 node3670 = true := by
  cega

/-- The fields `13` to `24` of the node `3670` pass. -/
theorem node3670_second : fieldsCheck 13 12 3670 node3670 = true := by
  cega

/-- The stored value of the node `3671`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3671 : ℕ :=
  consChunk 288 0x80000000000001d81f69938280000000000001e013b084e07ffffffffffffe41e2db2144 <|
  consChunk 288 0x80000000000000fcf0d489857ffffffffffffebd48ecaa467ffffffffffffe72e9b64c6e <|
  consChunk 288 0x7fffffffffffff7429519ec1800000000000003acdac8e777fffffffffffff49e30aa1f6 <|
  consChunk 288 0x80000000000000307079c3077fffffffffffffb0cae77ec4800000000000006b6ea2e373 <|
  consChunk 288 0x7fffffffffffffc2acb20e2e7fffffffffffffd903c10ad5800000000000003e001d69f6 <|
  consChunk 288 0x7fffffffffffffeeaeb6b89f800000000000003dcb1b778380000000000000125b4266b3 <|
  consChunk 288 0x7ffffffffffffffabff377ae80000000000000211734f8e27fffffffffffffd69ecd73f4 <|
  consChunk 288 0x7fffffffffffffecb0185f918000000000000000b61cced87fffffffffffffe2e33fe5f7 <|
  consChunk 288 0x80000006168e9bce01ca59068000000612a2aeec77a412067ffffffffffffffeb0ed2aed <|
  consChunk 288 0x800000018d66aafa9cfe8fbb80000002abd80350f7ab922b80000004a59b5a719495ae79 <|
  consChunk 288 0x800000000ce473803a477d2e80000000789103eed0e6fea580000000e8c69e9737736577 <|
  consChunk 288 0x800000001cf06451048a6e3b8000000030265e603cc96fe0800000004c2fa96e3caf084f <|
  consChunk 288 0x8000000008e89bb2623bbf40800000001267fd4dc2f867d3800000000995c769a770f055 <|
  consChunk 288 0x800000000bf387bfe62d91da8000000000acce02348ccb72800000000f7d5b727794d18e <|
  consChunk 288 0x800000000375dbe58e253db98000000004b795666d5be70580000000017c890d591048a3 <|
  consChunk 288 0x8000000000272d9fb55832e980000000037f69ec48d519bc80000000004027eea8bec958 <|
  consChunk 288 0x80000000000000002a0208bb8000000000190ada140a6eff8000000002580de7a642b3f9 <|
  0x80000000000b687f79b62aea80000000000b68a7982f9cd88000000000000000030c785e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3671` pass. -/
theorem node3671_first : firstCheck 3671 node3671 = true := by
  cega

/-- The fields `13` to `24` of the node `3671` pass. -/
theorem node3671_second : fieldsCheck 13 12 3671 node3671 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

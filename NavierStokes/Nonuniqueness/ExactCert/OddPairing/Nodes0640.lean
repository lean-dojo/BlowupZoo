/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0628
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5120` to `5127` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5120` to `5127`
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

* `node5120` to `node5127`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5120_first`, `_second` to `node5127_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5120`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5120 : ℕ :=
  consChunk 288 0x8000000000000156963278f58000000000000566cf20f3d67ffffffffffff95af6e828cd <|
  consChunk 288 0x80000000000000aa4aa0bedd7ffffffffffffe98b1de3db87ffffffffffffe9af1e812c8 <|
  consChunk 288 0x7fffffffffffffa33258f636800000000000004d7149bbc97fffffffffffff17bb16c2fb <|
  consChunk 288 0x80000000000000417aec72287fffffffffffffee91ac39cc80000000000000a601fb3789 <|
  consChunk 288 0x80000000000000013f3cfcdb7fffffffffffffcc304f25c4800000000000006b424c039e <|
  consChunk 288 0x7fffffffffffffd23b3f1dc0800000000000004fe0c2c79e7fffffffffffffff7c5b9f1d <|
  consChunk 288 0x8000000000000008131db3b27ffffffffffffff96610cd337fffffffffffffdcd202e6b4 <|
  consChunk 288 0x7fffffffffffffff25019a267ffffffffffffff8f2332f0d7fffffffffffffc10d3b931f <|
  consChunk 288 0x80000000002ec9027149dc5d80000000044e6c8767b3b34a800000000000000caf55f618 <|
  consChunk 288 0x8000000000034afe1312c2d2800000000003277e8aa94fb9800000000006f022d6f4df89 <|
  consChunk 288 0x8000000000013bae8f907509800000000002f7990824849e80000000000118c3b7ab1a80 <|
  consChunk 288 0x8000000000009d5939a8d6098000000000015d9b5fb58bc88000000000006dcb125e959b <|
  consChunk 288 0x800000000000150768aeca628000000000014b1953bf0117800000000000565037a3c43d <|
  consChunk 288 0x8000000000006622fdd1c7098000000000000f215249946e800000000000e075c9c81bac <|
  consChunk 288 0x800000000000a88c0727b0e8800000000000109b31f0a06f80000000000094a9a72c232f <|
  consChunk 288 0x8000000000000eacb616834e80000000000075cc5143bf228000000000001ac8188414c7 <|
  consChunk 288 0x800000000000009f4f68e7458000000000003a433062a16d8000000000003c5f15048262 <|
  0x80000000000109183730b75f800000000000cb4a7c5f94b780000000000000009a8ce121

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5120` pass. -/
theorem node5120_first : firstCheck 5120 node5120 = true := by
  cega

/-- The fields `13` to `24` of the node `5120` pass. -/
theorem node5120_second : fieldsCheck 13 12 5120 node5120 = true := by
  cega

/-- The stored value of the node `5121`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5121 : ℕ :=
  consChunk 288 0x800000000000014d7b25984680000000000005423cf9bb017ffffffffffff982ecc43ae1 <|
  consChunk 288 0x80000000000000a5e021ff807ffffffffffffea2387bbfd27ffffffffffffea4407c9004 <|
  consChunk 288 0x7fffffffffffffa5a40834ae800000000000004b979d76617fffffffffffff1df4b2ae54 <|
  consChunk 288 0x800000000000003ffab35c727fffffffffffffef233398f980000000000000a1a40e33f4 <|
  consChunk 288 0x80000000000000014c4d4a0c7fffffffffffffcd8041da7f80000000000000685dba2ce9 <|
  consChunk 288 0x7fffffffffffffd3847faace800000000000004de6d2c43b7fffffffffffffff5a636ac0 <|
  consChunk 288 0x8000000000000007fa79302b7ffffffffffffff9805d97ce7fffffffffffffddbe62205a <|
  consChunk 288 0x7fffffffffffffff3d79c1c27ffffffffffffff907a40b8b7fffffffffffffc2a14d5aff <|
  consChunk 288 0x80000000002e6e9f8080bbff800000000447960ce3677d46800000000000000c60fd3be3 <|
  consChunk 288 0x8000000000032d59bcec25378000000000031e1d2bcf25d2800000000006b07e18e84ad3 <|
  consChunk 288 0x800000000001332b3c762baa800000000002de93d7ca3c72800000000001140667c3b7ce <|
  consChunk 288 0x800000000000989563f5217580000000000151c14ef2fb7f8000000000006befbe32738b <|
  consChunk 288 0x800000000000147924fe2af68000000000013fc82c1cd88780000000000052fe0c33c053 <|
  consChunk 288 0x800000000000638260c800a08000000000000e661d2cd3c7800000000000d9d48834be47 <|
  consChunk 288 0x800000000000a3c5329ab96c80000000000010339f9076948000000000008f5d53103514 <|
  consChunk 288 0x8000000000000dd7b799d85880000000000072939efe82a88000000000001a43acf5f29c <|
  consChunk 288 0x800000000000009b2a52e19380000000000037fe679014bb8000000000003ac747f2111e <|
  0x800000000001088804edcf61800000000000c9b9d61094bf8000000000000000996eb3bf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5121` pass. -/
theorem node5121_first : firstCheck 5121 node5121 = true := by
  cega

/-- The fields `13` to `24` of the node `5121` pass. -/
theorem node5121_second : fieldsCheck 13 12 5121 node5121 = true := by
  cega

/-- The stored value of the node `5122`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5122 : ℕ :=
  consChunk 288 0x8000000000000144a6e507e0800000000000051ecb3954657ffffffffffff9a9c64651b4 <|
  consChunk 288 0x80000000000000a19a0592e17ffffffffffffeab7546c8677ffffffffffffead44d265ab <|
  consChunk 288 0x7fffffffffffffa8009fb6f68000000000000049ccf1b31d7fffffffffffff23fe812d08 <|
  consChunk 288 0x800000000000003e8411fcc47fffffffffffffefacb83d52800000000000009d66d3b128 <|
  consChunk 288 0x800000000000000155a646ae7fffffffffffffcec6a9269180000000000000658eba4da3 <|
  consChunk 288 0x7fffffffffffffd4c429c60c800000000000004bfa4752677fffffffffffffff3a98bb24 <|
  consChunk 288 0x8000000000000007e0faeb2e7ffffffffffffff99c962ad27fffffffffffffdea3e33dcf <|
  consChunk 288 0x7fffffffffffffff533af0b37ffffffffffffff91d77594b7fffffffffffffc42b04d9d2 <|
  consChunk 288 0x80000000002e146ab39d3ff6800000000440c7a2b4f6044e800000000000000c1421b25c <|
  consChunk 288 0x80000000000310bb02b5138780000000000314deab86c1fc8000000000067324dab53aa2 <|
  consChunk 288 0x8000000000012ae93b0e7b33800000000002c65c9b57978f8000000000010f6a2600e4ec <|
  consChunk 288 0x80000000000093f5355705fe80000000000146456e2b45ab8000000000006a232d04b0aa <|
  consChunk 288 0x80000000000013ee32d097fa80000000000134d3454fc17d8000000000004fc86bb97536 <|
  consChunk 288 0x80000000000060eced9ce6f58000000000000db3e7f4d2f3800000000000d35da60bbfce <|
  consChunk 288 0x8000000000009f1871957d1e8000000000000fce683c612e8000000000008a3d65d5914e <|
  consChunk 288 0x8000000000000d0e8ce33d3c8000000000006f6a8b6bd48480000000000019c0132b1154 <|
  consChunk 288 0x8000000000000097250e381a80000000000035cffb1ed0c1800000000000393606629647 <|
  0x80000000000107f7d8be2bda800000000000c82e69fb4c9b80000000000000009853aaf0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5122` pass. -/
theorem node5122_first : firstCheck 5122 node5122 = true := by
  cega

/-- The fields `13` to `24` of the node `5122` pass. -/
theorem node5122_second : fieldsCheck 13 12 5122 node5122 = true := by
  cega

/-- The stored value of the node `5123`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5123 : ℕ :=
  consChunk 288 0x800000000000013c182d024a80000000000004fc7105612d7ffffffffffff9cf8b92ae56 <|
  consChunk 288 0x800000000000009d77e805b67ffffffffffffeb469caa41f7ffffffffffffeb60078fd5b <|
  consChunk 288 0x7fffffffffffffaa4821ca2380000000000000481106ae5e7fffffffffffff29d94d9ded <|
  consChunk 288 0x800000000000003d171580bd7ffffffffffffff02e08f302800000000000009949e33849 <|
  consChunk 288 0x80000000000000015b18dd827fffffffffffffd003daf4a28000000000000062d50fc765 <|
  consChunk 288 0x7fffffffffffffd5fa3ef4e7800000000000004a1af1c69b7fffffffffffffff1cb28f89 <|
  consChunk 288 0x8000000000000007c6e445fa7ffffffffffffff9bad8ac3e7fffffffffffffdf82c47bf7 <|
  consChunk 288 0x7fffffffffffffff666068a87ffffffffffffff933ca36f27fffffffffffffc5aa82ca33 <|
  consChunk 288 0x80000000002dba38a103757580000000043a0221fec4c79e800000000000000bc8994a84 <|
  consChunk 288 0x800000000002f4ffdea1a1058000000000030bb8d197238780000000000637d6224e277d <|
  consChunk 288 0x80000000000122e8b0c3c7d6800000000002aed9919a179c8000000000010aec04e382d2 <|
  consChunk 288 0x8000000000008f7c1ba080dd8000000000013b19c9567dad800000000000686512b48c14 <|
  consChunk 288 0x8000000000001366951facb28000000000012a315dcfe5da8000000000004cac536bb09e <|
  consChunk 288 0x8000000000005e60c50dedfa8000000000000d0a0369a50e800000000000cd13af80c1d0 <|
  consChunk 288 0x8000000000009a8751db07948000000000000f6b8cfabe97800000000000854630051442 <|
  consChunk 288 0x8000000000000c50a35f74ac8000000000006c4fe5951af1800000000000193cd3035c5e <|
  consChunk 288 0x80000000000000933e8472bf80000000000033b7570cab9080000000000037abaf0954d4 <|
  0x8000000000010767e70a05ab800000000000c6a8559228db8000000000000000973b916e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5123` pass. -/
theorem node5123_first : firstCheck 5123 node5123 = true := by
  cega

/-- The fields `13` to `24` of the node `5123` pass. -/
theorem node5123_second : fieldsCheck 13 12 5123 node5123 = true := by
  cega

/-- The stored value of the node `5124`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5124 : ℕ :=
  consChunk 288 0x8000000000000133cd3c300a80000000000004db25670e357ffffffffffff9f4450b4cd2 <|
  consChunk 288 0x80000000000000997903d0e67ffffffffffffebd17f2861e7ffffffffffffebe755ddc09 <|
  consChunk 288 0x7fffffffffffffac7ae998738000000000000046638107707fffffffffffff2f863503da <|
  consChunk 288 0x800000000000003bb3a21a5c7ffffffffffffff0a73619d080000000000000954c90d924 <|
  consChunk 288 0x80000000000000015ca407447fffffffffffffd1382806798000000000000060304f1a54 <|
  consChunk 288 0x7fffffffffffffd726e2752f8000000000000048488b0c217fffffffffffffff008179be <|
  consChunk 288 0x8000000000000007ac5fb84e7ffffffffffffff9db26c37a7fffffffffffffe05b4037ed <|
  consChunk 288 0x7fffffffffffffff770945907ffffffffffffff94aa638c37fffffffffffffc71ff9d807 <|
  consChunk 288 0x80000000002d5fe8222d51b18000000004334622c2566694800000000000000b7e48c4fa <|
  consChunk 288 0x800000000002da0ee54749f780000000000302a2058648e0800000000005fe5feee5e6d9 <|
  consChunk 288 0x8000000000011b28d448e54780000000000297f7b9c272fa80000000000106882e0a9566 <|
  consChunk 288 0x8000000000008b2b9164b87980000000000130344fb0529980000000000066b449556fdd <|
  consChunk 288 0x80000000000012e24bb6f4008000000000011fdb8716268780000000000049a773fa0883 <|
  consChunk 288 0x8000000000005bdca9d0511d8000000000000c67d85296f3800000000000c6f7b9d09f6d <|
  consChunk 288 0x8000000000009612969655278000000000000f0b0b7dc6b88000000000008074d7fc4551 <|
  consChunk 288 0x8000000000000b9d6e18157e8000000000006942e3b4cfdf80000000000018b99fe2fb0f <|
  consChunk 288 0x800000000000008f75a9d2cb80000000000031b3ce2c163480000000000036287dc65f7d <|
  0x80000000000106d85a30b6c5800000000000c5279b925d9e8000000000000000962646e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5124` pass. -/
theorem node5124_first : firstCheck 5124 node5124 = true := by
  cega

/-- The fields `13` to `24` of the node `5124` pass. -/
theorem node5124_second : fieldsCheck 13 12 5124 node5124 = true := by
  cega

/-- The stored value of the node `5125`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5125 : ℕ :=
  consChunk 288 0x800000000000012bc3b871f680000000000004badf2502a17ffffffffffffa17fb6a42fe <|
  consChunk 288 0x80000000000000959c1abada7ffffffffffffec582224b067ffffffffffffec6a5e8ea9b <|
  consChunk 288 0x7fffffffffffffae99bcecc48000000000000044c3e10a107fffffffffffff3506bb4997 <|
  consChunk 288 0x800000000000003a596bda537ffffffffffffff1189ef01080000000000000916ddb38bc <|
  consChunk 288 0x80000000000000015a7f09127fffffffffffffd263db677a800000000000005d9fd1a040 <|
  consChunk 288 0x7fffffffffffffd84a6031a1800000000000004682ae6e2c7ffffffffffffffee5f3504f <|
  consChunk 288 0x8000000000000007917d66cd7ffffffffffffff9fd5dfd7f7fffffffffffffe12d8c3b64 <|
  consChunk 288 0x7fffffffffffffff855a7c187ffffffffffffff961fdeb6a7fffffffffffffc88bb21301 <|
  consChunk 288 0x80000000002d056af51e7b4580000000042c93de8e5e6c45800000000000000b35276d1c <|
  consChunk 288 0x800000000002bfda437d1ec5800000000002f9936ddcfed7800000000005c6a48867b4a2 <|
  consChunk 288 0x80000000000113a7b8259cba80000000000281ad0c9b010f800000000001023aa7f559a6 <|
  consChunk 288 0x8000000000008702bdc3faf18000000000012590291e27a9800000000000650f13bf09ad <|
  consChunk 288 0x80000000000012614f787bd180000000000115cddd3d81e180000000000046b879f8ec7d <|
  consChunk 288 0x80000000000059603b81c90a8000000000000bccefc187d5800000000000c1090dee66d9 <|
  consChunk 288 0x80000000000091ba097e4cab8000000000000eacdbf6c5688000000000007bc79a868ae4 <|
  consChunk 288 0x8000000000000af4619dcc928000000000006643451728db8000000000001836690ad44e <|
  consChunk 288 0x800000000000008bc97cdd268000000000002fc4907444b880000000000034ac84aba14c <|
  0x80000000000106491d5c3cb7800000000000c3abfd422b7980000000000000009513dd86

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5125` pass. -/
theorem node5125_first : firstCheck 5125 node5125 = true := by
  cega

/-- The fields `13` to `24` of the node `5125` pass. -/
theorem node5125_second : fieldsCheck 13 12 5125 node5125 = true := by
  cega

/-- The stored value of the node `5126`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5126 : ℕ :=
  consChunk 288 0x8000000000000123f8b962bf800000000000049b94c08ee27ffffffffffffa3ab7b6fd70 <|
  consChunk 288 0x8000000000000091df7bd1787ffffffffffffecdab3020107ffffffffffffece94f9051a <|
  consChunk 288 0x7fffffffffffffb0a5c582c580000000000000433183075c7fffffffffffff3a5cc71afe <|
  consChunk 288 0x800000000000003907fa53c97ffffffffffffff182ed1911800000000000008dac6e31fc <|
  consChunk 288 0x80000000000000015517096f7fffffffffffffd3873a7c81800000000000005b22b7672f <|
  consChunk 288 0x7fffffffffffffd9652a6ab98000000000000044c8db7db37ffffffffffffffecd10e3de <|
  consChunk 288 0x8000000000000007763509137ffffffffffffffa21386baa7fffffffffffffe1f9d99f03 <|
  consChunk 288 0x7fffffffffffffff917f228a7ffffffffffffff979ae70267fffffffffffffc9ee075241 <|
  consChunk 288 0x80000000002caaca22cf9ca5800000000425eb27690c56f5800000000000000aed3ee343 <|
  consChunk 288 0x800000000002a66036845434800000000002f08a70b55c7b800000000005909b72671a1f <|
  consChunk 288 0x8000000000010c6258fa9e748000000000026bf8c2331fbc800000000000fe00221e5173 <|
  consChunk 288 0x80000000000082fe991670bf8000000000011b2de359fd6280000000000063737fe3295d <|
  consChunk 288 0x80000000000011e39052027e8000000000010c0796d0f9f680000000000043df1e4c57c0 <|
  consChunk 288 0x80000000000056ebffa4f7038000000000000b38f542d276800000000000bb453a4406c4 <|
  consChunk 288 0x8000000000008d7c82e0f2f68000000000000e50f040f4a5800000000000773dd05738cd <|
  consChunk 288 0x8000000000000a54f1633a96800000000000635154e59c8b80000000000017b35c92735d <|
  consChunk 288 0x80000000000000883905ea248000000000002de8aafbc53a8000000000003337adb0b687 <|
  0x80000000000105b9c6ee179f800000000000c235127ddd0f8000000000000000940487bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5126` pass. -/
theorem node5126_first : firstCheck 5126 node5126 = true := by
  cega

/-- The fields `13` to `24` of the node `5126` pass. -/
theorem node5126_second : fieldsCheck 13 12 5126 node5126 = true := by
  cega

/-- The stored value of the node `5127`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5127 : ℕ :=
  consChunk 288 0x800000000000011c68f58d5d800000000000047d3c956f887ffffffffffffa5c831a0136 <|
  consChunk 288 0x800000000000008e41243a737ffffffffffffed5964111d57ffffffffffffed645c228bf <|
  consChunk 288 0x7fffffffffffffb2a073b81d8000000000000041aba87eea7fffffffffffff3f8a85afd4 <|
  consChunk 288 0x8000000000000037beb617fe7ffffffffffffff1e6ff9d67800000000000008a06b91f50 <|
  consChunk 288 0x80000000000000014d00b2a27fffffffffffffd4a285b25b8000000000000058b7f68ac9 <|
  consChunk 288 0x7fffffffffffffda77ceb71f80000000000000431a7e8a717ffffffffffffffeb5f6481c <|
  consChunk 288 0x80000000000000075a6ca6f07ffffffffffffffa46553bd47fffffffffffffe2c0554b44 <|
  consChunk 288 0x7fffffffffffffff9ba6fc647ffffffffffffff99185c7777fffffffffffffcb4762fa4e <|
  consChunk 288 0x80000000002c50253889ecd380000000041f4b74df5c10b4800000000000000aa6a70d1a <|
  consChunk 288 0x8000000000028da90056511b800000000002e7893eda62538000000000055c4e025a6665 <|
  consChunk 288 0x8000000000010554e9b8352780000000000256e1a8153142800000000000f9d694c5d96f <|
  consChunk 288 0x8000000000007f1a86fa01b28000000000011112785ef64180000000000061dfce1cca1d <|
  consChunk 288 0x8000000000001168f551f60e800000000001028a6f4a40e5800000000000411bfc9b2c7c <|
  consChunk 288 0x8000000000005481388a9e318000000000000aabb2435998800000000000b5a882b70660 <|
  consChunk 288 0x8000000000008958248051fe8000000000000df73497a9bd80000000000072d7b92ef8c1 <|
  consChunk 288 0x80000000000009be8ee7977b800000000000606dce7ba3588000000000001730dc825e83 <|
  consChunk 288 0x8000000000000084c356baaf8000000000002c1f112f5e2a80000000000031c9c489ef6b <|
  0x800000000001052a75340065800000000000c0c2d1b38d23800000000000000092f83092

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5127` pass. -/
theorem node5127_first : firstCheck 5127 node5127 = true := by
  cega

/-- The fields `13` to `24` of the node `5127` pass. -/
theorem node5127_second : fieldsCheck 13 12 5127 node5127 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

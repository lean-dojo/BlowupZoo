/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0108
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `960` to `967` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `960` to `967`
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

* `node0960` to `node0967`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0960_first`, `_second` to `node0967_first`, `_second`: the two tests of a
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

/-- The stored value of the node `960`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0960 : ℕ :=
  consChunk 288 0x800000000000b1fe00fdb39c800000000002506ffb9d0c2b7ffffffffffd503635ba515f <|
  consChunk 288 0x8000000000004c6d4b91bf5b7fffffffffff55ca034577827fffffffffff725f0a78def6 <|
  consChunk 288 0x7fffffffffffc3667e6a2db48000000000001da8619ff5a97fffffffffff9fe918d86ba8 <|
  consChunk 288 0x80000000000000c6123f96e47fffffffffffc75ad9803ce68000000000002b72118572c5 <|
  consChunk 288 0x7fffffffffffd2f5854245e17fffffffffffefdd15c0ff1780000000000010b13ee11697 <|
  consChunk 288 0x80000000000007b88f920c758000000000000e495fb98c4380000000000004434940cd2c <|
  consChunk 288 0x7ffffffffffff9f77204c48d80000000000020db19bf689c7ffffffffffff67c032773f4 <|
  consChunk 288 0x7fffffffffffed197d519d947ffffffffffff6f5a8016a397ffffffffffffa84525581b6 <|
  consChunk 288 0x8000000001a2e01bf6d90f388000000002302c350a3063407ffffffffffff8e88e160ee5 <|
  consChunk 288 0x80000000004e838a1ba730b1800000000088c19a6c4b67f48000000000cfac71888d7597 <|
  consChunk 288 0x8000000000540d1ec331d6608000000000191540df3f4a448000000000230a14fcaa7f21 <|
  consChunk 288 0x80000000004891031ec60ab280000000000b7063c74d1b6b800000000002c12f54d4e148 <|
  consChunk 288 0x80000000000628b7cb5b315b80000000000a503033a216a58000000000741ad23f3cbf7f <|
  consChunk 288 0x80000000000cd98b34599a6380000000001652ca50321c9e800000000028429b62c644a5 <|
  consChunk 288 0x80000000001e66fd00c36e0b800000000006450caba7e7ab80000000000ddd015da72f39 <|
  consChunk 288 0x80000000000f48987d0e321880000000000a91f046f845e580000000001abe3312916ee7 <|
  consChunk 288 0x80000000000045704e223b87800000000006852fdf21702f8000000000056364f269ccd9 <|
  0x800000000000a951a571c396800000000005842d95a140c780000000000000090e47dad2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `960` pass. -/
theorem node0960_first : firstCheck 960 node0960 = true := by
  cega

/-- The fields `13` to `24` of the node `960` pass. -/
theorem node0960_second : fieldsCheck 13 12 960 node0960 = true := by
  cega

/-- The stored value of the node `961`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0961 : ℕ :=
  consChunk 288 0x800000000000ae97f4e03c6a80000000000243bde47c457e7ffffffffffd5e03fcfb1b95 <|
  consChunk 288 0x8000000000004a44cd7e65177fffffffffff58d7854e76557fffffffffff75b15f4cb12b <|
  consChunk 288 0x7fffffffffffc54beea13eb48000000000001d08a639e2c47fffffffffffa147819a423a <|
  consChunk 288 0x80000000000000715ea696f27fffffffffffc90eaa34e4bb8000000000002b3679baa86e <|
  consChunk 288 0x7fffffffffffd426c11fb9657ffffffffffff042d8bc342880000000000010fc78621b40 <|
  consChunk 288 0x80000000000007466a6531c88000000000000dd6d0d5e58f8000000000000488430a72a9 <|
  consChunk 288 0x7ffffffffffff9b7d4e42d8c800000000000205af68614397ffffffffffff6b98bb6ec05 <|
  consChunk 288 0x7fffffffffffed1458614c2d7ffffffffffff764c34ca18f7ffffffffffffaf2e058074a <|
  consChunk 288 0x8000000001a2f45d49deac31800000000230e3c385d2c79f7ffffffffffff8f548d202f7 <|
  consChunk 288 0x800000000050168da8f42ef1800000000089d665426942d58000000000d0081e893371b5 <|
  consChunk 288 0x800000000052a60baab46c2880000000001a6987d5f50efb80000000002484c230d0f5fc <|
  consChunk 288 0x800000000045c75b48d6f5ec80000000000a3e9f07d589b08000000000026e36e51c7051 <|
  consChunk 288 0x800000000006344c2fe708b7800000000009a6c5d39626108000000000750587746b218b <|
  consChunk 288 0x80000000000cfb8ce991430e800000000016f9f228a8da4c800000000026dd5337414b9f <|
  consChunk 288 0x80000000001e67f1d587bd3980000000000649069899bb5a80000000000d4f625c3a061c <|
  consChunk 288 0x80000000000fe7c8f4685cb480000000000af36b6c3f499180000000001b9c072e519f26 <|
  consChunk 288 0x80000000000043feb4698bb7800000000006bf7169a43a87800000000005d73c67c5abbe <|
  0x800000000000a91c1adce12a80000000000576da134a2c2b8000000000000008f606b794

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `961` pass. -/
theorem node0961_first : firstCheck 961 node0961 = true := by
  cega

/-- The fields `13` to `24` of the node `961` pass. -/
theorem node0961_second : fieldsCheck 13 12 961 node0961 = true := by
  cega

/-- The stored value of the node `962`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0962 : ℕ :=
  consChunk 288 0x800000000000ab29f4a3db648000000000023742af8c8a907ffffffffffd6bc790315034 <|
  consChunk 288 0x800000000000482d9f811a957fffffffffff5beb340137267fffffffffff78ebd19f0e51 <|
  consChunk 288 0x7fffffffffffc727ab06ce5d8000000000001c6fe30b48fb7fffffffffffa2ad067bc00e <|
  consChunk 288 0x800000000000002a0853e7f97fffffffffffcac442e21fe08000000000002af9c7c73fdc <|
  consChunk 288 0x7fffffffffffd55e318845477ffffffffffff0a4ecab518980000000000011470e95ab67 <|
  consChunk 288 0x80000000000006cf59b9abe08000000000000d6c524072da80000000000004c80dcd0561 <|
  consChunk 288 0x7ffffffffffff97dc62a2fb78000000000001fcf9eba081e7ffffffffffff6f42c0cf49d <|
  consChunk 288 0x7fffffffffffed18a518f2827ffffffffffff7d47d260cc87ffffffffffffb568f771057 <|
  consChunk 288 0x8000000001a28b3501b70b56800000000230f0852f08a6837ffffffffffff90794d5ac3e <|
  consChunk 288 0x8000000000518bf3d9f0e9a780000000008abbad6f28ab528000000000d01fc30e7a3f92 <|
  consChunk 288 0x8000000000512a3edcb9e69b80000000001bbc2d9ef9f4e7800000000025f60592dbc3ac <|
  consChunk 288 0x800000000042ee4452da9f2d8000000000091d7c833cf0f38000000000022a54bfb89fa7 <|
  consChunk 288 0x8000000000063c39b3d72cf680000000000909cdf131c44c800000000075b13a95a7c888 <|
  consChunk 288 0x80000000000d1356e6ff2b0380000000001796646040fc3b80000000002563ce3e640199 <|
  consChunk 288 0x80000000001e4d4458654174800000000006496a6f0f1e5780000000000cbdab1ec40969 <|
  consChunk 288 0x800000000010880310f5a69d80000000000b4a494b6d27c780000000001c6db37cce7c58 <|
  consChunk 288 0x8000000000004290d5c223c4800000000007001abe073b6c8000000000064754adc29643 <|
  0x800000000000a8d7c51798d78000000000056904f91afd9e8000000000000008dcaeae0e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `962` pass. -/
theorem node0962_first : firstCheck 962 node0962 = true := by
  cega

/-- The fields `13` to `24` of the node `962` pass. -/
theorem node0962_second : fieldsCheck 13 12 962 node0962 = true := by
  cega

/-- The stored value of the node `963`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0963 : ℕ :=
  consChunk 288 0x800000000000a7b583af86038000000000022b0262cf17df7ffffffffffd797bb64ad357 <|
  consChunk 288 0x80000000000046287c58850d7fffffffffff5f03d2f1b98f7fffffffffff7c0d71f8b6dc <|
  consChunk 288 0x7fffffffffffc8f8c04ee2c18000000000001bde183797e47fffffffffffa4192ffaf528 <|
  consChunk 288 0x7fffffffffffffefe70515957fffffffffffcc7a57ab8d1b8000000000002abba2256973 <|
  consChunk 288 0x7fffffffffffd69ab883e2247ffffffffffff1033f03951b800000000000119055e4fad4 <|
  consChunk 288 0x80000000000006541a345d758000000000000d09d5334772800000000000050271575b8e <|
  consChunk 288 0x7ffffffffffff9497e9762aa8000000000001f39bb2de9d77ffffffffffff72bdee8a506 <|
  consChunk 288 0x7fffffffffffed265438db937ffffffffffff84451d3a7297ffffffffffffbaf6ccbef4a <|
  consChunk 288 0x8000000001a19fd366e062098000000002304d2fec44840e7ffffffffffff91f36abd13d <|
  consChunk 288 0x800000000052e13451f7de3780000000008b6e81efb2e72f8000000000cff13eb9e8f5df <|
  consChunk 288 0x80000000004f9b7d69d7dbc580000000001d0b4f3e13c4378000000000275b6ea4ef0a65 <|
  consChunk 288 0x800000000040093a03359f968000000000080dea8e04f8e4800000000001f5583e3d39d9 <|
  consChunk 288 0x8000000000064075c452aebc8000000000087a2e2fea92ab8000000000761d338645770b <|
  consChunk 288 0x80000000000d20c3a0f25266800000000018272ffac35645800000000023d8744b04d764 <|
  consChunk 288 0x80000000001e171bee549a008000000000064628b558bf3680000000000c28d7329eefbb <|
  consChunk 288 0x80000000001127de8db350a380000000000b95ae4893b74580000000001d3169ec7b0d9c <|
  consChunk 288 0x8000000000004127321aaddd80000000000746b825d9227b800000000006b25a95cc2fe0 <|
  0x800000000000a88046fa643a8000000000055a86e016e1548000000000000008c28658fe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `963` pass. -/
theorem node0963_first : firstCheck 963 node0963 = true := by
  cega

/-- The fields `13` to `24` of the node `963` pass. -/
theorem node0963_second : fieldsCheck 13 12 963 node0963 = true := by
  cega

/-- The stored value of the node `964`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0964 : ℕ :=
  consChunk 288 0x800000000000a43c0b3a80f88000000000021effc541c4df7ffffffffffd871c111cc85d <|
  consChunk 288 0x8000000000004435e0dbfa657fffffffffff62204782b8527fffffffffff7f15b73f665c <|
  consChunk 288 0x7fffffffffffcabe5faa1d528000000000001b532b1091877fffffffffffa58b939ffb2e <|
  consChunk 288 0x7fffffffffffffc2b436d7e77fffffffffffce2fa61f41878000000000002a7ba21cc81e <|
  consChunk 288 0x7fffffffffffd7db377d7fd47ffffffffffff15dca8be30680000000000011d79e4c27a5 <|
  consChunk 288 0x80000000000005d570700d588000000000000caf35d95a2a80000000000005373ec21fe9 <|
  consChunk 288 0x7ffffffffffff91b2d19f1d58000000000001e9a0289f3e37ffffffffffff760a8923f5c <|
  consChunk 288 0x7fffffffffffed3d471027137ffffffffffff8b3bfa4a30f7ffffffffffffbfd9e2fbaaf <|
  consChunk 288 0x8000000001a02de9ab413e4480000000022ef5c6dddd7c197ffffffffffff93be821ebb4 <|
  consChunk 288 0x8000000000541402faa8836b80000000008bec187754520b8000000000cf7b070fe5a44c <|
  consChunk 288 0x80000000004dfb9e35a3f97280000000001e55036c351584800000000028b2808d1fb557 <|
  consChunk 288 0x80000000003d1bcbb679fa5f80000000000710b4fcb6ebbd800000000001ceea27d3eb76 <|
  consChunk 288 0x80000000000640fcbde1dbc0800000000007f8ae79e3dc6e80000000007649239067f9f0 <|
  consChunk 288 0x80000000000d23c2a2c21db7800000000018ab7d8b26f96f8000000000223dd61a7bfdbb <|
  consChunk 288 0x80000000001dc5e3d59de6a18000000000063f39ffe9883d80000000000b91ecd2d22b18 <|
  consChunk 288 0x800000000011c5eb996c16db80000000000bd4dd6d3158b480000000001de57d41f71799 <|
  consChunk 288 0x8000000000003fc22b6e186d80000000000792b4172d0c21800000000007170d52885ab6 <|
  0x800000000000a816ec1f94a28000000000054b65465f97ca8000000000000008a7510ec5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `964` pass. -/
theorem node0964_first : firstCheck 964 node0964 = true := by
  cega

/-- The fields `13` to `24` of the node `964` pass. -/
theorem node0964_second : fieldsCheck 13 12 964 node0964 = true := by
  cega

/-- The stored value of the node `965`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0965 : ℕ :=
  consChunk 288 0x800000000000a0bed8e22d4a800000000002133c61f8d4457ffffffffffd94a51a5a5c8f <|
  consChunk 288 0x80000000000042560adf2dc67fffffffffff653f99c8d8a67fffffffffff82047f15ca9d <|
  consChunk 288 0x7fffffffffffcc77e0db7d748000000000001acee6d6b4dd7fffffffffffa703d4c03936 <|
  consChunk 288 0x7fffffffffffffa20bbe70b47fffffffffffcfe2f88ef1148000000000002a395481f447 <|
  consChunk 288 0x7fffffffffffd91e925c147f7ffffffffffff1b496e72bf6800000000000121c34ba1a90 <|
  consChunk 288 0x80000000000005542761ee308000000000000c5c3bd6f39880000000000005665137c58b <|
  consChunk 288 0x7ffffffffffff8f2f5ff65998000000000001df13721d8347ffffffffffff7929673a2bb <|
  consChunk 288 0x7fffffffffffed5d4fd1f5897ffffffffffff922480896177ffffffffffffc4161a2d87e <|
  consChunk 288 0x80000000019e31ff102af64680000000022ce7976f22f6547ffffffffffff95d59964123 <|
  consChunk 288 0x800000000055224ad205632980000000008c31f36f6f025d8000000000cebc183aed53b4 <|
  consChunk 288 0x80000000004c4c85776928fa80000000001f975b7692987f800000000029f8c34ba2dbfd <|
  consChunk 288 0x80000000003a29900e3e4fc8800000000006268375e63302800000000001b68d9c43daac <|
  consChunk 288 0x8000000000063dd20516c94680000000000785f88c412ceb8000000000763526e80735c8 <|
  consChunk 288 0x80000000000d1c595b4c2b77800000000019229080da7c6a80000000002096a3c864a618 <|
  consChunk 288 0x80000000001d5a49623a17ab800000000006349f3174ed2280000000000af9fc95085a53 <|
  consChunk 288 0x80000000001260ba208eade180000000000c073b9356cbd980000000001e8866845e8500 <|
  consChunk 288 0x8000000000003e6206555711800000000007e35aae9e1c7c8000000000077442e3255863 <|
  0x800000000000a79a8ca5adbe8000000000053bb2c3e6e9ca80000000000000088b19f9c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `965` pass. -/
theorem node0965_first : firstCheck 965 node0965 = true := by
  cega

/-- The fields `13` to `24` of the node `965` pass. -/
theorem node0965_second : fieldsCheck 13 12 965 node0965 = true := by
  cega

/-- The stored value of the node `966`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0966 : ℕ :=
  consChunk 288 0x8000000000009d3f1e05a2d780000000000207b891b0cfdf7ffffffffffda2141c3bef22 <|
  consChunk 288 0x8000000000004088f9597f8b7fffffffffff6860f46c2cd97fffffffffff84da0c0f583a <|
  consChunk 288 0x7fffffffffffce24c388833c8000000000001a50fdfa46847fffffffffffa881a49d1ddc <|
  consChunk 288 0x7fffffffffffff8d6ce7767c7fffffffffffd1932915757180000000000029f43afb84f9 <|
  consChunk 288 0x7fffffffffffda63b271904d7ffffffffffff207b7e6c8d5800000000000125d64b1bb62 <|
  consChunk 288 0x80000000000004d10e90d7fc8000000000000c109b355f7d800000000000058f8e917dca <|
  consChunk 288 0x7ffffffffffff8d0f25769558000000000001d4024b97fef7ffffffffffff7c1be89638d <|
  consChunk 288 0x7fffffffffffed86321b9f0b7ffffffffffff98f709b929b7ffffffffffffc7b0c4aa92b <|
  consChunk 288 0x80000000019ba9c6ea1c8b3980000000022a212bf1aa55ee7ffffffffffff9833358f609 <|
  consChunk 288 0x8000000000560a26d290d6b580000000008c3e09873de7678000000000cdb3e19a749b67 <|
  consChunk 288 0x80000000004a901ff634e884800000000020d0632c0a33b880000000002b2bd72bba232c <|
  consChunk 288 0x800000000037361933a068638000000000054fd7169d7080800000000001aba2f25bdfc8 <|
  consChunk 288 0x800000000006370006bd34808000000000072297695824c6800000000075e1c4b6621774 <|
  consChunk 288 0x80000000000d0aa3b314e8cb8000000000198bc805f71d3780000000001ee5a2b768067f <|
  consChunk 288 0x80000000001cd539181cb47a80000000000626619b79f7fa80000000000a6220b4ec0156 <|
  consChunk 288 0x800000000012f6e122479b2e80000000000c2c523c4253fd80000000001f18c9c6c313fb <|
  consChunk 288 0x8000000000003d06eb2af9c980000000000837dda77b4b50800000000007c8ec21e867c8 <|
  0x800000000000a7088b3dabcb8000000000052b7fc3a78b4380000000000000086e003887

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `966` pass. -/
theorem node0966_first : firstCheck 966 node0966 = true := by
  cega

/-- The fields `13` to `24` of the node `966` pass. -/
theorem node0966_second : fieldsCheck 13 12 966 node0966 = true := by
  cega

/-- The stored value of the node `967`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0967 : ℕ :=
  consChunk 288 0x80000000000099bdf00392bf800000000001fc738b71d1a97ffffffffffdaf67261a66d1 <|
  consChunk 288 0x8000000000003ece6e23f6cf7fffffffffff6b83a35719407fffffffffff8797013beafd <|
  consChunk 288 0x7fffffffffffcfc4af8a792e80000000000019d90be8418c7fffffffffffaa04c1977cc4 <|
  consChunk 288 0x7fffffffffffff843c1b922c7fffffffffffd33f2418d70f80000000000029abce0c169d <|
  consChunk 288 0x7fffffffffffdba98915c9707ffffffffffff2574cadecd6800000000000129a7a5defe1 <|
  consChunk 288 0x800000000000044cf807ee368000000000000bcbf5b92bbe80000000000005b2e7c74416 <|
  consChunk 288 0x7ffffffffffff8b52f8aa6278000000000001c879e6083ef7ffffffffffff7ee3eb57018 <|
  consChunk 288 0x7fffffffffffedb7a39f5b2f7ffffffffffff9fac431c2697ffffffffffffcab09047c56 <|
  consChunk 288 0x800000000198946623f46054800000000226a239a118bec47ffffffffffff9ad170366c5 <|
  consChunk 288 0x800000000056c9dc6aafbc7c80000000008c0ee7809aceab8000000000cc6233eaddce2c <|
  consChunk 288 0x800000000048c85e1c026bec800000000021fe213dd0f0d280000000002c49879921547a <|
  consChunk 288 0x80000000003444ea45e39fde8000000000048d0773df5484800000000001ad6c101b322f <|
  consChunk 288 0x8000000000062c981b43a8a3800000000006cef5e9580da88000000000754fed9f687020 <|
  consChunk 288 0x80000000000ceed447657728800000000019e69f792b824280000000001d2da3b32ee73e <|
  consChunk 288 0x80000000001c37db0df62fa38000000000061492f760ca54800000000009cb7b645aad03 <|
  consChunk 288 0x8000000000138705a90a1d1e80000000000c43d1dbbd22c380000000001f957a30e8114a <|
  consChunk 288 0x8000000000003bb0e7bb31de8000000000088f58dc224a9380000000000814186f795f9f <|
  0x800000000000a662a9019c788000000000051ab94d52dc4380000000000000085027df46

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `967` pass. -/
theorem node0967_first : firstCheck 967 node0967 = true := by
  cega

/-- The fields `13` to `24` of the node `967` pass. -/
theorem node0967_second : fieldsCheck 13 12 967 node0967 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing

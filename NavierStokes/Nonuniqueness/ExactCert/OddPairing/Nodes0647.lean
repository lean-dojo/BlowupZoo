/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0635
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5176` to `5183` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5176` to `5183`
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

* `node5176` to `node5183`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5176_first`, `_second` to `node5183_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5176`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5176 : ℕ :=
  consChunk 288 0x80000000000000543d7888dd800000000000016adc19c6b97ffffffffffffe017b40d1ea <|
  consChunk 288 0x8000000000000030de5bf1d67fffffffffffffa6a84098b17fffffffffffff9e0d80d7a8 <|
  consChunk 288 0x7fffffffffffffe4f54d92348000000000000019c6b19dfc7fffffffffffffc8f447f988 <|
  consChunk 288 0x8000000000000011dc9337677ffffffffffffff808e5d5308000000000000027d274b117 <|
  consChunk 288 0x7ffffffffffffffca9cda7017ffffffffffffff28c99fe688000000000000017dcfd75e5 <|
  consChunk 288 0x7ffffffffffffff70d535ca08000000000000013b584ad277ffffffffffffffef977373a <|
  consChunk 288 0x8000000000000001bfce6ea5800000000000000111a03a477ffffffffffffff747924ac3 <|
  consChunk 288 0x7ffffffffffffffe438706607ffffffffffffffd6d1240007ffffffffffffff1493ff50b <|
  consChunk 288 0x80000000001d468257385561800000000300e4d04631ed6c80000000000000027850b103 <|
  consChunk 288 0x8000000000006186f57085c48000000000019e109b532d03800000000000e5c28842040e <|
  consChunk 288 0x8000000000004c386b2db65a80000000000063989919782e800000000000774869cba83d <|
  consChunk 288 0x8000000000001895769b74df800000000000249dbcab950980000000000030fb5a4c46ca <|
  consChunk 288 0x80000000000004175c38d3268000000000002311ecba158c800000000000055d3c5b778f <|
  consChunk 288 0x8000000000000e873d35aa4280000000000000a0c2dd94c58000000000001c5b190c44e7 <|
  consChunk 288 0x8000000000001523e56fca9980000000000003dc184a0f6f8000000000000e0a12d2343c <|
  consChunk 288 0x800000000000008f3646ce218000000000000fc25850818f80000000000005074af0072b <|
  consChunk 288 0x8000000000000029efb795b5800000000000050b10c2048b8000000000000822c37ef74e <|
  0x800000000000ead4478a08458000000000008aeaf033d47880000000000000006af917f7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5176` pass. -/
theorem node5176_first : firstCheck 5176 node5176 = true := by
  cega

/-- The fields `13` to `24` of the node `5176` pass. -/
theorem node5176_second : fieldsCheck 13 12 5176 node5176 = true := by
  cega

/-- The stored value of the node `5177`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5177 : ℕ :=
  consChunk 288 0x8000000000000052411765a8800000000000016337ece3947ffffffffffffe0b6613cace <|
  consChunk 288 0x800000000000002ff61d4d4a7fffffffffffffa8ba2573097fffffffffffffa0014bc085 <|
  consChunk 288 0x7fffffffffffffe57056b2c28000000000000019612124a87fffffffffffffca51a30ad9 <|
  consChunk 288 0x8000000000000011709028ac7ffffffffffffff80d0dfe528000000000000026d4ba6e47 <|
  consChunk 288 0x7ffffffffffffffc937a53297ffffffffffffff2db0814ca800000000000001736b4aeb2 <|
  consChunk 288 0x7ffffffffffffff7549acc228000000000000013340528e47fffffffffffffff031bc06d <|
  consChunk 288 0x8000000000000001a8a9985b80000000000000012abe69327ffffffffffffff77c0c3634 <|
  consChunk 288 0x7ffffffffffffffe39f184897ffffffffffffffd7c649c457ffffffffffffff1b0389b55 <|
  consChunk 288 0x80000000001d04ec142219408000000002fbd0976285c575800000000000000261064c65 <|
  consChunk 288 0x8000000000005d978aabe1a9800000000001993b46ae9899800000000000de3531f2f653 <|
  consChunk 288 0x8000000000004a7a217dc85c8000000000005facbabf7e2a80000000000075ac5eb1724d <|
  consChunk 288 0x80000000000017c2ca86220e80000000000022e0c0fce6948000000000003064851edfee <|
  consChunk 288 0x80000000000003f66e0a151b8000000000002160455b6a0680000000000005088bf7d127 <|
  consChunk 288 0x8000000000000ddca4c3773680000000000000950c5568cd8000000000001b05884505fb <|
  consChunk 288 0x80000000000014198a4e41fb80000000000003c096c3ceed8000000000000d54094108f5 <|
  consChunk 288 0x8000000000000086f06849098000000000000f04b11b657680000000000004cdc7293344 <|
  consChunk 288 0x800000000000002909fa21db80000000000004c8ef4a51ba80000000000007c099c6a2d7 <|
  0x800000000000ea5041826e2c8000000000008a132b78756380000000000000006a58e01d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5177` pass. -/
theorem node5177_first : firstCheck 5177 node5177 = true := by
  cega

/-- The fields `13` to `24` of the node `5177` pass. -/
theorem node5177_second : fieldsCheck 13 12 5177 node5177 = true := by
  cega

/-- The stored value of the node `5178`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5178 : ℕ :=
  consChunk 288 0x80000000000000505372af77800000000000015bc5e826c17ffffffffffffe1516873f5a <|
  consChunk 288 0x800000000000002f151b2d737fffffffffffffaabd2bf0917fffffffffffffa1e71f8451 <|
  consChunk 288 0x7fffffffffffffe5e704a1da8000000000000018fe80ed807fffffffffffffcba4d7e18c <|
  consChunk 288 0x800000000000001107a653227ffffffffffffff8100b47f28000000000000025de75f2ec <|
  consChunk 288 0x7ffffffffffffffc7cd9fcb27ffffffffffffff327a323668000000000000016955eab25 <|
  consChunk 288 0x7ffffffffffffff79983dc7e8000000000000012b5f02bda7fffffffffffffff0c5d5402 <|
  consChunk 288 0x8000000000000001922f7c24800000000000000143d8bbef7ffffffffffffff7af4f31bd <|
  consChunk 288 0x7ffffffffffffffe306b5d647ffffffffffffffd8bc86b117ffffffffffffff2147c224a <|
  consChunk 288 0x80000000001cc37403eeb0088000000002f6c53d2ce1cb4180000000000000024a01210c <|
  consChunk 288 0x80000000000059c0dff870f9800000000001946046f75e2c800000000000d6e0924de3e5 <|
  consChunk 288 0x80000000000048ca8bd3cde08000000000005bd81eea7985800000000000740f029c2a71 <|
  consChunk 288 0x80000000000016f9193a5d72800000000000212effecfa688000000000002fcc5382d7a8 <|
  consChunk 288 0x80000000000003d688136e798000000000001fbb137c6a5780000000000004b757c0aa8a <|
  consChunk 288 0x8000000000000d368c0f5be48000000000000089decc6e9280000000000019bdc3836f84 <|
  consChunk 288 0x80000000000013198f9aa0fd80000000000003a5cbfdcea68000000000000ca3e0767bdd <|
  consChunk 288 0x800000000000007f3d07fa328000000000000e4cb3f260ea800000000000049575d97779 <|
  consChunk 288 0x800000000000002829d13e7c8000000000000489bc553bc8800000000000076218504afe <|
  0x800000000000e9cc1b4a6558800000000000893d0e92f1b1800000000000000069ba7514

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5178` pass. -/
theorem node5178_first : firstCheck 5178 node5178 = true := by
  cega

/-- The fields `13` to `24` of the node `5178` pass. -/
theorem node5178_second : fieldsCheck 13 12 5178 node5178 = true := by
  cega

/-- The stored value of the node `5179`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5179 : ℕ :=
  consChunk 288 0x800000000000004e73fdef088000000000000154847cff1c7ffffffffffffe1e8e369e62 <|
  consChunk 288 0x800000000000002e3afea25b7fffffffffffffacb1d941b97fffffffffffffa3bf8337b3 <|
  consChunk 288 0x7fffffffffffffe659970fba80000000000000189eb4a6447fffffffffffffccee43d3ca <|
  consChunk 288 0x8000000000000010a1b8e8087ffffffffffffff8120201c28000000000000024ef63a06d <|
  consChunk 288 0x7ffffffffffffffc66023a577ffffffffffffff37275f8ed8000000000000015f8cd0038 <|
  consChunk 288 0x7ffffffffffffff7dc29c82b80000000000000123b2a63a47fffffffffffffff154316ed <|
  consChunk 288 0x80000000000000017c57122180000000000000015ce408e77ffffffffffffff7e163a88b <|
  consChunk 288 0x7ffffffffffffffe26f831e07ffffffffffffffd9b3594527ffffffffffffff276203c13 <|
  consChunk 288 0x80000000001c8215a2c8954d8000000002f1c2b4bb664fe5800000000000000233444877 <|
  consChunk 288 0x8000000000005602039a1b938000000000018f7d5e6b57ab800000000000cfc1f11aef36 <|
  consChunk 288 0x8000000000004729158cf8ed800000000000581a4c70a5a7800000000000726ed37b2840 <|
  consChunk 288 0x80000000000016378c7948df8000000000001f884fb742e98000000000002f31f88d8e65 <|
  consChunk 288 0x80000000000003b7a724e5b58000000000001e2221f0c6208000000000000469847b4014 <|
  consChunk 288 0x8000000000000c94f089ad6f800000000000007f398d4f4180000000000018831843af3d <|
  consChunk 288 0x8000000000001223879c977a800000000000038bb5f2ba958000000000000bf9738ae462 <|
  consChunk 288 0x8000000000000078157235ee8000000000000d9a50f41a3e800000000000045e5c3e11b0 <|
  consChunk 288 0x80000000000000274f15b24e800000000000044d5744b2b480000000000007071f166f79 <|
  0x800000000000e94846dc071380000000000088695e5cd5d08000000000000000691d34b6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5179` pass. -/
theorem node5179_first : firstCheck 5179 node5179 = true := by
  cega

/-- The fields `13` to `24` of the node `5179` pass. -/
theorem node5179_second : fieldsCheck 13 12 5179 node5179 = true := by
  cega

/-- The stored value of the node `5180`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5180 : ℕ :=
  consChunk 288 0x800000000000004ca1c5720d800000000000014d71bb16ee7ffffffffffffe27cf17a9f3 <|
  consChunk 288 0x800000000000002d671e9f3b7fffffffffffffae9908dda47fffffffffffffa58b5a6464 <|
  consChunk 288 0x7fffffffffffffe6c89297388000000000000018418587017fffffffffffffce2e8cd0c8 <|
  consChunk 288 0x80000000000000103e8d18c17ffffffffffffff81348a74580000000000000240703c2b0 <|
  consChunk 288 0x7ffffffffffffffc4f2d30247ffffffffffffff3bb8925ae800000000000001560a7c0b7 <|
  consChunk 288 0x7ffffffffffffff81cc281c28000000000000011c384f2177fffffffffffffff1de4acf3 <|
  consChunk 288 0x80000000000000016708a4d2800000000000000175bc57737ffffffffffffff8124fff93 <|
  consChunk 288 0x7ffffffffffffffe1da157d17ffffffffffffffdaa956bcc7ffffffffffffff2d5481d13 <|
  consChunk 288 0x80000000001c40e0db0eaef58000000002ecc89eb872e93a80000000000000021cdefc40 <|
  consChunk 288 0x800000000000525d2008fe548000000000018a9514977d45800000000000c8dbabd244f9 <|
  consChunk 288 0x8000000000004594c86cabbc800000000000547559202b3580000000000070cc680babfc <|
  consChunk 288 0x800000000000157d542ed3b78000000000001dedd66792428000000000002e95ade21d0d <|
  consChunk 288 0x8000000000000399c496d3a78000000000001c95ff317eb9800000000000041f34ca9bb8 <|
  consChunk 288 0x8000000000000bf80e02aa1d8000000000000075227e71008000000000001754a397d801 <|
  consChunk 288 0x8000000000001136dd2554ff80000000000003724fd9fbda8000000000000b54e16ea22c <|
  consChunk 288 0x80000000000000716d259a988000000000000ced9e0fc7ea800000000000042891be69df <|
  consChunk 288 0x800000000000002679a178f08000000000000413934a20e980000000000006af88aa5552 <|
  0x800000000000e8c4716afed380000000000087977aeae859800000000000000068818fe5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5180` pass. -/
theorem node5180_first : firstCheck 5180 node5180 = true := by
  cega

/-- The fields `13` to `24` of the node `5180` pass. -/
theorem node5180_second : fieldsCheck 13 12 5180 node5180 = true := by
  cega

/-- The stored value of the node `5181`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5181 : ℕ :=
  consChunk 288 0x800000000000004adb92ee4380000000000001468b71cefc7ffffffffffffe30db56d421 <|
  consChunk 288 0x800000000000002c989be6857fffffffffffffb073ce61477fffffffffffffa74bc63d62 <|
  consChunk 288 0x7fffffffffffffe734a8c5aa8000000000000017e6aa8e007fffffffffffffcf668877b3 <|
  consChunk 288 0x800000000000000fddd4ce587ffffffffffffff81456b1da800000000000002324aec1ce <|
  consChunk 288 0x7ffffffffffffffc38ad6f3a7ffffffffffffff402e3998e8000000000000014cc7b8492 <|
  consChunk 288 0x7ffffffffffffff85b95509580000000000000114ec465cf7fffffffffffffff2664447e <|
  consChunk 288 0x800000000000000152232d2480000000000000018e2cb5fc7ffffffffffffff8421916e5 <|
  consChunk 288 0x7ffffffffffffffe14743d187ffffffffffffffdb9c7c8017ffffffffffffff3321f8899 <|
  consChunk 288 0x80000000001bfff6121ff6708000000002e7d65c1c72779e800000000000000206e8af57 <|
  consChunk 288 0x8000000000004ed694c654de80000000000185ae0b1c7bb7800000000000c233d5371127 <|
  consChunk 288 0x800000000000440c75712aef80000000000050ed1eb9f40b8000000000006f2a3f08db0a <|
  consChunk 288 0x80000000000014c9cc5cf71f8000000000001c6198a77ed38000000000002df89f5f184d <|
  consChunk 288 0x800000000000037cd6c568718000000000001b17b9ad89c080000000000003d8b3316b31 <|
  consChunk 288 0x8000000000000b60489bea33800000000000006ba2598ef380000000000016317a022514 <|
  consChunk 288 0x8000000000001052ec1df9588000000000000359929683c68000000000000ab6758a7704 <|
  consChunk 288 0x800000000000006b3326c8cc8000000000000c46c930b3f080000000000003f438ee6443 <|
  consChunk 288 0x8000000000000025a94fb86c80000000000003dc3c8ab12b800000000000065b2ef36937 <|
  0x800000000000e840b9717d7580000000000086c72b4628f7800000000000000067e7a86d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5181` pass. -/
theorem node5181_first : firstCheck 5181 node5181 = true := by
  cega

/-- The fields `13` to `24` of the node `5181` pass. -/
theorem node5181_second : fieldsCheck 13 12 5181 node5181 = true := by
  cega

/-- The stored value of the node `5182`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5182 : ℕ :=
  consChunk 288 0x800000000000004920207641800000000000013fcf61577f7ffffffffffffe39b52634a6 <|
  consChunk 288 0x800000000000002bce8875bf7fffffffffffffb2434b383b7fffffffffffffa901f971a9 <|
  consChunk 288 0x7fffffffffffffe79e96b06380000000000000178dd49ba07fffffffffffffd09718e366 <|
  consChunk 288 0x800000000000000f7f3d6ec27ffffffffffffff815ac8da5800000000000002247b1e47b <|
  consChunk 288 0x7ffffffffffffffc22dcc5c07ffffffffffffff4488b851d80000000000000143bcd5940 <|
  consChunk 288 0x7ffffffffffffff898edbcc78000000000000010dcaa69ee7fffffffffffffff2ee67a85 <|
  consChunk 288 0x80000000000000013d839af58000000000000001a5fa962a7ffffffffffffff870c30cce <|
  consChunk 288 0x7ffffffffffffffe0b7fe99a7ffffffffffffffdc8aa10197ffffffffffffff38cd4032b <|
  consChunk 288 0x80000000001bbf7eb4b65dc28000000002e2eb2e7bb205758000000000000001f17b73f8 <|
  consChunk 288 0x8000000000004b73ab2b4b7e80000000000180d1747c6edc800000000000bbd230349e48 <|
  consChunk 288 0x800000000000428ee914f4a08000000000004d861e177eb88000000000006d8c258ea7f2 <|
  consChunk 288 0x800000000000141c95e64f858000000000001ae5e1a067f98000000000002d5ca1e79719 <|
  consChunk 288 0x8000000000000360d23b6bc280000000000019a885c9341b8000000000000396557de448 <|
  consChunk 288 0x8000000000000ace0fafbcfe8000000000000062c090370b8000000000001518ce7832ce <|
  consChunk 288 0x8000000000000f771bee8317800000000000034175b634528000000000000a1e88abe328 <|
  consChunk 288 0x8000000000000065544369298000000000000ba6065759f880000000000003c1767dbb05 <|
  consChunk 288 0x8000000000000024ddfcb71b80000000000003a71eb5820a8000000000000609efe38967 <|
  0x800000000000e7bd3fb07c0080000000000085f8c114f60b8000000000000000674f3565

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5182` pass. -/
theorem node5182_first : firstCheck 5182 node5182 = true := by
  cega

/-- The fields `13` to `24` of the node `5182` pass. -/
theorem node5182_second : fieldsCheck 13 12 5182 node5182 = true := by
  cega

/-- The stored value of the node `5183`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5183 : ℕ :=
  consChunk 288 0x80000000000000476e4ea43080000000000001393b7098917ffffffffffffe425e89d313 <|
  consChunk 288 0x800000000000002b0811d7f87fffffffffffffb408814df97fffffffffffffaaaf084595 <|
  consChunk 288 0x7fffffffffffffe807015f75800000000000001736bbc70b7fffffffffffffd1c106dacc <|
  consChunk 288 0x800000000000000f227f78e27ffffffffffffff817b9eeb380000000000000216f6e5b0b <|
  consChunk 288 0x7ffffffffffffffc0e09be947ffffffffffffff48c874cfa8000000000000013ae304072 <|
  consChunk 288 0x7ffffffffffffff8d50da4ca80000000000000106d0010317fffffffffffffff3789d98e <|
  consChunk 288 0x8000000000000001290c75628000000000000001bcf2341e7ffffffffffffff89e5217d8 <|
  consChunk 288 0x7ffffffffffffffe02d22bbd7ffffffffffffffdd71eb7017ffffffffffffff3e58da636 <|
  consChunk 288 0x80000000001b7fa3e539c3048000000002de065ecf2dde648000000000000001dcade6e6 <|
  consChunk 288 0x8000000000004839342867148000000000017c090491b791800000000000b5bdfa0b9b39 <|
  consChunk 288 0x800000000000411b1fb513c78000000000004a44540265f58000000000006bf6595798fc <|
  consChunk 288 0x80000000000013759e5b0b5b800000000000197ca9a30c0e8000000000002cc3c89d04f2 <|
  consChunk 288 0x8000000000000345ab30a908800000000000184963c4febd80000000000003586109014b <|
  consChunk 288 0x8000000000000a41c0631cfe800000000000005a803c738c800000000000140a109d754e <|
  consChunk 288 0x8000000000000ea2f62a92d28000000000000329f0aaa7c9800000000000098d623f37cb <|
  consChunk 288 0x800000000000005fbe11a0e38000000000000b0b7d9b24fd800000000000039068889cac <|
  consChunk 288 0x80000000000000241785d1ea80000000000003740bc30db980000000000005bbb0e5b748 <|
  0x800000000000e73ab1ee29e4800000000000852c1fd8b62b800000000000000066b842fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5183` pass. -/
theorem node5183_first : firstCheck 5183 node5183 = true := by
  cega

/-- The fields `13` to `24` of the node `5183` pass. -/
theorem node5183_second : fieldsCheck 13 12 5183 node5183 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
